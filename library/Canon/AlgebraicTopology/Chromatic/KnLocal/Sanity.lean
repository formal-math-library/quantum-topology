import Canon.AlgebraicTopology.Chromatic.HoSpectra.Sanity
import Canon.AlgebraicTopology.Chromatic.KnLocal
import Canon.Lemmas.ComplementaryLemmas.VectorTriangles
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.ObjectProperty.Orthogonal

universe u w

open CategoryTheory Limits MonoidalCategory Pretriangulated IsLocalRing

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- In a monoidal preadditive category, `X ⊗ Y` is zero when `X` is. -/
lemma isZero_tensor_left {V : Type*} [Category* V] [Preadditive V] [MonoidalCategory V]
    [MonoidalPreadditive V] {X : V} (Y : V) (hX : IsZero X) : IsZero (X ⊗ Y) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← MonoidalCategory.id_whiskerRight, hX.eq_of_src (𝟙 X) 0,
      MonoidalPreadditive.zero_whiskerRight])

/-- In a monoidal preadditive category, `X ⊗ Y` is zero when `Y` is. -/
lemma isZero_tensor_right {V : Type*} [Category* V] [Preadditive V] [MonoidalCategory V]
    [MonoidalPreadditive V] (X : V) {Y : V} (hY : IsZero Y) : IsZero (X ⊗ Y) :=
  (IsZero.iff_id_eq_zero _).2 (by
    rw [← MonoidalCategory.whiskerLeft_id, hY.eq_of_src (𝟙 Y) 0,
      MonoidalPreadditive.whiskerLeft_zero])

namespace AlgebraBimodules

variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {U : D ⥤ C} {A : D} [MonObj A] {B : Type*} [Category* B] [MonoidalCategory B]
  (𝓑 : AlgebraBimodules U A B) {suspPlus : TopCat.{w} ⥤ C} (G : 𝓑.GroupRing suspPlus)

omit [Preadditive C] [HasShift C ℤ] in
/-- `π_* A[∗] = A_*(∗) = π_* A`: the underlying spectrum of `A[∗]` is `A`, given `Σ∞₊ ∗ ≅ S`. -/
theorem groupRing_point (e : suspPlus.obj (TopCat.of PUnit.{w + 1}) ≅ 𝟙_ C) :
    Nonempty (𝓑.forget.obj (G.functor.obj (TopCat.of PUnit.{w + 1})) ≅ U.obj A) :=
  ⟨G.underlying.app _ ≪≫ whiskerLeftIso (U.obj A) e ≪≫ ρ_ _⟩

omit [HasShift C ℤ] in
/-- `A[∅] = 0`, given `Σ∞₊ ∅ = 0`. -/
theorem groupRing_empty [MonoidalPreadditive C] (h : IsZero (suspPlus.obj (TopCat.of PEmpty))) :
    IsZero (𝓑.forget.obj (G.functor.obj (TopCat.of PEmpty.{w + 1}))) :=
  (isZero_tensor_right _ h).of_iso (G.underlying.app _)

omit [Preadditive C] [HasShift C ℤ] [MonoidalCategory C] in
/-- `μ` at `(𝟙_B, M)` is the left action: `A ⊗_E M ⟶ 𝟙_B ⊗_A M ≅ M`, through the unit bimodule
`A ≅ 𝟙_B`, is `a ⊗ m ↦ a m`. It uses that `μ` is `A`-balanced, that `ε` is the unit of `A` and the
left unitality of the lax structure. -/
theorem unitBimodIso_inv_whiskerRight_μ (M : B) :
    𝓑.unitBimodIso.inv.hom ▷ (𝓑.toBimod.obj M).X ≫
      Functor.LaxMonoidal.μ (𝓑.toBimod ⋙ Bimod.forget (Mon.mk A)) (𝟙_ B) M ≫
        (𝓑.toBimod.map (λ_ M).hom).hom = (𝓑.toBimod.obj M).actLeft := by
  set F := 𝓑.toBimod ⋙ Bimod.forget (Mon.mk A)
  set u := 𝓑.toBimod.obj (𝟙_ B)
  set a := 𝓑.toBimod.obj M
  set e : A ⟶ u.X := 𝓑.unitBimodIso.inv.hom
  set ε' : 𝟙_ D ⟶ u.X := MonObj.one ≫ e
  have h : MonObj.mul ≫ e = e ▷ A ≫ u.actRight := 𝓑.unitBimodIso.inv.right_act_hom
  have h1 : e = (λ_ A).inv ≫ (ε' ▷ A) ≫ u.actRight := by
    rw [comp_whiskerRight, Category.assoc, ← h, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]
  have key : (λ_ A).inv ▷ a.X ≫ (ε' ▷ A) ▷ a.X ≫ (α_ u.X A a.X).hom ≫ u.X ◁ a.actLeft =
      a.actLeft ≫ (λ_ a.X).inv ≫ ε' ▷ a.X := by
    rw [associator_naturality_left_assoc, ← whisker_exchange, leftUnitor_inv_whiskerRight_assoc,
      Iso.inv_hom_id_assoc, ← leftUnitor_inv_naturality_assoc]
  have h2 : ε' ▷ a.X ≫ Functor.LaxMonoidal.μ F (𝟙_ B) M ≫ (𝓑.toBimod.map (λ_ M).hom).hom =
      (λ_ a.X).hom := by
    have := (Functor.LaxMonoidal.left_unitality F M).symm
    rw [𝓑.ε_eq] at this
    exact this
  suffices H : ∀ {Z : D} (m : u.X ⊗ a.X ⟶ Z) (y : Z ⟶ a.X),
      u.actRight ▷ a.X ≫ m = (α_ u.X A a.X).hom ≫ u.X ◁ a.actLeft ≫ m →
      ε' ▷ a.X ≫ m ≫ y = (λ_ a.X).hom → e ▷ a.X ≫ m ≫ y = a.actLeft from
    H _ _ (𝓑.μ_balanced (𝟙_ B) M) h2
  intro Z m y hb hy
  rw [h1]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% hb, reassoc_of% key, hy, Iso.inv_hom_id, Category.comp_id]

omit [Preadditive C] [HasShift C ℤ] in
/-- `A[-]` inverts `Σ∞₊`-equivalences: `A[f]` is an isomorphism of bimodules when `Σ∞₊ f` is an
isomorphism, as the underlying spectrum `A ⊗ Σ∞₊ f` of `A[f]` then is one. -/
theorem isIso_map_of_isIso_suspPlus {X Y : TopCat.{w}} (f : X ⟶ Y) [IsIso (suspPlus.map f)] :
    IsIso (G.functor.map f) := by
  have : IsIso (𝓑.forget.map (G.functor.map f)) :=
    (NatIso.isIso_map_iff G.underlying f).2 (by dsimp; infer_instance)
  exact isIso_of_reflects_iso _ 𝓑.forget

/-- Evenness transported along an isomorphism of underlying spectra. -/
lemma odd_vanish_of_iso {X Y : C} (i : X ≅ Y)
    (h : ∀ d : ℤ, Odd d → ∀ f : (𝟙_ C)⟦d⟧ ⟶ Y, f = 0) :
    ∀ d : ℤ, Odd d → ∀ f : (𝟙_ C)⟦d⟧ ⟶ X, f = 0 := fun d hd f => by
  rw [← Category.comp_id f, ← i.hom_inv_id, ← Category.assoc, h d hd (f ≫ i.hom), zero_comp]

/-- The unit bimodule is even iff `π_odd A = 0`. -/
theorem isEven_unit_iff :
    𝓑.isEven (𝟙_ B) ↔ ∀ d : ℤ, Odd d → ∀ f : (𝟙_ C)⟦d⟧ ⟶ U.obj A, f = 0 :=
  ⟨odd_vanish_of_iso 𝓑.unitIso.symm, odd_vanish_of_iso 𝓑.unitIso⟩

/-- A bimodule is even iff `π_{2k+1} M = 0` for every `k ∈ ℤ`. -/
theorem isEven_iff (M : B) :
    𝓑.isEven M ↔ ∀ (k : ℤ) (f : (𝟙_ C)⟦2 * k + 1⟧ ⟶ 𝓑.forget.obj M), f = 0 :=
  ⟨fun h k f => h _ ⟨k, rfl⟩ f, fun h d ⟨m, hm⟩ f => by subst hm; exact h m f⟩

/-- A bimodule with zero underlying spectrum is even. -/
theorem isEven_of_isZero {M : B} (hM : IsZero (𝓑.forget.obj M)) : 𝓑.isEven M :=
  fun _ _ _ => hM.eq_of_tgt _ _

/-- Example: a point is `A`-even when `π_odd A = 0` (for `A = K(n)`, even by construction). -/
theorem isEvenSpace_point (e : suspPlus.obj (TopCat.of PUnit.{w + 1}) ≅ 𝟙_ C)
    (hA : ∀ d : ℤ, Odd d → ∀ f : (𝟙_ C)⟦d⟧ ⟶ U.obj A, f = 0) :
    G.isEvenSpace (TopCat.of PUnit.{w + 1}) :=
  odd_vanish_of_iso (G.underlying.app _ ≪≫ whiskerLeftIso (U.obj A) e ≪≫ ρ_ _) hA

/-- The empty space is `A`-even, given `Σ∞₊ ∅ = 0`. -/
theorem isEvenSpace_empty [MonoidalPreadditive C] (h : IsZero (suspPlus.obj (TopCat.of PEmpty))) :
    G.isEvenSpace (TopCat.of PEmpty.{w + 1}) :=
  𝓑.isEven_of_isZero (groupRing_empty 𝓑 G h)

end AlgebraBimodules

namespace ComplementaryLemmas.Bimodules

variable [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] {U : D ⥤ C} {A : D} [MonObj A] {B : Type*} [Category* B] [MonoidalCategory B]
  (𝓑 : AlgebraBimodules U A B)

omit [Preadditive C] [HasShift C ℤ] [MonoidalCategory C] in
/-- The `E`-module underlying the free bimodule on `M` is `A ⊗_E M ⊗_E A`. -/
theorem nonempty_free_iso (M : D) :
    Nonempty ((𝓑.toBimod.obj (𝓑.free.obj M)).X ≅ (A ⊗ M) ⊗ A) := by
  have := 𝓑.isIso_free M (𝟙_ B)
  exact ⟨(𝓑.toBimod ⋙ Bimod.forget (Mon.mk A)).mapIso (ρ_ (𝓑.free.obj M)).symm ≪≫
    (@asIso _ _ _ _ _ this).symm ≪≫
    whiskerLeftIso (A ⊗ M) ((Bimod.forget (Mon.mk A)).mapIso 𝓑.unitBimodIso)⟩

omit [Preadditive C] [HasShift C ℤ] [MonoidalCategory C] in
/-- Every map of `E`-modules `M ⟶ A ⊗_E M ⊗_E A` is one map of bimodules from the free bimodule on
`M` to itself. -/
theorem nonempty_end_free_equiv (M : D) :
    Nonempty ((𝓑.free.obj M ⟶ 𝓑.free.obj M) ≃ (M ⟶ (A ⊗ M) ⊗ A)) := by
  obtain ⟨e⟩ := nonempty_free_iso 𝓑 M
  exact ⟨(𝓑.adj.homEquiv _ _).trans (e.homToEquiv)⟩

omit [Preadditive C] [HasShift C ℤ] [MonoidalCategory C] in
include 𝓑 in
/-- The unit bimodule is not zero if `A` is not zero. So a category with one object and one map is
not the category of `A`-`A`-bimodules. -/
theorem not_isZero_unit (hA : ¬ IsZero A) : ¬ IsZero (𝟙_ B) := fun h =>
  letI := 𝓑.preadditive
  letI := 𝓑.hasShift
  haveI := 𝓑.hasZeroObject
  haveI := 𝓑.additive
  letI := 𝓑.pretriangulated
  letI := 𝓑.commShift
  haveI := 𝓑.isTriangulated
  hA (((𝓑.toBimod ⋙ Bimod.forget (Mon.mk A)).map_isZero h).of_iso
    ((Bimod.forget (Mon.mk A)).mapIso 𝓑.unitBimodIso).symm)

/-- An object as a bimodule over the unit, by the unitors. -/
@[simps]
def toUnitBimod : D ⥤ Bimod (Mon.mk (𝟙_ D)) (Mon.mk (𝟙_ D)) where
  obj M :=
    { X := M
      actLeft := (λ_ M).hom
      actRight := (ρ_ M).hom
      one_actLeft := by simp [MonObj.one]
      left_assoc := by simp [MonObj.mul]
      actRight_one := by simp [MonObj.one]
      right_assoc := by simp [MonObj.mul, unitors_equal]
      middle_assoc := by simp }
  map f := { hom := f }

/-- For the unit algebra `E` the bimodules are the `E`-modules, all of them. -/
noncomputable def ofUnit (U : D ⥤ C) [U.ReflectsIsomorphisms] [HasCoproductsOfShape ℕ D]
    (hD : ComplementaryLemmas.IsExactTensor D) : AlgebraBimodules U (𝟙_ D) D where
  forget := U
  toBimod := toUnitBimod
  forgetIso := Iso.refl _
  unitBimodIso := Bimod.isoOfIso (Iso.refl (𝟙_ D))
    (by change (λ_ (𝟙_ D)).hom ≫ 𝟙 _ = 𝟙_ D ◁ 𝟙 _ ≫ (λ_ (𝟙_ D)).hom; simp)
    (by change (ρ_ (𝟙_ D)).hom ≫ 𝟙 _ = 𝟙 _ ▷ 𝟙_ D ≫ (λ_ (𝟙_ D)).hom; simp [unitors_equal])
  laxMonoidal := inferInstanceAs (𝟭 D).LaxMonoidal
  ε_eq := by change 𝟙 (𝟙_ D) = 𝟙 _ ≫ 𝟙 _; simp
  μ_balanced M N := by
    change (ρ_ M).hom ▷ N ≫ 𝟙 (M ⊗ N) = (α_ M (𝟙_ D) N).hom ≫ M ◁ (λ_ N).hom ≫ 𝟙 (M ⊗ N)
    simp
  isExactTensor := hD
  commShift := inferInstanceAs ((𝟭 D).CommShift ℤ)
  isTriangulated := inferInstanceAs (𝟭 D).IsTriangulated
  preservesCoproducts := inferInstanceAs (PreservesColimitsOfShape (Discrete ℕ) (𝟭 D))
  free := 𝟭 D
  adj := Adjunction.id
  isIso_free M N := by
    change IsIso ((𝟙_ D ◁ 𝟙 M ≫ (λ_ M).hom) ▷ N ≫ 𝟙 (M ⊗ N))
    infer_instance

attribute [local instance] VectorTriangles.trivialShift VectorTriangles.additive_trivialShift
  VectorTriangles.exactTriangles

/-- In vector spaces over `ℚ` the bimodules over `ℚ` are the vector spaces. -/
noncomputable def ofVectorSpaces :
    AlgebraBimodules (𝟭 (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) (ModuleCat.{0} ℚ) :=
  ofUnit _ VectorTriangles.isExactTensor

/-- A category with one object and one map is not the category of bimodules over `ℚ`. -/
theorem isEmpty_punit :
    IsEmpty (AlgebraBimodules (𝟭 (ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) (Discrete PUnit.{1})) :=
  ⟨fun 𝓑 => not_isZero_unit 𝓑
    (fun h => one_ne_zero (α := ℚ) ((ModuleCat.isZero_iff_subsingleton.1 h).elim (1 : ℚ) 0))
    ⟨fun _ => ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩,
      fun _ => ⟨⟨⟨eqToHom (Subsingleton.elim _ _)⟩, fun _ => Subsingleton.elim _ _⟩⟩⟩⟩

end ComplementaryLemmas.Bimodules
