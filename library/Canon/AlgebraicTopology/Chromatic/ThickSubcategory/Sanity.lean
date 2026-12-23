import Canon.AlgebraicTopology.Chromatic.ThickSubcategory
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Topology.Inseparable
import Mathlib.Topology.Separation.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace CategoryTheory

section Generators

variable {C : Type*} [Category* C] [HasShift C ℤ]

omit [HasShift C ℤ] in
/-- Unique lifting through `f` transfers along an isomorphism of sources. -/
private theorem existsUnique_lift_of_iso {A B X Y : C} (e : A ≅ B) (f : X ⟶ Y)
    (hB : ∀ h : B ⟶ Y, ∃! h' : B ⟶ X, h' ≫ f = h) (h : A ⟶ Y) :
    ∃! h' : A ⟶ X, h' ≫ f = h := by
  obtain ⟨k, hk, hu⟩ := hB (e.inv ≫ h)
  refine ⟨e.hom ≫ k, by
    dsimp only; rw [Category.assoc, hk, Iso.hom_inv_id_assoc], fun k' hk' => ?_⟩
  rw [← hu (e.inv ≫ k') (by dsimp only at hk' ⊢; rw [Category.assoc, hk']),
    Iso.hom_inv_id_assoc]

/-- Every shift `G⟦a⟧` of a weak generator `G` is a weak generator. -/
theorem IsWeakGenerator.shift {G : C} (hG : IsWeakGenerator G) (a : ℤ) :
    IsWeakGenerator (G⟦a⟧) := by
  intro X Y f hf
  refine hG f ?_
  rintro _ ⟨m⟩ h
  exact existsUnique_lift_of_iso ((shiftFunctorAdd' C a (m - a) m (by omega)).app G) f
    (hf _ ⟨m - a⟩) h

/-- Every shift `G⟦a⟧` of a strong generator `G` is a strong generator. -/
theorem IsShiftSeparator.shift {G : C} (hG : IsShiftSeparator G) (a : ℤ) :
    IsShiftSeparator (G⟦a⟧) := by
  intro X Y f g hfg
  refine hG f g ?_
  rintro _ ⟨m⟩ h
  have e := (shiftFunctorAdd' C a (m - a) m (by omega)).app G
  have := hfg _ ⟨m - a⟩ (e.inv ≫ h)
  simpa using e.hom ≫= this

variable [Preadditive C]

/-- If `G` is a weak generator and every map `G⟦n⟧ ⟶ X` is zero (`[G, X]_* = 0`), then `X` is a
zero object. -/
theorem IsWeakGenerator.isZero_of_forall_eq_zero [HasZeroObject C] {G X : C}
    (hG : IsWeakGenerator G) (hX : ∀ (n : ℤ) (h : G⟦n⟧ ⟶ X), h = 0) : IsZero X := by
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  have : IsIso (0 : X ⟶ Z) := hG _ (by
    rintro _ ⟨n⟩ h
    exact ⟨0, hZ.eq_of_tgt _ _, fun h' _ => hX n h'⟩)
  exact hZ.of_iso (asIso (0 : X ⟶ Z))

/-- If `G` is a strong generator, a morphism `f` killing every map `G⟦n⟧ ⟶ X` (zero on
`[G, -]_*`) is zero. -/
theorem IsShiftSeparator.eq_zero {G X Y : C} (hG : IsShiftSeparator G) (f : X ⟶ Y)
    (hf : ∀ (n : ℤ) (h : G⟦n⟧ ⟶ X), h ≫ f = 0) : f = 0 :=
  hG f 0 (by rintro _ ⟨n⟩ h; rw [hf n h, comp_zero])

end Generators

section Support

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]

/-- The support of a zero object is empty. -/
theorem chromaticSupport_eq_empty_of_isZero [MonoidalPreadditive C] (K : ℕ∞ → C) {X : C}
    (hX : IsZero X) : chromaticSupport K X = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun n ⟨k, f, hf⟩ => hf ?_
  have hZ : IsZero (K n ⊗ X) := by
    rw [IsZero.iff_id_eq_zero, ← MonoidalCategory.whiskerLeft_id (K n) X, hX.eq_of_src (𝟙 X) 0,
      MonoidalPreadditive.whiskerLeft_zero]
  exact hZ.eq_of_tgt _ _

/-- If every `K n` has a nonzero homotopy group (`K(n)_* ≠ 0`), the support of the unit is
everything: `supp(S⁰) = ℤ_{≥0} ∪ {∞}`. -/
theorem chromaticSupport_unit (K : ℕ∞ → C)
    (hK : ∀ n, ∃ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ K n), f ≠ 0) : chromaticSupport K (𝟙_ C) = Set.univ := by
  refine Set.eq_univ_of_forall fun n => ?_
  obtain ⟨k, f, hf⟩ := hK n
  exact ⟨k, f ≫ (ρ_ (K n)).inv, fun h => hf (by simpa using h =≫ (ρ_ (K n)).hom)⟩

/-- `C_0` is the whole subcategory `F` of finite spectra. -/
theorem chromaticThickSubcategory_zero (F : ObjectProperty C) (K : ℕ∞ → C) :
    chromaticThickSubcategory F K 0 = F := by
  funext X
  exact propext ⟨fun h => h.1, fun h => ⟨h, fun n _ => by simp⟩⟩

/-- The `C_n` decrease: `C_{n+1} ⊆ C_n`. -/
theorem chromaticThickSubcategory_succ_le (F : ObjectProperty C) (K : ℕ∞ → C) (n : ℕ) :
    chromaticThickSubcategory F K (n + 1) ≤ chromaticThickSubcategory F K n :=
  fun _ hX => ⟨hX.1, hX.2.trans (Set.Ici_subset_Ici.2 (by exact_mod_cast Nat.le_succ n))⟩

/-- An object with height `n` in its support is not in `C_{n+1}`. -/
theorem not_chromaticThickSubcategory_succ (F : ObjectProperty C) (K : ℕ∞ → C) {X : C} {n : ℕ}
    (hn : (n : ℕ∞) ∈ chromaticSupport K X) : ¬ chromaticThickSubcategory F K (n + 1) X :=
  fun h => absurd (Nat.cast_le.1 (Set.mem_Ici.1 (h.2 hn))) (by omega)

end Support

section Balmer

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] [Pretriangulated C] [MonoidalCategory C]

namespace BalmerSpectrum

/-- If the unit is a zero object, `Spc(C)` is empty (the analogue of `Spec 0 = ∅`). -/
theorem isEmpty_of_isZero_unit (h : IsZero (𝟙_ C)) : IsEmpty (BalmerSpectrum C) :=
  ⟨fun P => by
    have := P.isThick
    exact P.not_unit (P.carrier.prop_of_isZero h)⟩

/-- A point is a prime ⊗-ideal: `X ⊗ Y ∈ P ↔ X ∈ P ∨ Y ∈ P`. -/
theorem tensor_mem_iff (P : BalmerSpectrum C) (X Y : C) :
    P.carrier (X ⊗ Y) ↔ P.carrier X ∨ P.carrier Y :=
  ⟨P.prime, fun h => h.elim (P.tensor_left Y) (P.tensor_right X)⟩

/-- Balmer, Prop. 2.9: the closure of `{P}` is `{Q | Q ⊆ P}`. -/
theorem mem_closure_singleton_iff (P Q : BalmerSpectrum C) :
    Q ∈ closure ({P} : Set (BalmerSpectrum C)) ↔ Q.carrier ≤ P.carrier := by
  rw [← specializes_iff_mem_closure, specializes_iff_forall_open]
  constructor
  · intro h X hQ
    exact h {R | R.carrier X} (TopologicalSpace.isOpen_generateFrom_of_mem ⟨X, rfl⟩) hQ
  · intro h s hs
    change TopologicalSpace.GenerateOpen
      (Set.range fun X : C => {R : BalmerSpectrum C | R.carrier X}) s at hs
    induction hs with
    | basic s hs => obtain ⟨X, rfl⟩ := hs; exact fun hQ => h X hQ
    | univ => exact fun _ => trivial
    | inter s t _ _ hs ht => exact fun hQ => ⟨hs hQ.1, ht hQ.2⟩
    | sUnion S _ hS => exact fun ⟨t, ht, hQt⟩ => ⟨t, ht, hS t ht hQt⟩

/-- `Spc(C)` is T₀. -/
theorem t0Space : T0Space (BalmerSpectrum C) := by
  rw [t0Space_iff_inseparable]
  intro P Q h
  have h1 := (mem_closure_singleton_iff P Q).1 (specializes_iff_mem_closure.1 h.specializes)
  have h2 := (mem_closure_singleton_iff Q P).1 (specializes_iff_mem_closure.1 h.specializes')
  cases P; cases Q
  congr
  exact le_antisymm h2 h1

/-- The kernel of `φ : R → End(𝟙)` lies in every `ρ(P)`: the cone of `0 : 𝟙 ⟶ 𝟙` has `𝟙` as a
retract, so it is not in `P`. -/
theorem ComparisonMap.mem_of_map_eq_zero {R : Type*} [CommRing R] {φ : R →+* End (𝟙_ C)}
    (ρ : ComparisonMap φ) (P : BalmerSpectrum C) {r : R} (hr : φ r = 0) :
    r ∈ (ρ.toFun P).asIdeal := by
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (φ r : 𝟙_ C ⟶ 𝟙_ C)
  refine (ρ.mem_iff P r).2 ⟨Z, g, h, hT, fun hZ => P.not_unit ?_⟩
  have := P.isThick
  obtain ⟨s, hs⟩ := Triangle.yoneda_exact₂ _ hT (𝟙 (𝟙_ C))
    (by show (φ r : 𝟙_ C ⟶ 𝟙_ C) ≫ 𝟙 _ = 0; rw [Category.comp_id]; exact hr)
  exact P.carrier.prop_of_retract ⟨g, s, hs.symm⟩ hZ

/-- The law determines `ρ`: two comparison maps for the same `φ` agree. -/
theorem ComparisonMap.toFun_eq {R : Type*} [CommRing R] {φ : R →+* End (𝟙_ C)}
    (ρ ρ' : ComparisonMap φ) : ρ.toFun = ρ'.toFun := by
  funext P
  ext r
  rw [ρ.mem_iff, ρ'.mem_iff]

end BalmerSpectrum

end Balmer

end CategoryTheory

noncomputable section

namespace CategoryTheory.SpcVect

/-- The trivial shift `X⟦n⟧ = X` on `ℚ`-vector spaces. -/
def vectShiftCore : ShiftMkCore (ModuleCat.{0} ℚ) ℤ where
  F _ := 𝟭 _
  zero := Iso.refl _
  add _ _ := Iso.refl _

instance vectHasShift : HasShift (ModuleCat.{0} ℚ) ℤ := hasShiftMk _ _ vectShiftCore

instance vectShiftAdditive (n : ℤ) : (shiftFunctor (ModuleCat.{0} ℚ) n).Additive :=
  ⟨fun {_ _ _ _} => rfl⟩

theorem shift_hom {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) (n : ℤ) : (f⟦n⟧').hom = f.hom := rfl

/-- `X ⟶ Y ⟶ Z` is exact at `Y`, as linear maps. -/
def ExactAt {X Y Z : ModuleCat.{0} ℚ} (f : X ⟶ Y) (g : Y ⟶ Z) : Prop :=
  LinearMap.range f.hom = LinearMap.ker g.hom

theorem ExactAt.comp_apply {X Y Z : ModuleCat.{0} ℚ} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : ExactAt f g) (x : X) : g.hom (f.hom x) = 0 :=
  LinearMap.mem_ker.1 (h ▸ LinearMap.mem_range_self f.hom x)

theorem exactAt_of_iso {A B C A' B' C' : ModuleCat.{0} ℚ} (f : A ⟶ B) (g : B ⟶ C)
    (f' : A' ⟶ B') (g' : B' ⟶ C') (eA : A ≅ A') (eB : B ≅ B') (eC : C ≅ C')
    (h1 : f ≫ eB.hom = eA.hom ≫ f') (h2 : g ≫ eC.hom = eB.hom ≫ g') (h : ExactAt f' g') :
    ExactAt f g := by
  have k1 (x : A) : eB.hom.hom (f.hom x) = f'.hom (eA.hom.hom x) :=
    congrArg (fun φ => φ.hom x) h1
  have k2 (y : B) : eC.hom.hom (g.hom y) = g'.hom (eB.hom.hom y) :=
    congrArg (fun φ => φ.hom y) h2
  have inj {P Q : ModuleCat.{0} ℚ} (e : P ≅ Q) : Function.Injective e.hom.hom :=
    fun a b hab => by
    have := congrArg e.inv.hom hab
    simpa using this
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    apply inj eC
    rw [k2, k1, h.comp_apply, map_zero]
  · intro hy
    have : eB.hom.hom y ∈ LinearMap.ker g'.hom := by
      rw [LinearMap.mem_ker, ← k2, hy, map_zero]
    rw [← h] at this
    obtain ⟨x', hx'⟩ := this
    refine ⟨eA.inv.hom x', inj eB ?_⟩
    rw [k1, hx'.symm]
    simp

/-- A triangle of `ℚ`-vector spaces is *exact* at its three vertices. -/
def IsExactTriangle (T : Triangle (ModuleCat.{0} ℚ)) : Prop :=
  ExactAt T.mor₁ T.mor₂ ∧ ExactAt T.mor₂ T.mor₃ ∧ ExactAt T.mor₃ (T.mor₁⟦(1 : ℤ)⟧')

theorem exactAt_neg_left {X Y Z : ModuleCat.{0} ℚ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ExactAt (-f) g ↔ ExactAt f g := by
  simp [ExactAt, ModuleCat.hom_neg, LinearMap.range_neg]

theorem exactAt_neg_right {X Y Z : ModuleCat.{0} ℚ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ExactAt f (-g) ↔ ExactAt f g := by
  simp [ExactAt, ModuleCat.hom_neg, LinearMap.ker_neg]

theorem isExactTriangle_rotate (T : Triangle (ModuleCat.{0} ℚ)) :
    IsExactTriangle T ↔ IsExactTriangle T.rotate := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, (exactAt_neg_right _ _).2 h3, (exactAt_neg_left _ _).2 h1⟩
  · rintro ⟨h2, h3, h1⟩
    exact ⟨(exactAt_neg_left _ _).1 h1, h2, (exactAt_neg_right _ _).1 h3⟩

theorem isExactTriangle_of_iso (T₁ T₂ : Triangle (ModuleCat.{0} ℚ)) (e : T₂ ≅ T₁)
    (h : IsExactTriangle T₁) : IsExactTriangle T₂ := by
  refine ⟨exactAt_of_iso _ _ _ _ (Triangle.π₁.mapIso e) (Triangle.π₂.mapIso e)
    (Triangle.π₃.mapIso e) e.hom.comm₁ e.hom.comm₂ h.1,
    exactAt_of_iso _ _ _ _ (Triangle.π₂.mapIso e) (Triangle.π₃.mapIso e)
    ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₁.mapIso e)) e.hom.comm₂ e.hom.comm₃ h.2.1,
    exactAt_of_iso _ _ _ _ (Triangle.π₃.mapIso e)
    ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₁.mapIso e))
    ((shiftFunctor _ (1 : ℤ)).mapIso (Triangle.π₂.mapIso e)) e.hom.comm₃ ?_ h.2.2⟩
  exact (Functor.map_comp _ _ _).symm.trans
    ((congrArg (shiftFunctor _ (1 : ℤ)).map e.hom.comm₁).trans (Functor.map_comp _ _ _))

theorem isZero_subsingleton {Z : ModuleCat.{0} ℚ} (hZ : IsZero Z) (z : Z) : z = 0 := by
  have : Subsingleton Z := (ModuleCat.isZero_iff_subsingleton.1 hZ)
  exact Subsingleton.elim _ _

theorem isExactTriangle_contractible (X : ModuleCat.{0} ℚ) :
    IsExactTriangle (contractibleTriangle X) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext z
  · exact ⟨fun _ => rfl, fun _ => ⟨z, rfl⟩⟩
  · simp only [contractibleTriangle, Triangle.mk_mor₂, Triangle.mk_mor₃,
      LinearMap.mem_ker, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact ⟨fun _ => rfl, fun _ => ⟨0, (isZero_subsingleton (isZero_zero _) z).symm⟩⟩
  · simp only [ExactAt, contractibleTriangle, Triangle.mk_mor₃, Triangle.mk_mor₁,
      LinearMap.mem_range, LinearMap.mem_ker, ModuleCat.hom_zero, LinearMap.zero_apply,
      Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply]
    exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

/-- The cone `Y ⧸ im f ⊕ ker f` of `f`. -/
def coneObj {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ ((Y ⧸ LinearMap.range f.hom) × LinearMap.ker f.hom)

theorem cone_exact₁ {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) :
    LinearMap.range f.hom = LinearMap.ker ((LinearMap.range f.hom).mkQ.prod
      (0 : Y →ₗ[ℚ] LinearMap.ker f.hom)) := by
  ext y
  simp [Submodule.Quotient.mk_eq_zero]

theorem cone_exact₂ {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) :
    LinearMap.range ((LinearMap.range f.hom).mkQ.prod (0 : Y →ₗ[ℚ] LinearMap.ker f.hom)) =
      LinearMap.ker ((LinearMap.ker f.hom).subtype ∘ₗ LinearMap.snd ℚ _ _) := by
  ext ⟨q, k⟩
  constructor
  · rintro ⟨y, hy⟩
    have : (0 : LinearMap.ker f.hom) = k := congrArg _root_.Prod.snd hy
    simp [← this]
  · intro hk
    have hk' : k = 0 := Subtype.ext (by simpa using hk)
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ q
    exact ⟨y, by simp [hk']⟩

theorem cone_exact₃ {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) :
    LinearMap.range ((LinearMap.ker f.hom).subtype ∘ₗ
      LinearMap.snd ℚ (Y ⧸ LinearMap.range f.hom) _) = LinearMap.ker f.hom := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.snd_apply, Submodule.coe_subtype]
  exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2.2, fun hx => ⟨(0, ⟨x, hx⟩), rfl⟩⟩

theorem isExactTriangle_cone {X Y : ModuleCat.{0} ℚ} (f : X ⟶ Y) :
    IsExactTriangle (Triangle.mk f
      (ModuleCat.ofHom ((LinearMap.range f.hom).mkQ.prod 0) : Y ⟶ coneObj f)
      (ModuleCat.ofHom ((LinearMap.ker f.hom).subtype ∘ₗ LinearMap.snd ℚ _ _) :
        coneObj f ⟶ X)) :=
  ⟨cone_exact₁ f, cone_exact₂ f, cone_exact₃ f⟩

theorem exists_completion (T₁ T₂ : Triangle (ModuleCat.{0} ℚ)) (h₁ : IsExactTriangle T₁)
    (h₂ : IsExactTriangle T₂) (a : T₁.obj₁ ⟶ T₂.obj₁) (b : T₁.obj₂ ⟶ T₂.obj₂)
    (comm : T₁.mor₁ ≫ b = a ≫ T₂.mor₁) :
    ∃ c, T₁.mor₂ ≫ c = b ≫ T₂.mor₂ ∧ T₁.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T₂.mor₃ := by
  obtain ⟨X₁, Y₁, Z₁, f₁, g₁, k₁⟩ := T₁
  obtain ⟨X₂, Y₂, Z₂, f₂, g₂, k₂⟩ := T₂
  obtain ⟨e₁, e₂, e₃⟩ := h₁
  obtain ⟨d₁, d₂, d₃⟩ := h₂
  have hc (x : X₁) : b.hom (f₁.hom x) = f₂.hom (a.hom x) := congrArg (fun φ => φ.hom x) comm
  have hker : LinearMap.ker g₁.hom ≤ LinearMap.ker (g₂.hom ∘ₗ b.hom) := by
    intro y hy
    rw [← e₁] at hy
    obtain ⟨x, rfl⟩ := hy
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, hc]
    exact d₁.comp_apply _
  let c₁ : LinearMap.range g₁.hom →ₗ[ℚ] Z₂ :=
    (LinearMap.ker g₁.hom).liftQ _ hker ∘ₗ g₁.hom.quotKerEquivRange.symm.toLinearMap
  have hmem (z : Z₁) : a.hom (k₁.hom z) ∈ LinearMap.range k₂.hom := by
    have h0 : f₂.hom (a.hom (k₁.hom z)) = 0 :=
      (hc (k₁.hom z)).symm.trans ((congrArg b.hom (e₃.comp_apply z)).trans (map_zero _))
    have : a.hom (k₁.hom z) ∈ LinearMap.ker (f₂⟦(1 : ℤ)⟧').hom := h0
    rwa [← d₃] at this
  obtain ⟨q, hpq⟩ := Submodule.exists_isCompl (LinearMap.range g₁.hom)
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective k₂.hom.rangeRestrict
    (LinearMap.range_rangeRestrict _)
  let m : q →ₗ[ℚ] LinearMap.range k₂.hom :=
    LinearMap.codRestrict _ (a.hom ∘ₗ k₁.hom ∘ₗ q.subtype) fun z => hmem z
  let c : Z₁ →ₗ[ℚ] Z₂ := LinearMap.ofIsCompl hpq c₁ (s ∘ₗ m)
  have hc₁ (y : Y₁) : c (g₁.hom y) = g₂.hom (b.hom y) := by
    have := LinearMap.ofIsCompl_apply_left hpq (φ := c₁) (ψ := s ∘ₗ m)
      ⟨g₁.hom y, LinearMap.mem_range_self _ y⟩
    refine this.trans ?_
    simp only [c₁, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hc₂ (z : q) : k₂.hom (c z) = a.hom (k₁.hom z) := by
    have := LinearMap.ofIsCompl_apply_right hpq (φ := c₁) (ψ := s ∘ₗ m) z
    rw [this]
    have h' := congrArg Subtype.val (LinearMap.congr_fun hs (m z))
    exact h'
  refine ⟨ModuleCat.ofHom c, ?_, ?_⟩
  · ext y
    exact hc₁ y
  · let φ : Z₁ →ₗ[ℚ] X₂ := a.hom ∘ₗ k₁.hom
    let ψ : Z₁ →ₗ[ℚ] X₂ := k₂.hom ∘ₗ c
    have hφψ : φ = ψ := by
      ext z
      obtain ⟨y, hy, w, hw, rfl⟩ :=
        Submodule.mem_sup.1 (hpq.sup_eq_top ▸ Submodule.mem_top : z ∈ _)
      obtain ⟨y, rfl⟩ := hy
      have h1 : φ (g₁.hom y) = 0 :=
        (congrArg a.hom (e₂.comp_apply y)).trans (map_zero _)
      have h2 : ψ (g₁.hom y) = 0 :=
        (congrArg k₂.hom (hc₁ y)).trans (d₂.comp_apply _)
      have h3 : ψ w = φ w := hc₂ ⟨w, hw⟩
      rw [map_add, map_add, h1, h2, h3]
    ext z
    exact LinearMap.congr_fun hφψ z

/-- The pretriangulated structure on `ℚ`-vector spaces with the trivial shift, the exact
triangles distinguished (the stable category of `ℚ[ε]/ε²`). -/
instance vectPretriangulated : Pretriangulated (ModuleCat.{0} ℚ) where
  distinguishedTriangles := {T | IsExactTriangle T}
  isomorphic_distinguished T₁ h T₂ e := isExactTriangle_of_iso T₁ T₂ e h
  contractible_distinguished X := isExactTriangle_contractible X
  distinguished_cocone_triangle f := ⟨_, _, _, isExactTriangle_cone f⟩
  rotate_distinguished_triangle T := isExactTriangle_rotate T
  complete_distinguished_triangle_morphism T₁ T₂ h₁ h₂ a b comm :=
    exists_completion T₁ T₂ h₁ h₂ a b comm

/-- A `ℚ`-vector space is a zero object iff it has rank `0`. -/
theorem isZero_iff_rank (X : ModuleCat.{0} ℚ) : IsZero X ↔ Module.rank ℚ X = 0 :=
  ModuleCat.isZero_iff_subsingleton.trans rank_zero_iff.symm

/-- `rank (X ⊗ Y) = rank X * rank Y`. -/
theorem rank_tensorObj (X Y : ModuleCat.{0} ℚ) :
    Module.rank ℚ (X ⊗ Y : ModuleCat.{0} ℚ) = Module.rank ℚ X * Module.rank ℚ Y :=
  rank_tensorProduct' (R := ℚ) (S := ℚ) (M := X) (M₁ := Y)

/-- The unit `ℚ` is not a zero object. -/
theorem not_isZero_unit : ¬ IsZero (𝟙_ (ModuleCat.{0} ℚ)) := fun h =>
  one_ne_zero (α := ℚ) (isZero_subsingleton h (1 : ℚ))

/-- A nonzero vector space has the unit `ℚ` as a retract. -/
def unitRetract {X : ModuleCat.{0} ℚ} (hX : ¬ IsZero X) :
    Retract (𝟙_ (ModuleCat.{0} ℚ)) X := by
  have hx : ∃ x : X, x ≠ 0 := by
    by_contra h
    push Not at h
    exact hX (ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => (h a).trans (h b).symm⟩)
  let x := hx.choose
  let i : ℚ →ₗ[ℚ] X := LinearMap.toSpanSingleton ℚ X x
  have hi : LinearMap.ker i = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro r hr
    exact (smul_eq_zero.1 hr).resolve_right hx.choose_spec
  let r := (i.exists_leftInverse_of_injective hi).choose
  exact ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, by
    ext1
    exact (i.exists_leftInverse_of_injective hi).choose_spec⟩

/-- The zero objects of `Vect_ℚ`. -/
def zeroObjects : ObjectProperty (ModuleCat.{0} ℚ) := fun X => IsZero X

instance : zeroObjects.IsClosedUnderIsomorphisms := ⟨fun e h => IsZero.of_iso h e.symm⟩

instance : zeroObjects.IsStableUnderRetracts :=
  ⟨fun e h => by
    change IsZero _
    rw [IsZero.iff_id_eq_zero, ← e.retract, h.eq_of_tgt e.i 0, zero_comp]⟩

/-- The zero objects are a thick subcategory. -/
theorem zeroObjects_isThick : zeroObjects.IsThick where
  exists_zero :=
    ⟨_, (HasZeroObject.zero (C := ModuleCat.{0} ℚ)).choose_spec,
      (HasZeroObject.zero (C := ModuleCat.{0} ℚ)).choose_spec⟩
  isStableUnderShiftBy a := ⟨fun _ h => (shiftFunctor (ModuleCat.{0} ℚ) a).map_isZero h⟩
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ (Triangle.isZero₂_of_isZero₁₃ T hT h₁ h₃)

/-- The unit map `ℤ → End(𝟙)` of `Vect_ℚ` (the analogue of `ℤ ≅ [S⁰, S⁰]`). -/
abbrev unitMap : ℤ →+* End (𝟙_ (ModuleCat.{0} ℚ)) := Int.castRingHom _

/-- `r : End(𝟙)` acts as multiplication by `r`. -/
theorem unitMap_hom_apply (r : ℤ) (x : 𝟙_ (ModuleCat.{0} ℚ)) :
    (unitMap r : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _).hom x = (r : ℚ) • x := by
  have : (unitMap r : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _) = r • 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) :=
    (zsmul_one r).symm
  rw [this, ModuleCat.hom_zsmul]
  simp

/-- For `r ≠ 0` the map `r : 𝟙 ⟶ 𝟙` is invertible. -/
theorem isIso_unitMap {r : ℤ} (hr : r ≠ 0) :
    IsIso (unitMap r : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _) := by
  have hr' : (r : ℚ) ≠ 0 := Int.cast_ne_zero.2 hr
  let e : 𝟙_ (ModuleCat.{0} ℚ) →ₗ[ℚ] 𝟙_ (ModuleCat.{0} ℚ) := (r : ℚ)⁻¹ • LinearMap.id
  refine ⟨ModuleCat.ofHom e, ModuleCat.hom_ext (LinearMap.ext fun x => ?_),
    ModuleCat.hom_ext (LinearMap.ext fun x => ?_)⟩
  · change e ((unitMap r : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _).hom x) = x
    rw [unitMap_hom_apply]
    simp [e, smul_smul, hr']
  · change (unitMap r : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _).hom (e x) = x
    rw [unitMap_hom_apply]
    simp [e, smul_smul, hr']

/-- The cone of `r : 𝟙 ⟶ 𝟙` is nonzero iff `r = 0`. -/
theorem exists_cone_not_isZero_iff (r : ℤ) :
    (∃ (Z : ModuleCat.{0} ℚ) (g : 𝟙_ _ ⟶ Z) (h : Z ⟶ (𝟙_ _)⟦(1 : ℤ)⟧),
      Triangle.mk (unitMap r : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _) g h ∈ distTriang _ ∧ ¬ IsZero Z) ↔
      r = 0 := by
  constructor
  · rintro ⟨Z, g, h, hT, hZ⟩
    by_contra hr
    have := isIso_unitMap hr
    exact hZ (Triangle.isZero₃_of_isIso₁ _ hT this)
  · rintro rfl
    obtain ⟨Z, g, h, hT⟩ :=
      distinguished_cocone_triangle (unitMap 0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _)
    refine ⟨Z, g, h, hT, fun hZ => not_isZero_unit ?_⟩
    obtain ⟨s, hs⟩ : ∃ s : Z ⟶ 𝟙_ _, 𝟙 _ = g ≫ s :=
      Triangle.yoneda_exact₂ _ hT (𝟙 (𝟙_ (ModuleCat.{0} ℚ)))
      (by show (unitMap 0 : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ _) ≫ 𝟙 _ = 0; simp)
    rw [IsZero.iff_id_eq_zero, hs, hZ.eq_of_tgt g 0, zero_comp]

/-- The inhabitant: the point `(0)` of `Spc(Vect_ℚ)`, the zero objects, a prime thick ⊗-ideal of
the nonzero tt-category `Vect_ℚ` (unit `ℚ ≠ 0`), since `rank (X ⊗ Y) = rank X * rank Y`; the
analogue of the point `(0)` of `Spec` of a field.
Catalogue: ht-def-balmer-spectrum. -/
def vectPoint_prepWitness : BalmerSpectrum (ModuleCat.{0} ℚ) where
  carrier := zeroObjects
  isThick := zeroObjects_isThick
  tensor_left Y h := by
    change IsZero _
    rw [isZero_iff_rank, rank_tensorObj, (isZero_iff_rank _).1 h, zero_mul]
  tensor_right X {Y} h := by
    change IsZero _
    rw [isZero_iff_rank, rank_tensorObj, (isZero_iff_rank Y).1 h, mul_zero]
  not_unit := not_isZero_unit
  prime {X Y} h := by
    change IsZero _ ∨ IsZero _
    change IsZero _ at h
    rw [isZero_iff_rank, rank_tensorObj, mul_eq_zero] at h
    rw [isZero_iff_rank, isZero_iff_rank]
    exact h

/-- Every point of `Spc(Vect_ℚ)` is the zero ideal: a nonzero object has the unit as a retract. -/
theorem vectCarrier_iff (P : BalmerSpectrum (ModuleCat.{0} ℚ)) (X : ModuleCat.{0} ℚ) :
    P.carrier X ↔ IsZero X := by
  have := P.isThick
  refine ⟨fun h => ?_, fun h => P.carrier.prop_of_isZero h⟩
  by_contra hX
  exact P.not_unit (P.carrier.prop_of_retract (unitRetract hX) h)

/-- The inhabitant: Balmer's comparison map `ρ : Spc(Vect_ℚ) → Spec ℤ` for the unit map
`ℤ → End(𝟙)`: the point goes to the generic point `(0)`, the `r` whose cone is nonzero.
Catalogue: ht-con-balmer-s-comparison-map-from-spc-sp-to-spec-z. -/
def vectComparisonMap_prepWitness : BalmerSpectrum.ComparisonMap unitMap where
  toFun _ := ⟨⊥, Ideal.isPrime_bot⟩
  mem_iff P r := by
    simp only [vectCarrier_iff P]
    exact Ideal.mem_bot.trans (exists_cone_not_isZero_iff r).symm

end CategoryTheory.SpcVect

end

