import Canon.CategoryTheory.Preadditive.KrullSchmidt
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
import Canon.CategoryTheory.Idempotents.SplitGrothendieck
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.Complex.Basic

universe v u

open CategoryTheory Limits Opposite MonoidalCategory ZeroObject

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Additive

variable [HasFiniteBiproducts C]

/-- In a Krull–Schmidt category, for an indecomposable object `X` and any endomorphism `f`,
either `f` or `𝟙 X - f` is an isomorphism. -/
theorem IsKrullSchmidt.isIso_or_isIso_id_sub [IsKrullSchmidt C] {X : C} (hX : Indecomposable X)
    (f : X ⟶ X) : IsIso f ∨ IsIso (𝟙 X - f) := by
  have := (IsKrullSchmidt.indecomposable_iff_isLocalRing X).1 hX
  obtain ⟨g, rfl⟩ : ∃ g : End X, g = f := ⟨f, rfl⟩
  rcases @IsLocalRing.isUnit_or_isUnit_of_add_one (End X) _ this g (1 - g) (by abel) with h | h
  · exact Or.inl ((isUnit_iff_isIso g).1 h)
  · exact Or.inr ((isUnit_iff_isIso (1 - g)).1 h)

/-- In a Krull–Schmidt category every nonzero object has an indecomposable retract. -/
theorem IsKrullSchmidt.exists_indecomposable_retract [IsKrullSchmidt C] {X : C}
    (hX : ¬ IsZero X) : ∃ (Y : C) (i : Y ⟶ X) (p : X ⟶ Y), Indecomposable Y ∧ i ≫ p = 𝟙 Y := by
  obtain ⟨n, Y, hY, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  cases n with
  | zero =>
    refine absurd (IsZero.of_iso ?_ e) hX
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ (fun j => Fin.elim0 j)
  | succ n =>
    exact ⟨Y 0, biproduct.ι Y 0 ≫ e.inv, e.hom ≫ biproduct.π Y 0, hY 0, by simp⟩

/-- In an exact category every identity morphism is an inflation (`X → X → 0` is split). -/
theorem ExactCategory.isInflation_id (E : ExactCategory C) (X : C) :
    ExactCategory.IsInflation E.conflation (𝟙 X) :=
  ⟨0, 0, by simp, E.of_split _ (𝟙 X) 0 (by simp) ((isZero_zero C).eq_of_src _ _) (by simp)⟩

/-- On a category with a nonzero object, no exact structure has every short complex as a
conflation (conflations must be kernel–cokernel pairs). -/
theorem ExactCategory.not_forall_conflation {X : C} (hX : ¬ IsZero X) (E : ExactCategory C) :
    ¬ ∀ S, E.conflation S := by
  intro h
  obtain ⟨⟨hl⟩, -⟩ :=
    E.kernel_cokernel (ShortComplex.mk (0 : X ⟶ X) (0 : X ⟶ X) (by simp)) (h _)
  apply hX
  rw [IsZero.iff_id_eq_zero]
  exact Fork.IsLimit.hom_ext hl
    (by simp)

/-- Every representable presheaf `Hom(-, X)` lies in `(A, E)~`. -/
theorem ExactCategory.isLeftExact_preadditiveYoneda_obj (E : ExactCategory C) (X : C) :
    E.IsLeftExact (preadditiveYoneda.obj X) := by
  refine ⟨inferInstance, fun S hS => ?_⟩
  obtain ⟨-, ⟨hc⟩⟩ := E.kernel_cokernel S hS
  refine ⟨fun a b hab => ?_, fun y hy => ?_⟩
  · change S.g ≫ a = S.g ≫ b at hab
    exact Cofork.IsColimit.hom_ext hc hab
  · change S.f ≫ y = 0 at hy
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hc y hy
    exact ⟨l, hl⟩

/-- Every object of `(A, E)~` sends a zero object to the zero group. -/
theorem ExactCategory.isZero_obj_of_isLeftExact (E : ExactCategory C)
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (hF : E.IsLeftExact F) {Z : C} (hZ : IsZero Z) :
    IsZero (F.obj (op Z)) := by
  have := hF.1
  exact F.map_isZero hZ.op

end Additive

namespace Preadditive

theorem mem_radical {X Y : C} {f : X ⟶ Y} :
    f ∈ radical X Y ↔ ∀ g : Y ⟶ X, IsIso (𝟙 X - f ≫ g) :=
  Iff.rfl

theorem isZero_of_isIso_zero {X : C} (h : IsIso (0 : X ⟶ X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : X ⟶ X), zero_comp]

/-- The zero morphism lies in the radical. -/
theorem zero_mem_radical (X Y : C) : (0 : X ⟶ Y) ∈ radical X Y := by
  rw [mem_radical]
  intro g
  rw [zero_comp, sub_zero]
  infer_instance

/-- `𝟙 X` lies in the radical if and only if `X` is a zero object. -/
theorem id_mem_radical_iff (X : C) : 𝟙 X ∈ radical X X ↔ IsZero X := by
  constructor
  · intro h
    have := (show ∀ g : X ⟶ X, IsIso (𝟙 X - 𝟙 X ≫ g) from h) (𝟙 X)
    rw [Category.comp_id, sub_self] at this
    exact isZero_of_isIso_zero this
  · intro hX
    rw [mem_radical]
    intro g
    rw [hX.eq_of_src (𝟙 X - 𝟙 X ≫ g) (𝟙 X)]
    infer_instance

/-- An isomorphism out of a nonzero object is never in the radical. -/
theorem not_mem_radical_of_isIso {X Y : C} (f : X ⟶ Y) [IsIso f] (hX : ¬ IsZero X) :
    f ∉ radical X Y := by
  intro h
  have := (show ∀ g : Y ⟶ X, IsIso (𝟙 X - f ≫ g) from h) (inv f)
  rw [IsIso.hom_inv_id, sub_self] at this
  exact hX (isZero_of_isIso_zero this)

theorem isIso_id_sub_comp_swap {a s : C} (x : s ⟶ a) (u : a ⟶ s)
    (h : IsIso (𝟙 a - u ≫ x)) : IsIso (𝟙 s - x ≫ u) := by
  obtain ⟨v, hv1, hv2⟩ : ∃ v, (𝟙 a - u ≫ x) ≫ v = 𝟙 a ∧ v ≫ (𝟙 a - u ≫ x) = 𝟙 a :=
    ⟨inv (𝟙 a - u ≫ x), IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩
  refine ⟨⟨𝟙 s + x ≫ v ≫ u, ?_, ?_⟩⟩
  · have e : (𝟙 s - x ≫ u) ≫ (𝟙 s + x ≫ v ≫ u) =
        𝟙 s - x ≫ u + x ≫ ((𝟙 a - u ≫ x) ≫ v) ≫ u := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.comp_add,
        Category.id_comp, Category.comp_id, Category.assoc]
    rw [e, hv1, Category.id_comp, sub_add_cancel]
  · have e : (𝟙 s + x ≫ v ≫ u) ≫ (𝟙 s - x ≫ u) =
        𝟙 s - x ≫ u + x ≫ (v ≫ (𝟙 a - u ≫ x)) ≫ u := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub, Preadditive.add_comp,
        Category.id_comp, Category.comp_id, Category.assoc]
      abel
    rw [e, hv2, Category.id_comp, sub_add_cancel]

theorem comp_mem_radical {s a b t : C} (x : s ⟶ a) {d : a ⟶ b} (hd : d ∈ radical a b)
    (y : b ⟶ t) : x ≫ d ≫ y ∈ radical s t := by
  rw [mem_radical]
  intro g
  have := isIso_id_sub_comp_swap x (d ≫ y ≫ g)
    (by simpa only [Category.assoc] using mem_radical.1 hd (y ≫ g ≫ x))
  simpa only [Category.assoc] using this

theorem neg_mem_radical {X Y : C} {d : X ⟶ Y} (hd : d ∈ radical X Y) : -d ∈ radical X Y := by
  rw [mem_radical]
  intro g
  simpa only [Preadditive.neg_comp, Preadditive.comp_neg] using mem_radical.1 hd (-g)

theorem isIso_sub_of_mem_radical {X Y : C} (f : X ⟶ Y) [IsIso f] {d : X ⟶ Y}
    (hd : d ∈ radical X Y) : IsIso (f - d) := by
  have := mem_radical.1 hd (inv f)
  have e : f - d = (𝟙 X - d ≫ inv f) ≫ f := by
    simp only [Preadditive.sub_comp, Category.id_comp, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  rw [e]
  infer_instance

theorem isIso_iff_of_sub_mem_radical {X Y : C} {f g : X ⟶ Y} (h : f - g ∈ radical X Y) :
    IsIso f ↔ IsIso g := by
  constructor
  · intro hf
    simpa using isIso_sub_of_mem_radical f h
  · intro hg
    simpa using isIso_sub_of_mem_radical g (neg_mem_radical h)

theorem sub_mem_radical_of_compClosure {X Y : C} {f g : X ⟶ Y}
    (h : HomRel.CompClosure (radicalRel C) f g) : f - g ∈ radical X Y := by
  cases h with
  | intro a b x m₁ m₂ y hm =>
    have e : x ≫ m₁ ≫ y - x ≫ m₂ ≫ y = x ≫ (m₁ - m₂) ≫ y := by
      simp only [Preadditive.sub_comp, Preadditive.comp_sub]
    rw [e]
    exact comp_mem_radical x (d := m₁ - m₂) hm y

end Preadditive

section Additive

variable [HasFiniteBiproducts C]

/-- Morphisms whose difference is radical become equal in `B^ss`. -/
theorem SemisimpleQuotient.map_eq_of_sub_mem_radical {X Y : C} {f g : X ⟶ Y}
    (h : f - g ∈ Preadditive.radical X Y) :
    (SemisimpleQuotient.functor C).map f = (SemisimpleQuotient.functor C).map g :=
  Quotient.sound (Preadditive.radicalRel C) h

/-- Morphisms identified in `B^ss` are invertible together: the quotient is not too coarse. -/
theorem SemisimpleQuotient.isIso_iff_of_map_eq {X Y : C} {f g : X ⟶ Y}
    (h : (SemisimpleQuotient.functor C).map f = (SemisimpleQuotient.functor C).map g) :
    IsIso f ↔ IsIso g := by
  have h' := (Quotient.functor_homRel_eq_compClosure_eqvGen (Preadditive.radicalRel C) f g).1 h
  clear h
  induction h' with
  | rel x y hxy =>
    exact Preadditive.isIso_iff_of_sub_mem_radical (Preadditive.sub_mem_radical_of_compClosure hxy)
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For a nonzero object `X`, `q (𝟙 X) ≠ q 0` in `B^ss`. -/
theorem SemisimpleQuotient.map_id_ne_map_zero {X : C} (hX : ¬ IsZero X) :
    (SemisimpleQuotient.functor C).map (𝟙 X) ≠ (SemisimpleQuotient.functor C).map 0 := by
  intro h
  exact hX (Preadditive.isZero_of_isIso_zero ((isIso_iff_of_map_eq h).1 inferInstance))

end Additive

/-- `ι` applied twice is the identity functor. -/
theorem AntiInvolution.toFunctor_comp_op {D : Type u} [Category.{v} D] [MonoidalCategory D]
    (ι : AntiInvolution D) : ι.toFunctor ⋙ ι.toFunctor.op ⋙ unopUnop D = 𝟭 D :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (ι.map_map f))

/-- On a monoidal groupoid, inversion of morphisms is an antiinvolution. -/
theorem AntiInvolution.nonempty_of_groupoid (D : Type u) [Groupoid.{v} D] [MonoidalCategory D] :
    Nonempty (AntiInvolution D) :=
  ⟨{ map := fun f => inv f
     map_id := fun X => by simp
     map_comp := fun f g => by simp
     map_map := fun f => by simp
     map_tensorHom := fun f g => by simp
     map_associator := fun X Y Z => by simp
     map_leftUnitor := fun X => by simp
     map_rightUnitor := fun X => by simp }⟩

/-- The device `ι.toFunctor : D ⥤ Dᵒᵖ` is an isomorphism of categories, with inverse
`ι.toFunctor.leftOp` (since `ι` applied twice is the identity), and it is strict monoidal for
Mathlib's monoidal structure on `Dᵒᵖ`: it carries `⊗` of objects and of morphisms, the unit, the
associators and the unitors of `D` to those of `Dᵒᵖ` on the nose.
Catalogue: rt-def-antiinvolution. -/
theorem AntiInvolution.toFunctor_isoOfCategories_strictMonoidal {D : Type u} [Category.{v} D]
    [MonoidalCategory D] (ι : AntiInvolution D) :
    (ι.toFunctor ⋙ ι.toFunctor.leftOp = 𝟭 D ∧ ι.toFunctor.leftOp ⋙ ι.toFunctor = 𝟭 Dᵒᵖ) ∧
    (∀ X Y : D, ι.toFunctor.obj (X ⊗ Y) = ι.toFunctor.obj X ⊗ ι.toFunctor.obj Y) ∧
    ι.toFunctor.obj (𝟙_ D) = 𝟙_ Dᵒᵖ ∧
    (∀ {X Y X' Y' : D} (f : X ⟶ Y) (g : X' ⟶ Y'),
      ι.toFunctor.map (f ⊗ₘ g) = ι.toFunctor.map f ⊗ₘ ι.toFunctor.map g) ∧
    (∀ X Y Z : D, ι.toFunctor.map (α_ X Y Z).hom = (α_ (op X) (op Y) (op Z)).hom) ∧
    (∀ X : D, ι.toFunctor.map (λ_ X).hom = (λ_ (op X)).hom) ∧
    (∀ X : D, ι.toFunctor.map (ρ_ X).hom = (ρ_ (op X)).hom) :=
  ⟨⟨Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (ι.map_map f)),
      Functor.hext (fun _ => rfl)
        (fun _ _ f => heq_of_eq (Quiver.Hom.unop_inj (ι.map_map f.unop)))⟩,
    fun _ _ => rfl, rfl,
    fun f g => Quiver.Hom.unop_inj (ι.map_tensorHom f g),
    fun X Y Z => Quiver.Hom.unop_inj (ι.map_associator X Y Z),
    fun X => Quiver.Hom.unop_inj (ι.map_leftUnitor X),
    fun X => Quiver.Hom.unop_inj (ι.map_rightUnitor X)⟩

end CategoryTheory

namespace CategoryTheory.KrullSchmidtPrep

open Module

attribute [local instance] Abelian.hasFiniteBiproducts

section General

variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

/-- In a preadditive category, an object with local endomorphism ring is indecomposable. -/
theorem indecomposable_of_isLocalRing {X : C} [IsLocalRing (End X)] : Indecomposable X := by
  refine ⟨fun hX => one_ne_zero (α := End X) (hX.eq_of_src _ _), fun Y Z i => ?_⟩
  let e₁ : End X := i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv
  let e₂ : End X := i.hom ≫ biprod.snd ≫ biprod.inr ≫ i.inv
  have hsum : e₁ + e₂ = 1 := by
    rw [End.one_def]
    change i.hom ≫ _ + i.hom ≫ _ = _
    rw [← Preadditive.comp_add, ← Category.assoc biprod.fst, ← Category.assoc biprod.snd,
      ← Preadditive.add_comp, biprod.total]
    simp
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with h | h
  · rw [isUnit_iff_isIso] at h
    have h0 : e₁ ≫ e₂ = e₁ ≫ 0 := by simp [e₁, e₂]
    have he : e₂ = 0 := (cancel_epi e₁).1 h0
    right
    rw [IsZero.iff_id_eq_zero]
    have : biprod.inr ≫ i.inv ≫ e₂ ≫ i.hom ≫ biprod.snd = 𝟙 Z := by simp [e₂]
    rw [← this, he]
    simp
  · rw [isUnit_iff_isIso] at h
    have h0 : e₂ ≫ e₁ = e₂ ≫ 0 := by simp [e₁, e₂]
    have he : e₁ = 0 := (cancel_epi e₂).1 h0
    left
    rw [IsZero.iff_id_eq_zero]
    have : biprod.inl ≫ i.inv ≫ e₁ ≫ i.hom ≫ biprod.fst = 𝟙 Y := by simp [e₁]
    rw [← this, he]
    simp

end General

section FG

variable {K : Type} [Field K]

theorem finrank_eq_of_iso {V W : FGModuleCat.{0} K} (i : V ≅ W) :
    finrank K V = finrank K W :=
  (FGModuleCat.isoToLinearEquiv i).finrank_eq

theorem nonempty_iso_of_finrank_eq {V W : FGModuleCat.{0} K}
    (h : finrank K V = finrank K W) : Nonempty (V ≅ W) :=
  ⟨(ModuleCat.isFG K).isoMk (LinearEquiv.ofFinrankEq V W h).toModuleIso⟩

theorem isZero_iff_finrank_eq_zero (V : FGModuleCat.{0} K) :
    IsZero V ↔ finrank K V = 0 := by
  rw [IsZero.iff_id_eq_zero, Module.finrank_zero_iff]
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    have hx : (𝟙 V : V ⟶ V).hom.hom x = (0 : V ⟶ V).hom.hom x := by rw [h]
    have hy : (𝟙 V : V ⟶ V).hom.hom y = (0 : V ⟶ V).hom.hom y := by rw [h]
    simp at hx hy
    rw [hx, hy]
  · intro h
    ext x
    exact Subsingleton.elim _ _

theorem finrank_biprod (Y Z : FGModuleCat.{0} K) :
    finrank K ↑(Y ⊞ Z) = finrank K Y + finrank K Z := by
  have := preservesBinaryBiproducts_of_preservesBiproducts
    (forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K))
  rw [← Module.finrank_prod]
  exact (((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).mapBiprod Y Z ≪≫
    ModuleCat.biprodIsoProd _ _).toLinearEquiv).finrank_eq

theorem finrank_biproduct_line (n : ℕ) :
    finrank K ↑(⨁ fun _ : Fin n => FGModuleCat.of K K) = n := by
  have e := (((forget₂ (FGModuleCat.{0} K) (ModuleCat.{0} K)).mapBiproduct
    (fun _ : Fin n => FGModuleCat.of K K) ≪≫ ModuleCat.biproductIsoPi _).toLinearEquiv)
  exact e.finrank_eq.trans (Module.finrank_fin_fun K)

theorem finrank_eq_one_of_indecomposable {V : FGModuleCat.{0} K} (h : Indecomposable V) :
    finrank K V = 1 := by
  have h0 : finrank K V ≠ 0 := fun h' => h.1 ((isZero_iff_finrank_eq_zero V).2 h')
  obtain ⟨m, hm⟩ : ∃ m, finrank K V = m + 1 := Nat.exists_eq_succ_of_ne_zero h0
  cases m with
  | zero => simpa using hm
  | succ m =>
    exfalso
    obtain ⟨i⟩ := nonempty_iso_of_finrank_eq (V := V)
      (W := FGModuleCat.of K K ⊞ FGModuleCat.of K (Fin (m + 1) → K))
      (by rw [hm, finrank_biprod]; simp [add_comm])
    rcases h.2 _ _ i with h1 | h1 <;> rw [isZero_iff_finrank_eq_zero] at h1 <;> simp at h1

theorem indecomposable_of_finrank_eq_one {V : FGModuleCat.{0} K} (h : finrank K V = 1) :
    Indecomposable V := by
  refine ⟨fun h' => by rw [isZero_iff_finrank_eq_zero] at h'; omega, fun Y Z i => ?_⟩
  have := finrank_eq_of_iso i
  rw [finrank_biprod, h] at this
  simp only [isZero_iff_finrank_eq_zero]
  omega

theorem isLocalRing_of_finrank_eq_one {V : FGModuleCat.{0} K} (h : finrank K V = 1) :
    IsLocalRing (End V) := by
  have hV : ¬ IsZero V := fun h' => by rw [isZero_iff_finrank_eq_zero] at h'; omega
  have : Nontrivial (End V) := ⟨⟨1, 0, fun h' => hV ((IsZero.iff_id_eq_zero V).2 h')⟩⟩
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun f => ?_
  by_cases hf : f = 0
  · right
    rw [hf, sub_zero]
    exact isUnit_one
  · left
    have : IsSimpleModule K V :=
      (isSimpleModule_iff ..).mpr (is_simple_module_of_finrank_eq_one h)
    have hb : Function.Bijective f.hom.hom :=
      LinearMap.bijective_of_ne_zero fun h' => hf (FGModuleCat.hom_ext (h'.trans rfl))
    let e := LinearEquiv.ofBijective f.hom.hom hb
    rw [isUnit_iff_isIso]
    refine ⟨⟨(ModuleCat.isFG K).homMk (ModuleCat.ofHom e.symm.toLinearMap), ?_, ?_⟩⟩
    · ext x
      exact e.symm_apply_apply x
    · ext x
      exact e.apply_symm_apply x

end FG

end CategoryTheory.KrullSchmidtPrep

namespace CategoryTheory.KrullSchmidtPrep

open Module

attribute [local instance] Abelian.hasFiniteBiproducts

section Exact

variable {A : Type*} [Category A] [Abelian A]

theorem isInflation_iff_mono {X Y : A} (i : X ⟶ Y) :
    ExactCategory.IsInflation (fun S : ShortComplex A => S.ShortExact) i ↔ Mono i := by
  constructor
  · rintro ⟨Z, p, w, hS⟩
    exact hS.mono_f
  · intro _
    refine ⟨cokernel i, cokernel.π i, cokernel.condition i, ?_⟩
    exact { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel i) }

theorem isDeflation_iff_epi {Y Z : A} (p : Y ⟶ Z) :
    ExactCategory.IsDeflation (fun S : ShortComplex A => S.ShortExact) p ↔ Epi p := by
  constructor
  · rintro ⟨X, i, w, hS⟩
    exact hS.epi_g
  · intro _
    refine ⟨kernel p, kernel.ι p, kernel.condition p, ?_⟩
    exact { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel p) }

variable (A) in
/-- The exact structure of an abelian category: the conflations are the short exact sequences. -/
noncomputable def abelianExactCategory : ExactCategory A where
  conflation S := S.ShortExact
  kernel_cokernel S hS := by
    have := hS.mono_f
    have := hS.epi_g
    exact ⟨⟨hS.exact.fIsKernel⟩, ⟨hS.exact.gIsCokernel⟩⟩
  of_iso e hS := ShortComplex.shortExact_of_iso e hS
  of_split S r s hr hs hid :=
    (⟨r, s, hr, hs, hid⟩ : S.Splitting).shortExact
  inflation_comp i j hi hj := by
    rw [isInflation_iff_mono] at hi hj ⊢
    infer_instance
  deflation_comp p q hp hq := by
    rw [isDeflation_iff_epi] at hp hq ⊢
    infer_instance
  deflation_pullback p c hp := by
    rw [isDeflation_iff_epi] at hp
    exact ⟨pullback p c, pullback.fst p c, pullback.snd p c, IsPullback.of_hasPullback p c,
      (isDeflation_iff_epi _).2 inferInstance⟩
  inflation_pushout i c hi := by
    rw [isInflation_iff_mono] at hi
    exact ⟨pushout i c, pushout.inl i c, pushout.inr i c, IsPushout.of_hasPushout i c,
      (isInflation_iff_mono _).2 inferInstance⟩

end Exact

/-- Finite-dimensional vector spaces over a field form a Krull–Schmidt category. -/
theorem isKrullSchmidt_fgModuleCat {K : Type} [Field K] : IsKrullSchmidt (FGModuleCat.{0} K) where
  exists_iso_biproduct V :=
    ⟨finrank K V, fun _ => FGModuleCat.of K K,
      fun _ => indecomposable_of_finrank_eq_one (Module.finrank_self K),
      nonempty_iso_of_finrank_eq (finrank_biproduct_line _).symm⟩
  indecomposable_iff_isLocalRing _ :=
    ⟨fun h => isLocalRing_of_finrank_eq_one (finrank_eq_one_of_indecomposable h),
      fun _ => indecomposable_of_isLocalRing⟩

end CategoryTheory.KrullSchmidtPrep

namespace CategoryTheory

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The category of finite-dimensional `ℚ`-vector spaces is Krull–Schmidt; its indecomposables
are the lines, whose endomorphism ring `ℚ` is local.
Catalogue: rt-def-krull-schmidt-category. -/
theorem isKrullSchmidt_fgModuleCat_prepWitness : IsKrullSchmidt (FGModuleCat.{0} ℚ) :=
  KrullSchmidtPrep.isKrullSchmidt_fgModuleCat

/-- The abelian exact structure on finite-dimensional `ℚ`-vector spaces, whose conflations are
the short exact sequences `0 → V₁ → V₂ → V₃ → 0`.
Catalogue: rt-def-exact-category. -/
noncomputable def exactCategory_fgModuleCat_prepWitness : ExactCategory (FGModuleCat.{0} ℚ) :=
  KrullSchmidtPrep.abelianExactCategory _

/-- On the free monoidal category on `Bool`, a (non-strict) monoidal groupoid, inversion of
morphisms is an antiinvolution; it sends each associator and unitor to its inverse.
Degenerate witness: `FreeMonoidalCategory Bool` is thin, so every field holds by subsingleton.
Catalogue: rt-def-antiinvolution. -/
noncomputable def antiInvolution_freeMonoidal_prepWitness :
    AntiInvolution (FreeMonoidalCategory Bool) where
  map f := inv f
  map_id X := by simp
  map_comp f g := by simp
  map_map f := by simp
  map_tensorHom f g := by simp
  map_associator X Y Z := by simp
  map_leftUnitor X := by simp
  map_rightUnitor X := by simp

end CategoryTheory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Preadditive C]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

section Additive

variable [HasFiniteBiproducts C]

/-- Lusztig's `K(C)` is `SplitGrothendieckGroup C`: the classes `[A]` depend only on the
isomorphism class of `A`, satisfy `[A ⊕ B] = [A] + [B]`, and the group is the universal one
with these relations (a function on objects, invariant under isomorphism and additive on direct
sums, factors uniquely through an additive map out of it).
Catalogue: rt-con-grothendieck-group-additive-category-2. -/
theorem krullSchmidt_splitGrothendieckGroup_agreement {A : Type*} [AddCommGroup A] (f : C → A)
    (hiso : ∀ X Y : C, (X ≅ Y) → f X = f Y) (hsum : ∀ X Y : C, f (X ⊞ Y) = f X + f Y) :
    (∀ X Y : C, Nonempty (X ≅ Y) →
      SplitGrothendieckGroup.of X = SplitGrothendieckGroup.of Y) ∧
    (∀ X Y : C, SplitGrothendieckGroup.of (X ⊞ Y) =
      SplitGrothendieckGroup.of X + SplitGrothendieckGroup.of Y) ∧
    ∃! φ : SplitGrothendieckGroup C →+ A, ∀ X : C, φ (SplitGrothendieckGroup.of X) = f X := by
  have hrel : ∀ M N P : C, (M ≅ N ⊞ P) → SplitGrothendieckGroup.of M =
      SplitGrothendieckGroup.of N + SplitGrothendieckGroup.of P := by
    intro M N P e
    have hmem : FreeAbelianGroup.of M - (FreeAbelianGroup.of N + FreeAbelianGroup.of P) ∈
        SplitGrothendieckGroup.relations C :=
      AddSubgroup.subset_closure ⟨M, N, P, ⟨e⟩, rfl⟩
    have h0 := (QuotientAddGroup.eq_zero_iff _).2 hmem
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, sub_eq_zero] at h0
    exact h0
  have hadd : ∀ X Y : C, SplitGrothendieckGroup.of (X ⊞ Y) =
      SplitGrothendieckGroup.of X + SplitGrothendieckGroup.of Y :=
    fun X Y => hrel _ X Y (Iso.refl _)
  have hf : ∀ M N P : C, (M ≅ N ⊞ P) → f M = f N + f P :=
    fun M N P e => by rw [hiso M _ e, hsum]
  refine ⟨fun X Y ⟨e⟩ => ?_, hadd, ⟨SplitGrothendieckGroup.lift f hf,
    SplitGrothendieckGroup.lift_of f hf, fun ψ hψ => ?_⟩⟩
  · have h := hrel (X ⊞ Y) Y Y (biprod.mapIso e (Iso.refl Y))
    rw [hadd] at h
    exact add_right_cancel h
  · refine QuotientAddGroup.addMonoidHom_ext _ ?_
    refine FreeAbelianGroup.lift_ext _ _ fun X => ?_
    exact (hψ X).trans (SplitGrothendieckGroup.lift_of f hf X).symm

end Additive

/-- Mathlib's `Linear k C` is the source's k-linear category (with `[HasFiniteBiproducts C]`
supplying the finite direct sums): composition is `k`-bilinear (additivity is `Preadditive`),
and a functor is `k`-linear (`Functor.Linear`) exactly when it respects scalar multiplication
on morphism spaces.
Catalogue: rt-def-k-linear-category-2. -/
theorem krullSchmidt_linear_agreement (k : Type*) [Field k] [Linear k C] [HasFiniteBiproducts C]
    {D : Type*} [Category D] [Preadditive D] [Linear k D] (F : C ⥤ D) :
    (∀ {X Y Z : C} (r : k) (f : X ⟶ Y) (g : Y ⟶ Z),
      (r • f) ≫ g = r • (f ≫ g) ∧ f ≫ (r • g) = r • (f ≫ g)) ∧
    (F.Linear k ↔ ∀ {X Y : C} (r : k) (f : X ⟶ Y), F.map (r • f) = r • F.map f) :=
  ⟨fun r f g => ⟨Linear.smul_comp _ _ _ r f g, Linear.comp_smul _ _ _ f r g⟩,
    ⟨fun _ {_ _} r f => by exact Functor.Linear.map_smul f r, fun h => ⟨fun f r => h r f⟩⟩⟩

end CategoryTheory

namespace CategoryTheory.AntiInvolutionNatWitness

/-- The one-object category of the commutative monoid `(ℕ, +)` is monoidal: the tensor product
of two morphisms is their composite (their sum), and every structure isomorphism is an
identity. -/
instance : MonoidalCategory (SingleObj (Multiplicative ℕ)) where
  tensorObj _ _ := SingleObj.star _
  tensorUnit := SingleObj.star _
  tensorHom f g := f ≫ g
  whiskerLeft _ _ _ g := g
  whiskerRight f _ := f
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := rfl
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (G := Multiplicative ℕ) g₂ g₁ f₂ f₁
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (one_mul (M := Multiplicative ℕ) _).trans
      ((mul_assoc (G := Multiplicative ℕ) f₃ f₂ f₁).symm.trans (mul_one _).symm)
  leftUnitor_naturality f :=
    (one_mul (M := Multiplicative ℕ) f).trans (mul_one (M := Multiplicative ℕ) f).symm
  rightUnitor_naturality f :=
    (one_mul (M := Multiplicative ℕ) f).trans (mul_one (M := Multiplicative ℕ) f).symm
  pentagon _ _ _ _ := rfl
  triangle _ _ := rfl

/-- On the one-object monoidal category of `(ℕ, +)` the identity on morphisms is an
antiinvolution: the monoid is commutative, so reversing composition changes nothing, and every
structure isomorphism is an identity. The category is neither thin nor a groupoid. -/
def natAntiInvolution : AntiInvolution (SingleObj (Multiplicative ℕ)) where
  map := fun f => f
  map_id _ := rfl
  map_comp f g := mul_comm (G := Multiplicative ℕ) g f
  map_map _ := rfl
  map_tensorHom _ _ := rfl
  map_associator _ _ _ := rfl
  map_leftUnitor _ := rfl
  map_rightUnitor _ := rfl

/-- The one-object category of `(ℕ, +)` is not thin: `0` and `1` are distinct endomorphisms. -/
example : ¬ Quiver.IsThin (SingleObj (Multiplicative ℕ)) := by
  intro h
  have h01 := (h (SingleObj.star _) (SingleObj.star _)).elim
    (Multiplicative.ofAdd 0) (Multiplicative.ofAdd 1)
  exact absurd (Multiplicative.ofAdd.injective h01) (by decide)

/-- The one-object category of `(ℕ, +)` is not a groupoid: `1` has no additive inverse in `ℕ`. -/
example : ¬ IsIso (SingleObj.toEnd (Multiplicative ℕ) (Multiplicative.ofAdd 1) :
    SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) := by
  intro h
  have hg := IsIso.hom_inv_id (SingleObj.toEnd (Multiplicative ℕ) (Multiplicative.ofAdd 1) :
    SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ))
  rw [SingleObj.comp_as_mul, SingleObj.id_as_one] at hg
  obtain ⟨g, hg'⟩ : ∃ g : Multiplicative ℕ, g * Multiplicative.ofAdd 1 = 1 := ⟨_, hg⟩
  have h' := congrArg (Multiplicative.toAdd : Multiplicative ℕ → ℕ) hg'
  simp at h'

/-- Multiplication by `2` on `ZMod 4` is a nonzero morphism of `ModuleCat (ZMod 4)` that lies in
the radical (for every `g`, `𝟙 - 2 • g` is its own inverse, since `4 = 0`), and the quotient
functor sends it to the image of `0`. -/
example :
    let f : ModuleCat.of (ZMod 4) (ZMod 4) ⟶ ModuleCat.of (ZMod 4) (ZMod 4) :=
      ModuleCat.ofHom ((2 : ZMod 4) • LinearMap.id)
    f ≠ 0 ∧
    f ∈ Preadditive.radical (ModuleCat.of (ZMod 4) (ZMod 4)) (ModuleCat.of (ZMod 4) (ZMod 4)) ∧
    (SemisimpleQuotient.functor (ModuleCat.{0} (ZMod 4))).map f =
      (SemisimpleQuotient.functor (ModuleCat.{0} (ZMod 4))).map 0 := by
  intro f
  have hrad : f ∈ Preadditive.radical (ModuleCat.of (ZMod 4) (ZMod 4))
      (ModuleCat.of (ZMod 4) (ZMod 4)) := by
    intro g
    have hinv : (𝟙 _ - f ≫ g) ≫ (𝟙 _ - f ≫ g) = 𝟙 (ModuleCat.of (ZMod 4) (ZMod 4)) := by
      ext
      simp [f]
      have key : ∀ y : ZMod 4, g.hom (2 * y) = 2 * g.hom y := fun y => by
        simpa [smul_eq_mul] using g.hom.map_smul (2 : ZMod 4) y
      have h1 : g.hom 2 = 2 * g.hom 1 := by rw [← key, mul_one]
      have h3 : g.hom (g.hom 2) = 2 * g.hom (g.hom 1) := by rw [h1, key]
      have h4 : (4 : ZMod 4) = 0 := rfl
      linear_combination key (g.hom 2) + 2 * h3 - 2 * h1 + (g.hom (g.hom 1) - g.hom 1) * h4
    exact ⟨⟨𝟙 _ - f ≫ g, hinv, hinv⟩⟩
  refine ⟨fun h => ?_, hrad, SemisimpleQuotient.map_eq_of_sub_mem_radical (by rwa [sub_zero])⟩
  have h1 := congrArg (fun φ => φ.hom (1 : ZMod 4)) h
  simp [f] at h1
  exact absurd h1 (by decide)

end CategoryTheory.AntiInvolutionNatWitness

namespace CategoryTheory.KrullSchmidtPrep

/-- The short complex `ℤ → ℤ → ℤ/2` of multiplication by `2` followed by reduction mod `2`. -/
def intTwoSeq : ShortComplex (ModuleCat.{0} ℤ) :=
  ShortComplex.mk
    (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)))
    (ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap)
    w
where
  /-- Reduction mod `2` kills the even integers. -/
  w : ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫
      ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap = 0 := by
    ext
    simp
    decide

/-- `0 → ℤ → ℤ → ℤ/2 → 0` is a conflation of the abelian exact structure on `ModuleCat ℤ`. -/
example : (abelianExactCategory (ModuleCat.{0} ℤ)).conflation intTwoSeq := by
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    change ∀ x : ℤ, (x : ZMod 2) = 0 → ∃ k : ℤ, (2 : ℤ) • k = x
    intro x hx
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
    exact ⟨k, by rw [hk, smul_eq_mul]; simp⟩
  · rw [ModuleCat.mono_iff_injective]
    change Function.Injective (fun a : ℤ => (2 : ℤ) • a)
    intro a b hab
    have hab' : (2 : ℤ) * a = 2 * b := hab
    omega
  · rw [ModuleCat.epi_iff_surjective]
    change Function.Surjective (fun a : ℤ => (a : ZMod 2))
    exact ZMod.intCast_surjective

/-- The conflation `0 → ℤ → ℤ → ℤ/2 → 0` does not split: a retraction `r` of `2` would give
`2 * r 1 = 1` in `ℤ`. -/
example : ¬ ∃ r : intTwoSeq.X₂ ⟶ intTwoSeq.X₁, intTwoSeq.f ≫ r = 𝟙 _ := by
  change ¬ ∃ r : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ,
    ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫ r = 𝟙 _
  rintro ⟨r, hr⟩
  have h1 : (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫ r).hom 1 =
      (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ).hom 1 := by
    rw [hr]
  rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    LinearMap.id_apply, map_smul, ModuleCat.hom_id, LinearMap.id_apply, smul_eq_mul] at h1
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * n = 1 := ⟨_, h1⟩
  omega

end CategoryTheory.KrullSchmidtPrep

/-- In a `k`-linear category composition is `k`-bilinear, so scalars on the two sides multiply:
`(r • f) ≫ (s • g) = (r * s) • (f ≫ g)`; in particular the scalar endomorphisms `r • 𝟙` commute
with every morphism, `(r • 𝟙 X) ≫ f = r • f = f ≫ (r • 𝟙 Y)`.
Catalogue: rt-def-k-linear-category-2. -/
theorem CategoryTheory.krullSchmidt_linear_smul_comp_smul (k : Type*) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] :
    (∀ {X Y Z : C} (r s : k) (f : X ⟶ Y) (g : Y ⟶ Z), (r • f) ≫ (s • g) = (r * s) • (f ≫ g)) ∧
    (∀ {X Y : C} (r : k) (f : X ⟶ Y), (r • 𝟙 X) ≫ f = r • f ∧ f ≫ (r • 𝟙 Y) = r • f) := by
  refine ⟨fun r s f g => ?_, fun r f => ⟨?_, ?_⟩⟩
  · rw [Linear.smul_comp, Linear.comp_smul, smul_smul]
  · rw [Linear.smul_comp, Category.id_comp]
  · rw [Linear.comp_smul, Category.comp_id]

/-- Restriction of scalars along complex conjugation, `ModuleCat ℂ ⥤ ModuleCat ℂ`, is an additive
functor that is not `ℂ`-linear: it keeps the underlying map of `i • 𝟙` on `ℂ`, multiplication by
`i`, while `i` times the image of `𝟙` is multiplication by `conj i = -i`. So a `k`-linear functor
is more than an additive functor between `k`-linear categories.
Catalogue: rt-def-k-linear-category-2. -/
theorem CategoryTheory.krullSchmidt_linear_restrictScalars_conj :
    (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).Additive ∧
      ¬ (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).Linear ℂ := by
  refine ⟨inferInstance, fun h => ?_⟩
  have h1 := congrArg (fun φ => φ.hom (1 : ℂ))
    (h.map_smul (𝟙 (ModuleCat.of ℂ ℂ)) Complex.I)
  change Complex.I • (1 : ℂ) = starRingEnd ℂ Complex.I • (1 : ℂ) at h1
  rw [Complex.conj_I, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
  have h2 := congrArg Complex.im h1
  simp at h2
  norm_num at h2

/-- The split Grothendieck group of finite-dimensional `ℚ`-vector spaces is `ℤ`, by dimension:
an additive isomorphism `K(FGModuleCat ℚ) ≃+ ℤ` sends the class `[V]` to `dim V`.
Catalogue: rt-con-grothendieck-group-additive-category-2. -/
theorem CategoryTheory.krullSchmidt_splitGrothendieckGroup_fgModuleCat_rat :
    ∃ φ : SplitGrothendieckGroup (FGModuleCat.{0} ℚ) ≃+ ℤ,
      ∀ V : FGModuleCat.{0} ℚ, φ (SplitGrothendieckGroup.of V) = Module.finrank ℚ V := by
  have hf : ∀ M N P : FGModuleCat.{0} ℚ, (M ≅ N ⊞ P) →
      (Module.finrank ℚ M : ℤ) = Module.finrank ℚ N + Module.finrank ℚ P := by
    intro M N P e
    rw [KrullSchmidtPrep.finrank_eq_of_iso e, KrullSchmidtPrep.finrank_biprod]
    push_cast
    rfl
  have hrel : ∀ M N P : FGModuleCat.{0} ℚ, (M ≅ N ⊞ P) → SplitGrothendieckGroup.of M =
      SplitGrothendieckGroup.of N + SplitGrothendieckGroup.of P := by
    intro M N P e
    have hmem : FreeAbelianGroup.of M - (FreeAbelianGroup.of N + FreeAbelianGroup.of P) ∈
        SplitGrothendieckGroup.relations (FGModuleCat.{0} ℚ) :=
      AddSubgroup.subset_closure ⟨M, N, P, ⟨e⟩, rfl⟩
    have h0 := (QuotientAddGroup.eq_zero_iff _).2 hmem
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add, sub_eq_zero] at h0
    exact h0
  let L : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ ℚ
  have hdim : ∀ (n : ℕ) (V : FGModuleCat.{0} ℚ), Module.finrank ℚ V = n →
      SplitGrothendieckGroup.of V = (n : ℤ) • SplitGrothendieckGroup.of L := by
    intro n
    induction n with
    | zero =>
      intro V hV
      obtain ⟨e⟩ := KrullSchmidtPrep.nonempty_iso_of_finrank_eq (V := V) (W := V ⊞ V)
        (by rw [KrullSchmidtPrep.finrank_biprod, hV])
      have h := hrel _ _ _ e
      rw [Nat.cast_zero, zero_smul]
      exact left_eq_add.1 h
    | succ n ih =>
      intro V hV
      obtain ⟨e⟩ := KrullSchmidtPrep.nonempty_iso_of_finrank_eq (V := V)
        (W := L ⊞ FGModuleCat.of ℚ (Fin n → ℚ))
        (by rw [hV, KrullSchmidtPrep.finrank_biprod]; simp [L, add_comm])
      rw [hrel _ _ _ e, ih (FGModuleCat.of ℚ (Fin n → ℚ)) (by simp)]
      push_cast
      rw [add_smul, one_smul, add_comm]
  let d := SplitGrothendieckGroup.lift
    (fun V : FGModuleCat.{0} ℚ => (Module.finrank ℚ V : ℤ)) hf
  let ψ : ℤ →+ SplitGrothendieckGroup (FGModuleCat.{0} ℚ) :=
    zmultiplesHom _ (SplitGrothendieckGroup.of L)
  have hdL : d (SplitGrothendieckGroup.of L) = 1 := by
    simp [d, SplitGrothendieckGroup.lift_of, L]
  have h1 : ψ.comp d = AddMonoidHom.id _ := by
    refine QuotientAddGroup.addMonoidHom_ext _ ?_
    refine FreeAbelianGroup.lift_ext _ _ fun X => ?_
    change ψ (d (SplitGrothendieckGroup.of X)) = SplitGrothendieckGroup.of X
    rw [SplitGrothendieckGroup.lift_of, hdim _ X rfl]
    rfl
  have h2 : d.comp ψ = AddMonoidHom.id ℤ := by
    refine AddMonoidHom.ext_int ?_
    simp [ψ, hdL]
  exact ⟨AddMonoidHom.toAddEquiv d ψ h1 h2, fun V => SplitGrothendieckGroup.lift_of _ hf V⟩

/-- A left exact presheaf `F` carries each conflation `X₁ → X₂ → X₃` to an exact sequence
`0 → F(X₃) → F(X₂) → F(X₁)`: `F(X₃) → F(X₂)` is injective and its image is the kernel
of `F(X₂) → F(X₁)` (the inclusion of the image in the kernel uses that `F` is additive).
Catalogue: rt-con-category-left-exact-contravariant-functors-exact-category. -/
theorem CategoryTheory.ExactCategory.IsLeftExact.injective_and_ker_eq_range {C : Type u}
    [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] (E : ExactCategory C)
    {F : Cᵒᵖ ⥤ AddCommGrpCat.{v}} (hF : E.IsLeftExact F) (S : ShortComplex C)
    (hS : E.conflation S) :
    Function.Injective (F.map S.g.op) ∧
      ∀ y, F.map S.f.op y = 0 ↔ ∃ x, F.map S.g.op x = y := by
  refine ⟨(hF.2 S hS).1, fun y => ⟨(hF.2 S hS).2 y, ?_⟩⟩
  rintro ⟨x, rfl⟩
  have := hF.1
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← op_comp, S.zero, op_zero, F.map_zero]
  rfl

/-- For the abelian exact structure on `ℤ`-modules, `0 → ℤ → ℤ → ℤ/2 → 0` (multiplication by `2`,
then reduction mod `2`) is a conflation, the representable presheaf `Hom(-, ℤ)` is left exact,
and yet `Hom(2, ℤ) : Hom(ℤ, ℤ) → Hom(ℤ, ℤ)` is not onto: a left exact presheaf need not carry a
conflation to a short exact sequence. (The hypothesis `w` is the composite being zero.)
Catalogue: rt-con-category-left-exact-contravariant-functors-exact-category. -/
theorem CategoryTheory.ExactCategory.exists_isLeftExact_not_surjective_intTwo
    (w : ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫
      ModuleCat.ofHom (Int.castAddHom (ZMod 2)).toIntLinearMap = 0) :
    ∃ E : ExactCategory (ModuleCat.{0} ℤ),
      E.conflation (ShortComplex.mk _ _ w) ∧
      E.IsLeftExact (preadditiveYoneda.obj (ModuleCat.of ℤ ℤ)) ∧
      ¬ Function.Surjective ((preadditiveYoneda.obj (ModuleCat.of ℤ ℤ)).map
        (ShortComplex.mk _ _ w).f.op) := by
  refine ⟨KrullSchmidtPrep.abelianExactCategory _, ?_,
    ExactCategory.isLeftExact_preadditiveYoneda_obj _ _, ?_⟩
  · change (ShortComplex.mk _ _ w).ShortExact
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      change ∀ x : ℤ, (x : ZMod 2) = 0 → ∃ k : ℤ, (2 : ℤ) • k = x
      intro x hx
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x 2).1 hx
      exact ⟨k, by rw [hk, smul_eq_mul]; simp⟩
    · rw [ModuleCat.mono_iff_injective]
      change Function.Injective (fun a : ℤ => (2 : ℤ) • a)
      intro a b hab
      have hab' : (2 : ℤ) * a = 2 * b := hab
      omega
    · rw [ModuleCat.epi_iff_surjective]
      change Function.Surjective (fun a : ℤ => (a : ZMod 2))
      exact ZMod.intCast_surjective
  · intro h
    obtain ⟨r₀, hr₀⟩ := h (𝟙 (ModuleCat.of ℤ ℤ))
    obtain ⟨r, hr⟩ : ∃ r : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ,
        ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫ r = 𝟙 _ :=
      ⟨r₀, hr₀⟩
    have h1 : (ModuleCat.ofHom ((2 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) ≫ r).hom 1 =
        (𝟙 (ModuleCat.of ℤ ℤ) : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ).hom 1 := by
      rw [hr]
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul, ModuleCat.hom_id, LinearMap.id_apply, smul_eq_mul] at h1
    obtain ⟨n, hn⟩ : ∃ n : ℤ, 2 * n = 1 := ⟨_, h1⟩
    omega

/-- On the one-object category of the monoid `(ℕ, +)`, whatever its monoidal structure, the only
antiinvolution is the identity on morphisms: `ι` reverses composition, so it is additive on the
commutative monoid `ℕ`, hence multiplication by `ι 1`, and `ι (ι 1) = 1` forces `ι 1 = 1`.
Catalogue: rt-def-antiinvolution. -/
theorem CategoryTheory.AntiInvolution.map_eq_self_singleObj_nat
    [MonoidalCategory (SingleObj (Multiplicative ℕ))]
    (ι : AntiInvolution (SingleObj (Multiplicative ℕ)))
    (f : SingleObj.star (Multiplicative ℕ) ⟶ SingleObj.star (Multiplicative ℕ)) :
    ι.map f = f := by
  let s := SingleObj.star (Multiplicative ℕ)
  let φ : Multiplicative ℕ → Multiplicative ℕ := fun m => ι.map (X := s) (Y := s) m
  have hmul : ∀ a b : Multiplicative ℕ, φ (a * b) = φ a * φ b := by
    intro a b
    have h := ι.map_comp (X := s) (Y := s) (Z := s) b a
    rw [SingleObj.comp_as_mul, SingleObj.comp_as_mul] at h
    exact h.trans (mul_comm (G := Multiplicative ℕ) _ _)
  have hone : φ 1 = 1 := ι.map_id s
  have hinv : ∀ m, φ (φ m) = m := fun m => ι.map_map (X := s) (Y := s) m
  have hpow : ∀ n : ℕ, Multiplicative.toAdd (φ (Multiplicative.ofAdd n)) =
      n * Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) := by
    intro n
    induction n with
    | zero => simpa using congrArg Multiplicative.toAdd hone
    | succ n ih =>
      have e : Multiplicative.ofAdd (n + 1) =
          Multiplicative.ofAdd n * Multiplicative.ofAdd (1 : ℕ) := rfl
      rw [e, hmul, toAdd_mul, ih]
      ring
  have ha : Multiplicative.toAdd (φ (Multiplicative.ofAdd 1)) = 1 := by
    have h := congrArg Multiplicative.toAdd (hinv (Multiplicative.ofAdd 1))
    have e : φ (Multiplicative.ofAdd 1) =
        Multiplicative.ofAdd (Multiplicative.toAdd (φ (Multiplicative.ofAdd 1))) := rfl
    rw [e, hpow] at h
    change _ = 1 at h
    exact (mul_eq_one.1 h).1
  have hf : Multiplicative.toAdd (φ f) = Multiplicative.toAdd f := by
    have e : f = Multiplicative.ofAdd (Multiplicative.toAdd f) := rfl
    rw [e, hpow, ha, mul_one]
    rfl
  exact hf

/-- An antiinvolution `ι` carries every isomorphism `f : X ⟶ Y` to an isomorphism
`ι f : Y ⟶ X`, whose two-sided inverse is `ι (f⁻¹)`, and carries the inverse associator and
unitors back to the associator and unitors: `ι α⁻¹ = α`, `ι λ⁻¹ = λ`, `ι ρ⁻¹ = ρ`.
Catalogue: rt-def-antiinvolution. -/
theorem CategoryTheory.AntiInvolution.map_inv_comp_map {D : Type u} [Category.{v} D]
    [MonoidalCategory D] (ι : AntiInvolution D) :
    (∀ {X Y : D} (f : X ⟶ Y) [IsIso f],
      ι.map f ≫ ι.map (inv f) = 𝟙 Y ∧ ι.map (inv f) ≫ ι.map f = 𝟙 X) ∧
    (∀ X Y Z : D, ι.map (α_ X Y Z).inv = (α_ X Y Z).hom) ∧
    (∀ X : D, ι.map (λ_ X).inv = (λ_ X).hom) ∧
    (∀ X : D, ι.map (ρ_ X).inv = (ρ_ X).hom) := by
  refine ⟨fun {X Y} f _ => ⟨?_, ?_⟩, fun X Y Z => ?_, fun X => ?_, fun X => ?_⟩
  · rw [← ι.map_comp, IsIso.inv_hom_id, ι.map_id]
  · rw [← ι.map_comp, IsIso.hom_inv_id, ι.map_id]
  · rw [← ι.map_associator X Y Z, ι.map_map]
  · rw [← ι.map_leftUnitor X, ι.map_map]
  · rw [← ι.map_rightUnitor X, ι.map_map]
