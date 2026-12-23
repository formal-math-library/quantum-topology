import Canon.CategoryTheory.Monoidal.TensorCategory.Multiring
import Canon.Lemmas.TensorCat.PairVec
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.MultitensorCategory
import Canon.TensorCat.TensorCategory
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.CategoryTheory.Action.Monoidal
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RepresentationTheory.FDRep

universe w v u v₁ v₂ u₁ u₂

namespace CategoryTheory.MultiringSanity

open MonoidalCategory Limits

section Vec

variable (k : Type u) [Field k]

/-- A monomorphism of `FGModuleCat k` is injective. -/
lemma injective_of_mono {X Y : FGModuleCat.{u} k} (f : X ⟶ Y) [Mono f] :
    Function.Injective f.hom.hom := by
  have : Mono ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this

/-- A bijective morphism of `FGModuleCat k` is an isomorphism. -/
lemma isIso_of_bijective {X Y : FGModuleCat.{u} k} (f : X ⟶ Y)
    (hf : Function.Bijective f.hom.hom) : IsIso f := by
  have : IsIso ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map f) :=
    (ConcreteCategory.isIso_iff_bijective _).2 hf
  exact isIso_of_reflects_iso f (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k))

/-- The dimension of a subobject is strictly monotone in the subobject. -/
lemma finrank_strictMono (X : FGModuleCat.{u} k) :
    StrictMono fun S : Subobject X => Module.finrank k (S : FGModuleCat.{u} k).obj := by
  intro S T hST
  have : Module.Finite k (T : FGModuleCat.{u} k).obj := (T : FGModuleCat.{u} k).property
  have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
  let g := Subobject.ofLE S T hST.le
  have hinj : Function.Injective g.hom.hom := injective_of_mono k g
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso g := isIso_of_bijective k g
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

/-- Every finite-dimensional vector space has finite length in `FGModuleCat k`. -/
lemma isFiniteLengthObject_fg (X : FGModuleCat.{u} k) : IsFiniteLengthObject X := by
  have : Module.Finite k X.obj := X.property
  let d : Subobject X → Fin (Module.finrank k X.obj + 1) := fun S =>
    ⟨Module.finrank k (S : FGModuleCat.{u} k).obj, by
      have : Module.Finite k (S : FGModuleCat.{u} k).obj := (S : FGModuleCat.{u} k).property
      exact Nat.lt_succ_of_le
        (LinearMap.finrank_le_finrank_of_injective (injective_of_mono k S.arrow))⟩
  have hd : StrictMono d := fun S T h => by
    change Module.finrank k _ < Module.finrank k _
    exact finrank_strictMono k X h
  exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
      not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
    (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
      not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

/-- `Vec` is locally finite. -/
lemma isLocallyFiniteAbelian_vec : IsLocallyFiniteAbelian k (FGModuleCat.{u} k) :=
  ⟨fun _ _ => inferInstance, isFiniteLengthObject_fg k⟩

/-- `End(𝟙_Vec) = End_k(k) ≃ k`, `f ↦ f 1`. -/
noncomputable def unitEndEquiv :
    (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] k :=
  InducedCategory.homLinearEquiv.trans
    ((ModuleCat.homLinearEquiv (S := k)).trans (LinearMap.ringLmapEquivSelf k k k))

/-- `unitEndEquiv (c • 𝟙) = c`. -/
lemma unitEndEquiv_smul_id (c : k) : unitEndEquiv k (c • 𝟙 (𝟙_ (FGModuleCat.{u} k))) = c := by
  rw [map_smul]
  change c • (1 : k) = c
  exact mul_one c

/-- `End(𝟙_Vec) = k`. -/
lemma bijective_smul_id_vec : Function.Bijective fun c : k => c • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
  refine ⟨fun c d hcd => ?_, fun f => ⟨unitEndEquiv k f, (unitEndEquiv k).injective ?_⟩⟩
  · have h := congrArg (unitEndEquiv k) hcd
    simp only [unitEndEquiv_smul_id] at h
    exact h
  · exact unitEndEquiv_smul_id k _

/-- `ModuleCat k` is not locally finite: `Hom(k, k^(ℕ)) ≅ k^(ℕ)`. -/
lemma not_isLocallyFiniteAbelian_moduleCat : ¬IsLocallyFiniteAbelian k (ModuleCat.{u} k) := by
  intro h
  have := h.finiteDimensional_hom (ModuleCat.of k k) (ModuleCat.of k (ℕ →₀ k))
  have : Module.Finite k (ℕ →₀ k) := Module.Finite.equiv
    ((ModuleCat.homLinearEquiv (M := ModuleCat.of k k) (N := ModuleCat.of k (ℕ →₀ k))
      (S := k)).trans (LinearMap.ringLmapEquivSelf k k (ℕ →₀ k)))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne : Module.Basis ℕ k (ℕ →₀ k))
  exact not_finite ℕ

end Vec

section Categories

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Characterisation (EGNO Proposition 4.2.1): a multitensor category is a multiring category;
`X ⊗ -` and `- ⊗ X` have adjoints on both sides, `- ⊗ ᘁX`/`- ⊗ Xᘁ`, so they are exact.
Catalogue: qt-def-multiring-category. -/
theorem IsMultitensorCategory.isMultiringCategory [h : IsMultitensorCategory k C] :
    IsMultiringCategory k C where
  toIsLocallyFiniteAbelian := h.toIsLocallyFiniteAbelian
  preservesFiniteLimits_tensorLeft X := by
    obtain ⟨_⟩ := h.nonempty_hasRightDual X
    have : PreservesLimitsOfSize.{0, 0} (tensorLeft X) :=
      (tensorLeftAdjunction X Xᘁ).rightAdjoint_preservesLimits
    infer_instance
  preservesFiniteColimits_tensorLeft X := by
    obtain ⟨_⟩ := h.nonempty_hasLeftDual X
    have : PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
      (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits
    infer_instance
  preservesFiniteLimits_tensorRight X := by
    obtain ⟨_⟩ := h.nonempty_hasLeftDual X
    have : PreservesLimitsOfSize.{0, 0} (tensorRight X) :=
      (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits
    infer_instance
  preservesFiniteColimits_tensorRight X := by
    obtain ⟨_⟩ := h.nonempty_hasRightDual X
    have : PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
      (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits
    infer_instance

/-- Degenerate case (the module's Decisions): a category all of whose objects are zero (the zero
category) is a multitensor category; its Hom spaces are points, its objects have length zero, and
every object is its own dual with zero evaluation and coevaluation.
Catalogue: qt-def-multitensor-category. -/
theorem isMultitensorCategory_of_forall_isZero (hC : ∀ X : C, IsZero X) :
    IsMultitensorCategory k C where
  finiteDimensional_hom X Y := by
    have : Subsingleton (X ⟶ Y) := ⟨fun f g => (hC X).eq_of_src f g⟩
    infer_instance
  isFiniteLengthObject X :=
    ⟨isArtinianObject_of_isZero (hC X), isNoetherianObject_of_isZero (hC X)⟩
  nonempty_hasLeftDual X := ⟨{ leftDual := X, exact :=
    { coevaluation' := 0, evaluation' := 0,
      coevaluation_evaluation' := (hC _).eq_of_src _ _,
      evaluation_coevaluation' := (hC _).eq_of_src _ _ } }⟩
  nonempty_hasRightDual X := ⟨{ rightDual := X, exact :=
    { coevaluation' := 0, evaluation' := 0,
      coevaluation_evaluation' := (hC _).eq_of_src _ _,
      evaluation_coevaluation' := (hC _).eq_of_src _ _ } }⟩

/-- Degenerate case (the module's Decisions): a category all of whose objects are zero (the zero
category) is a multiring category, being a multitensor category.
Catalogue: qt-def-multiring-category. -/
theorem isMultiringCategory_of_forall_isZero (hC : ∀ X : C, IsZero X) :
    IsMultiringCategory k C :=
  have := isMultitensorCategory_of_forall_isZero (k := k) hC
  IsMultitensorCategory.isMultiringCategory

/-- Characterisation (biexactness): in a multiring category `X ⊗ -` preserves monomorphisms.
Catalogue: qt-def-multiring-category. -/
theorem IsMultiringCategory.mono_whiskerLeft [h : IsMultiringCategory k C] (X : C) {Y Z : C}
    (f : Y ⟶ Z) [Mono f] : Mono (X ◁ f) :=
  have := h.preservesFiniteLimits_tensorLeft X
  (tensorLeft X).map_mono f

/-- Characterisation (biexactness): in a multiring category `X ⊗ -` preserves epimorphisms.
Catalogue: qt-def-multiring-category. -/
theorem IsMultiringCategory.epi_whiskerLeft [h : IsMultiringCategory k C] (X : C) {Y Z : C}
    (f : Y ⟶ Z) [Epi f] : Epi (X ◁ f) :=
  have := h.preservesFiniteColimits_tensorLeft X
  (tensorLeft X).map_epi f

/-- Characterisation (biexactness): in a multiring category `- ⊗ X` preserves monomorphisms.
Catalogue: qt-def-multiring-category. -/
theorem IsMultiringCategory.mono_whiskerRight [h : IsMultiringCategory k C] {Y Z : C}
    (f : Y ⟶ Z) [Mono f] (X : C) : Mono (f ▷ X) :=
  have := h.preservesFiniteLimits_tensorRight X
  (tensorRight X).map_mono f

/-- Characterisation (biexactness): in a multiring category `- ⊗ X` preserves epimorphisms.
Catalogue: qt-def-multiring-category. -/
theorem IsMultiringCategory.epi_whiskerRight [h : IsMultiringCategory k C] {Y Z : C}
    (f : Y ⟶ Z) [Epi f] (X : C) : Epi (f ▷ X) :=
  have := h.preservesFiniteColimits_tensorRight X
  (tensorRight X).map_epi f

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- `End(𝟙) = k` forces `𝟙 ≠ 0`. -/
lemma not_isZero_of_bijective (hb : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C)) :
    ¬IsZero (𝟙_ C) := fun hz =>
  zero_ne_one (hb.1 (show (0 : k) • 𝟙 (𝟙_ C) = (1 : k) • 𝟙 (𝟙_ C) from hz.eq_of_src _ _))

/-- Degenerate case: the unit of a ring category is nonzero, so the zero category (a multiring
category) is not a ring category.
Catalogue: qt-def-ring-category. -/
theorem IsRingCategory.not_isZero_tensorUnit [h : IsRingCategory k C] : ¬IsZero (𝟙_ C) :=
  not_isZero_of_bijective h.bijective_smul_id_tensorUnit

/-- Degenerate case: the unit of a tensor category is nonzero, so the zero category (a
multitensor category) is not a tensor category.
Catalogue: qt-def-tensor-category-2. -/
theorem IsTensorCategory.not_isZero_tensorUnit [h : IsTensorCategory k C] : ¬IsZero (𝟙_ C) :=
  not_isZero_of_bijective h.bijective_smul_id_tensorUnit

/-- Characterisation (EGNO §4.2): a tensor category is a ring category.
Catalogue: qt-def-ring-category. -/
theorem IsTensorCategory.isRingCategory [h : IsTensorCategory k C] : IsRingCategory k C :=
  { IsMultitensorCategory.isMultiringCategory (k := k) (C := C) with
    bijective_smul_id_tensorUnit := h.bijective_smul_id_tensorUnit }

/-- Characterisation: an indecomposable multitensor category has a nonzero unit (some object
`X ≠ 0` and `X ≅ 𝟙 ⊗ X`).
Catalogue: qt-def-indecomposable-category. -/
theorem IsIndecomposableMultitensorCategory.not_isZero_tensorUnit
    [h : IsIndecomposableMultitensorCategory k C] : ¬IsZero (𝟙_ C) := by
  intro hz
  obtain ⟨X, hX⟩ := h.isIndecomposable.1
  apply hX
  have : IsZero (𝟙_ C ⊗ X) := by
    rw [IsZero.iff_id_eq_zero, ← id_whiskerRight, hz.eq_of_src (𝟙 _) 0,
      MonoidalPreadditive.zero_whiskerRight]
  exact this.of_iso (λ_ X).symm

/-- Degenerate case: a category all of whose objects are zero (the zero category) is not an
indecomposable multitensor category.
Catalogue: qt-def-indecomposable-category. -/
theorem not_isIndecomposableMultitensorCategory_of_forall_isZero (hC : ∀ X : C, IsZero X) :
    ¬IsIndecomposableMultitensorCategory k C := fun h => by
  obtain ⟨X, hX⟩ := h.isIndecomposable.1
  exact hX (hC X)

/-- Agreement (qt-def-multifusion-category, realised by `IsFusionCategory`): the fusion condition
`dim End(𝟙) = 1` is this module's `End(𝟙) = k`, bijectivity of `c ↦ c • 𝟙`.
Catalogue: qt-def-multifusion-category. -/
theorem IsFusionCategory.bijective_smul_id_tensorUnit [RigidCategory C]
    [h : IsFusionCategory k C] : Function.Bijective fun c : k => c • 𝟙 (𝟙_ C) := by
  have hfin : Module.finrank k (𝟙_ C ⟶ 𝟙_ C) = 1 := h.finrank_end_tensorUnit
  have : FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C) := Module.finite_of_finrank_eq_succ hfin
  have hne : 𝟙 (𝟙_ C) ≠ 0 := by
    intro h0
    have : Subsingleton (𝟙_ C ⟶ 𝟙_ C) := ⟨fun f g => by
      rw [← Category.comp_id f, ← Category.comp_id g, h0, comp_zero, comp_zero]⟩
    rw [Module.finrank_zero_of_subsingleton] at hfin
    exact zero_ne_one hfin
  have hinj : Function.Injective fun c : k => c • 𝟙 (𝟙_ C) := fun a b hab => by
    have h1 : (a - b) • 𝟙 (𝟙_ C) = 0 := by rw [sub_smul]; exact sub_eq_zero.2 hab
    rcases smul_eq_zero.1 h1 with h2 | h2
    · exact sub_eq_zero.1 h2
    · exact absurd h2 hne
  let L : k →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) := LinearMap.toSpanSingleton k _ (𝟙 _)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L)
    (by rw [hfin, Module.finrank_self])).1 hinj⟩

end Categories

section VecExamples

variable (k : Type u) [Field k]

/-- EGNO Definition 4.1.1 (the definition of a tensor category): finite-dimensional vector spaces
form a tensor category. The category is locally finite abelian, left duals come from right duals
through the symmetry, and scalars act bijectively on the endomorphisms of the unit.
Catalogue: qt-def-tensor-category-2. -/
theorem isTensorCategory_vec : IsTensorCategory k (FGModuleCat.{u} k) where
  toIsLocallyFiniteAbelian := isLocallyFiniteAbelian_vec k
  nonempty_hasLeftDual _ := ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩
  nonempty_hasRightDual _ := ⟨inferInstance⟩
  bijective_smul_id_tensorUnit := bijective_smul_id_vec k

/-- Test (EGNO Definition 4.1.1): `Vec` is a multitensor category.
Catalogue: qt-def-multitensor-category. -/
theorem isMultitensorCategory_vec : IsMultitensorCategory k (FGModuleCat.{u} k) :=
  (isTensorCategory_vec k).toIsMultitensorCategory

/-- Test (EGNO Example 4.2.4 for the trivial monoid): `Vec` is a multiring category.
Catalogue: qt-def-multiring-category. -/
theorem isMultiringCategory_vec : IsMultiringCategory k (FGModuleCat.{u} k) :=
  have := isMultitensorCategory_vec k
  IsMultitensorCategory.isMultiringCategory

/-- `Vec` is a ring category.
Catalogue: qt-def-ring-category. -/
theorem isRingCategory_vec : IsRingCategory k (FGModuleCat.{u} k) :=
  have := isTensorCategory_vec k
  IsTensorCategory.isRingCategory

/-- Non-instance: `ModuleCat k`, all vector spaces, is not a multiring category (its Hom spaces
are infinite-dimensional).
Catalogue: qt-def-multiring-category. -/
theorem not_isMultiringCategory_moduleCat : ¬IsMultiringCategory k (ModuleCat.{u} k) :=
  fun h => not_isLocallyFiniteAbelian_moduleCat k h.toIsLocallyFiniteAbelian

/-- Non-instance: `ModuleCat k` is not a multitensor category.
Catalogue: qt-def-multitensor-category. -/
theorem not_isMultitensorCategory_moduleCat : ¬IsMultitensorCategory k (ModuleCat.{u} k) :=
  fun h => not_isLocallyFiniteAbelian_moduleCat k h.toIsLocallyFiniteAbelian

/-- EGNO Definition 4.1.1 (the definition of a tensor category): finite-dimensional rational
vector spaces form a tensor category. -/
theorem isTensorCategory_vecRat : IsTensorCategory ℚ (FGModuleCat.{0} ℚ) :=
  isTensorCategory_vec ℚ

/-- Model (EGNO Definition 4.1.1): finite-dimensional rational vector spaces form a multitensor
category. -/
theorem isMultitensorCategory_vecRat : IsMultitensorCategory ℚ (FGModuleCat.{0} ℚ) :=
  isMultitensorCategory_vec ℚ

/-- Model (EGNO Definition 4.2.3, Example 4.2.4 for the trivial monoid): finite-dimensional
rational vector spaces form a multiring category. -/
theorem isMultiringCategory_vecRat : IsMultiringCategory ℚ (FGModuleCat.{0} ℚ) :=
  isMultiringCategory_vec ℚ

/-- Model (EGNO Definition 4.2.3): finite-dimensional rational vector spaces form a ring
category. -/
theorem isRingCategory_vecRat : IsRingCategory ℚ (FGModuleCat.{0} ℚ) :=
  isRingCategory_vec ℚ

end VecExamples

section Decomposition

open ZeroObject

section Zero

variable {C₁ : Type*} {C₂ : Type*} [Category C₁] [Category C₂]

/-- The first component of a zero object of `C₁ × C₂` is a zero object. -/
lemma isZero_fst {X : C₁ × C₂} (h : IsZero X) : IsZero X.1 := by
  refine ⟨fun Y => ⟨⟨⟨(h.to_ (Y, X.2)).1⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(h.from_ (Y, X.2)).1⟩, fun f => ?_⟩⟩⟩
  · exact congrArg _root_.Prod.fst (h.eq_to (show X ⟶ (Y, X.2) from (f, 𝟙 _)))
  · exact congrArg _root_.Prod.fst (h.eq_from (show (Y, X.2) ⟶ X from (f, 𝟙 _)))

/-- The second component of a zero object of `C₁ × C₂` is a zero object. -/
lemma isZero_snd {X : C₁ × C₂} (h : IsZero X) : IsZero X.2 := by
  refine ⟨fun Y => ⟨⟨⟨(h.to_ (X.1, Y)).2⟩, fun f => ?_⟩⟩,
    fun Y => ⟨⟨⟨(h.from_ (X.1, Y)).2⟩, fun f => ?_⟩⟩⟩
  · exact congrArg _root_.Prod.snd (h.eq_to (show X ⟶ (X.1, Y) from (𝟙 _, f)))
  · exact congrArg _root_.Prod.snd (h.eq_from (show (X.1, Y) ⟶ X from (𝟙 _, f)))

end Zero

variable (k : Type u) [Field k]

/-- A nonzero object of `Vec` has a nonzero vector. -/
lemma nontrivial_of_not_isZero {V : FGModuleCat.{u} k} (hV : ¬IsZero V) : Nontrivial V.obj := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  refine hV ((IsZero.iff_id_eq_zero V).2 ?_)
  ext x
  exact Subsingleton.elim _ _

/-- Between nonzero objects of `Vec` there is a nonzero morphism. -/
lemma not_subsingleton_hom {V W : FGModuleCat.{u} k} (hV : ¬IsZero V) (hW : ¬IsZero W) :
    ¬Subsingleton (V ⟶ W) := by
  have := nontrivial_of_not_isZero k hV
  have := nontrivial_of_not_isZero k hW
  obtain ⟨v, hv⟩ := exists_ne (0 : V.obj)
  obtain ⟨w, hw⟩ := exists_ne (0 : W.obj)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual k V.obj, φ v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff k v).1 h)
  intro hs
  let f : V ⟶ W := ObjectProperty.homMk (ModuleCat.ofHom (φ.smulRight w))
  have h0 : f.hom.hom v = (0 : V ⟶ W).hom.hom v := by rw [Subsingleton.elim f 0]
  exact smul_ne_zero hφ hw h0

/-- `Vec` is nonzero and has no monoidal decomposition into two nonzero factors: for
nonzero `A ∈ C₁`, `B ∈ C₂`, the objects of `Vec` over `(A, 0)` and `(0, B)` would be nonzero with
no nonzero morphism between them. -/
theorem isIndecomposable_vec : MonoidalCategory.IsIndecomposable (FGModuleCat.{u} k) := by
  refine ⟨⟨𝟙_ _, IsTensorCategory.not_isZero_tensorUnit (h := isTensorCategory_vec k)⟩, ?_⟩
  rintro C₁ C₂ _ _ _ _ ⟨e⟩
  let E := e.toEquivalence
  by_contra hne
  push Not at hne
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := hne
  have hP : IsZero (E.functor.obj 0) :=
    IsZero.of_full_of_faithful_of_isZero E.inverse _
      ((isZero_zero _).of_iso (E.unitIso.app 0).symm)
  have hZ₁ := isZero_fst hP
  have hZ₂ := isZero_snd hP
  have hV : ¬IsZero (E.inverse.obj (A, (E.functor.obj 0).2)) := fun h =>
    hA (isZero_fst (IsZero.of_full_of_faithful_of_isZero E.inverse _ h))
  have hW : ¬IsZero (E.inverse.obj ((E.functor.obj 0).1, B)) := fun h =>
    hB (isZero_snd (IsZero.of_full_of_faithful_of_isZero E.inverse _ h))
  apply not_subsingleton_hom k hV hW
  refine ⟨fun f g => E.fullyFaithfulInverse.homEquiv.symm.injective ?_⟩
  exact Prod.hom_ext (hZ₁.eq_of_tgt _ _) (hZ₂.eq_of_src _ _)

/-- EGNO §4.3 (the definition of an indecomposable multitensor category, here for `Vec`):
finite-dimensional vector spaces form an indecomposable multitensor category.
Catalogue: qt-def-indecomposable-category. -/
theorem isIndecomposableMultitensorCategory_vec :
    IsIndecomposableMultitensorCategory k (FGModuleCat.{u} k) where
  toIsMultitensorCategory := isMultitensorCategory_vec k
  isIndecomposable := isIndecomposable_vec k

/-- Non-instance (the decomposition clause): the direct sum `Vec × Vec`, with componentwise
tensor product, is not indecomposable; the identity is a monoidal equivalence onto a product of
two nonzero monoidal categories.
Catalogue: qt-def-indecomposable-category. -/
theorem not_isIndecomposable_vec_prod_vec :
    ¬MonoidalCategory.IsIndecomposable (FGModuleCat.{u} k × FGModuleCat.{u} k) := by
  rintro ⟨-, h⟩
  have hne := IsTensorCategory.not_isZero_tensorUnit (h := isTensorCategory_vec k)
  rcases h (FGModuleCat.{u} k) (FGModuleCat.{u} k)
    ⟨{ toEquivalence := CategoryTheory.Equivalence.refl, isMonoidal := inferInstance }⟩ with h | h
  · exact hne (h _)
  · exact hne (h _)

/-- Characterisation (the decomposition clause): an indecomposable multitensor category is not
monoidally equivalent to the direct sum `Vec × Vec` of two nonzero multitensor categories.
Catalogue: qt-def-indecomposable-category. -/
theorem IsIndecomposableMultitensorCategory.isEmpty_monoidalEquivalence_vec_prod_vec
    {C : Type (u + 1)} [Category.{u} C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [h : IsIndecomposableMultitensorCategory k C] :
    IsEmpty (MonoidalEquivalence C (FGModuleCat.{u} k × FGModuleCat.{u} k)) := by
  refine ⟨fun e => ?_⟩
  have hne := IsTensorCategory.not_isZero_tensorUnit (h := isTensorCategory_vec k)
  rcases h.isIndecomposable.2 (FGModuleCat.{u} k) (FGModuleCat.{u} k) ⟨e⟩ with h | h
  · exact hne (h _)
  · exact hne (h _)

end Decomposition

section MonoidRepresentations

variable (k : Type u) [Field k] (M : Type) [Monoid M]

/-- An endofunctor of `Action V M` lying over a left exact endofunctor of `V` is left
exact. -/
lemma preservesFiniteLimits_of_forget {V : Type*} [Category* V] [HasFiniteLimits V]
    (F : Action V M ⥤ Action V M) (G : V ⥤ V) [PreservesFiniteLimits G]
    (e : F ⋙ Action.forget V M ≅ Action.forget V M ⋙ G) : PreservesFiniteLimits F :=
  ⟨fun _ _ _ => Action.preservesLimitsOfShape_of_preserves F
    (preservesLimitsOfShape_of_natIso e.symm)⟩

/-- An endofunctor of `Action V M` lying over a right exact endofunctor of `V` is right
exact. -/
lemma preservesFiniteColimits_of_forget {V : Type*} [Category* V] [HasFiniteColimits V]
    (F : Action V M ⥤ Action V M) (G : V ⥤ V) [PreservesFiniteColimits G]
    (e : F ⋙ Action.forget V M ≅ Action.forget V M ⋙ G) : PreservesFiniteColimits F :=
  ⟨fun _ _ _ => Action.preservesColimitsOfShape_of_preserves F
    (preservesColimitsOfShape_of_natIso e.symm)⟩

/-- The dimension of the underlying space is strictly monotone on subobjects of a
representation. -/
lemma finrank_strictMono_action (X : Action (FGModuleCat.{u} k) M) :
    StrictMono fun S : Subobject X =>
      Module.finrank k ((S : Action (FGModuleCat.{u} k) M).V : FGModuleCat.{u} k).obj := by
  intro S T hST
  have : Module.Finite k (T : Action (FGModuleCat.{u} k) M).V.obj :=
    (T : Action (FGModuleCat.{u} k) M).V.property
  have : Module.Finite k (S : Action (FGModuleCat.{u} k) M).V.obj :=
    (S : Action (FGModuleCat.{u} k) M).V.property
  let g := Subobject.ofLE S T hST.le
  have : Mono g.hom := (Action.forget (FGModuleCat.{u} k) M).map_mono g
  have hinj : Function.Injective g.hom.hom.hom := injective_of_mono k g.hom
  refine lt_of_le_of_ne (LinearMap.finrank_le_finrank_of_injective hinj) fun heq => hST.ne ?_
  have : IsIso g.hom := isIso_of_bijective k g.hom
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).1 hinj⟩
  exact Subobject.eq_of_comm (asIso g) (Subobject.ofLE_arrow hST.le)

/-- Finite-dimensional representations of `M` form a locally finite category. -/
lemma isLocallyFiniteAbelian_action :
    IsLocallyFiniteAbelian k (Action (FGModuleCat.{u} k) M) := by
  refine ⟨fun X Y => ?_, fun X => ?_⟩
  · have := (isLocallyFiniteAbelian_vec k).finiteDimensional_hom X.V Y.V
    exact Module.Finite.of_injective ((Action.forget (FGModuleCat.{u} k) M).mapLinearMap k)
      (Action.forget (FGModuleCat.{u} k) M).map_injective
  · have : Module.Finite k X.V.obj := X.V.property
    let d : Subobject X → Fin (Module.finrank k X.V.obj + 1) := fun S =>
      ⟨Module.finrank k ((S : Action (FGModuleCat.{u} k) M).V : FGModuleCat.{u} k).obj, by
        have : Module.Finite k (S : Action (FGModuleCat.{u} k) M).V.obj :=
          (S : Action (FGModuleCat.{u} k) M).V.property
        have : Mono S.arrow.hom := (Action.forget (FGModuleCat.{u} k) M).map_mono S.arrow
        exact Nat.lt_succ_of_le (LinearMap.finrank_le_finrank_of_injective
          (injective_of_mono k S.arrow.hom))⟩
    have hd : StrictMono d := fun S T h => by
      change Module.finrank k _ < Module.finrank k _
      exact finrank_strictMono_action k M X h
    exact ⟨(isArtinianObject_iff_not_strictAnti X).2 fun f hf =>
        not_strictAnti_of_wellFoundedLT (d ∘ f) (hd.comp_strictAnti hf),
      (isNoetherianObject_iff_not_strictMono X).2 fun f hf =>
        not_strictMono_of_wellFoundedGT (d ∘ f) (hd.comp hf)⟩

/-- Finite-dimensional representations of a monoid `M` form a multiring category; `⊗` is
computed on underlying spaces, where it is exact. -/
theorem isMultiringCategory_action : IsMultiringCategory k (Action (FGModuleCat.{u} k) M) where
  toIsLocallyFiniteAbelian := isLocallyFiniteAbelian_action k M
  preservesFiniteLimits_tensorLeft X :=
    have := (isMultiringCategory_vec k).preservesFiniteLimits_tensorLeft X.V
    preservesFiniteLimits_of_forget M _ (tensorLeft X.V) (NatIso.ofComponents fun _ => Iso.refl _)
  preservesFiniteColimits_tensorLeft X :=
    have := (isMultiringCategory_vec k).preservesFiniteColimits_tensorLeft X.V
    preservesFiniteColimits_of_forget M _ (tensorLeft X.V)
      (NatIso.ofComponents fun _ => Iso.refl _)
  preservesFiniteLimits_tensorRight X :=
    have := (isMultiringCategory_vec k).preservesFiniteLimits_tensorRight X.V
    preservesFiniteLimits_of_forget M _ (tensorRight X.V)
      (NatIso.ofComponents fun _ => Iso.refl _)
  preservesFiniteColimits_tensorRight X :=
    have := (isMultiringCategory_vec k).preservesFiniteColimits_tensorRight X.V
    preservesFiniteColimits_of_forget M _ (tensorRight X.V)
      (NatIso.ofComponents fun _ => Iso.refl _)

/-- The line `k` as a representation of the multiplicative monoid `ZMod 2`, on which `0`
acts by `0` and `1` by the identity. -/
noncomputable def zeroActionLine : Action (FGModuleCat.{u} k) (ZMod 2) where
  V := 𝟙_ (FGModuleCat.{u} k)
  ρ :=
    { toFun := fun m => if m = 0 then 0 else 1
      map_one' := by simp
      map_mul' := fun m n => by
        by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn] }

/-- `zeroActionLine` has no right dual: an equivariant coevaluation `𝟙 → L ⊗ Lᘁ` commutes
with the action of `0`, which is `0` on `L ⊗ Lᘁ` and the identity on `𝟙`, so it vanishes, and
the zigzag identity then makes `L ≅ 𝟙 ⊗ L` zero. -/
theorem isEmpty_hasRightDual_zeroActionLine : IsEmpty (HasRightDual (zeroActionLine k)) := by
  refine ⟨fun h => ?_⟩
  have hne := IsTensorCategory.not_isZero_tensorUnit (h := isTensorCategory_vec k)
  have hη : η_ (zeroActionLine k) (zeroActionLine k)ᘁ = 0 := by
    ext1
    have h0 : (zeroActionLine k).ρ 0 = 0 := rfl
    have := (η_ (zeroActionLine k) (zeroActionLine k)ᘁ).comm 0
    rw [Action.tensor_ρ, h0, MonoidalPreadditive.zero_tensor, comp_zero,
      Action.tensorUnit_ρ] at this
    exact (Category.id_comp _).symm.trans this
  have hz : IsZero (𝟙_ _ ⊗ zeroActionLine k) := by
    have h1 := ExactPairing.evaluation_coevaluation (zeroActionLine k) (zeroActionLine k)ᘁ
    rw [hη, MonoidalPreadditive.zero_whiskerRight, zero_comp] at h1
    rw [IsZero.iff_id_eq_zero, ← Iso.hom_inv_id_assoc (λ_ _) (𝟙 _), Category.comp_id,
      ← Iso.inv_hom_id_assoc (ρ_ (zeroActionLine k)) (λ_ _).inv, ← Category.assoc,
      ← Category.assoc, ← h1, zero_comp, zero_comp]
  exact hne ((Action.forget (FGModuleCat.{u} k) (ZMod 2)).map_isZero
    (hz.of_iso (λ_ (zeroActionLine k)).symm))

/-- EGNO Definition 4.2.3 (the definition of a multiring category; cf. Example 4.2.4 for a monoid
that is not a group): finite-dimensional representations of the multiplicative monoid `ZMod 2`
form a multiring category which is not multitensor (the line on which `0` acts by `0` has no
dual).
Catalogue: qt-def-multiring-category. -/
theorem isMultiringCategory_and_not_isMultitensorCategory_action_zmod :
    IsMultiringCategory k (Action (FGModuleCat.{u} k) (ZMod 2)) ∧
      ¬IsMultitensorCategory k (Action (FGModuleCat.{u} k) (ZMod 2)) :=
  ⟨isMultiringCategory_action k (ZMod 2), fun h =>
    (isEmpty_hasRightDual_zeroActionLine k).false (h.nonempty_hasRightDual _).some⟩

end MonoidRepresentations

section QuasiTensor

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D]

/-- Characterisation: a quasi-tensor functor is faithful, so it reflects zero objects.
Catalogue: qt-def-quasi-tensor-functor. -/
theorem QuasiTensorFunctor.isZero_of_isZero_obj (F : QuasiTensorFunctor k C D) {X : C}
    (hX : IsZero (F.toFunctor.obj X)) : IsZero X := by
  rw [IsZero.iff_id_eq_zero]
  apply F.toFunctor.map_injective
  rw [F.toFunctor.map_id, F.toFunctor.map_zero]
  exact hX.eq_of_src _ _

/-- Characterisation (`F(𝟙) = 𝟙`): if the unit of `C` is zero, so is the unit of `D`.
Catalogue: qt-def-quasi-tensor-functor. -/
theorem QuasiTensorFunctor.isZero_tensorUnit (F : QuasiTensorFunctor k C D)
    (h : IsZero (𝟙_ C)) : IsZero (𝟙_ D) :=
  (F.toFunctor.map_isZero h).of_iso F.unitIso

/-- Test (EGNO Example 4.2.7 with equal cocycles): the identity functor, with `J` and `F(𝟙) = 𝟙`
the identities, is a quasi-tensor functor.
Catalogue: qt-def-quasi-tensor-functor. -/
theorem exists_quasiTensorFunctor_id [HasFiniteLimits C] [HasFiniteColimits C] :
    ∃ F : QuasiTensorFunctor k C C, F.toFunctor = 𝟭 C :=
  ⟨{ toFunctor := 𝟭 C
     tensorIso := NatIso.ofComponents (fun _ => Iso.refl _)
     unitIso := Iso.refl _ }, rfl⟩

end QuasiTensor

section QuasiTensorVec

variable (k : Type u) [Field k]

/-- The scalar automorphism `c • 𝟙` of a vector space, for a unit `c`. -/
@[simps]
noncomputable def unitsSmulIso (c : kˣ) (X : FGModuleCat.{u} k) : X ≅ X where
  hom := (c : k) • 𝟙 X
  inv := ((c⁻¹ : kˣ) : k) • 𝟙 X
  hom_inv_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul]

/-- EGNO Example 4.2.7 at the trivial cocycle (quasi-tensor functors that are not tensor
functors): for a unit `c ≠ 1`, the identity of `Vec` with `J = c • 𝟙` and `F(𝟙) = 𝟙` the identity
is a quasi-tensor functor that violates left unitality
`φ ▷ F X ≫ J_{𝟙,X} ≫ F(λ_X) = λ_{F X}` (at `X = 𝟙`), so it is not a tensor functor.
Catalogue: qt-def-quasi-tensor-functor. -/
theorem exists_quasiTensorFunctor_id_not_leftUnitality (c : kˣ) (hc : c ≠ 1) :
    ∃ F : QuasiTensorFunctor k (FGModuleCat.{u} k) (FGModuleCat.{u} k),
      F.toFunctor = 𝟭 _ ∧ ¬∀ X : FGModuleCat.{u} k,
        F.unitIso.hom ▷ F.toFunctor.obj X ≫ F.tensorIso.hom.app (𝟙_ _, X) ≫
          F.toFunctor.map (λ_ X).hom = (λ_ (F.toFunctor.obj X)).hom := by
  refine ⟨{ toFunctor := 𝟭 _
            tensorIso := NatIso.ofComponents (fun X => unitsSmulIso k c _) fun f => by
              simp only [unitsSmulIso_hom, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
                Category.id_comp]
              rfl
            unitIso := Iso.refl _ }, rfl, fun h => hc ?_⟩
  have h1 := h (𝟙_ _)
  simp only [Iso.refl_hom, id_whiskerRight, Functor.id_obj, Functor.id_map, Category.id_comp,
    NatIso.ofComponents_hom_app, unitsSmulIso_hom, Linear.smul_comp] at h1
  have h2 : (c : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) = (1 : k) • 𝟙 (𝟙_ (FGModuleCat.{u} k)) := by
    rw [one_smul, ← cancel_epi (λ_ (𝟙_ (FGModuleCat.{u} k))).hom, Linear.comp_smul,
      Category.comp_id]
    exact h1
  exact Units.val_eq_one.1 ((bijective_smul_id_vec k).1 h2)

end QuasiTensorVec

/-- EGNO §4.3 (the definition of an indecomposable multitensor category): finite-dimensional
rational vector spaces form an indecomposable multitensor category (a nonzero category with a
nonzero unit, admitting no monoidal splitting into two nonzero factors).
Catalogue: qt-def-indecomposable-category. -/
theorem vecRat_prepWitness :
    IsIndecomposableMultitensorCategory ℚ (FGModuleCat.{0} ℚ) :=
  isIndecomposableMultitensorCategory_vec ℚ

/-- Model (EGNO Definition 4.2.5(i)): the forgetful fibre functor from finite-dimensional rational
representations of `ℤ/2` to `Vec`, exact and faithful, with `J` its tensorator `μ` and
`F(𝟙) ≅ 𝟙` its unit isomorphism `ε`. It is not an equivalence: the sign representation and
the trivial representation have the same image.
Catalogue: qt-def-quasi-tensor-functor. -/
noncomputable def forgetRepZModTwo_prepWitness :
    QuasiTensorFunctor ℚ (FDRep ℚ (Multiplicative (ZMod 2))) (FGModuleCat.{0} ℚ) where
  toFunctor := Action.forget (FGModuleCat.{0} ℚ) (Multiplicative (ZMod 2))
  tensorIso := NatIso.ofComponents
    (fun X => Functor.Monoidal.μIso (Action.forget (FGModuleCat.{0} ℚ) _) X.1 X.2)
    (fun f => by
      simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Functor.comp_map,
        Functor.prod_map, tensor_map, Functor.Monoidal.μIso_hom]
      exact Functor.LaxMonoidal.μ_natural _ _ _)
  unitIso := Functor.Monoidal.εIso _

section Agreement

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- Agreement (EGNO Definition 4.1.1): a fusion category (`IsFusionCategory`) is exactly a
multifusion category (`IsMultifusionCategory`, finite semisimple multitensor) with
`End(𝟙) ≅ k`, the bijectivity of `c ↦ c • 𝟙_𝟙`.
Catalogue: qt-def-multifusion-category. -/
theorem isFusionCategory_iff_isMultifusionCategory_and_bijective :
    IsFusionCategory k C ↔
      IsMultifusionCategory k C ∧ Function.Bijective fun c : k => c • 𝟙 (𝟙_ C) := by
  refine ⟨fun h => ⟨h.toIsMultifusionCategory, IsFusionCategory.bijective_smul_id_tensorUnit⟩,
    fun ⟨hm, hb⟩ => ?_⟩
  let L : k →ₗ[k] (𝟙_ C ⟶ 𝟙_ C) := LinearMap.toSpanSingleton k _ (𝟙 _)
  have hL : Function.Bijective L := hb
  exact { hm with
    finrank_end_tensorUnit := by
      rw [← (LinearEquiv.ofBijective L hL).finrank_eq, Module.finrank_self] }

end Agreement

section BraidedAgreement

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- Agreement (EGNO Definition 4.2.5(ii), one direction): the structure maps of a braided functor
`F` (`Functor.Braided`) form a tensor functor in EGNO's sense: `J = μ` and `φ = ε` are
isomorphisms and satisfy diagram (2.23), compatibility with the associativity constraints, and the
two unit squares. The converse fails: `Functor.Braided` also asks `J` to respect the braidings,
which EGNO's tensor functor does not.
Catalogue: qt-def-tensor-functor. -/
theorem braided_isTensorFunctor_agreement (F : C ⥤ D) [F.Braided] :
    (∀ X Y : C, IsIso (Functor.LaxMonoidal.μ F X Y)) ∧ IsIso (Functor.LaxMonoidal.ε F) ∧
      (∀ X Y Z : C, Functor.LaxMonoidal.μ F X Y ▷ F.obj Z ≫ Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫
          F.map (α_ X Y Z).hom =
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ Functor.LaxMonoidal.μ F Y Z ≫
          Functor.LaxMonoidal.μ F X (Y ⊗ Z)) ∧
      (∀ X : C, (λ_ (F.obj X)).hom =
        Functor.LaxMonoidal.ε F ▷ F.obj X ≫ Functor.LaxMonoidal.μ F (𝟙_ C) X ≫
          F.map (λ_ X).hom) ∧
      (∀ X : C, (ρ_ (F.obj X)).hom =
        F.obj X ◁ Functor.LaxMonoidal.ε F ≫ Functor.LaxMonoidal.μ F X (𝟙_ C) ≫
          F.map (ρ_ X).hom) :=
  ⟨fun _ _ => inferInstance, inferInstance, Functor.LaxMonoidal.associativity F,
    Functor.LaxMonoidal.left_unitality F, Functor.LaxMonoidal.right_unitality F⟩

end BraidedAgreement

end CategoryTheory.MultiringSanity

namespace CategoryTheory.MultiringSanity

open MonoidalCategory Limits

/-- Value (`End(𝟙) = k` on `Vec_ℚ`): the inverse of the bijection `ℚ ≃ End(𝟙)`, `c ↦ c • 𝟙`,
given by the ring-category field, reads off the scalar: it sends `2 • 𝟙 + 3 • 𝟙` to `5`. The
inverse exists only because `c ↦ c • 𝟙` is injective (distinct scalars act differently on `𝟙`).
Catalogue: qt-def-ring-category. -/
theorem IsRingCategory.smul_id_tensorUnit_equiv_symm_vecRat
    (h : IsRingCategory ℚ (FGModuleCat.{0} ℚ)) :
    (Equiv.ofBijective _ h.bijective_smul_id_tensorUnit).symm
      ((2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) + (3 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) = 5 := by
  rw [← add_smul, show (2 : ℚ) + 3 = 5 by norm_num]
  exact Equiv.ofBijective_symm_apply_apply _ _ _

/-- Non-instance (faithfulness): there is no quasi-tensor functor from `Vec_ℚ` to a category all
of whose objects are zero. The functor to the point is additive, `ℚ`-linear and exact, and `J`,
`φ` can be taken to be identities, but it sends `𝟙` and `0 : 𝟙_ ⟶ 𝟙_` to the same morphism, so it
is not faithful.
Catalogue: qt-def-quasi-tensor-functor. -/
theorem isEmpty_quasiTensorFunctor_vecRat_of_forall_isZero (D : Type) [Category.{0} D]
    [Preadditive D] [Linear ℚ D] [MonoidalCategory D] (hD : ∀ Y : D, IsZero Y) :
    IsEmpty (QuasiTensorFunctor ℚ (FGModuleCat.{0} ℚ) D) := by
  refine ⟨fun F => IsTensorCategory.not_isZero_tensorUnit (h := isTensorCategory_vecRat) ?_⟩
  rw [IsZero.iff_id_eq_zero]
  exact F.toFunctor.map_injective ((hD _).eq_of_src _ _)

/-- Test (EGNO Definition 4.2.5(i): no unit law is imposed): the identity of `Vec_ℚ` with `J`
the identity and `φ = 2 • 𝟙 : 𝟙 ≅ 𝟙`, built from exactly the fields of `QuasiTensorFunctor`, is a
quasi-tensor functor whose left unitality `φ ▷ F 𝟙 ≫ J_{𝟙,𝟙} ≫ F(λ_𝟙) = λ_{F 𝟙}` fails: the left
side is `2 • λ_𝟙`.
Catalogue: qt-def-quasi-tensor-functor. -/
theorem not_leftUnitality_id_twiceUnit_vecRat :
    let F : QuasiTensorFunctor ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
      { toFunctor := 𝟭 _
        tensorIso := NatIso.ofComponents fun _ => Iso.refl _
        unitIso := unitsSmulIso ℚ (Units.mk0 2 two_ne_zero) _ }
    F.unitIso.hom ▷ F.toFunctor.obj (𝟙_ _) ≫ F.tensorIso.hom.app (𝟙_ _, 𝟙_ _) ≫
      F.toFunctor.map (λ_ (𝟙_ _)).hom ≠ (λ_ (F.toFunctor.obj (𝟙_ _))).hom := by
  intro F h
  simp only [F, unitsSmulIso_hom, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Functor.id_obj, Functor.id_map, NatIso.ofComponents_hom_app, Iso.refl_hom,
    Category.id_comp, Linear.smul_comp, Units.val_mk0] at h
  have h2 : (2 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) = (1 : ℚ) • 𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
    rw [one_smul, ← cancel_epi (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom, Linear.comp_smul,
      Category.comp_id]
    exact h
  exact absurd ((bijective_smul_id_vec ℚ).1 h2) (by norm_num)

end CategoryTheory.MultiringSanity

namespace CategoryTheory.MultiringSanity

open MonoidalCategory Limits

section ZeroCategory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Non-instance (`End(𝟙) = k`): a category all of whose objects are zero is a multitensor
category (`isMultitensorCategory_of_forall_isZero`) and is not a tensor category: its
`End(𝟙)` is zero, and `k → End(𝟙)` is not injective.
Catalogue: qt-def-tensor-category-2. -/
theorem not_isTensorCategory_of_forall_isZero (hC : ∀ X : C, IsZero X) :
    ¬IsTensorCategory k C := fun h =>
  IsTensorCategory.not_isZero_tensorUnit (h := h) (hC _)

end ZeroCategory

section UnitEndomorphisms

variable (k : Type u) [Field k] (G : Type) [Monoid G]

/-- `End(𝟙) = k` for the representations of a monoid `G`: an endomorphism of the trivial
line is a scalar. -/
lemma bijective_smul_id_action :
    Function.Bijective fun c : k => c • 𝟙 (𝟙_ (Action (FGModuleCat.{u} k) G)) := by
  refine ⟨fun c d h => (bijective_smul_id_vec k).1 ?_, fun f => ?_⟩
  · have := congrArg Action.Hom.hom h
    simpa using this
  · obtain ⟨c, hc⟩ := (bijective_smul_id_vec k).2 f.hom
    exact ⟨c, Action.Hom.ext (by simpa using hc)⟩

/-- Test (EGNO Definition 4.2.3; cf. Example 4.2.4): the finite-dimensional representations of
the multiplicative monoid `ZMod 2` form a ring category (`End(𝟙) = k`) which is not rigid: a
ring category need not have duals.
Catalogue: qt-def-ring-category. -/
theorem isRingCategory_and_not_isMultitensorCategory_action_zmod :
    IsRingCategory k (Action (FGModuleCat.{u} k) (ZMod 2)) ∧
      ¬IsMultitensorCategory k (Action (FGModuleCat.{u} k) (ZMod 2)) :=
  ⟨{ toIsMultiringCategory := isMultiringCategory_action k (ZMod 2)
     bijective_smul_id_tensorUnit := bijective_smul_id_action k (ZMod 2) },
    (isMultiringCategory_and_not_isMultitensorCategory_action_zmod k).2⟩

end UnitEndomorphisms

section GroupRepresentations

variable (k : Type u) [Field k] (G : Type) [Group G]

/-- Test (EGNO Example 4.1.2): the finite-dimensional representations of a group `G` over `k`
form a tensor category: the duals are the contragredient representations, and the
endomorphisms of the trivial representation are the scalars.
Catalogue: qt-def-tensor-category-2. -/
theorem isTensorCategory_action_group : IsTensorCategory k (Action (FGModuleCat.{u} k) G) where
  toIsLocallyFiniteAbelian := isLocallyFiniteAbelian_action k G
  nonempty_hasLeftDual _ := ⟨BraidedCategory.hasLeftDualOfHasRightDual⟩
  nonempty_hasRightDual _ := ⟨inferInstance⟩
  bijective_smul_id_tensorUnit := bijective_smul_id_action k G

end GroupRepresentations

section JordanBlock

variable (k : Type u) [Field k]

/-- The shear `(a, b) ↦ (a + c b, b)` of the plane `k²`, with matrix
`[[1, c], [0, 1]]`. -/
def shear (c : k) : (k × k) →ₗ[k] (k × k) :=
  (LinearMap.fst k k k + c • LinearMap.snd k k k).prod (LinearMap.snd k k k)

/-- The value of a shear. -/
@[simp]
lemma shear_apply (c : k) (x : k × k) : shear k c x = (x.1 + c * x.2, x.2) := rfl

/-- The shear by `0` is the identity. -/
lemma shear_zero : shear k 0 = LinearMap.id := by
  ext <;> simp

/-- Shears compose by adding their parameters. -/
lemma shear_add (c d : k) : shear k (c + d) = shear k c ∘ₗ shear k d := by
  ext <;> simp
  ring

/-- The representation of the infinite cyclic group `ℤ` on the plane `k²` in which `n`
acts by the shear `[[1, n], [0, 1]]`; the generator acts by a Jordan block. -/
noncomputable def jordanBlock : Action (FGModuleCat.{u} k) (Multiplicative ℤ) where
  V := FGModuleCat.of k (k × k)
  ρ :=
    { toFun := fun g => FGModuleCat.ofHom (shear k (g.toAdd : k))
      map_one' := FGModuleCat.hom_ext (by
        change shear k ((0 : ℤ) : k) = LinearMap.id
        rw [Int.cast_zero, shear_zero])
      map_mul' := fun g h => FGModuleCat.hom_ext (by
        change shear k ((g.toAdd + h.toAdd : ℤ) : k) =
          shear k (g.toAdd : k) ∘ₗ shear k (h.toAdd : k)
        rw [Int.cast_add, shear_add]) }

/-- The line `k` with the trivial action of `ℤ`. -/
noncomputable def trivialLine : Action (FGModuleCat.{u} k) (Multiplicative ℤ) where
  V := FGModuleCat.of k k
  ρ := 1

/-- The inclusion of the line of fixed vectors `k (1, 0)` into the Jordan block. -/
noncomputable def fixedLine : trivialLine k ⟶ jordanBlock k where
  hom := FGModuleCat.ofHom (LinearMap.inl k k k)
  comm g := FGModuleCat.hom_ext (by
    change LinearMap.inl k k k ∘ₗ LinearMap.id = shear k (g.toAdd : k) ∘ₗ LinearMap.inl k k k
    ext <;> simp)

/-- The inclusion of the fixed line is a monomorphism. -/
lemma mono_fixedLine : Mono (fixedLine k) := by
  have : Mono (FGModuleCat.ofHom (LinearMap.inl k k k)) :=
    ConcreteCategory.mono_of_injective _ LinearMap.inl_injective
  exact (Action.forget _ _).mono_of_mono_map
    (this : Mono ((Action.forget _ _).map (fixedLine k)))

/-- The fixed line of the Jordan block has no invariant complement: an equivariant
functional `r` on the plane satisfies `r (1, 1) = r (0, 1)`, so it kills `(1, 0)`. -/
lemma not_isSplitMono_fixedLine : ¬IsSplitMono (fixedLine k) := by
  intro h
  let r : (k × k) →ₗ[k] k := (retraction (fixedLine k)).hom.hom.hom
  have h1 : r ∘ₗ LinearMap.inl k k k = LinearMap.id :=
    congrArg (fun f : trivialLine k ⟶ trivialLine k => f.hom.hom.hom)
      (IsSplitMono.id (fixedLine k))
  have h2 : r ∘ₗ shear k ((1 : ℤ) : k) = LinearMap.id ∘ₗ r :=
    congrArg (fun f : (jordanBlock k).V ⟶ (trivialLine k).V => f.hom.hom)
      ((retraction (fixedLine k)).comm (Multiplicative.ofAdd 1))
  have h3 : r (1, 0) = 1 := by simpa using LinearMap.congr_fun h1 1
  have h4 : r (1, 1) = r (0, 1) := by simpa using LinearMap.congr_fun h2 (0, 1)
  have h5 : r (1, 1) = r (1, 0) + r (0, 1) := by rw [← map_add]; simp
  rw [h5, h3] at h4
  exact one_ne_zero (add_eq_right.1 h4)

/-- Test (EGNO Example 4.1.2 for `G = ℤ`): the finite-dimensional representations of the
infinite cyclic group form a multitensor category that is not semisimple. In the plane on which
the generator acts by the Jordan block `[[1, 1], [0, 1]]`, the line of fixed vectors is a
subobject without a complement. So a multitensor category need not be multifusion.
Catalogue: qt-def-multitensor-category. -/
theorem isMultitensorCategory_action_int_and_exists_not_isSplitMono :
    IsMultitensorCategory k (Action (FGModuleCat.{u} k) (Multiplicative ℤ)) ∧
      ∃ (X Y : Action (FGModuleCat.{u} k) (Multiplicative ℤ)) (f : X ⟶ Y),
        Mono f ∧ ¬IsSplitMono f :=
  ⟨(isTensorCategory_action_group k (Multiplicative ℤ)).toIsMultitensorCategory,
    trivialLine k, jordanBlock k, fixedLine k, mono_fixedLine k, not_isSplitMono_fixedLine k⟩

end JordanBlock

section Twin

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- Agreement: the class `IsMultitensorCategory` and the proposition
`TensorCat.IsMultitensorCategory` say the same of a linear abelian monoidal category whose
tensor product is bilinear. The first asks for artinian and noetherian objects and for a dual on
each side of each object; the second for composition series and for a rigid structure.
Catalogue: qt-def-multitensor-category. -/
theorem isMultitensorCategory_iff_tensorCat :
    IsMultitensorCategory k C ↔ TensorCat.IsMultitensorCategory k C := by
  constructor
  · intro h
    refine ⟨(TensorCat.BasicSanity.isLocallyFinite_iff_isArtinianObject_and_isNoetherianObject
        k).2 ⟨fun X Y => h.finiteDimensional_hom X Y, fun X =>
          ⟨(h.isFiniteLengthObject X).isArtinianObject,
            (h.isFiniteLengthObject X).isNoetherianObject⟩⟩,
      ⟨{ rightDual := fun X => (h.nonempty_hasRightDual X).some
         leftDual := fun X => (h.nonempty_hasLeftDual X).some }⟩, fun a f f' g g' => ?_⟩
    simp [MonoidalCategory.tensorHom_def, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  · rintro ⟨hlf', ⟨hr⟩, -⟩
    have hlf := (TensorCat.BasicSanity.isLocallyFinite_iff_isArtinianObject_and_isNoetherianObject
      k).1 hlf'
    exact
      { finiteDimensional_hom := hlf.1
        isFiniteLengthObject := fun X => ⟨(hlf.2 X).1, (hlf.2 X).2⟩
        nonempty_hasLeftDual := fun X => ⟨inferInstance⟩
        nonempty_hasRightDual := fun X => ⟨inferInstance⟩ }

/-- Agreement: the class `IsTensorCategory` and the proposition `TensorCat.IsTensorCategory`
say the same of a linear abelian monoidal category whose tensor product is bilinear. The first
asks that `c ↦ c • 𝟙` be a bijection from `k` to `End(𝟙)`; the second that `End(𝟙)` be
isomorphic to `k` as an algebra.
Catalogue: qt-def-tensor-category-2. -/
theorem isTensorCategory_iff_tensorCat :
    IsTensorCategory k C ↔ TensorCat.IsTensorCategory k C := by
  have hmap : (fun c : k => c • 𝟙 (𝟙_ C)) = algebraMap k (End (𝟙_ C)) := by
    funext c
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro h
    obtain ⟨hlf, hr, -⟩ := (isMultitensorCategory_iff_tensorCat k C).1 h.toIsMultitensorCategory
    have hbij : Function.Bijective (algebraMap k (End (𝟙_ C))) :=
      hmap ▸ h.bijective_smul_id_tensorUnit
    exact ⟨{ hlf with
        rigid := hr
        monoidalPreadditiveB := inferInstance
        monoidalLinear := inferInstance },
      ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ C))) hbij).symm⟩⟩
  · rintro ⟨hm, ⟨e⟩⟩
    have hbij : Function.Bijective (algebraMap k (End (𝟙_ C))) := by
      have he : ⇑(algebraMap k (End (𝟙_ C))) = ⇑e.symm := by
        ext a
        rw [← e.symm.commutes a]
        rfl
      rw [he]
      exact e.symm.bijective
    have hmt : TensorCat.IsMultitensorCategory k C :=
      ⟨hm.toIsLocallyFinite, hm.rigid, fun a f f' g g' => by
        simp [MonoidalCategory.tensorHom_def, Preadditive.add_comp, Preadditive.comp_add,
          MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
          MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]⟩
    exact
      { (isMultitensorCategory_iff_tensorCat k C).2 hmt with
        bijective_smul_id_tensorUnit := hmap ▸ hbij }

/-- Agreement: the class `IsMultitensorCategory` and the class `TensorCat.IsMultitensor` of the
library of tensor categories say the same of a linear abelian monoidal category whose tensor
product is bilinear. The second takes the category preadditive and asks, as fields, that it be
abelian with the given addition and that its tensor product be additive and linear in each
variable.
Catalogue: qt-def-multitensor-category. -/
theorem isMultitensorCategory_iff_isMultitensor :
    IsMultitensorCategory k C ↔ TensorCat.IsMultitensor k C := by
  constructor
  · intro h
    obtain ⟨hlf, hr, -⟩ := (isMultitensorCategory_iff_tensorCat k C).1 h
    exact { hlf with
      rigid := hr
      monoidalPreadditiveB := inferInstance
      monoidalLinear := inferInstance }
  · intro hm
    exact (isMultitensorCategory_iff_tensorCat k C).2
      ⟨hm.toIsLocallyFinite, hm.rigid, fun a f f' g g' => by
        simp [MonoidalCategory.tensorHom_def, Preadditive.add_comp, Preadditive.comp_add,
          MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
          MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]⟩

/-- Agreement: the class `IsTensorCategory` and the class `TensorCat.IsTensor` of the library of
tensor categories say the same of a linear abelian monoidal category whose tensor product is
bilinear: a multitensor category in either sense (`isMultitensorCategory_iff_isMultitensor`) in
which the scalars are all the endomorphisms of the unit, `c ↦ c • 𝟙` being the structure map
`k → End(𝟙)` of the second class.
Catalogue: qt-def-tensor-category-2. -/
theorem isTensorCategory_iff_isTensor :
    IsTensorCategory k C ↔ TensorCat.IsTensor k C := by
  have hmap : (fun c : k => c • 𝟙 (𝟙_ C)) = algebraMap k (End (𝟙_ C)) := by
    funext c
    rw [Algebra.algebraMap_eq_smul_one]
    rfl
  constructor
  · intro h
    exact { (isMultitensorCategory_iff_isMultitensor k C).1 h.toIsMultitensorCategory with
      unit_end := hmap ▸ h.bijective_smul_id_tensorUnit }
  · intro h
    exact { (isMultitensorCategory_iff_isMultitensor k C).2 h.toIsMultitensor with
      bijective_smul_id_tensorUnit := hmap ▸ h.unit_end }

/-- Example (through the agreement): over a field of characteristic two, the finite-dimensional
representations of the group of order two form a tensor category, hence a multitensor category,
that is not semisimple (`TensorCat.IsSemisimple`: every object a direct sum of simple objects).
Catalogue: qt-def-tensor-category-2. -/
theorem isTensorCategory_fdRep_cyclicTwo_and_not_isSemisimple (k : Type u) [Field k] [CharP k 2] :
    IsTensorCategory k (FDRep k (Multiplicative (ZMod 2))) ∧
      ¬TensorCat.IsSemisimple (FDRep k (Multiplicative (ZMod 2))) :=
  have hT := TensorCat.BasicSanity.isTensor_fdRep k (Multiplicative (ZMod 2))
  ⟨(isTensorCategory_iff_tensorCat k _).2 ⟨hT.toIsMultitensor,
      ⟨(AlgEquiv.ofBijective (Algebra.ofId k (End (𝟙_ (FDRep k (Multiplicative (ZMod 2))))))
        hT.unit_end).symm⟩⟩,
    TensorCat.BasicSanity.not_isSemisimple_fdRep_cyclicTwo k⟩

end Twin

section PairsOfVectorSpaces

variable (k : Type u) [Field k]

/-- The componentwise tensor product of pairs of finite-dimensional vector spaces is
additive in each variable. -/
instance monoidalPreadditive_pair_vec :
    MonoidalPreadditive (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  TensorCat.functorCategory_monoidalPreadditive _

/-- The componentwise tensor product of pairs of finite-dimensional vector spaces is
`k`-linear in each variable. -/
instance monoidalLinear_pair_vec :
    MonoidalLinear k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) :=
  TensorCat.functorCategory_monoidalLinear k _

/-- On pairs of vector spaces, `c ↦ c • 𝟙` is the structure map `k → End(𝟙)`. -/
lemma smul_id_tensorUnit_pair_vec :
    (fun c : k => c • 𝟙 (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) =
      algebraMap k (End (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) := by
  funext c
  rw [Algebra.algebraMap_eq_smul_one]
  rfl

/-- Non-instance (EGNO Definition 4.1.1, the clause `End(𝟙) ≅ k`, on the direct sum `Vec ⊕ Vec`):
pairs of finite-dimensional vector spaces, with the componentwise tensor product, form a
multitensor category on whose unit object `(k, k)` the scalars act faithfully, and yet they are
not a tensor category: `End(𝟙) = k × k` holds the idempotent `(1, 0)`, which is not a scalar.
So `End(𝟙) ≅ k` asks more than `End(𝟙) ≠ 0`.
Catalogue: qt-def-tensor-category-2. -/
theorem isMultitensorCategory_and_injective_smul_id_and_not_isTensorCategory_pair_vec :
    IsMultitensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      (Function.Injective fun c : k =>
        c • 𝟙 (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) ∧
      ¬IsTensorCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) := by
  refine ⟨(isMultitensorCategory_iff_tensorCat k _).2
      ⟨(TensorCat.BasicSanity.isMultifusion_pairFGModuleCat k).toIsLocallyFinite,
        TensorCat.pairFGModuleCat_nonempty_rigidCategory, fun a f f' g g' => ?_⟩, ?_, fun h => ?_⟩
  · simp [MonoidalCategory.tensorHom_def, Preadditive.add_comp, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, MonoidalPreadditive.whiskerLeft_add,
      MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul]
  · rw [smul_id_tensorUnit_pair_vec]
    exact TensorCat.pairFGModuleCat_unit_end_injective
  · have hs := h.bijective_smul_id_tensorUnit.2
    rw [smul_id_tensorUnit_pair_vec] at hs
    exact TensorCat.pairFGModuleCat_unit_end_not_surjective hs

/-- Non-instance (EGNO Definition 4.2.3, the clause `End(𝟙) = k`, on `Vec ⊕ Vec`): pairs of
finite-dimensional vector spaces form a multiring category on whose unit object the scalars act
faithfully, and yet they are not a ring category.
Catalogue: qt-def-ring-category. -/
theorem isMultiringCategory_and_injective_smul_id_and_not_isRingCategory_pair_vec :
    IsMultiringCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) ∧
      (Function.Injective fun c : k =>
        c • 𝟙 (𝟙_ (Discrete WalkingPair ⥤ FGModuleCat.{u} k))) ∧
      ¬IsRingCategory k (Discrete WalkingPair ⥤ FGModuleCat.{u} k) := by
  obtain ⟨h1, h2, -⟩ :=
    isMultitensorCategory_and_injective_smul_id_and_not_isTensorCategory_pair_vec k
  refine ⟨IsMultitensorCategory.isMultiringCategory, h2, fun h => ?_⟩
  have hs := h.bijective_smul_id_tensorUnit.2
  rw [smul_id_tensorUnit_pair_vec] at hs
  exact TensorCat.pairFGModuleCat_unit_end_not_surjective hs

end PairsOfVectorSpaces

end CategoryTheory.MultiringSanity
