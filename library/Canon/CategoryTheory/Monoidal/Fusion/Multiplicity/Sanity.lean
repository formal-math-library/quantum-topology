import Canon.CategoryTheory.Monoidal.Fusion.Multiplicity
import Canon.Lemmas.CategoryTheory.TwistedLine
import Canon.Models.MatVec
import Canon.Lemmas.RepS3.Classification
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Free.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Tests for iterated tensor products and multiplicity spaces

Tests of `CategoryTheory.MonoidalCategory.tensorList`, the product `X_ℓ = X_{l_1} ⊗ ⋯ ⊗ X_{l_n}` of a
list of objects: its values on short lists, its exact shape in a free monoidal category, its value
in a strict monoidal category (the product of the list, in the order of the list), its dimension
for vector spaces, and its compatibility with concatenation and with monoidal functors. The
second section is about the source's `A_C`, a chosen complete family of pairwise non-isomorphic
simple objects, and `X_ℓ = tensorList (ℓ.map X)` for it: vector spaces with `A_C = {k}`, the
representations of `S₃` with `A_C = {𝟙, sgn, std}`, and the choice being harmless (two choices
differ by one bijection of the labels and give isomorphic `X_ℓ`).

Tests of `CategoryTheory.MonoidalCategory.MultiplicitySpace` and of
`CategoryTheory.MonoidalCategory.multiplicityFunctor`, in the last section: their values on short
lists and tuples, their agreement, the discrete monoidal category of a monoid as a non-instance,
the dimension for vector spaces, the order in which a tuple of maps acts (the two coordinates of
`ℚ²` on the vector `e₀ ⊗ e₁`), and additivity and homogeneity in each map separately.
-/

namespace CategoryTheory.MonoidalCategory.FusionMultiplicitySanity

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Value: the product of three objects is bracketed to the right. -/
theorem tensorList_triple (X Y Z : C) : tensorList [X, Y, Z] = X ⊗ (Y ⊗ Z) := rfl

/-- Value: in a free monoidal category, where no two distinct bracketings are equal, the empty
product is the unit object itself. -/
theorem tensorList_nil_free (S : Type) :
    tensorList ([] : List (FreeMonoidalCategory S)) = FreeMonoidalCategory.unit := rfl

/-- Value: in a free monoidal category the product of one generator is that generator, with no
unit attached, and the product of three generators is `a ⊗ (b ⊗ c)`. -/
theorem tensorList_free_values (S : Type) (a b c : S) :
    tensorList [FreeMonoidalCategory.of a] = FreeMonoidalCategory.of a ∧
      tensorList [FreeMonoidalCategory.of a, FreeMonoidalCategory.of b,
        FreeMonoidalCategory.of c] = (FreeMonoidalCategory.of a).tensor
          ((FreeMonoidalCategory.of b).tensor (FreeMonoidalCategory.of c)) :=
  ⟨rfl, rfl⟩

/-- Instance of the source's kind (a strict monoidal category): in the discrete category on a
monoid the product of a list of objects is the product of the list in the monoid. -/
theorem tensorList_discrete {M : Type u} [Monoid M] (l : List (Discrete M)) :
    tensorList l = Discrete.mk (l.map Discrete.as).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [tensorList_cons_cons, ih]
      simp
      rfl

/-- Property: in a strict monoidal category no bracketing needs to be specified; the product of a
concatenation is the product of the two products, on the nose. -/
theorem tensorList_discrete_append {M : Type u} [Monoid M] (l l' : List (Discrete M)) :
    tensorList (l ++ l') = tensorList l ⊗ tensorList l' := by
  rw [tensorList_discrete, tensorList_discrete, tensorList_discrete, List.map_append,
    List.prod_append]
  rfl

/-- Non-instance: the order of the labels matters. Over the free monoid on two letters the
products `X_a ⊗ X_b` and `X_b ⊗ X_a` are different objects. -/
theorem tensorList_discrete_swap_ne :
    tensorList [Discrete.mk (FreeMonoid.of false), Discrete.mk (FreeMonoid.of true)] ≠
      tensorList [Discrete.mk (FreeMonoid.of true), Discrete.mk (FreeMonoid.of false)] := by
  rw [tensorList_discrete, tensorList_discrete]
  intro h
  have := congrArg (fun x => FreeMonoid.toList x.as) h
  simp at this

/-- Property: in any monoidal category the product of a concatenation is isomorphic to the
product of the two products. -/
theorem nonempty_tensorList_append_iso (l l' : List C) :
    Nonempty (tensorList (l ++ l') ≅ tensorList l ⊗ tensorList l') :=
  ⟨tensorListAppendIso l l'⟩

/-- Property: a monoidal functor carries the product of a list to the product of the images. -/
theorem nonempty_map_tensorList_iso {D : Type*} [Category D] [MonoidalCategory D] (F : C ⥤ D)
    [F.Monoidal] (l : List C) : Nonempty (F.obj (tensorList l) ≅ tensorList (l.map F.obj)) := by
  induction l with
  | nil => exact ⟨(Functor.Monoidal.εIso F).symm⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨Iso.refl _⟩
    | cons b l =>
      obtain ⟨e⟩ := ih
      exact ⟨(Functor.Monoidal.μIso F a (tensorList (b :: l))).symm ≪≫ whiskerLeftIso (F.obj a) e⟩

/-- Value: on morphisms, the product of two objects is the tensor product of the two maps. -/
theorem tensorTupleFunctor_map_two {X Y : Fin 2 → C} (f : X ⟶ Y) :
    (tensorTupleFunctor C 2).map f = f 0 ⊗ₘ f 1 := rfl

/-- Instance: for vector spaces the dimension of the product of a list is the product of the
dimensions. -/
theorem finrank_tensorList {k : Type u} [Field k] (l : List (ModuleCat.{u} k)) :
    Module.finrank k (tensorList l : ModuleCat.{u} k) =
      (l.map fun M : ModuleCat.{u} k => Module.finrank k M).prod := by
  induction l with
  | nil => exact Module.finrank_self k
  | cons a l ih =>
    cases l with
    | nil => exact (mul_one _).symm
    | cons b l =>
      rw [tensorList_cons_cons, List.map_cons, List.prod_cons, ← ih]
      exact Module.finrank_tensorProduct (R := k) (S := k) (M := a)
        (M' := (tensorList (b :: l) : ModuleCat.{u} k))

end CategoryTheory.MonoidalCategory.FusionMultiplicitySanity

/-! ### The source's `A_C` and `X_ℓ`: products of chosen representatives of the simple objects -/

namespace CategoryTheory.MonoidalCategory.SimpleRepresentativesSanity

open CategoryTheory MonoidalCategory Limits

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Property: replacing every object of a list by an isomorphic object gives an isomorphic
product. -/
theorem nonempty_tensorList_iso_of_forall₂ {l l' : List C}
    (h : List.Forall₂ (fun X Y : C => Nonempty (X ≅ Y)) l l') :
    Nonempty (tensorList l ≅ tensorList l') := by
  induction h with
  | nil => exact ⟨Iso.refl _⟩
  | @cons a b l l' hab hl ih =>
    obtain ⟨e⟩ := hab
    cases hl with
    | nil => exact ⟨e⟩
    | @cons c d l l' hcd hl =>
      obtain ⟨e'⟩ := ih
      exact ⟨tensorIso e e'⟩

/-- The source's `X_ℓ` does not depend on the chosen representatives, up to isomorphism: for
labels `I` and two choices `X`, `X'` of an object for every label, with `X i ≃ X' i` for all `i`,
the products `X_ℓ = X_{l_1} ⊗ ⋯ ⊗ X_{l_n}` and `X'_ℓ` of a list `ℓ` of labels are isomorphic. -/
theorem nonempty_tensorList_map_iso {I : Type*} (X X' : I → C) (h : ∀ i, Nonempty (X i ≅ X' i))
    (ℓ : List I) : Nonempty (tensorList (ℓ.map X) ≅ tensorList (ℓ.map X')) := by
  refine nonempty_tensorList_iso_of_forall₂ ?_
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact List.forall₂_same.2 fun i _ => h i

variable [HasZeroMorphisms C]

omit [MonoidalCategory C] in
/-- The condition on `A_C` in the source, unpacked: for a family `X : I → C` of simple objects,
each simple `S` has a unique label `i` with `S ≅ X_i` if and only if distinct labels give
non-isomorphic objects and each simple `S` has at least one label `i` with `S ≅ X_i`. -/
theorem forall_existsUnique_label_iff {I : Type*} (X : I → C) (hs : ∀ i, Simple (X i)) :
    (∀ S : C, Simple S → ∃! i, Nonempty (S ≅ X i)) ↔
      (∀ i j, Nonempty (X i ≅ X j) → i = j) ∧ ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, fun S hS => (h S hS).exists⟩
    exact (h (X i) (hs i)).unique ⟨Iso.refl _⟩ hij
  · rintro ⟨hi, hc⟩ S hS
    obtain ⟨i, ⟨e⟩⟩ := hc S hS
    exact ⟨i, ⟨e⟩, fun j ⟨e'⟩ => hi j i ⟨e'.symm ≪≫ e⟩⟩

/-- The choice of `A_C` is harmless: two complete families `X : I → C` and `X' : I' → C` of
pairwise non-isomorphic simple objects differ by exactly one bijection `σ` of the labels, the one
for which `X_ℓ ≃ X'_{σ ℓ}` for every list `ℓ` of labels. -/
theorem existsUnique_equiv_tensorList_map_iso {I I' : Type*} (X : I → C) (X' : I' → C)
    (hs : ∀ i, Simple (X i)) (hi : ∀ i j, Nonempty (X i ≅ X j) → i = j)
    (hc : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X i))
    (hs' : ∀ i, Simple (X' i)) (hi' : ∀ i j, Nonempty (X' i ≅ X' j) → i = j)
    (hc' : ∀ S : C, Simple S → ∃ i, Nonempty (S ≅ X' i)) :
    ∃! σ : I ≃ I', ∀ ℓ : List I,
      Nonempty (tensorList (ℓ.map X) ≅ tensorList ((ℓ.map σ).map X')) := by
  choose f hf using fun i => hc' (X i) (hs i)
  choose g hg using fun i => hc (X' i) (hs' i)
  refine ⟨⟨f, g, fun i => ?_, fun i => ?_⟩, fun ℓ => ?_, fun τ hτ => ?_⟩
  · obtain ⟨e⟩ := hf i
    obtain ⟨e'⟩ := hg (f i)
    exact (hi i (g (f i)) ⟨e ≪≫ e'⟩).symm
  · obtain ⟨e⟩ := hg i
    obtain ⟨e'⟩ := hf (g i)
    exact (hi' i (f (g i)) ⟨e ≪≫ e'⟩).symm
  · rw [List.map_map]
    exact nonempty_tensorList_map_iso X (X' ∘ f) hf ℓ
  · ext i
    obtain ⟨e⟩ := hτ [i]
    obtain ⟨e'⟩ := hf i
    exact hi' _ _ ⟨e.symm ≪≫ e'⟩

/-- Instance of the source's kind (vector spaces over a field `k`, whose only simple object up to
isomorphism is `k`): an object is simple exactly when it is isomorphic to `k`. So the one-element
family `X_* = k` is an `A_C`. -/
theorem simple_moduleCat_iff {k : Type u} [Field k] (M : ModuleCat.{u} k) :
    Simple M ↔ Nonempty (M ≅ ModuleCat.of k k) := by
  rw [simple_iff_isSimpleModule', isSimpleModule_iff_finrank_eq_one]
  constructor
  · intro h
    have : Module.Finite k M := Module.finite_of_finrank_pos (by rw [h]; exact one_pos)
    exact ⟨(LinearEquiv.ofFinrankEq M k (by rw [h, Module.finrank_self])).toModuleIso⟩
  · rintro ⟨e⟩
    exact (e.toLinearEquiv.finrank_eq).trans (Module.finrank_self k)

/-- Value: for vector spaces with `A_C = {k}`, every `X_ℓ = k ⊗ ⋯ ⊗ k` has dimension `1`. -/
theorem finrank_tensorList_map_unit {k : Type u} [Field k] (ℓ : List Unit) :
    Module.finrank k (tensorList (ℓ.map fun _ => ModuleCat.of k k) : ModuleCat.{u} k) = 1 := by
  rw [FusionMultiplicitySanity.finrank_tensorList, List.map_map]
  induction ℓ with
  | nil => rfl
  | cons a ℓ ih =>
    rw [List.map_cons, List.prod_cons, ih, mul_one]
    exact Module.finrank_self k

/-- Non-instance: the plane `ℚ²` is not simple, so it belongs to no `A_C`; the product of the
list `[ℚ², ℚ²]` has dimension `4`, which no `X_ℓ` of vector spaces has. -/
theorem not_simple_moduleCat_plane :
    ¬ Simple (ModuleCat.of ℚ (Fin 2 → ℚ)) ∧
      Module.finrank ℚ (tensorList [ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 2 → ℚ)] :
        ModuleCat.{0} ℚ) = 4 := by
  constructor
  · rw [simple_iff_isSimpleModule', isSimpleModule_iff_finrank_eq_one]
    change Module.finrank ℚ (Fin 2 → ℚ) ≠ 1
    rw [Module.finrank_fin_fun]
    decide
  · rw [FusionMultiplicitySanity.finrank_tensorList]
    simp

/-- Instance of the source's kind with three labels: in the fusion category of complex
representations of the symmetric group `S₃` the family `X₀ = 𝟙`, `X₁ = sgn`, `X₂ = std` (the
trivial, the sign and the two-dimensional representation) is an `A_C`: its members are simple,
distinct labels give non-isomorphic objects, and every simple object is isomorphic to one of
them. -/
theorem repS3_simples_complete :
    (∀ i, Simple (RepS3.simples i)) ∧
      (∀ i j, Nonempty (RepS3.simples i ≅ RepS3.simples j) → i = j) ∧
        ∀ S : RepS3, Simple S → ∃ i, Nonempty (S ≅ RepS3.simples i) := by
  refine ⟨RepS3.simple_simples, fun i j ⟨e⟩ => ?_, RepS3.exists_iso_simples⟩
  have h := (Linear.homCongr ℂ (Iso.refl (RepS3.simples i)) e).finrank_eq
  rw [RepS3.finrank_hom_simples, RepS3.finrank_hom_simples, if_pos rfl] at h
  by_contra hij
  rw [if_neg hij] at h
  exact one_ne_zero h

/-- Value for `S₃`: `X_ℓ` for the list `ℓ = (2, 2)` is `std ⊗ std`, of dimension `4`, and each
of `X₀`, `X₁`, `X₂` maps to it in exactly one way up to scalars (`std ⊗ std ≃ 𝟙 ⊕ sgn ⊕ std`).
So a product `X_ℓ` of chosen representatives is in general not simple. -/
theorem repS3_tensorList_two_two :
    Module.finrank ℂ (tensorList ([2, 2].map RepS3.simples) : RepS3) = 4 ∧
      (∀ l, Module.finrank ℂ (RepS3.simples l ⟶ tensorList ([2, 2].map RepS3.simples)) = 1) ∧
        ¬ Simple (tensorList ([2, 2].map RepS3.simples)) := by
  rw [show tensorList ([2, 2].map RepS3.simples) = RepS3.simples 2 ⊗ RepS3.simples 2 from rfl]
  have h : ∀ l, Module.finrank ℂ (RepS3.simples l ⟶ RepS3.simples 2 ⊗ RepS3.simples 2) = 1 := by
    intro l
    rw [RepS3.finrank_hom_tensor]
    fin_cases l <;> rfl
  refine ⟨?_, h, fun hs => ?_⟩
  · rw [RepS3.finrank_tensor, RepS3.finrank_simples]
    rfl
  · obtain ⟨i, ⟨e⟩⟩ := RepS3.exists_iso_simples _ hs
    have h0 := (Linear.homCongr ℂ (Iso.refl (RepS3.simples 0)) e).finrank_eq
    have h1 := (Linear.homCongr ℂ (Iso.refl (RepS3.simples 1)) e).finrank_eq
    rw [h, RepS3.finrank_hom_simples] at h0 h1
    have e0 : (0 : Fin 3) = i := by by_contra hne; rw [if_neg hne] at h0; exact one_ne_zero h0
    have e1 : (1 : Fin 3) = i := by by_contra hne; rw [if_neg hne] at h1; exact one_ne_zero h1
    exact absurd (e0.trans e1.symm) (by decide)

/-- Value for `S₃`: a label may occur twice in the list, and then counts twice: `X_ℓ` for
`ℓ = (1, 1)` is `sgn ⊗ sgn`, to which `X₀ = 𝟙` maps in one way up to scalars and `X₁ = sgn` not
at all, so `X_{(1, 1)}` is not `X_{(1)} = sgn`. -/
theorem repS3_tensorList_one_one :
    Module.finrank ℂ (RepS3.simples 0 ⟶ tensorList ([1, 1].map RepS3.simples)) = 1 ∧
      Module.finrank ℂ (RepS3.simples 1 ⟶ tensorList ([1, 1].map RepS3.simples)) = 0 ∧
        Module.finrank ℂ (RepS3.simples 1 ⟶ tensorList ([1].map RepS3.simples)) = 1 :=
  ⟨(RepS3.finrank_hom_tensor 1 1 0).trans rfl, (RepS3.finrank_hom_tensor 1 1 1).trans rfl,
    (RepS3.finrank_hom_simples 1 1).trans rfl⟩

end CategoryTheory.MonoidalCategory.SimpleRepresentativesSanity

/-! ### The comparison for concatenated lists and the composition map -/

namespace CategoryTheory.MonoidalCategory.CompositionMapSanity

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Value: the comparison for `[a, b]` and `[c]` is the associator `a ⊗ (b ⊗ c) ≅ (a ⊗ b) ⊗ c`. -/
theorem tensorListAppendIso_pair_singleton (a b c : C) :
    (tensorListAppendIso [a, b] [c]).hom = (α_ a b c).inv := by
  change (a ◁ 𝟙 (b ⊗ c)) ≫ (α_ a b c).inv = _
  rw [whiskerLeft_id, Category.id_comp]

/-- Value: the comparison for `[a]` and a nonempty list is the identity: both sides are
`a ⊗ (b ⊗ ⋯)`. -/
theorem tensorListAppendIso_singleton_cons (a b : C) (l : List C) :
    (tensorListAppendIso [a] (b :: l)).hom = 𝟙 (a ⊗ tensorList (b :: l)) := by
  simp [tensorListAppendIso]

/-- Value: for `[a, b]` and `[c, d]`, the associator `a ⊗ (b ⊗ (c ⊗ d)) ≅ (a ⊗ b) ⊗ (c ⊗ d)`. -/
theorem tensorListAppendIso_pair_pair (a b c d : C) :
    (tensorListAppendIso [a, b] [c, d]).hom = (α_ a b (c ⊗ d)).inv := by
  change (a ◁ 𝟙 (b ⊗ (c ⊗ d))) ≫ (α_ a b (c ⊗ d)).inv = _
  rw [whiskerLeft_id, Category.id_comp]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Value: for the unit object, which is its own dual, and no further objects, the composition
map sends two endomorphisms of the unit (two scalars) to their product. -/
theorem compositionMap_unit (φ ψ : 𝟙_ C ⟶ 𝟙_ C) :
    compositionMap k ([] : List C) [] (𝟙_ C) φ ψ = φ ≫ ψ := by
  change (λ_ (𝟙_ C)).inv ≫ ((φ ≫ (λ_ (𝟙_ C)).inv) ⊗ₘ (ψ ≫ (ρ_ (𝟙_ C)).inv)) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)).hom ≫ 𝟙_ C ◁ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      𝟙_ C ◁ ((ρ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom = φ ≫ ψ
  have h : ((λ_ (𝟙_ C)).inv ⊗ₘ (ρ_ (𝟙_ C)).inv) ≫
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C ⊗ 𝟙_ C)).hom ≫ 𝟙_ C ◁ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).inv ≫
      𝟙_ C ◁ ((ρ_ (𝟙_ C)).hom ▷ 𝟙_ C) ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom := by
    monoidal_coherence
  rw [← tensorHom_comp_tensorHom, Category.assoc, h, tensorHom_def, Category.assoc,
    leftUnitor_naturality, unitors_equal, ← Category.assoc (φ ▷ 𝟙_ C),
    rightUnitor_naturality, ← unitors_equal, Category.assoc, Iso.inv_hom_id_assoc]

/-- Property: composing `φ : 𝟙 ⟶ X` with the coevaluation `𝟙 ⟶ X* ⊗ X` gives `φ` back. The
evaluation is applied to the adjacent factors `X ⊗ X*`, and the zigzag identity removes it. -/
theorem compositionMap_coevaluation (X : C) [HasLeftDual X] (φ : 𝟙_ C ⟶ X) :
    compositionMap k ([] : List C) [X] X φ (η_ (ᘁX : C) X) = φ := by
  change (λ_ (𝟙_ C)).inv ≫ ((φ ≫ (λ_ X).inv) ⊗ₘ (η_ (ᘁX : C) X ≫ 𝟙 _)) ≫
      (α_ (𝟙_ C) X ((ᘁX : C) ⊗ X)).hom ≫ 𝟙_ C ◁ (α_ X (ᘁX : C) X).inv ≫
      𝟙_ C ◁ (ε_ (ᘁX : C) X ▷ X) ≫ 𝟙_ C ◁ (λ_ X).hom ≫ (λ_ X).hom = φ
  have key : (λ_ (𝟙_ C)).inv ≫ ((φ ≫ (λ_ X).inv) ▷ 𝟙_ C ≫ (𝟙_ C ⊗ X) ◁ η_ (ᘁX : C) X) ≫
      (α_ (𝟙_ C) X ((ᘁX : C) ⊗ X)).hom ≫ 𝟙_ C ◁ (α_ X (ᘁX : C) X).inv ≫
      𝟙_ C ◁ (ε_ (ᘁX : C) X ▷ X) ≫ 𝟙_ C ◁ (λ_ X).hom ≫ (λ_ X).hom =
      (λ_ (𝟙_ C)).inv ≫ φ ▷ 𝟙_ C ≫
        (X ◁ η_ (ᘁX : C) X ≫ (α_ X (ᘁX : C) X).inv ≫ ε_ (ᘁX : C) X ▷ X) ≫ (λ_ X).hom := by
    monoidal
  rw [Category.comp_id, tensorHom_def, key, ExactPairing.coevaluation_evaluation]
  monoidal

/-- Property: the other zigzag identity. Composing the coevaluation `𝟙 ⟶ X* ⊗ X` with
`ψ : 𝟙 ⟶ X*` along `X` gives `ψ` back. -/
theorem compositionMap_coevaluation_left (X : C) [HasLeftDual X] (ψ : 𝟙_ C ⟶ (ᘁX : C)) :
    compositionMap k [(ᘁX : C)] ([] : List C) X (η_ (ᘁX : C) X) ψ = ψ := by
  change (λ_ (𝟙_ C)).inv ≫ ((η_ (ᘁX : C) X ≫ 𝟙 _) ⊗ₘ (ψ ≫ (ρ_ (ᘁX : C)).inv)) ≫
      (α_ (ᘁX : C) X ((ᘁX : C) ⊗ 𝟙_ C)).hom ≫ (ᘁX : C) ◁ (α_ X (ᘁX : C) (𝟙_ C)).inv ≫
      (ᘁX : C) ◁ (ε_ (ᘁX : C) X ▷ 𝟙_ C) ≫ (ᘁX : C) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (ᘁX : C)).hom = ψ
  have key : (λ_ (𝟙_ C)).inv ≫
      (𝟙_ C ◁ (ψ ≫ (ρ_ (ᘁX : C)).inv) ≫ η_ (ᘁX : C) X ▷ ((ᘁX : C) ⊗ 𝟙_ C)) ≫
      (α_ (ᘁX : C) X ((ᘁX : C) ⊗ 𝟙_ C)).hom ≫ (ᘁX : C) ◁ (α_ X (ᘁX : C) (𝟙_ C)).inv ≫
      (ᘁX : C) ◁ (ε_ (ᘁX : C) X ▷ 𝟙_ C) ≫ (ᘁX : C) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (ᘁX : C)).hom =
      (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ψ ≫
        (η_ (ᘁX : C) X ▷ (ᘁX : C) ≫ (α_ (ᘁX : C) X (ᘁX : C)).hom ≫ (ᘁX : C) ◁ ε_ (ᘁX : C) X) ≫
        (ρ_ (ᘁX : C)).hom := by
    monoidal
  rw [Category.comp_id, tensorHom_def', key, ExactPairing.evaluation_coevaluation]
  monoidal

/-- Naturality in the outer objects, one on each side: for `f : A ⟶ A'` and `g : B ⟶ B'`,
pushing `φ` forward along `f ⊗ X` and `ψ` along `X* ⊗ g` and then composing along `X` is the
same as composing first and pushing the result forward along `f ⊗ g`. -/
theorem compositionMap_natural (X : C) [HasLeftDual X] {A A' B B' : C} (f : A ⟶ A') (g : B ⟶ B')
    (φ : 𝟙_ C ⟶ A ⊗ X) (ψ : 𝟙_ C ⟶ (ᘁX : C) ⊗ B) :
    compositionMap k [A'] [B'] X (φ ≫ f ▷ X) (ψ ≫ (ᘁX : C) ◁ g) =
      compositionMap k [A] [B] X φ ψ ≫ (f ⊗ₘ g) := by
  have pair : ∀ (A B : C) (φ : 𝟙_ C ⟶ A ⊗ X) (ψ : 𝟙_ C ⟶ (ᘁX : C) ⊗ B),
      compositionMap k [A] [B] X φ ψ =
        (λ_ (𝟙_ C)).inv ≫ (φ ⊗ₘ ψ) ≫ (α_ A X ((ᘁX : C) ⊗ B)).hom ≫
          A ◁ ((α_ X (ᘁX : C) B).inv ≫ ε_ (ᘁX : C) X ▷ B ≫ (λ_ B).hom) := by
    intro A B φ ψ
    change (λ_ (𝟙_ C)).inv ≫ ((φ ≫ 𝟙 _) ⊗ₘ (ψ ≫ 𝟙 _)) ≫ (α_ A X ((ᘁX : C) ⊗ B)).hom ≫
        A ◁ (α_ X (ᘁX : C) B).inv ≫ A ◁ (ε_ (ᘁX : C) X ▷ B) ≫ A ◁ (λ_ B).hom ≫ 𝟙 _ = _
    simp only [Category.comp_id, whiskerLeft_comp]
  have key : ((f ▷ X) ⊗ₘ ((ᘁX : C) ◁ g)) ≫ (α_ A' X ((ᘁX : C) ⊗ B')).hom ≫
      A' ◁ ((α_ X (ᘁX : C) B').inv ≫ ε_ (ᘁX : C) X ▷ B' ≫ (λ_ B').hom) =
      ((α_ A X ((ᘁX : C) ⊗ B)).hom ≫
        A ◁ ((α_ X (ᘁX : C) B).inv ≫ ε_ (ᘁX : C) X ▷ B ≫ (λ_ B).hom)) ≫ (f ⊗ₘ g) := by
    have h1 : ε_ (ᘁX : C) X ▷ B ≫ (λ_ B).hom ≫ g =
        (X ⊗ (ᘁX : C)) ◁ g ≫ ε_ (ᘁX : C) X ▷ B' ≫ (λ_ B').hom := by
      rw [← leftUnitor_naturality, ← Category.assoc, ← whisker_exchange, Category.assoc]
    rw [tensorHom_def f g, Category.assoc, whisker_exchange_assoc, ← whiskerLeft_comp,
      Category.assoc, Category.assoc, h1, tensorHom_def (f ▷ X) ((ᘁX : C) ◁ g)]
    monoidal
  refine (pair A' B' (φ ≫ f ▷ X) (ψ ≫ (ᘁX : C) ◁ g)).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ (f ⊗ₘ g)) (pair A B φ ψ).symm)
  rw [← tensorHom_comp_tensorHom, Category.assoc, key]
  simp only [Category.assoc]
  rfl

/-- Property: composing `φ : 𝟙 ⟶ A ⊗ X` with the coevaluation `𝟙 ⟶ X* ⊗ X` along `X` gives `φ`
back. The evaluation contracts the middle factors `X ⊗ X*` of `A ⊗ X ⊗ X* ⊗ X` and is the
identity on `A` and on the last `X`. -/
theorem compositionMap_coevaluation_pair (X : C) [HasLeftDual X] (A : C) (φ : 𝟙_ C ⟶ A ⊗ X) :
    compositionMap k [A] [X] X φ (η_ (ᘁX : C) X) = φ := by
  change (λ_ (𝟙_ C)).inv ≫ ((φ ≫ 𝟙 _) ⊗ₘ (η_ (ᘁX : C) X ≫ 𝟙 _)) ≫
      (α_ A X ((ᘁX : C) ⊗ X)).hom ≫ A ◁ (α_ X (ᘁX : C) X).inv ≫
      A ◁ (ε_ (ᘁX : C) X ▷ X) ≫ A ◁ (λ_ X).hom ≫ 𝟙 _ = φ
  have key : (λ_ (𝟙_ C)).inv ≫ (φ ▷ 𝟙_ C ≫ (A ⊗ X) ◁ η_ (ᘁX : C) X) ≫
      (α_ A X ((ᘁX : C) ⊗ X)).hom ≫ A ◁ (α_ X (ᘁX : C) X).inv ≫
      A ◁ (ε_ (ᘁX : C) X ▷ X) ≫ A ◁ (λ_ X).hom =
      (λ_ (𝟙_ C)).inv ≫ φ ▷ 𝟙_ C ≫ (α_ A X (𝟙_ C)).hom ≫
        A ◁ ((X ◁ η_ (ᘁX : C) X ≫ (α_ X (ᘁX : C) X).inv ≫ ε_ (ᘁX : C) X ▷ X)) ≫
        A ◁ (λ_ X).hom := by
    monoidal
  rw [Category.comp_id, Category.comp_id, Category.comp_id, tensorHom_def, key,
    ExactPairing.coevaluation_evaluation]
  monoidal

/-- Instance of the source's kind (vector spaces over `ℚ`): composing the identity of the unit
with itself along the unit gives the identity of the unit, which is not zero. -/
theorem compositionMap_unit_moduleCat :
    compositionMap ℚ ([] : List (ModuleCat.{0} ℚ)) [] (𝟙_ (ModuleCat.{0} ℚ))
      (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
  rw [compositionMap_unit]
  exact Category.comp_id _

/-- Non-degeneracy: over `ℚ` the composition map along the unit is not the zero map. -/
theorem compositionMap_unit_moduleCat_ne_zero :
    compositionMap ℚ ([] : List (ModuleCat.{0} ℚ)) [] (𝟙_ (ModuleCat.{0} ℚ)) ≠ 0 := by
  intro h
  have h1 := compositionMap_unit_moduleCat
  rw [h] at h1
  have h2 := congrArg
    (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ 𝟙_ (ModuleCat.{0} ℚ) => f.hom (1 : ℚ)) h1
  simp at h2
  have h3 : (0 : ℚ) = 1 := h2
  norm_num at h3

/-! ### A contraction along an object that is not the unit -/

/-- The scalar `⟨x, ξ⟩ : 𝟙 ⟶ 𝟙` obtained by evaluating `x : 𝟙 ⟶ X` against `ξ : 𝟙 ⟶ X*`. -/
def scalarPairing {X : C} [HasLeftDual X] (x : 𝟙_ C ⟶ X) (ξ : 𝟙_ C ⟶ (ᘁX : C)) : 𝟙_ C ⟶ 𝟙_ C :=
  (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ ξ) ≫ ε_ (ᘁX : C) X

/-- Value on decomposable elements, one object on each side: for `a ⊗ x : 𝟙 ⟶ A ⊗ X` and
`ξ ⊗ b : 𝟙 ⟶ X* ⊗ B` the composition contracts the adjacent factors `x` and `ξ` to the scalar
`⟨x, ξ⟩` and leaves `a` and `b` alone: `(a ⊗ x) ∘_X (ξ ⊗ b) = a ⊗ ⟨x, ξ⟩ b`. -/
theorem compositionMap_tensor_tensor {A B X : C} [HasLeftDual X] (a : 𝟙_ C ⟶ A)
    (x : 𝟙_ C ⟶ X) (ξ : 𝟙_ C ⟶ (ᘁX : C)) (b : 𝟙_ C ⟶ B) :
    compositionMap k [A] [B] X ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ x)) ((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b)) =
      (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (scalarPairing x ξ ⊗ₘ b) ≫ (λ_ B).hom)) := by
  change (λ_ (𝟙_ C)).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ x)) ≫ 𝟙 _) ⊗ₘ
        (((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b)) ≫ 𝟙 _)) ≫
      (α_ A X ((ᘁX : C) ⊗ B)).hom ≫ A ◁ (α_ X (ᘁX : C) B).inv ≫
      A ◁ (ε_ (ᘁX : C) X ▷ B) ≫ A ◁ (λ_ B).hom ≫ 𝟙 _ = _
  simp only [scalarPairing, Category.comp_id]
  monoidal

/-- The same with two objects in the first list, where the comparison of the concatenated lists
is an associator: `(a ⊗ a' ⊗ x) ∘_X (ξ ⊗ b) = a ⊗ a' ⊗ ⟨x, ξ⟩ b`. -/
theorem compositionMap_tensor_tensor_pair {A A' B X : C} [HasLeftDual X] (a : 𝟙_ C ⟶ A)
    (a' : 𝟙_ C ⟶ A') (x : 𝟙_ C ⟶ X) (ξ : 𝟙_ C ⟶ (ᘁX : C)) (b : 𝟙_ C ⟶ B) :
    compositionMap k [A, A'] [B] X
        ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (a' ⊗ₘ x))))
        ((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b)) =
      (λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫
        (a' ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (scalarPairing x ξ ⊗ₘ b) ≫ (λ_ B).hom)))) := by
  change (λ_ (𝟙_ C)).inv ≫ ((((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ C)).inv ≫ (a' ⊗ₘ x)))) ≫
          (tensorListAppendIso [A, A'] [X]).hom) ⊗ₘ
        (((λ_ (𝟙_ C)).inv ≫ (ξ ⊗ₘ b)) ≫ 𝟙 _)) ≫
      (α_ (A ⊗ A') X ((ᘁX : C) ⊗ B)).hom ≫
      (A ⊗ A') ◁ (α_ X (ᘁX : C) B).inv ≫ (A ⊗ A') ◁ (ε_ (ᘁX : C) X ▷ B) ≫
      (A ⊗ A') ◁ (λ_ B).hom ≫ (tensorListAppendIso [A, A'] [B]).inv = _
  have hX : (tensorListAppendIso [A, A'] [X]).hom = (α_ A A' X).inv := by
    change (A ◁ 𝟙 (A' ⊗ X)) ≫ (α_ A A' X).inv = _
    rw [whiskerLeft_id, Category.id_comp]
  have hB : (tensorListAppendIso [A, A'] [B]).inv = (α_ A A' B).hom := by
    change (α_ A A' B).hom ≫ A ◁ 𝟙 (A' ⊗ B) = _
    rw [whiskerLeft_id, Category.comp_id]
  rw [hX, hB]
  simp only [scalarPairing, Category.comp_id]
  monoidal

section FiniteDimensional

attribute [local instance] BraidedCategory.hasLeftDualOfHasRightDual

/-- In finite-dimensional rational vector spaces, where `X*` is the dual space and the evaluation
is `x ⊗ ξ ↦ ξ(x)`, the scalar `⟨x, ξ⟩` is `ξ(x)`. -/
theorem scalarPairing_fgModuleCat (X : FGModuleCat.{0} ℚ) (x : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X)
    (ξ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ (ᘁX : FGModuleCat.{0} ℚ)) :
    scalarPairing x ξ = Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
      𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) := by
  apply InducedCategory.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  have h1 : (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv.hom (1 : ℚ) = (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) :=
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply (M := 𝟙_ (ModuleCat.{0} ℚ)) (1 : ℚ)
  have h2 : (x.hom ⊗ₘ ξ.hom).hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      x.hom.hom (1 : ℚ) ⊗ₜ[ℚ] ξ.hom.hom (1 : ℚ) := rfl
  have h3 : (β_ X.obj (FGModuleCat.FGModuleCatDual ℚ X).obj).hom.hom
      (x.hom.hom (1 : ℚ) ⊗ₜ[ℚ] ξ.hom.hom (1 : ℚ)) =
      ξ.hom.hom (1 : ℚ) ⊗ₜ[ℚ] x.hom.hom (1 : ℚ) := rfl
  have h4 : (FGModuleCat.FGModuleCatEvaluation ℚ X).hom.hom
      (ξ.hom.hom (1 : ℚ) ⊗ₜ[ℚ] x.hom.hom (1 : ℚ)) =
      Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) :=
    FGModuleCat.FGModuleCatEvaluation_apply ℚ X _ _
  have h5 : InducedCategory.Hom.hom
      (Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
        𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) =
      Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
        InducedCategory.Hom.hom (𝟙 (𝟙_ (FGModuleCat.{0} ℚ))) := rfl
  change (FGModuleCat.FGModuleCatEvaluation ℚ X).hom.hom
    ((β_ X.obj (FGModuleCat.FGModuleCatDual ℚ X).obj).hom.hom
      ((x.hom ⊗ₘ ξ.hom).hom ((λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv.hom (1 : ℚ)))) = _
  refine ((congrArg _ ((congrArg _ ((congrArg _ h1).trans h2)).trans h3)).trans h4).trans ?_
  rw [h5, ModuleCat.hom_smul, LinearMap.smul_apply]
  exact (mul_one (Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)))).symm

/-- Instance of the source's kind, along any object: for finite-dimensional rational vector
spaces `A`, `B`, `X`, vectors `a`, `x`, `b` and a functional `ξ` on `X`, each given as a map out
of `ℚ`, the composite of `a ⊗ x ∈ ⟨A, X⟩` and `ξ ⊗ b ∈ ⟨X*, B⟩` along `X` is
`ξ(x) • (a ⊗ b) ∈ ⟨A, B⟩`. -/
theorem compositionMap_fgModuleCat {A B X : FGModuleCat.{0} ℚ}
    (a : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A) (x : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X)
    (ξ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ (ᘁX : FGModuleCat.{0} ℚ)) (b : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ B) :
    compositionMap ℚ [A] [B] X ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ x))
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (ξ ⊗ₘ b)) =
      Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ b)) := by
  rw [compositionMap_tensor_tensor, scalarPairing_fgModuleCat]
  have h : (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ b) ≫ (λ_ B).hom = b := by
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [tensorHom_def (_ • 𝟙 _) b, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, ← tensorHom_def, h, tensorHom_def a,
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, ← tensorHom_def]

/-- The vector `v` of a finite-dimensional rational vector space as a map out of `ℚ`. -/
def vec (V : FGModuleCat.{0} ℚ) (v : V) : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ V :=
  InducedCategory.homMk (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ V v))

theorem vec_apply (V : FGModuleCat.{0} ℚ) (v : V) : (vec V v).hom.hom (1 : ℚ) = v :=
  one_smul ℚ v

/-- A number, along an object that is not the unit: in the plane `X = ℚ²` take the vector
`x = (1, 2)` and the functional `ξ = 3 e₁* + 4 e₂*`, so that `ξ(x) = 11`. Then
`(a ⊗ x) ∘_X (ξ ⊗ b) = 11 • (a ⊗ b)`. -/
theorem compositionMap_fgModuleCat_plane {A B : FGModuleCat.{0} ℚ}
    (a : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A) (b : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ B) :
    compositionMap ℚ [A] [B] (FGModuleCat.of ℚ (Fin 2 → ℚ))
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
          (a ⊗ₘ vec (FGModuleCat.of ℚ (Fin 2 → ℚ)) ![1, 2]))
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
          (vec (ᘁ(FGModuleCat.of ℚ (Fin 2 → ℚ)) : FGModuleCat.{0} ℚ)
            ((3 : ℚ) • LinearMap.proj 0 + (4 : ℚ) • LinearMap.proj 1) ⊗ₘ b)) =
      (11 : ℚ) • ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ b)) := by
  rw [compositionMap_fgModuleCat, vec_apply, vec_apply]
  congr 1
  show (3 : ℚ) * 1 + 4 * 2 = 11
  norm_num

/-- The same with two objects in the first list:
`(a ⊗ a' ⊗ x) ∘_X (ξ ⊗ b) = ξ(x) • (a ⊗ a' ⊗ b)`. -/
theorem compositionMap_fgModuleCat_pair {A A' B X : FGModuleCat.{0} ℚ}
    (a : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A) (a' : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A')
    (x : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ X)
    (ξ : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ (ᘁX : FGModuleCat.{0} ℚ)) (b : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ B) :
    compositionMap ℚ [A, A'] [B] X
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
          (a' ⊗ₘ x))))
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (ξ ⊗ₘ b)) =
      Module.Dual.eval ℚ X (x.hom.hom (1 : ℚ)) (ξ.hom.hom (1 : ℚ)) •
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
          (a ⊗ₘ ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a' ⊗ₘ b)))) := by
  rw [compositionMap_tensor_tensor_pair, scalarPairing_fgModuleCat]
  have h : (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (𝟙 (𝟙_ (FGModuleCat.{0} ℚ)) ⊗ₘ b) ≫ (λ_ B).hom = b := by
    rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [tensorHom_def (_ • 𝟙 _) b, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.smul_comp, Linear.comp_smul, ← tensorHom_def, h, tensorHom_def a',
    MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul, ← tensorHom_def,
    tensorHom_def a, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, Linear.comp_smul,
    ← tensorHom_def]

/-- The same number with two objects in the first list: in the plane, with `x = (1, 2)` and
`ξ = 3 e₁* + 4 e₂*`, `(a ⊗ a' ⊗ x) ∘_X (ξ ⊗ b) = 11 • (a ⊗ a' ⊗ b)`. -/
theorem compositionMap_fgModuleCat_plane_pair {A A' B : FGModuleCat.{0} ℚ}
    (a : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A) (a' : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ A')
    (b : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ B) :
    compositionMap ℚ [A, A'] [B] (FGModuleCat.of ℚ (Fin 2 → ℚ))
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a ⊗ₘ ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
          (a' ⊗ₘ vec (FGModuleCat.of ℚ (Fin 2 → ℚ)) ![1, 2]))))
        ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
          (vec (ᘁ(FGModuleCat.of ℚ (Fin 2 → ℚ)) : FGModuleCat.{0} ℚ)
            ((3 : ℚ) • LinearMap.proj 0 + (4 : ℚ) • LinearMap.proj 1) ⊗ₘ b)) =
      (11 : ℚ) • ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫
        (a ⊗ₘ ((λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv ≫ (a' ⊗ₘ b)))) := by
  rw [compositionMap_fgModuleCat_pair, vec_apply, vec_apply]
  congr 1
  show (3 : ℚ) * 1 + 4 * 2 = 11
  norm_num

end FiniteDimensional

end CategoryTheory.MonoidalCategory.CompositionMapSanity

/-! ### Multiplicity spaces and the multiplicity functor -/

namespace CategoryTheory.MonoidalCategory.MultiplicityFunctorSanity

open CategoryTheory MonoidalCategory Opposite

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Value: the multiplicity space of no objects is the set of endomorphisms of the unit, that of
one object `X` is `Hom(𝟙, X)`, and that of three objects is `Hom(𝟙, X ⊗ (Y ⊗ Z))`. -/
theorem multiplicitySpace_values (X Y Z : C) :
    MultiplicitySpace ([] : List C) = (𝟙_ C ⟶ 𝟙_ C) ∧ MultiplicitySpace [X] = (𝟙_ C ⟶ X) ∧
      MultiplicitySpace [X, Y, Z] = (𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :=
  ⟨rfl, rfl, rfl⟩

/-- Non-instance: in the discrete monoidal category on a monoid, whose objects are the elements
and whose only maps are identities, a list of objects has a multiplicity vector exactly when its
product is `1`. So `⟨a, b⟩` is empty unless `a b = 1`. -/
theorem nonempty_multiplicitySpace_discrete {M : Type u} [Monoid M] (l : List (Discrete M)) :
    Nonempty (MultiplicitySpace l) ↔ (l.map Discrete.as).prod = 1 := by
  rw [show MultiplicitySpace l = (𝟙_ (Discrete M) ⟶ tensorList l) from rfl,
    FusionMultiplicitySanity.tensorList_discrete]
  constructor
  · rintro ⟨f⟩
    exact (Discrete.eq_of_hom f).symm
  · intro h
    exact ⟨Discrete.eqToHom h.symm⟩

/-- Value, the direction of the maps: in the category of types with the cartesian product the
multiplicity space of one object is the set of its points, the maps from the one-point set. So
`⟨Bool⟩` has two elements, whereas there is only one map from `Bool` to the unit object. -/
theorem card_multiplicitySpace_bool : Nat.card (MultiplicitySpace ([Bool] : List Type)) = 2 :=
  (Nat.card_congr ((TypeCat.homEquiv (X := PUnit.{1}) (Y := Bool)).trans
    (Equiv.punitArrowEquiv Bool))).trans (by rw [Nat.card_eq_fintype_card, Fintype.card_bool])

/-- Value, the order of the objects: for the self-maps `pred` and `succ` of `ℕ`, objects of the
discrete monoidal category of the monoid of self-maps, the pair `⟨pred, succ⟩` has a multiplicity
vector, since `pred ∘ succ` is the identity, and the pair `⟨succ, pred⟩` has none. -/
theorem nonempty_multiplicitySpace_pred_succ (a b : Function.End ℕ) (ha : ∀ n, a n = n - 1)
    (hb : ∀ n, b n = n + 1) :
    Nonempty (MultiplicitySpace [Discrete.mk a, Discrete.mk b]) ∧
      IsEmpty (MultiplicitySpace [Discrete.mk b, Discrete.mk a]) := by
  have hab : a * b = 1 := by
    funext n
    show a (b n) = n
    rw [hb, ha, Nat.add_sub_cancel]
  refine ⟨(nonempty_multiplicitySpace_discrete _).2 (by simpa using hab), ⟨fun f => ?_⟩⟩
  have h := (nonempty_multiplicitySpace_discrete [Discrete.mk b, Discrete.mk a]).1 ⟨f⟩
  have hba : b * a = 1 := by simpa using h
  have h0 : b (a 0) = (1 : Function.End ℕ) 0 := congrFun hba 0
  rw [ha, hb] at h0
  exact absurd h0 (by decide)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- Value: on an `n`-tuple of objects the multiplicity functor is the space of maps from the unit
to their product. -/
theorem multiplicityFunctor_obj (n : ℕ) (V : Fin n → C) :
    ((multiplicityFunctor C k n).obj V : Type v) = (𝟙_ C ⟶ (tensorTupleFunctor C n).obj V) :=
  rfl

/-- The two notions agree: on the tuple of a list the multiplicity functor is the multiplicity
space of the list. -/
theorem multiplicityFunctor_obj_get (l : List C) :
    ((multiplicityFunctor C k l.length).obj l.get : Type v) = MultiplicitySpace l :=
  rfl

/-- Value: on an `n`-tuple of maps the multiplicity functor is composition with their product. -/
theorem multiplicityFunctor_map_apply (n : ℕ) {V W : Fin n → C} (f : V ⟶ W)
    (φ : 𝟙_ C ⟶ (tensorTupleFunctor C n).obj V) :
    ((multiplicityFunctor C k n).map f).hom φ = φ ≫ (tensorTupleFunctor C n).map f :=
  rfl

/-- Value: a pair of maps `f₀`, `f₁` acts on `⟨V₀, V₁⟩` by `φ ↦ (f₀ ⊗ f₁) ∘ φ`. -/
theorem multiplicityFunctor_map_two {V W : Fin 2 → C} (f : V ⟶ W) (φ : 𝟙_ C ⟶ V 0 ⊗ V 1) :
    ((multiplicityFunctor C k 2).map f).hom φ = φ ≫ (f 0 ⊗ₘ f 1) :=
  rfl

/-- Value: a triple of maps acts on `⟨V₀, V₁, V₂⟩` by `φ ↦ (f₀ ⊗ (f₁ ⊗ f₂)) ∘ φ`. -/
theorem multiplicityFunctor_map_three {V W : Fin 3 → C} (f : V ⟶ W)
    (φ : 𝟙_ C ⟶ V 0 ⊗ (V 1 ⊗ V 2)) :
    ((multiplicityFunctor C k 3).map f).hom φ = φ ≫ (f 0 ⊗ₘ (f 1 ⊗ₘ f 2)) :=
  rfl

/-- Instance of the source's kind (vector spaces over a field): the multiplicity space of a list
of vector spaces has dimension the product of their dimensions. In particular it is zero as soon
as one of them is zero. -/
theorem finrank_multiplicityFunctor_obj {k : Type u} [Field k] (l : List (ModuleCat.{u} k)) :
    Module.finrank k ((multiplicityFunctor (ModuleCat.{u} k) k l.length).obj l.get) =
      (l.map fun M : ModuleCat.{u} k => Module.finrank k M).prod := by
  rw [← FusionMultiplicitySanity.finrank_tensorList]
  exact ((ModuleCat.homLinearEquiv (S := k)).trans
    (LinearMap.ringLmapEquivSelf k k (tensorList l : ModuleCat.{u} k))).finrank_eq

/-- Value: over the rational numbers `⟨ℚ², ℚ³⟩` has dimension `6`. -/
theorem finrank_multiplicityFunctor_obj_pair :
    Module.finrank ℚ ((multiplicityFunctor (ModuleCat.{0} ℚ) ℚ 2).obj
      ![ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ)]) = 6 := by
  have h := finrank_multiplicityFunctor_obj
    [ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ)]
  have e : [ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ)].get =
      ![ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ (Fin 3 → ℚ)] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h
  simpa using h

/-- Non-instance: over the rational numbers `⟨ℚ², 0⟩` is zero. -/
theorem finrank_multiplicityFunctor_obj_zero :
    Module.finrank ℚ ((multiplicityFunctor (ModuleCat.{0} ℚ) ℚ 2).obj
      ![ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ PUnit]) = 0 := by
  have h := finrank_multiplicityFunctor_obj
    [ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ PUnit]
  have e : [ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ PUnit].get =
      ![ModuleCat.of ℚ (Fin 2 → ℚ), ModuleCat.of ℚ PUnit] := by
    funext i
    fin_cases i <;> rfl
  rw [e] at h
  refine h.trans ?_
  rw [List.map_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_cons,
    List.prod_nil, mul_one]
  exact mul_eq_zero_of_right _ Module.finrank_zero_of_subsingleton

section Order

open scoped TensorProduct

/-- Value, the order of the maps: over the rational numbers let `π₀, π₁ : ℚ² → ℚ` be the two
coordinates and `e₀ ⊗ e₁` the vector of `⟨ℚ², ℚ²⟩` made of the two basis vectors. The pair
`(π₀, π₁)` sends it to `π₀ e₀ ⊗ π₁ e₁ = 1 ⊗ 1`, and the pair `(π₁, π₀)` sends it to
`π₁ e₀ ⊗ π₀ e₁ = 0`: the `i`-th map acts on the `i`-th factor. -/
theorem multiplicityFunctor_map_proj_moduleCat :
    ((((multiplicityFunctor (ModuleCat.{0} ℚ) ℚ 2).map
        (X := fun _ => ModuleCat.of ℚ (Fin 2 → ℚ)) (Y := fun _ => ModuleCat.of ℚ ℚ)
        (fun i => ModuleCat.ofHom (LinearMap.proj i))).hom
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
          ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)))) :
      𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ ⊗ ModuleCat.of ℚ ℚ)).hom (1 : ℚ) =
        (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) ∧
    ((((multiplicityFunctor (ModuleCat.{0} ℚ) ℚ 2).map
        (X := fun _ => ModuleCat.of ℚ (Fin 2 → ℚ)) (Y := fun _ => ModuleCat.of ℚ ℚ)
        (fun i => ModuleCat.ofHom (LinearMap.proj i.rev))).hom
        (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
          ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ)))) :
      𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ ⊗ ModuleCat.of ℚ ℚ)).hom (1 : ℚ) = 0 := by
  have h1 : (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
      ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))) :
        𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ)).hom
          (1 : ℚ) = (Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ) := by
    change (LinearMap.toSpanSingleton ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) _) 1 = _
    rw [LinearMap.toSpanSingleton_apply, one_smul]
  constructor
  · change ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))) :
          𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ)) ≫
        ((ModuleCat.ofHom (LinearMap.proj 0) : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ ℚ) ⊗ₘ
          (ModuleCat.ofHom (LinearMap.proj 1) :
            ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ ℚ))).hom (1 : ℚ) = _
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, h1]
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    simp
  · change ((ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ))
        ((Pi.single 0 1 : Fin 2 → ℚ) ⊗ₜ[ℚ] (Pi.single 1 1 : Fin 2 → ℚ))) :
          𝟙_ (ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) ⊗ ModuleCat.of ℚ (Fin 2 → ℚ)) ≫
        ((ModuleCat.ofHom (LinearMap.proj 1) : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ ℚ) ⊗ₘ
          (ModuleCat.ofHom (LinearMap.proj 0) :
            ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ ℚ))).hom (1 : ℚ) = _
    rw [ModuleCat.hom_comp, LinearMap.comp_apply, h1]
    erw [ModuleCat.MonoidalCategory.tensorHom_tmul]
    simp
    rfl

end Order

variable [MonoidalPreadditive C]

/-- The product of an `n`-tuple of maps is additive in each of the maps separately. -/
theorem tensorTupleFunctor_map_add : ∀ (n : ℕ) {V W : Fin (n + 1) → C} (i : Fin (n + 1))
    (f g h : V ⟶ W), (∀ j, j ≠ i → g j = f j) → (∀ j, j ≠ i → h j = f j) → f i = g i + h i →
    (tensorTupleFunctor C (n + 1)).map f =
      (tensorTupleFunctor C (n + 1)).map g + (tensorTupleFunctor C (n + 1)).map h
  | 0, _, _, i, f, g, h, _, _, hi => by
    obtain rfl : i = 0 := Fin.eq_zero i
    exact hi
  | n + 1, _, _, i, f, g, h, hg, hh, hi => by
    change (f 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map fun j : Fin (n + 1) => f j.succ) =
      (g 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map fun j : Fin (n + 1) => g j.succ) +
        (h 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map fun j : Fin (n + 1) => h j.succ)
    induction i using Fin.cases with
    | zero =>
      have hg' : (fun j : Fin (n + 1) => g j.succ) = fun j : Fin (n + 1) => f j.succ :=
        funext fun j => hg _ (Fin.succ_ne_zero j)
      have hh' : (fun j : Fin (n + 1) => h j.succ) = fun j : Fin (n + 1) => f j.succ :=
        funext fun j => hh _ (Fin.succ_ne_zero j)
      rw [hg', hh', hi, MonoidalPreadditive.add_tensor]
    | succ i =>
      rw [hg 0 (Fin.succ_ne_zero i).symm, hh 0 (Fin.succ_ne_zero i).symm,
        tensorTupleFunctor_map_add n i (fun j => f j.succ) (fun j => g j.succ)
          (fun j => h j.succ) (fun j hj => hg _ fun e => hj (Fin.succ_injective _ e))
          (fun j hj => hh _ fun e => hj (Fin.succ_injective _ e)) hi,
        MonoidalPreadditive.tensor_add]

/-- Property: the action of the multiplicity functor on an `n`-tuple of maps is additive in each
of the `n` maps separately. -/
theorem multiplicityFunctor_map_add (n : ℕ) {V W : Fin n → C} (i : Fin n) (f g h : V ⟶ W)
    (hg : ∀ j, j ≠ i → g j = f j) (hh : ∀ j, j ≠ i → h j = f j) (hi : f i = g i + h i) :
    (multiplicityFunctor C k n).map f =
      (multiplicityFunctor C k n).map g + (multiplicityFunctor C k n).map h := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    ext φ
    change φ ≫ (tensorTupleFunctor C (n + 1)).map f =
      φ ≫ (tensorTupleFunctor C (n + 1)).map g + φ ≫ (tensorTupleFunctor C (n + 1)).map h
    rw [tensorTupleFunctor_map_add n i f g h hg hh hi]
    exact Preadditive.comp_add _ _ _ φ _ _

variable [MonoidalLinear k C]

/-- The product of an `n`-tuple of maps is homogeneous in each of the maps separately. -/
theorem tensorTupleFunctor_map_smul : ∀ (n : ℕ) {V W : Fin (n + 1) → C} (i : Fin (n + 1))
    (c : k) (f g : V ⟶ W), (∀ j, j ≠ i → g j = f j) → f i = c • g i →
    (tensorTupleFunctor C (n + 1)).map f = c • (tensorTupleFunctor C (n + 1)).map g
  | 0, _, _, i, c, f, g, _, hi => by
    obtain rfl : i = 0 := Fin.eq_zero i
    exact hi
  | n + 1, _, _, i, c, f, g, hg, hi => by
    change (f 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map fun j : Fin (n + 1) => f j.succ) =
      c • (g 0 ⊗ₘ (tensorTupleFunctor C (n + 1)).map fun j : Fin (n + 1) => g j.succ)
    induction i using Fin.cases with
    | zero =>
      have hg' : (fun j : Fin (n + 1) => g j.succ) = fun j : Fin (n + 1) => f j.succ :=
        funext fun j => hg _ (Fin.succ_ne_zero j)
      rw [hg', hi, tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp]
    | succ i =>
      rw [hg 0 (Fin.succ_ne_zero i).symm,
        tensorTupleFunctor_map_smul n i c (fun j => f j.succ) (fun j => g j.succ)
          (fun j hj => hg _ fun e => hj (Fin.succ_injective _ e)) hi,
        tensorHom_def, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

/-- Property: the action of the multiplicity functor on an `n`-tuple of maps is homogeneous in
each of the `n` maps separately. -/
theorem multiplicityFunctor_map_smul (n : ℕ) {V W : Fin n → C} (i : Fin n) (c : k)
    (f g : V ⟶ W) (hg : ∀ j, j ≠ i → g j = f j) (hi : f i = c • g i) :
    (multiplicityFunctor C k n).map f = c • (multiplicityFunctor C k n).map g := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    ext φ
    change φ ≫ (tensorTupleFunctor C (n + 1)).map f =
      c • (φ ≫ (tensorTupleFunctor C (n + 1)).map g)
    rw [tensorTupleFunctor_map_smul k n i c f g hg hi]
    exact Linear.comp_smul _ _ _ φ c _

end CategoryTheory.MonoidalCategory.MultiplicityFunctorSanity

/-! ### The comparison for concatenated lists: the empty list -/

namespace CategoryTheory.MonoidalCategory.CompositionMapSanity

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Value: joining on the empty list in front inserts the unit by the left unitor. -/
theorem tensorListAppendIso_nil (l : List C) :
    (tensorListAppendIso [] l).hom = (λ_ (tensorList l)).inv := by
  simp [tensorListAppendIso]

/-- Value: joining the empty list after a single object inserts the unit by the right unitor. -/
theorem tensorListAppendIso_singleton_nil (a : C) :
    (tensorListAppendIso [a] []).hom = (ρ_ a).inv := by
  simp [tensorListAppendIso]

/-- Auxiliary: an equality of two lists with the same head acts on a longer product through
its second factor. -/
theorem whiskerLeft_eqToHom_cons (a b : C) {m m' : List C} (h : m = m') :
    eqToHom (congrArg (fun x => tensorList (a :: b :: x)) h) =
      a ◁ eqToHom (congrArg (fun x => tensorList (b :: x)) h) := by
  subst h
  exact (whiskerLeft_id _ _).symm

/-- Auxiliary: the inductive step of the associativity coherence. -/
theorem tensorListAppendIso_assoc_step (a : C) {X Y P Q R S W : C} (e : X ⟶ Y) (u : Y ⟶ P ⊗ S)
    (v : S ⟶ Q ⊗ R) (p : X ⟶ W ⊗ R) (q : W ⟶ P ⊗ Q)
    (h : e ≫ u ≫ P ◁ v = p ≫ q ▷ R ≫ (α_ P Q R).hom) :
    a ◁ e ≫ (a ◁ u ≫ (α_ a P S).inv) ≫ (a ⊗ P) ◁ v =
      (a ◁ p ≫ (α_ a W R).inv) ≫ (a ◁ q ≫ (α_ a P Q).inv) ▷ R ≫ (α_ (a ⊗ P) Q R).hom :=
  calc a ◁ e ≫ (a ◁ u ≫ (α_ a P S).inv) ≫ (a ⊗ P) ◁ v
      = a ◁ (e ≫ u ≫ P ◁ v) ≫ (α_ a P (Q ⊗ R)).inv := by simp
    _ = (a ◁ p ≫ (α_ a W R).inv) ≫ (a ◁ q ≫ (α_ a P Q).inv) ▷ R ≫
        (α_ (a ⊗ P) Q R).hom := by
      rw [h]
      monoidal

/-- Coherence: the two ways of splitting the product of three concatenated lists into three
factors differ by the associator. -/
theorem tensorListAppendIso_assoc : ∀ l₁ l₂ l₃ : List C,
    eqToHom (congrArg tensorList (List.append_assoc l₁ l₂ l₃)) ≫
        (tensorListAppendIso l₁ (l₂ ++ l₃)).hom ≫
          tensorList l₁ ◁ (tensorListAppendIso l₂ l₃).hom =
      (tensorListAppendIso (l₁ ++ l₂) l₃).hom ≫
        (tensorListAppendIso l₁ l₂).hom ▷ tensorList l₃ ≫ (α_ _ _ _).hom
  | [], l₂, l₃ => by
    simp [tensorListAppendIso]
  | [a], [], [] => by
    rw [show eqToHom (congrArg tensorList (List.append_assoc [a] [] [])) = 𝟙 _ from rfl]
    simp [tensorListAppendIso]
    monoidal
  | [a], [], c :: l₃ => by
    rw [show eqToHom (congrArg tensorList (List.append_assoc [a] [] (c :: l₃))) = 𝟙 _ from rfl]
    simp [tensorListAppendIso]
  | [a], b :: l₂, l₃ => by
    rw [show eqToHom (congrArg tensorList (List.append_assoc [a] (b :: l₂) l₃)) = 𝟙 _ from rfl]
    simp [tensorListAppendIso]
  | a :: b :: l, l₂, l₃ => by
    rw [show eqToHom (congrArg tensorList (List.append_assoc (a :: b :: l) l₂ l₃)) =
      a ◁ eqToHom (congrArg tensorList (List.append_assoc (b :: l) l₂ l₃)) from
      whiskerLeft_eqToHom_cons a b (List.append_assoc l l₂ l₃)]
    exact tensorListAppendIso_assoc_step a _ _ _ _ _ (tensorListAppendIso_assoc (b :: l) l₂ l₃)

/-- Auxiliary: the inductive step of the unit coherence. -/
theorem tensorListAppendIso_nil_step (a : C) {X Y : C} (e : X ⟶ Y) (g : X ⟶ Y ⊗ 𝟙_ C)
    (h : g = e ≫ (ρ_ Y).inv) :
    a ◁ g ≫ (α_ a Y (𝟙_ C)).inv = a ◁ e ≫ (ρ_ (a ⊗ Y)).inv := by
  subst h
  monoidal

/-- Coherence: joining the empty list at the end inserts the unit by the right unitor. -/
theorem tensorListAppendIso_append_nil : ∀ l : List C,
    (tensorListAppendIso l []).hom =
      eqToHom (congrArg tensorList (List.append_nil l)) ≫ (ρ_ (tensorList l)).inv
  | [] => by
    rw [show eqToHom (congrArg tensorList (List.append_nil ([] : List C))) = 𝟙 _ from rfl]
    simp [tensorListAppendIso, unitors_inv_equal]
  | [a] => by
    rw [show eqToHom (congrArg tensorList (List.append_nil [a])) = 𝟙 _ from rfl]
    simp [tensorListAppendIso]
  | a :: b :: l => by
    rw [show eqToHom (congrArg tensorList (List.append_nil (a :: b :: l))) =
      a ◁ eqToHom (congrArg tensorList (List.append_nil (b :: l))) from
      whiskerLeft_eqToHom_cons a b (List.append_nil l)]
    exact tensorListAppendIso_nil_step a _ _ (tensorListAppendIso_append_nil (b :: l))

/-- Naturality in the first object: a morphism out of the head passes through the comparison
onto the first factor. -/
theorem tensorListAppendIso_naturality_head {a a' : C} (f : a ⟶ a') (b : C) (l l' : List C) :
    f ▷ tensorList (b :: (l ++ l')) ≫ (tensorListAppendIso (a' :: b :: l) l').hom =
      (tensorListAppendIso (a :: b :: l) l').hom ≫ (f ▷ tensorList (b :: l)) ▷ tensorList l' := by
  simp only [tensorListAppendIso]
  erw [← whisker_exchange_assoc]
  simp

/-- Auxiliary: the tensor product of a list of morphisms. -/
def tensorArrows : (l : List (Arrow C)) →
    (tensorList (l.map (·.left)) ⟶ tensorList (l.map (·.right)))
  | [] => 𝟙 _
  | [f] => f.hom
  | f :: g :: l => f.hom ⊗ₘ tensorArrows (g :: l)

/-- Auxiliary: the tensor product of the morphisms of two lists, one after the other, between the
products of the concatenated lists. -/
def tensorArrowsAppend : (l l' : List (Arrow C)) →
    (tensorList (l.map (·.left) ++ l'.map (·.left)) ⟶
      tensorList (l.map (·.right) ++ l'.map (·.right)))
  | [], l' => tensorArrows l'
  | [f], [] => f.hom
  | [f], g :: l' => f.hom ⊗ₘ tensorArrows (g :: l')
  | f :: g :: l, l' => f.hom ⊗ₘ tensorArrowsAppend (g :: l) l'

/-- Auxiliary: the inductive step of naturality. -/
theorem tensorListAppendIso_naturality_step {a a' X X' P P' S S' : C} (f : a ⟶ a') (m : X ⟶ X')
    (e : X ⟶ P ⊗ S) (e' : X' ⟶ P' ⊗ S') (u : P ⟶ P') (w : S ⟶ S')
    (h : m ≫ e' = e ≫ (u ⊗ₘ w)) :
    (f ⊗ₘ m) ≫ a' ◁ e' ≫ (α_ a' P' S').inv =
      (a ◁ e ≫ (α_ a P S).inv) ≫ ((f ⊗ₘ u) ⊗ₘ w) := by
  rw [Category.assoc, ← associator_inv_naturality, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h]
  simp

/-- Naturality in every object of both lists: the comparison carries the product of all the
morphisms to the product of the two partial products. -/
theorem tensorListAppendIso_naturality : ∀ l l' : List (Arrow C),
    tensorArrowsAppend l l' ≫
        (tensorListAppendIso (l.map (·.right)) (l'.map (·.right))).hom =
      (tensorListAppendIso (l.map (·.left)) (l'.map (·.left))).hom ≫
        (tensorArrows l ⊗ₘ tensorArrows l')
  | [], l' => (leftUnitor_inv_naturality (tensorArrows l')).trans
    (congrArg ((λ_ (tensorList (l'.map (·.left)))).inv ≫ ·) (id_tensorHom _ _).symm)
  | [f], [] => (rightUnitor_inv_naturality f.hom).trans
    (congrArg ((ρ_ f.left).inv ≫ ·) (tensorHom_id _ _).symm)
  | [f], g :: l' => (Category.comp_id _).trans (Category.id_comp _).symm
  | f :: g :: l, l' =>
    tensorListAppendIso_naturality_step f.hom _ _ _ _ _
      (tensorListAppendIso_naturality (g :: l) l')

end CategoryTheory.MonoidalCategory.CompositionMapSanity
