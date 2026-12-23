/-
Braided categories of orthogonal and symplectic type are determined by the eigenvalues of the
braiding of the vector object.
-/
import Canon.KazhdanWenzl.AssociatedFusionCategory
import Canon.KazhdanWenzl.AssociatedFusionCategory.QuantumGroup
import Canon.KazhdanWenzl.BoxRule
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.KazhdanWenzl.HookObject
import Canon.KazhdanWenzl.SelfDualityScalar
import Canon.RepresentationTheory.PolynomialRep.Monoidal
import Canon.TensorCat.BraidedEquivalence
import Canon.TensorCat.RSymbol
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Determination of orthogonal and symplectic braided categories by the braiding eigenvalues

The uniqueness half of the classification of Tuba and Wenzl, with the braided equivalence.
-/

open CategoryTheory MonoidalCategory Limits TensorCat

universe v u

namespace TubaWenzl

/-- **The braiding eigenvalues determine an orthogonal or symplectic braided category** (Tuba
and Wenzl). Let two braided categorifications over `ℂ` of one ring with distinguished basis be
given: semisimple rigid braided categories with simple unit whose Grothendieck semirings are
identified, simple classes with simple classes. The ring is that of the orthogonal group of
`N × N` matrices with `3 ≤ N`, that of the symplectic group of `2m × 2m` matrices with
`2 ≤ m`, that of an associated fusion category with vector representation `V`: the part that
`V` generates of the semisimple quotient at a root of unity for a quantum group of type `B`, `C` or
`D`, or the analogue for the full orthogonal group, which is built from the BMW algebras; or that of
the formal group `O(∞)`, where every Young diagram labels one simple class and the product with the
class of one box, which stands for the vector representation, adds or removes a box in every way.

The simple objects `X`, `X'` match the vector representation. Suppose that `X ⊗ X` and
`X' ⊗ X'` are the unit plus two non-isomorphic simple objects `Y`, `Z` and `Y'`, `Z'` that match
each other, and that the two braidings act on the three summands by the same scalars `a`, `b`,
`c`; for a fusion ring suppose also that the third tensor power of `V` has a simple summand
labelled `[2, 1]`, which is automatic for the groups. Then `X` has a scalar `d(X)`, the
composite `ι ≫ π` for every `ι`, `π` satisfying the zigzag identity, and, provided that
`d(X) = d(X')` in case `b ^ 2 = c ^ 2`, some braided tensor equivalence takes `X` to `X'`.
With the spinors of the whole semisimple quotient this is false, for example for `so(7)` at level
three (`TubaWenzl.not_braiding_eigenvalues_determine_spinors`).

The representations of the two groups are the algebraic ones
(`FDRep.isPolynomial_iff_forall_mem_regularFunctions`). An object labelled `[2, 1]` occurs in the
third tensor power of `V` (`TubaWenzl.IsHookObject.nontrivial_hom_cube`). It is the object of this
diagram where diagrams are the labels (`TubaWenzl.isHookObject_iff_nonempty_iso`), and that of
highest weight `2ε₁ + ε₂` for a quantum group of rank at least two
(`TubaWenzl.isHookObject_iff_hasHighestWeight`). Both kinds of groups have it
(`TubaWenzl.exists_isHookObject_orthogonal`, `TubaWenzl.exists_isHookObject_symplectic`). One zigzag
identity for `ι` and `π` determines `d(X)`
(`TubaWenzl.HasThreeSummandSquare.exists_loop_of_zigzag`), which is `-2m` for `Sp(2m)`
(`TubaWenzl.isSelfDualityScalar_symplectic`).

Convention: types B, C, D are the listed SO and Sp quotients, less spinors, as V must generate; [2, 1] labels the simple W ≠ V in Y ⊗ V and Z ⊗ V, V ⊗ V = 1 + Y + Z; Rep: polynomial; O(∞), orthogonal by 6.3: one-box rule on all diagrams; all are rigid, ⊗ bilinear; one zigzag gives both (d(X) = -2m for Sp(2m)).

First proved or stated (we believe): Tuba, Wenzl (2003), On braided tensor categories of type BCD; Copeland (2020), Classification of ribbon categories with the fusion rules of SO(N).
See more: tuba-wenzl-braided p.29

Catalogue: qt-thm-w-tubawenzl-braiding-eigenvalues-determine-orthogo -/
theorem braiding_eigenvalues_determine :
    let acts : ∀ {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
        [BraidedCategory C], C → C → ℂ → Prop :=
      fun {C} _ _ _ _ _ X W a => rSymbol ℂ X X W = a • LinearMap.id
    let splits : ∀ {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C],
        C → C → C → Prop :=
      fun {C} _ _ _ X Y Z => Simple Y ∧ Simple Z ∧ IsEmpty (Y ≅ Z) ∧ IsEmpty (Y ≅ 𝟙_ C) ∧
        IsEmpty (Z ≅ 𝟙_ C) ∧ Nonempty (X ⊗ X ≅ 𝟙_ C ⊞ (Y ⊞ Z))
    let determined : ∀ {A : Type 1} [Ring A] {B : Set A}
        (𝒞 𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B), 𝒞.C → 𝒞'.C → Prop :=
      fun 𝒞 𝒞' X X' => ∀ (Y Z : 𝒞.C) (Y' Z' : 𝒞'.C) (a b c : ℂ),
        splits X Y Z → splits X' Y' Z' →
        𝒞.iso.1.symm (GrothendieckRing.mk Y) = 𝒞'.iso.1.symm (GrothendieckRing.mk Y') →
        𝒞.iso.1.symm (GrothendieckRing.mk Z) = 𝒞'.iso.1.symm (GrothendieckRing.mk Z') →
        acts X (𝟙_ 𝒞.C) a → acts X Y b → acts X Z c →
        acts X' (𝟙_ 𝒞'.C) a → acts X' Y' b → acts X' Z' c →
        (∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ ∀ (ι : 𝟙_ 𝒞.C ⟶ X ⊗ X) (π : X ⊗ X ⟶ 𝟙_ 𝒞.C),
          (λ_ X).inv ≫ ι ▷ X ≫ (α_ X X X).hom ≫ X ◁ π ≫ (ρ_ X).hom = 𝟙 X →
            ι ≫ π = d • 𝟙 (𝟙_ 𝒞.C)) ∧
        ((b ^ 2 = c ^ 2 → ∃ d : ℂ, IsSelfDualityScalar ℂ X d ∧ IsSelfDualityScalar ℂ X' d) →
          ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
            IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj X ≅ X'))
    let ofRing : ∀ {A : Type 1} [Ring A], Set A → A → Prop :=
      fun {A} _ B x => ∀ (𝒞 𝒞' : BraidedCategorification.{0, 1, v, u} ℂ B) (X : 𝒞.C) (X' : 𝒞'.C),
        𝒞.iso.1 x = GrothendieckRing.mk X → 𝒞'.iso.1 x = GrothendieckRing.mk X' →
        Simple X → Simple X' → determined 𝒞 𝒞' X X'
    (∀ N : ℕ, 3 ≤ N →
      let ι := (Matrix.orthogonalGroup (Fin N) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      ofRing (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)
        (GrothendieckRing.mk V)) ∧
    (∀ m : ℕ, 2 ≤ m →
      let ι := (Matrix.symplecticGroup (Fin m) ℂ).subtype
      let V : (FDRep.IsPolynomial ι).FullSubcategory :=
        ⟨FDRep.vector ι, FDRep.isPolynomial_vector ι⟩
      ofRing (GrothendieckRing.simpleClasses (FDRep.IsPolynomial ι).FullSubcategory)
        (GrothendieckRing.mk V)) ∧
    (∀ (D : Type 1) [Category.{0} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] [IsSemisimple D]
      [IsTensor ℂ D] (N : ℕ) (q : ℂ) (V : D),
      (IsAssociatedFusionCategory false N q V ∨ ∃ S, IsVectorFusionCategory S N q V) →
      (∃ W : D, IsHookObject V W) →
      ofRing (GrothendieckRing.simpleClasses D) (GrothendieckRing.mk V)) ∧
    ∀ (A : Type 1) [Ring A] (B : Set A) (x : A) (𝒟 : BraidedCategorification.{0, 1, v, u} ℂ B)
      (L : YoungDiagram → 𝒟.C), IsBoxRuleLabelling Set.univ L →
      𝒟.iso.1 x = GrothendieckRing.mk (L (YoungDiagram.ofRowLens [1] (by decide))) →
      ofRing B x := sorry

end TubaWenzl
