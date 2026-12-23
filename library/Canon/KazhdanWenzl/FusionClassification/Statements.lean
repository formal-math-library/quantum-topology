/-
The classification of braided fusion categories with orthogonal or symplectic fusion rules.
-/
import Canon.KazhdanWenzl.AssociatedFusionCategory
import Canon.KazhdanWenzl.BoxRule
import Canon.KazhdanWenzl.ParityTwist
import Canon.TensorCat.Functor
import Canon.TensorCat.GrothendieckEquivalence

/-!
# Braided categories with the fusion rules of a fusion category of type BCD

Tuba and Wenzl: such a category is, as a monoidal category, a fusion category associated with
`O(N)` or `Sp(N)` or the twist of one along the parity.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace TubaWenzl

/-- **Classification of braided categories with the fusion rules of `O(N)` or `Sp(N)` fusion
categories** (Tuba and Wenzl).  Let `G` be `O(N)` or `Sp(N)`.  If `D` is a fusion category
associated with `G` at `q` (`TubaWenzl.IsAssociatedFusionCategory`), then `q` is a root of unity,
and `D` comes from the construction for `G`: for `Sp(N)` it is the fusion category that the vector
representation of the quantum group of `𝔰𝔭_{2N}` generates, and for `O(N)` the completed Kauffman
(BMW) category at the parameters of `O(N)` modulo its negligible morphisms.  A finite set of Young
diagrams labels the simple objects, and there is a parity under which a simple summand of the `n`th
power of the generator has degree `n mod 2`.
If a semisimple rigid braided `ℂ`-category `C` with simple unit has the Grothendieck
semiring of such a category, then for some `q` and some category `D` associated with `G` at `q` the
semirings of `D` and `C` are isomorphic, and `C` is tensor equivalent to `D` or to its twist
`D⁻` by `(-1) ^ {abc}` along the parity.

Convention: semisimple means abelian semisimple; semiring isomorphisms are ring isomorphisms that match the simple objects; a category counts as associated with `G` if it is braided equivalent to one that the source constructs, from the quantum group for `Sp(N)` and as a Kauffman (BMW) quotient for `O(N)`. In full: an associated category is given by properties that fix it up to braided equivalence, by the quantum group for `Sp(N)` and as a Kauffman (BMW) quotient for `O(N)`.

First proved or stated (we believe): Tuba, Wenzl (2003), On braided tensor categories of type BCD.
See more: tuba-wenzl-braided p.29

Catalogue: qt-thm-w-tubawenzl-classification-of-braided-categories-w-2 -/
theorem fusion_category_classification :
    let parity : ∀ {A : Type u} [Category.{v} A] [Preadditive A] [MonoidalCategory A],
        A → Grading (Multiplicative (ZMod 2)) A → Prop :=
      fun {A} _ _ _ V γ => ∀ (W : A) (n : ℕ), Simple W →
        Nontrivial (W ⟶ BraidRep.tensorPow V n) → γ.component (Multiplicative.ofAdd (n : ZMod 2)) W
    ∀ (symplectic : Bool) (N : ℕ),
      (∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
        [MonoidalPreadditive D] [MonoidalLinear ℂ D] [BraidedCategory D] (V : D) (q : ℂ),
          IsAssociatedFusionCategory symplectic N q V → IsOfFinOrder q ∧ IsFusion ℂ D ∧
            (symplectic = true → IsVectorFusionCategory .C N q V) ∧
            (symplectic = false → ∃ r : ℂ, (r = q ^ (N - 1) ∨ Odd N ∧ r = -q ^ (N - 1)) ∧
              IsKauffmanQuotient ℂ V (q - q⁻¹) r (1 + (r - r⁻¹) / (q - q⁻¹))) ∧
            (∃ (S : Set YoungDiagram) (X : YoungDiagram → D),
              S.Finite ∧ IsBoxRuleLabelling S X) ∧ ∃ γ, parity V γ) ∧
      ∀ (C : Type u) [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
        [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] [IsSemisimple C]
        [IsTensor ℂ C],
        (∃ (D₀ : Type u) (_ : Category.{v} D₀) (_ : Abelian D₀) (_ : Linear ℂ D₀)
          (_ : MonoidalCategory D₀) (_ : MonoidalPreadditive D₀) (_ : MonoidalLinear ℂ D₀)
          (_ : BraidedCategory D₀) (V₀ : D₀) (q₀ : ℂ),
            IsAssociatedFusionCategory symplectic N q₀ V₀ ∧ IsGrothendieckEquivalent D₀ C) →
        ∃ (D : Type u) (_ : Category.{v} D) (_ : Abelian D) (_ : Linear ℂ D)
          (_ : MonoidalCategory D) (_ : MonoidalPreadditive D) (_ : MonoidalLinear ℂ D)
          (_ : BraidedCategory D) (V : D) (q : ℂ),
            IsAssociatedFusionCategory symplectic N q V ∧ IsGrothendieckEquivalent D C ∧
            (IsTensorEquivalent ℂ C D ∨
              ∃ (γ : Grading (Multiplicative (ZMod 2)) D) (ξ : ℂˣ) (hξ : ξ ^ 4 = 1),
                parity V γ ∧ (ξ : ℂ) ^ 2 = -1 ∧
                  IsTensorEquivalent ℂ C (ParityTwist γ ξ hξ).1) := by
  sorry

end TubaWenzl
