/-
Fusion theories as coordinates of braided fusion categories.
-/
import Canon.FusionTheory.Braiding
import Canon.TensorCat.Modular

/-!
# The coordinates of a braided fusion category

A braided fusion theory is what remains of a braided fusion category after the choice of one
simple object in each class and of orthonormal bases of the spaces of splittings. Here the
relation between the two is stated: the category has bases in which its associator, its
braiding and its twist have the given matrices.

## Main definitions

* `FusionTheory.Braiding.IsCoordinatesOf`: a braided fusion theory gives the coordinates of a
  braided category with twist.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace FusionTheory

universe v u

variable {M : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- The fusion theory `T` with the braiding `B` gives the coordinates of the braided fusion
category `C` with twist `θ` for the objects `S a`. The product of `C` is bilinear, finite direct
sums exist, every object is one of simple objects, and `θ` is balanced. The `S a` are the simple
objects, one in each class, with scalar endomorphisms, `S (T.dual a)` is dual to `S a`, and there
are an isomorphism of `S T.one` with the unit object and bases `e a b c` of the morphisms
`S c ⟶ S a ⊗ S b`, indexed by `T.V a b c`, in which

* the vectors `T.unitL a` and `T.unitR a` are the inverses of the unit isomorphisms;
* the associator takes the left tree `(ξ, η)` to the sum of the right trees with the
  coefficients of `T.F`;
* the braiding takes `ψ` to the sum of the `ψ'` with the coefficients of `B.R`;
* the twist of `S a` is the topological spin of `a`.

See more: kitaev-anyons p.68 ; kitaev-anyons p.81
Convention: splittings are morphisms from the total charge to the product; a twist with these scalars is the canonical one, of positive dimensions; the category is fusion by its laws: semisimple, with duals, finitely many simples and scalar endomorphisms. -/
def Braiding.IsCoordinatesOf (B : T.Braiding) (θ : 𝟭 C ≅ 𝟭 C) (S : M → C) : Prop :=
  (∃ _ : MonoidalPreadditive C, MonoidalLinear ℂ C) ∧
    Limits.HasFiniteBiproducts C ∧
    IsSemisimple C ∧
    IsTwist θ ∧
    (∀ a, Simple (S a)) ∧
    (∀ a b, Nonempty (S a ≅ S b) → a = b) ∧
    (∀ X : C, Simple X → ∃ a, Nonempty (X ≅ S a)) ∧
    (∀ a, Module.finrank ℂ (S a ⟶ S a) = 1) ∧
    (∀ a, Nonempty (ExactPairing (S a) (S (T.dual a)))) ∧
    (∀ a, θ.hom.app (S a) = T.topologicalSpin B a • 𝟙 (S a)) ∧
    ∃ (unit : S T.one ≅ 𝟙_ C) (e : ∀ a b c, Module.Basis (T.V a b c) ℂ (S c ⟶ S a ⊗ S b)),
      (∀ a, e a T.one a (T.unitL a) ≫ (S a ◁ unit.hom) ≫ (ρ_ (S a)).hom = 𝟙 (S a)) ∧
      (∀ a, e T.one a a (T.unitR a) ≫ (unit.hom ▷ S a) ≫ (λ_ (S a)).hom = 𝟙 (S a)) ∧
      (∀ a b c u (l : Σ p, T.V a b p × T.V p c u),
        e l.1 c u l.2.2 ≫ (e a b l.1 l.2.1 ▷ S c) ≫ (α_ (S a) (S b) (S c)).hom =
          ∑ r : Σ q, T.V a q u × T.V b c q,
            T.F a b c u l r • (e a r.1 u r.2.1 ≫ (S a ◁ e b c r.1 r.2.2))) ∧
      ∀ a b c (ψ : T.V a b c),
        e a b c ψ ≫ (β_ (S a) (S b)).hom = ∑ ψ', B.R a b c ψ ψ' • e b a c ψ'

end FusionTheory
