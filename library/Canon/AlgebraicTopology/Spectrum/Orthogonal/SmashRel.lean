import Canon.AlgebraicTopology.Spectrum.Orthogonal.Flat
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeLevel

/-!
# The relation defining `O(V, W) ∧_G A`

For a representation `ρ` of a group `G` on an inner product space `V` and a based `G`-space `A`,
the relation on `O(V, W) × A` whose quotient is the smash product over `G`.

## See more

* [S. Schwede, *Global homotopy theory*], Construction 4.1.23
-/

open CategoryTheory MonoidalCategory Topology
open scoped OnePoint

universe u

noncomputable section

namespace OrthogonalEmbeddingSpace

/-- The base point of a based `G`-space. -/
def SemifreeSmash.basePt {G : Type} [Group G] (A : Under (𝟙_ (Action TopCat.{u} G))) :
    A.right.V :=
  A.hom.hom.hom PUnit.unit

/-- The base point of a based `G`-space is fixed by `G`. -/
theorem SemifreeSmash.act_basePt {G : Type} [Group G] (A : Under (𝟙_ (Action TopCat.{u} G)))
    (g : G) : (A.right.ρ g).hom (SemifreeSmash.basePt A) = SemifreeSmash.basePt A :=
  (ConcreteCategory.congr_hom (A.hom.comm g) PUnit.unit).symm

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (W : Type u) [NormedAddCommGroup W] [InnerProductSpace ℝ W] {G : Type} [Group G]

/-- The relation whose quotient of `O(V, W) × A` is `O(V, W) ∧_G A`: it balances the right action
of `G` on `O(V, W)` through `ρ` against the left action on `A`, and sends every pair with a base
point in either coordinate to `(∞, *)`. The definition makes sense for any group `G` and any
homomorphism `ρ`.
See more: schwede-global-homotopy-theory p.378
Convention: the smash product over `G` is the quotient by the equivalence relation that these generating pairs generate; `G` is any group, `ρ` any homomorphism. -/
def SmashRel (ρ : G →* (V ≃ₗᵢ[ℝ] V)) (A : Under (𝟙_ (Action TopCat.{u} G)))
    (p q : OrthogonalEmbeddingSpace V W × A.right.V) : Prop :=
  (∃ g x a, p = (precomp (ρ g) x, a) ∧ q = (x, (A.right.ρ g).hom a)) ∨
    (∃ a, p = (∞, a) ∧ q = (∞, SemifreeSmash.basePt A)) ∨
      ∃ x, p = (x, SemifreeSmash.basePt A) ∧ q = (∞, SemifreeSmash.basePt A)

namespace SmashRel

variable {W} {ρ : G →* (V ≃ₗᵢ[ℝ] V)} {A : Under (𝟙_ (Action TopCat.{u} G))}

/-- The two actions are balanced. -/
theorem orbit (g : G) (x : OrthogonalEmbeddingSpace V W) (a : A.right.V) :
    SmashRel W ρ A (precomp (ρ g) x, a) (x, (A.right.ρ g).hom a) :=
  Or.inl ⟨g, x, a, rfl, rfl⟩

/-- A pair with `∞` in the first coordinate goes to `(∞, *)`. -/
theorem infty (a : A.right.V) : SmashRel W ρ A (∞, a) (∞, SemifreeSmash.basePt A) :=
  Or.inr (Or.inl ⟨a, rfl, rfl⟩)

/-- A pair with the base point of `A` in the second coordinate goes to `(∞, *)`. -/
theorem base (x : OrthogonalEmbeddingSpace V W) :
    SmashRel W ρ A (x, SemifreeSmash.basePt A) (∞, SemifreeSmash.basePt A) :=
  Or.inr (Or.inr ⟨x, rfl, rfl⟩)

/-- To prove something of related pairs it suffices to treat the three generators. -/
theorem casesGenerators
    {motive : ∀ p q : OrthogonalEmbeddingSpace V W × A.right.V, SmashRel W ρ A p q → Prop}
    {p q : OrthogonalEmbeddingSpace V W × A.right.V} (h : SmashRel W ρ A p q)
    (orbit : ∀ g x a, motive _ _ (orbit g x a)) (infty : ∀ a, motive _ _ (infty a))
    (base : ∀ x, motive _ _ (base x)) : motive p q h := by
  obtain ⟨g, x, a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ := h
  exacts [orbit g x a, infty a, base x]

end SmashRel

end OrthogonalEmbeddingSpace
