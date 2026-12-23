/-
The embedded and the abstract form of Wehrli's category with quantum gradings: statement.
-/
import Canon.Khovanov.Mutation.EmbeddedGraded
import Canon.Khovanov.Mutation.EmbeddedType

/-!
# Embedded and abstract decorated cobordisms of degree zero

Over the closed disc, the category of curves with quantum shifts and of sums of embedded decorated
cobordisms of degree zero is equivalent to the category of smoothings with quantum shifts and of
sums of abstract dotted cobordisms of degree zero, by the functor that forgets the embedding.
-/

open CategoryTheory KhovanovB.Wehrli

namespace ComparisonTheorems.WehrliEmbedded

/-- **Over the disc the embedding can be forgotten, with quantum gradings.**  Let `exp (i θ_j)`, for
`j` in `Fin k`, be `k` points of the unit circle, numbered counterclockwise.  There is a functor `F`
from Wehrli's category of embedded decorated cobordisms to his category of abstract dotted
cobordisms which records the arcs and the circles of a curve, and the components of a decorated
cobordism with their boundaries, genera and numbers of dots.  It is linear over `𝔽₂`, full and
faithful.  Between the categories with quantum shifts and with morphisms of degree zero it has a
restriction `G`, which is additive, so linear over `𝔽₂`, and which is full, faithful and essentially
surjective, so it is an equivalence.

Catalogue: qt-thm-w-std-bridge-3-13-shifted-ell
First proved or stated (we believe): This library. -/
theorem exists_isRestriction_isEquivalence {k : ℕ} (θ : Fin k → ℝ) (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ (F : EmbeddedCobEll (Set.range fun i => Complex.exp (θ i * Complex.I)) ⥤ CobEll k)
      (G : EmbeddedShiftedEll (Set.range fun i => Complex.exp (θ i * Complex.I)) ⥤ ShiftedEll k),
      ForgetsEmbedding (fun i => Complex.exp (θ i * Complex.I)) F ∧ F.Additive ∧
        F.Linear (ZMod 2) ∧ F.Full ∧ F.Faithful ∧
        IsRestriction F G ∧ G.Additive ∧ G.IsEquivalence := sorry

end ComparisonTheorems.WehrliEmbedded
