/-
The embedded and the abstract form of Wehrli's category of decorated cobordisms.
-/
import Canon.Khovanov.Mutation.EmbeddedType

/-!
# Embedded and abstract decorated cobordisms

Over the closed disc, Wehrli's category of decorated cobordisms embedded in the cylinder is
equivalent to his category of abstract dotted cobordisms, by the functor that forgets the embedding.
-/

open CategoryTheory KhovanovB.Wehrli

namespace ComparisonTheorems.WehrliEmbedded

/-- **Over the disc the embedding can be forgotten.**  Let `exp (i θ_j)`, for `j` in `Fin k`, be
`k` points of the unit circle, numbered counterclockwise.  Taking a curve in the disc that ends in
these points to its arcs and circles, and a decorated cobordism in the cylinder over the disc to its
components, with their boundaries, genera and numbers of dots, is a well-defined functor from
Wehrli's category of embedded decorated cobordisms to his category of abstract dotted cobordisms.
It is linear over `𝔽₂`, full, faithful and essentially surjective, so it is an equivalence.

Catalogue: qt-thm-w-std-bridge-3-12-cob-ell
First proved or stated (we believe): This library. -/
theorem exists_forgetsEmbedding {k : ℕ} (θ : Fin k → ℝ) (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ F : EmbeddedCobEll (Set.range fun i => Complex.exp (θ i * Complex.I)) ⥤ CobEll k,
      ForgetsEmbedding (fun i => Complex.exp (θ i * Complex.I)) F ∧
        F.Additive ∧ F.Linear (ZMod 2) ∧ F.IsEquivalence := sorry

end ComparisonTheorems.WehrliEmbedded
