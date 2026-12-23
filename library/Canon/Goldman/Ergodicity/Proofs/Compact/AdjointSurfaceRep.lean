/-
The adjoint representation of a surface group through a homomorphism.
-/
import Canon.Lemmas.Goldman.Symplectic.SmoothLocus
import Canon.Lemmas.Goldman.Symplectic.SurfaceGroupCocycle

/-!
# The adjoint representation of a surface group

A homomorphism of a group `π` to a Lie group and an identification of `π` with a surface group
give the adjoint representation of the surface group on the tangent space at the identity.  Its
cocycles are the cocycles of the homomorphism, and they are cut out by the relator differential.

## Main definitions

* `Goldman.CompactErgodicity.adjointSurfaceRep`: this representation.
-/

open LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Goldman.CompactErgodicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  {π : Type*} [Group π] {φ : π →* G} {g : ℕ} (e : π ≃* SurfaceGroup g)

variable (φ) in
/-- The adjoint representation of the surface group through `φ` and `e`. -/
def adjointSurfaceRep : Representation ℝ (SurfaceGroup g) E where
  toFun w := (chartAd 𝓘(ℝ, E) (φ (e.symm w))).toLinearMap
  map_one' := by ext z; simp [chartAd_one]
  map_mul' a b := by ext z; simp [chartAd_mul]

end Goldman.CompactErgodicity
