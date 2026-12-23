/-
Operations on the chains on moduli spaces of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Products

/-!
# Operations on the chains on moduli spaces of surfaces

## Main definitions

* `FurtherNotions.OpenClosedModuli.comp`: the composition, which glues surfaces.
* `FurtherNotions.OpenClosedModuli.union`: the disjoint union.
* `FurtherNotions.OpenClosedModuli.thin`: the thinnest strips and annuli, which identify boundaries.
-/

open ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L : Type u} (K : Type u) [CommRing K] (d : ℤ)

/-- The composition of chains, the later one first, which glues surfaces. -/
def comp (α β γ : OpenClosedBoundary L) : SurfaceChains (det K d β γ) →ₗ[K]
    SurfaceChains (det K d α β) →ₗ[K] SurfaceChains (det K d α γ) :=
  (existsUnique_isProductMap_isComposite K d α β γ).choose

/-- The disjoint union of chains. -/
def union (α α' β β' : OpenClosedBoundary L) : SurfaceChains (det K d α α') →ₗ[K]
    SurfaceChains (det K d β β') →ₗ[K] SurfaceChains (det K d (α.union β) (α'.union β')) :=
  (existsUnique_isProductMap_isUnion K d α α' β β').choose

/-- The chain of the thinnest strips and annuli, which identify boundaries. -/
def thin {α β : OpenClosedBoundary L} (f : BoundaryIso α β) : SurfaceChains (det K d α β) :=
  (existsUnique_isThin K d f).choose

end FurtherNotions.OpenClosedModuli
