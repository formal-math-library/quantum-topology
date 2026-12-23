import Canon.CobordismSingularities.Structured.Proofs.Extend.Stage.Spatial

/-!
# The subcomplexes and the time of a stage

The bordisms with straight walls below a codimension that are flat of the width of their labels
form a subcomplex, and a simplex of the interval gives a smooth time on the extended simplex.

## Main definitions

* `CobordismSingularities.Extend.stageWidth c p`: the width.
* `CobordismSingularities.Extend.flatSub X m K a c`: the flat bordisms.
* `CobordismSingularities.Extend.nextSub X m K a`: those with one more straight wall.
* `CobordismSingularities.Extend.stageTime θ`: the time.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m' l : ℕ} (X : SingularityShape n k) (m : SegalGamma)
  (K : (Fin n → SimplexCategory)ᵒᵖ) (a : ℕ)
  (c : ∀ i : Fin k, (X.toStructured.bundle i.succ).Base → ℝ)

/-- The width of a bordism: a fixed part of the least width at its labels. -/
def stageWidth {K : Fin n → ℕ} (p : X.toStructured.Tuple m' K l) : ℝ :=
  tupleWidth c p / 2 ^ k

/-- The flat bordisms among those with straight walls below `a`. -/
def flatSub : (straightSub X m K a : SSet.{0}).Subcomplex where
  obj _ := {p | IsFlat (stageWidth X c p.1) p.1}
  map f p hp :=
    haveI : ∀ i : Fin k, DiscreteTopology (X.toStructured.bundle i.succ).Base := fun i =>
      inferInstanceAs (DiscreteTopology (WithDiscreteTopology (X.Label i.succ)))
    (congrArg (fun w => IsFlat w (p.1.spatial f.unop.toOrderHom))
    (congrArg (· / 2 ^ k) (tupleWidth_spatial (c := c) f.unop.toOrderHom p.1))).mpr
      (IsFlat.spatial (hp : IsFlat (stageWidth X c p.1) p.1) _)

/-- The bordisms with straight walls below `a + 1` among those with straight walls below `a`. -/
def nextSub : (straightSub X m K a : SSet.{0}).Subcomplex :=
  (straightSub X m K (a + 1)).preimage (straightSub X m K a).ι

variable {L : SimplexCategoryᵒᵖ}

/-- The time at a point of an extended simplex given by a simplex of the interval: the smoothed
weight of the vertices at the end `1`. -/
def stageTime (θ : Δ[1].obj L) (s : Fin (L.unop.len + 1) → ℝ) : ℝ :=
  Real.smoothTransition (ExtSimplex.pushforward (SSet.stdSimplex.asOrderHom θ) s 1)

/-- The time commutes with maps of simplices. -/
theorem stageTime_map {L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (θ : Δ[1].obj L)
    (s : ExtSimplex L'.unop.len) :
    stageTime (Δ[1].map f θ) s.1 =
      stageTime θ (ExtSimplex.map f.unop.toOrderHom s).1 := by
  unfold stageTime
  exact congrArg (fun g : ExtSimplex 1 => Real.smoothTransition (g.1 1))
    (ExtSimplex.map_comp f.unop.toOrderHom (SSet.stdSimplex.asOrderHom θ) s :)

end CobordismSingularities.Extend
