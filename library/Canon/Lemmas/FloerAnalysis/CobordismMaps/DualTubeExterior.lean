/-
Off the dual tube the outgoing end of a two-handle cobordism is the top of the cylinder.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.DualTubeOfCobordism

/-!
# The exterior of a dual tube

Let `W` be the two-handle cobordism of a tube `T` and `T'` a tube in its outgoing end that is the
dual of `T`.  The identification of the dual tube carries the closed tube of `T'` onto that of
`T`, so off it the outgoing end lies over the top of the exterior of `T`.

## Main results

* `FloerAnalysis.BasedCobordism.exists_top_of_notMem_closedTube`: off the closed dual tube every
  point of the outgoing end lies over a point off the closed tube.
-/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FloerAnalysis.BasedCobordism

variable {X X' : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T : Knot.Tube K}
  {W : BasedCobordism X X'} {c : X.carrier × unitInterval → W.bordism.carrier}

/-- Off the closed dual tube, a point of the outgoing end lies over the top of a point off the
closed tube. -/
theorem exists_top_of_notMem_closedTube {K' : Knot.Link (𝓡 3) X'.carrier 1} {T' : Knot.Tube K'}
    (hW : W.IsTwoHandle T c) (hd : W.IsDualTube T c T') {x : X'.carrier}
    (hx : x ∉ T'.closedTube) :
    ∃ z ∉ T.closedTube, W.bordism.outEnd x = c (z, 1) := by
  have h : (DualTube.ofTwoHandle hW hd).toBase x ∉ T.closedTube := fun hm =>
    hx (((DualTube.ofTwoHandle hW hd).toBase_mem_closedTube_iff x).1 hm)
  exact ⟨_, h, DualTube.outEnd_ofTwoHandle hW hd h⟩

end FloerAnalysis.BasedCobordism
