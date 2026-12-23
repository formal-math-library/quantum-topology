/-
The maps of the box models as maps of the models of the other part of the library.
-/
import Canon.Bridge.Proofs.Clasper.Model.ForthData
import Canon.Bridge.Proofs.Clasper.Model.HairpinTarget

/-!
# The forth model of the box models

The maps of the boxes of nodes, leaves, disk-leaves and edges with the polar graphs of their
hairpins make a `Clasper.ForthModel`, given the bounds on those graphs.

## Main definitions

* `Clasper.ModelBridge.forthModelOfBounds`: the model.
-/

noncomputable section

open Set Function Real Metric
open scoped ContDiff

namespace Clasper.ModelBridge

open Canon.Clasper (Constituent)

/-- The forth model of the box models, given the bounds on the images of hairpins. -/
def forthModelOfBounds
    (hband : ∀ k φ, 9 / 10 ≤ cos φ → hairpinRadius k φ = Polar.coreRadius φ ∧
      hairpinHeight k φ 0 = Polar.coreHeight φ)
    (hbounds : ∀ k φ, 1 / 2 < hairpinRadius k φ ∧ hairpinRadius k φ ≤ Polar.radiusBound φ ∧
      |hairpinHeight k φ 0| < 1)
    (hsep : ∀ φ,
      (Polar.auxHeight φ = Polar.auxHeight (φ - 2 * π / 3) →
        hairpinRadius .node φ < hairpinRadius .node (φ - 2 * π / 3)) ∧
      (hairpinRadius .node φ = hairpinRadius .node (φ - 2 * π / 3) →
        0 < (Polar.auxHeight φ - Polar.auxHeight (φ - 2 * π / 3)) *
          (hairpinHeight .node φ 0 - hairpinHeight .node (φ - 2 * π / 3) 0))) :
    ForthModel where
  chart := kindMap
  source := kindNhd
  edge := edgeMap
  edgeSource := edgeNhd
  radius := hairpinRadius
  height := hairpinHeight
  leafPlane := endPlane
  isOpen_source := isOpen_kindNhd
  region_subset := region_subset_kindNhd
  mapsTo_chart := mapsTo_kindMap
  contDiffOn_chart k := (contDiff_kindMap k).contDiffOn
  injOn_chart := injOn_kindMap
  preservesAt_chart k _ hp := preservesAt_kindMap k hp
  re_lt k _ hp j _ _ h := kindMap_re_lt k hp j h
  isOpen_edgeSource := isOpen_edgeNhd
  edgeRegion_subset := edgeRegion_subset_edgeNhd
  mapsTo_edge tw _ hp := edgeMap_mem tw hp
  contDiffOn_edge tw := (contDiff_edgeMap tw).contDiffOn
  injOn_edge tw := (injective_edgeMap tw).injOn
  preservesAt_edge tw p _ := preservesAt_edgeMap tw p
  joined := kindMap_joined
  mem_joint k j b tw _ hp _ hr h := mem_joint_of_kindMap_eq k j b tw hp hr h
  vertical p _ := endMap_snd p
  injOn_leafPlane := injective_endPlane.injOn
  ball_subset := ball_subset_endPlane
  contDiff_radius := contDiff_hairpinRadius
  periodic_radius := periodic_hairpinRadius
  contDiff_height := contDiff_hairpinHeight
  periodic_height := periodic_hairpinHeight
  radius_band := hband
  radius_bounds := hbounds
  node_sep := hsep
  core := kindMap_core
  plane := kindMap_plane

end Clasper.ModelBridge
