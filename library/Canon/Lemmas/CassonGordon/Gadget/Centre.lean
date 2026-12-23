/-
Centres with three arms and the gadgets made from them.
-/
import Canon.Lemmas.CassonGordon.Gadget.Leg
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Centres and gadgets

A centre for three legs is an oriented manifold with a free action of `G` and three arms: maps of
the regions of the legs, equivariant along the characters, whose translates are open, disjoint
and closed where the length of the first coordinate and the second coordinate are bounded, and
which carry the orientation of `ℂ²` to that of the centre.  A gadget is the centre with the three
legs glued along the arms: a manifold covered by open copies of the centre and of the legs, in
which a point of a leg is a point of the centre exactly when the arm carries it there.

## Main definitions

* `CassonGordon.Centre`, `CassonGordon.Gadget`.
-/

open Set Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {G : Type} [CommGroup G]

/-- A free oriented manifold with arms for three legs. -/
structure Centre (L : Fin 3 → Leg G) (C : Type) [TopologicalSpace C]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C] where
  /-- The arms, used on the region only. -/
  arm : Fin 3 → EuclideanSpace ℝ (Fin 4) → C
  /-- An arm is a local diffeomorphism on the region. -/
  isLocalDiffeomorphAt_arm : ∀ i, ∀ v ∈ Leg.region,
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (arm i) v
  /-- An arm is equivariant along the character. -/
  arm_rot : ∀ i h, ∀ v ∈ Leg.region, arm i ((L i).rot h v) = (L i).char h • arm i v
  /-- Translates of arms meet only where equivariance makes them. -/
  exists_rot_of_smul_arm_eq : ∀ (g : G) (i j : Fin 3), ∀ v ∈ Leg.region, ∀ v' ∈ Leg.region,
    g • arm i v = arm j v' → i = j ∧ ∃ h, (L i).char h = g ∧ (L i).rot h v = v'
  /-- The translates of the bounded parts of an arm are closed. -/
  isClosed_arm : ∀ i (c : ℝ), IsClosed (⋃ g : G, (fun v => g • arm i v) ''
    (Leg.region ∩ {v | ‖Leg.fst v‖ ≤ c ∧ ‖Leg.snd v‖ ≤ c}))
  /-- The action is free. -/
  free : ∀ (g : G) (x : C), g • x = x → g = 1
  /-- The action is smooth. -/
  contMDiff_smul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : C → C)
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 4) C
  /-- The action keeps it. -/
  preserves_smul : ∀ g : G, orientation.Preserves orientation (g • · : C → C)
  /-- An arm carries the orientation of `ℂ²` to it. -/
  preservesAt_arm : ∀ i, ∀ v ∈ Leg.region,
    (Manifold.Orientation.euclidean 4).PreservesAt orientation (arm i) v

variable {L : Fin 3 → Leg G} {C : Type} [TopologicalSpace C]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) C] [IsManifold (𝓡 4) ∞ C] [MulAction G C]

/-- The centre with the three legs glued along its arms. -/
structure Gadget (K : Centre L C) (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [MulAction G W] where
  /-- The centre in the gadget. -/
  centre : C → W
  /-- The legs in the gadget. -/
  leg : ∀ i, (L i).Space → W
  /-- The centre is open in the gadget. -/
  isOpenEmbedding_centre : IsOpenEmbedding centre
  /-- The legs are open in the gadget. -/
  isOpenEmbedding_leg : ∀ i, IsOpenEmbedding (leg i)
  /-- The inclusion of the centre is a local diffeomorphism. -/
  isLocalDiffeomorph_centre : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ centre
  /-- The class maps of the legs are local diffeomorphisms into the gadget. -/
  isLocalDiffeomorph_leg : ∀ i g,
    IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (leg i ∘ inducedClass (L i).char g)
  /-- The centre is equivariant. -/
  centre_smul : ∀ (g : G) (x : C), centre (g • x) = g • centre x
  /-- The legs are equivariant. -/
  leg_smul : ∀ i (g : G) (q : (L i).Space), leg i (g • q) = g • leg i q
  /-- They cover the gadget. -/
  exists_eq : ∀ p, (∃ x, centre x = p) ∨ ∃ i q, leg i q = p
  /-- The legs are disjoint. -/
  disjoint_leg : ∀ i j, i ≠ j → Disjoint (range (leg i)) (range (leg j))
  /-- A point of a leg is in the centre exactly when the arm carries it there. -/
  leg_eq_centre_iff : ∀ i g (v : (L i).Plane) x, leg i (inducedClass (L i).char g v) = centre x ↔
    (v : EuclideanSpace ℝ (Fin 4)) ∈ Leg.region ∧ g • K.arm i v = x
  /-- The action is smooth. -/
  contMDiff_smul : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : W → W)
  /-- The action is free. -/
  free : ∀ (g : G) (p : W), g • p = p → g = 1
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 4) W
  /-- The action keeps it. -/
  preserves_smul : ∀ g : G, orientation.Preserves orientation (g • · : W → W)
  /-- It is that of the centre. -/
  preserves_centre : K.orientation.Preserves orientation centre
  /-- On the legs it is that of `ℂ²`. -/
  preserves_leg : ∀ i g, ((Manifold.Orientation.euclidean 4).restrictOpens (L i).points).Preserves
    orientation (leg i ∘ inducedClass (L i).char g)

end CassonGordon

end
