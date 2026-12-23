/-
Tame planes of a punctured surface as discs of the copy.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Collar
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.CollarJoining
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.SmoothTopological

/-!
# The collar of a puncture on tame planes

Taking discs in the small copy is a map of systems from the tame planes of the punctured surface
which is injective and an equivalence of fundamental groupoids, and it turns attaching along the
collar of the puncture into joining by its joint.

## Main definitions

* `FactorizationHomology.Bridge.Puncture.copyMap`: the map of systems.
* `FactorizationHomology.Bridge.Puncture.copyCollarLift`: the lift of the joining of the collar.

## Main results

* `FactorizationHomology.Bridge.Puncture.isEquivalence_copyMap`.
-/

open CategoryTheory Topology

noncomputable section

namespace FactorizationHomology.Bridge.Puncture

universe u

variable {M M' : Surface.{u} false} [BoundarylessManifold M.corners M]
  [BoundarylessManifold M'.corners M'] {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : M ≃ₜ M₀)
  {e : Surface.plane.{u} false ⟶ M} {j : M' ⟶ M} {c : Surface.plane.{u} false ⟶ M'}
  (hc : Surface.IsPlaneBesidePuncture e j c)

/-- Tame planes of the punctured surface as discs of the copy without the centre. -/
def copyMap :
    DiscSystem.Map (DiscSystem.smooth M') (DiscSystem.disc (punctured (chartDisc h e))) :=
  (DiscSystem.smoothMap M').comp
    (discsSystemMap (copyPuncture h hc) (isPositiveAt_punctureHomeomorph_iff h hc.1))

theorem copyMap_toMap {r : ℕ} (g : TamePlanes M' r) :
    (copyMap h hc).toMap r g = copyDiscs h hc r g.planes :=
  rfl

theorem injective_copyMap (r : ℕ) : Function.Injective ((copyMap h hc).toMap r) := fun _ _ e =>
  TamePlanes.ext (injective_embeddedDiscs ((discsHomeomorph (copyPuncture h hc)
    (isPositiveAt_punctureHomeomorph_iff h hc.1) r).injective e))

/-- Taking discs in the copy is an equivalence of fundamental groupoids. -/
instance isEquivalence_copyMap (r : ℕ) :
    (FundamentalGroupoid.map ((copyMap h hc).toMap r)).IsEquivalence := by
  have h₁ : (FundamentalGroupoid.map ((discsSystemMap (copyPuncture h hc)
      (isPositiveAt_punctureHomeomorph_iff h hc.1)).toMap r)).IsEquivalence := inferInstance
  have h₂ : (FundamentalGroupoid.map ((DiscSystem.smoothMap M').toMap r)).IsEquivalence :=
    inferInstance
  change (FundamentalGroupoid.map (((discsSystemMap (copyPuncture h hc)
    (isPositiveAt_punctureHomeomorph_iff h hc.1)).toMap r).comp
      ((DiscSystem.smoothMap M').toMap r))).IsEquivalence
  rw [FundamentalGroupoid.map_comp]
  infer_instance

variable (hp : Surface.IsProperAtEnd c)
  [LocallyCompactSpace ({(chartDisc h e).centrePoint}ᶜ : Set M₀)]

/-- Attaching along the collar of the puncture, as the lift of joining by its joint. -/
def copyCollarLift : DiscSystem.JoinLift (copyMap h hc) (collarJoint h hc hp).toDiscJoining :=
  .ofCollar c hp (injective_copyMap h hc) fun g =>
    copyDiscs_join h hc hp g.planes (joinPlanes c hp g.planes) rfl fun _ => joinPlanes_succ ..

end FactorizationHomology.Bridge.Puncture

end
