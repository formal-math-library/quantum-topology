/-
The path integral over a cylinder gives back the state, in every dimension.
-/
import Canon.Lemmas.FiniteGauge.AmplitudeDegree
import Canon.Lemmas.FiniteGauge.CylinderAmplitude

/-!
# The amplitude of a cylinder in every dimension

Let `α` be a cocycle of degree `d + 1` of a finite group and `S` a closed oriented manifold of
dimension `d`.  The cylinder `[0, 1] × S` retracts by deformation onto its outgoing end, so it
has one flat bundle with a given restriction to that end, up to the gauge transformations which
are `1` there, and this bundle has no automorphism of this kind other than the identity.  The
action of the bundle on a fundamental cycle `w` of the cylinder with `∂w = y' - y` is the phase
by which a state of `S` changes from the cycle `y` to the cycle `y'`.  So the path integral over
the cylinder gives back the state: the identity is an amplitude of the cylinder.

## Main results

* `FiniteGauge.bundleIntegral_cylinder_cochain`: the path integral over the cylinder.
* `FiniteGauge.isAmplitude_cylinder_id`: the identity is an amplitude of the cylinder.
-/

open AlgebraicTopology BordismB groupCohomology

namespace FiniteGauge

variable {G : Type*} [Group G] [Finite G] {d : ℕ} {α : (Fin (d + 1) → G) → Circle}
  {hα : IsMulCocycleOf (1 : G →* MulAut Circle) α}

/-- **The path integral over the cylinder gives back the state**, in every dimension.  Let `f`
be a state of the closed manifold `S` of dimension `d`, for a cocycle `α` of degree `d + 1`, and
`τ'` a path transport on `S`.  For a singular chain `w` of the cylinder over `S` and fundamental
cycles `y`, `y'` of `S` with `∂w = y' - y`, the cycle `y'` on the outgoing end and `y` on the
incoming end, the integral of the action times the value of `f` at the restriction to the
incoming end, over the flat bundles on the cylinder with restriction `τ'` to the outgoing end,
is the value of `f` at `τ'` and `y'`. -/
theorem bundleIntegral_cylinder_cochain (hα : IsMulCocycleOf (1 : G →* MulAut Circle) α)
    (S : ClosedOrientedManifold d) (f : StateSpace α hα S) (τ' : PathTransport S.carrier G)
    (w : singularChain (cylinder S).carrier (d + 1)) (y y' : singularChain S.carrier d)
    (hy : Manifold.IsFundamentalCycle S.orientation y)
    (hy' : Manifold.IsFundamentalCycle S.orientation y')
    (hw : singularChainBoundary (cylinder S).carrier (d + 1) w =
      singularChainPush d (cylinder S).outEnd y' - singularChainPush d (cylinder S).inEnd y) :
    bundleIntegral (Set.range (cylinder S).outEnd)
        {ρ | ρ.comap (cylinder S).outEnd = τ'} (fun ρ =>
          (chainPhase (ρ.cochain α) w : ℂ) * f (ρ.comap (cylinder S).inEnd) y) =
      f τ' y' := by
  rw [bundleIntegral_eq_of_deformation (cylinder S).outEnd (cylinderProj S)
    (cylinderProj_comp_outEnd S) (cylinderDeformation S) (cylinderDeformation_outEnd S) τ' _
    (fun ρ k hk => amplitude_integrand_gauge_of_eq_one hα (cylinder S) f w y y' hy hy' hw ρ k hk)]
  have e1 : (τ'.comap (cylinderProj S)).comap (cylinder S).inEnd = τ' := by
    rw [PathTransport.comap_comap, cylinderProj_comp_inEnd, PathTransport.comap_id]
  have e2 : (τ'.comap (cylinderProj S)).cochain α =
      (τ'.cochain α) ∘ singularSimplexMap (d + 1) (cylinderProj S) := rfl
  have e3 : singularChainBoundary S.carrier (d + 1)
      (singularChainPush (d + 1) (cylinderProj S) w) = y' - y := by
    rw [singularChainBoundary_singularChainPush, hw, map_sub]
    change singularChainPush d (cylinderProj S) (singularChainPush d (cylinder S).outEnd y') -
      singularChainPush d (cylinderProj S) (singularChainPush d (cylinder S).inEnd y) = y' - y
    rw [← singularChainPush_comp, ← singularChainPush_comp, cylinderProj_comp_outEnd,
      cylinderProj_comp_inEnd, singularChainPush_id, singularChainPush_id]
  have h₂ := f.2.2.2 τ' y (singularChainPush (d + 1) (cylinderProj S) w) hy
  rw [e3, add_sub_cancel] at h₂
  rw [e1, e2, ← chainPhase_singularChainPush]
  exact h₂.symm

/-- **The identity is an amplitude of the cylinder**, in every dimension. -/
theorem isAmplitude_cylinder_id (S : ClosedOrientedManifold d) :
    IsAmplitude α hα (cylinder S) LinearMap.id := fun f τ' w y y' _ hy hy' hw =>
  (bundleIntegral_cylinder_cochain hα S f τ' w y y' hy hy' hw).symm

end FiniteGauge
