/-
The framed points of the boundary of a curve.
-/
import Canon.Lemmas.BareCurves.BoundaryCurves
import Canon.Lemmas.BareCurves.BoundaryDirection

/-!
# The framed points of the boundary of a curve

A map of surfaces that preserves the orientation and the boundary shows the boundary of the target,
with its direction, through the boundary curves of the source.

## Main definitions

* `BareCurves.edgePoints`: the framed points of the boundary over one point.

## Main results

* `BareCurves.exists_mfderiv_eq_velocity_of_eq`: velocities on the threefold, seen in three-space.
* `BareCurves.edgePoints_eq_of_mfderiv`, `BareCurves.edgePoints_eq`: the framed points, in terms of
  a curve in three-space.
* `BareCurves.edgePoints_nonempty`: there are framed points.

This file contains definitions for lemmas only.
-/

open Filter Function Homfly Manifold Set SkeinCount Topology
open SkeinsOnBranes (IsBoundaryLoops)
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {F : Set ℂ} {i : SkeinCount.thickening F → X} {s : ℝ}

/-- The velocity of a point of the threefold, seen in three-space. -/
theorem exists_mfderiv_eq_velocity_of_eq {c : ℝ → R3} {g : ℝ → X} (hc : DifferentiableAt ℝ c s)
    (hi : ∀ m : SkeinCount.thickening F, (m : R3) = c s → MDifferentiableAt (𝓡 3) 𝓘(ℝ, E) i m)
    (hc' : ∀ᶠ s' in 𝓝 s, ∃ h, i ⟨c s', h⟩ = g s') :
    ∃ m : SkeinCount.thickening F, (m : R3) = c s ∧ i m = g s ∧
      (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (deriv c s)) = velocity E g s := by
  classical
  obtain ⟨h0, hc0⟩ := hc'.self_of_nhds
  let m (s' : ℝ) : SkeinCount.thickening F :=
    if h : c s' ∈ SkeinCount.thickening F then ⟨c s', h⟩ else ⟨c s, h0⟩
  have hm : ∀ᶠ s' in 𝓝 s, (m s' : R3) = c s' ∧ i (m s') = g s' :=
    hc'.mono fun s' ⟨h, h'⟩ => by simp [m, dif_pos h, h']
  have h1 : HasDerivAt (fun s' => (m s' : R3)) (deriv c s) s :=
    hc.hasDerivAt.congr_of_eventuallyEq (hm.mono fun s' h => h.1)
  have h2 := (hi _ hm.self_of_nhds.1).hasMFDerivAt.comp s (hasMFDerivAt_opens h1)
  have h3 : (i ∘ m) =ᶠ[𝓝 s] g := hm.mono fun s' h => h.2
  have h4 := DFunLike.congr_fun (h3.mfderiv_eq.symm.trans h2.mfderiv) (1 : ℝ)
  refine ⟨m s, hm.self_of_nhds.1, hm.self_of_nhds.2, Eq.trans ?_ h4.symm⟩
  exact (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E) i (m s)) (one_smul ℝ (deriv c s))).symm

variable {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  (hi : IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)

/-- The framed points of the boundary of the surface `v` over the point `p`. -/
def edgePoints (i : SkeinCount.thickening F → X) (V : R3 → R3) (v : S' → X) (p : S') :
    Set (R3 × R3 × R3) :=
  {q | ∃ (m : SkeinCount.thickening F) (w : R3) (a e b : ℝ), i m = v p ∧ 0 < a ∧ 0 < e ∧
    (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m w) =
      (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (EuclideanSpace.single 1 (1 : ℝ))) ∧
    q = ((m : R3), a • w, e • V m + b • w)}

include hi in
/-- The boundary of a curve has framed points. -/
theorem edgePoints_nonempty {v : BareMap (range i)} (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v.toFun)
    {p : v.carrier} (hp : p ∈ (𝓡∂ 2).boundary v.carrier) (V : R3 → R3) :
    (edgePoints (E := E) i V v.toFun p).Nonempty := by
  obtain ⟨n, γ, c, hγ, hc, -, -, hcd⟩ := exists_boundaryCurves hi hv v.mapsTo_boundary
  obtain ⟨⟨j, s⟩, ⟨-, rfl⟩, -⟩ := hγ.2 p hp
  let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i (c j s)
  refine ⟨_, c j s, (BorderedRiemannSurface.boundarySpeed (γ j) univ s)⁻¹ •
    deriv (fun s => (c j s : R3)) s, 1, 1, 0, hc j s, one_pos, one_pos, ?_, rfl⟩
  refine (map_smul D _ _).trans ?_
  rw [show D (deriv (fun s => (c j s : R3)) s) = _ from hcd j s]
  exact inv_smul_smul₀ ((hγ.1 j).2 s).2.2.ne' _

variable [IsManifold 𝓘(ℝ, E) ∞ X]

include hi in
/-- The boundary is nowhere tangent to a field if its framed points are framed. -/
theorem exists_linearIndependent_of_edgePoints {V : R3 → R3} {v : S' → X} {p : S'}
    (hp : (edgePoints (E := E) i V v p).Nonempty)
    (h : ∀ q ∈ edgePoints (E := E) i V v p, LinearIndependent ℝ ![q.2.1, q.2.2]) :
    ∃ m, i m = v p ∧ LinearIndependent ℝ
      ![(show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (EuclideanSpace.single 1 (1 : ℝ))),
        (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (V m))] := by
  obtain ⟨_, m, w, a, e, b, hm, -, -, hw, -⟩ := hp
  refine ⟨m, hm, ?_⟩
  let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  have h1 : LinearIndependent ℝ ![w, V m] := by
    simpa using h _ ⟨m, w, 1, 1, 0, hm, one_pos, one_pos, hw, rfl⟩
  have h2 := h1.map' D.toLinearMap
    (LinearMap.ker_eq_bot.2 (hi.isImmersion.injective_mfderiv (by simp) m))
  have h3 : D.toLinearMap ∘ ![w, V m] = ![mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p
      (EuclideanSpace.single 1 (1 : ℝ)), D (V m)] := by
    funext l
    fin_cases l
    exacts [hw, rfl]
  exact h3 ▸ h2

include hi in
/-- The framed points of the boundary over a point, in terms of a curve in three-space. -/
theorem edgePoints_eq_of_mfderiv {v : S' → X} {p : S'} {m : SkeinCount.thickening F}
    (hm : i m = v p) {c : ℝ → R3} (hc : (m : R3) = c s) {b : ℝ} (hb : 0 < b)
    (h : (show E from mfderiv (𝓡 3) 𝓘(ℝ, E) i m (deriv c s)) =
      b • (show E from mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (EuclideanSpace.single 1 (1 : ℝ))))
    (V : R3 → R3) :
    edgePoints (E := E) i V v p = framedPointsOn c (fun s => V (c s)) {s} := by
  let D : R3 →L[ℝ] E := mfderiv (𝓡 3) 𝓘(ℝ, E) i m
  let x : E := mfderiv (𝓡∂ 2) 𝓘(ℝ, E) v p (EuclideanSpace.single 1 (1 : ℝ))
  have h2 : D (deriv c s) = b • x := h
  have hD : Injective D := hi.isImmersion.injective_mfderiv (by simp) m
  ext q
  constructor
  · rintro ⟨m', w, a, e', b', hm', ha, he', hw, rfl⟩
    obtain rfl : m' = m := hi.isEmbedding.injective (hm'.trans hm.symm)
    have h3 : deriv c s = b • w := hD (by
      rw [h2, map_smul]
      exact congrArg (b • ·) hw.symm)
    refine ⟨s, rfl, a / b, e', b' / b, div_pos ha hb, he', ?_⟩
    rw [h3, smul_smul, smul_smul, div_mul_cancel₀ _ hb.ne', div_mul_cancel₀ _ hb.ne', hc]
  · rintro ⟨s', rfl, a, e', b', ha, he', rfl⟩
    refine ⟨m, b⁻¹ • deriv c s', a * b, e', b' * b, hm, mul_pos ha hb, he', ?_, ?_⟩
    · refine (map_smul D _ _).trans ?_
      rw [h2]
      exact inv_smul_smul₀ hb.ne' x
    · rw [smul_smul, smul_smul, mul_assoc, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one, mul_one, hc]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [BorderedRiemannSurface S'] {n : ℕ} {γ : Fin n → ℝ → S} {j : Fin n}

include hi in
/-- **The framed points of the boundary** of a surface, seen through the boundary of another one. -/
theorem edgePoints_eq (hγ : IsBoundaryLoops γ) {K : Set S} (hK : IsOpen K) (hs : γ j s ∈ K)
    {e : S → S'} (he : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ e K)
    (ho : ∀ p ∈ K, (BorderedRiemannSurface.orientation S).PreservesAt
      (BorderedRiemannSurface.orientation S') e p)
    (hb : ∀ p ∈ K, p ∈ (𝓡∂ 2).boundary S → e p ∈ (𝓡∂ 2).boundary S') {v : S' → X}
    (hv : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ v) (V : R3 → R3) {c : ℝ → R3} (hc : DifferentiableAt ℝ c s)
    (hc' : ∀ᶠ s' in 𝓝 s, ∃ h, i ⟨c s', h⟩ = v (e (γ j s'))) :
    edgePoints (E := E) i V v (e (γ j s)) = framedPointsOn c (fun s => V (c s)) {s} := by
  obtain ⟨b, hb, hspeed⟩ := exists_mfderiv_eq_smul_of_boundary hγ hK hs he ho hb hv
  obtain ⟨m, hms, him, h1⟩ := exists_mfderiv_eq_velocity_of_eq hc
    (fun m _ => hi.contMDiff.mdifferentiable (by simp) m) hc'
  exact edgePoints_eq_of_mfderiv hi him hms hb (h1.trans hspeed) V

end BareCurves
