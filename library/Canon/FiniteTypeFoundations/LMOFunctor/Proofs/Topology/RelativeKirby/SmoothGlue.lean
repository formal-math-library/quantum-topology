/-
Two presentations of equivalent cobordisms glued onto one manifold.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.SmoothGlue.Smoothed
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.TangleUnique

/-!
# The glue between two presentations

Regular presentations with one speed of tangles that present equivalent cobordisms are glued onto
one manifold by exterior maps that agree along the tangles.

Route: the tangles are homeomorphic with boundary and tubes; the homeomorphism is capped by the
outside of the box and made smooth relative to the exterior and thin tubes of the arcs.
Departure: everything is relative to the boundary of the cube.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_gluings`
-/

open Set Filter Topology Metric Function
open Canon (SphereThree SpatialFramedLink toSphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

variable {g f k k' : ℕ}

/-- The point of the cube of a point of the box of width and height two. -/
private def toCube (p : ℝ × ℝ × ℝ) : Space := cubeShift.symm (spaceEquiv p)

/-- The point of the box of width and height two of a point of the cube. -/
private def ofCube (x : Space) : ℝ × ℝ × ℝ := spaceEquiv.symm (cubeShift x)

private theorem boxSphere_eq (p : ℝ × ℝ × ℝ) : boxSphere p = cubeSphere (toCube p) := by
  rw [cubeSphere, toCube, Homeomorph.apply_symm_apply]
  rfl

private theorem boxSphere_ofCube (x : Space) : boxSphere (ofCube x) = cubeSphere x := by
  rw [boxSphere, ofCube, ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem hasFDerivAt_toCube (p : ℝ × ℝ × ℝ) :
    HasFDerivAt toCube (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] Space) p :=
  (spaceEquiv.hasFDerivAt.add_const (-!₂[1, 0, 1] : Space) :)

private theorem hasFDerivAt_ofCube (x : Space) :
    HasFDerivAt ofCube (spaceEquiv.symm : Space →L[ℝ] ℝ × ℝ × ℝ) x :=
  (spaceEquiv.symm.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const (!₂[1, 0, 1] : Space)) :)

variable {S : FramedTangleB (g + f) k} {S' : FramedTangleB (g + f) k'}
  {B B' : BottomTopTangle g f} {K K' : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space} {J' : Fin k' → ℝ × ℂ → Space} {c ρ ρ' r : ℝ}

namespace IsRegularPresentation

private theorem toCube_arc (h : IsRegularPresentation S B K J c ρ) (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : toCube (S.arc (finSumFinEquiv a) t) = K a (t, 0) ∧
      ofCube (K a (t, 0)) = S.arc (finSumFinEquiv a) t := by
  rw [(h.soft.arc_core a t ht).2.1, toCube, ofCube,
    cubeShift_boxToCube h.soft.width h.soft.height, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨?_, rfl⟩
  rw [Homeomorph.symm_apply_eq, cubeShift_boxToCube h.soft.width h.soft.height]

/-- A map between the tubes carries the framing of an arc to that of the other, up to a positive
factor and the velocity. -/
private theorem exists_framing (h : IsRegularPresentation S B K J c ρ)
    (h' : IsRegularPresentation S' B' K' J' c ρ') {θ : Space → Space} (a : ArcIndex g f) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hd : DifferentiableAt ℝ θ (K a (t, 0)))
    (hθ : ∀ᶠ p in 𝓝 ((t, 0) : ℝ × ℂ), θ (K a p) = K' a p) :
    ∃ c' d : ℝ, 0 < c' ∧ fderiv ℝ (ofCube ∘ θ ∘ toCube) (S.arc (finSumFinEquiv a) t)
        (S.arcFrame (finSumFinEquiv a) t) =
      c' • S'.arcFrame (finSumFinEquiv a) t + d • deriv (S'.arc (finSumFinEquiv a)) t := by
  have hK : DifferentiableAt ℝ (K a) (t, 0) :=
    (h.soft.arc_core a t ht).1.self_of_nhds.differentiableAt (by simp)
  have hD : ∀ v, fderiv ℝ θ (K a (t, 0)) (fderiv ℝ (K a) (t, 0) v) = fderiv ℝ (K' a) (t, 0) v :=
    fun v => by
      rw [← Filter.EventuallyEq.fderiv_eq (f₁ := θ ∘ K a) hθ, fderiv_comp _ hd hK]
      rfl
  obtain ⟨c₁, d₁, hc₁, h₁⟩ := h.soft.fderiv_arc_framing a ht
  obtain ⟨c₂, d₂, hc₂, h₂⟩ := h'.soft.fderiv_arc_framing a ht
  have hv := hD (1, 0)
  have hw := hD (0, 1)
  rw [h.soft.fderiv_arc a ht, h'.soft.fderiv_arc a ht,
    boxToCubeLinear_eq h.soft.width h.soft.height,
    boxToCubeLinear_eq h'.soft.width h'.soft.height] at hv
  rw [h₁, h₂, boxToCubeLinear_eq h.soft.width h.soft.height,
    boxToCubeLinear_eq h.soft.width h.soft.height,
    boxToCubeLinear_eq h'.soft.width h'.soft.height,
    boxToCubeLinear_eq h'.soft.width h'.soft.height, map_add, map_smul, map_smul, hv,
    ← eq_sub_iff_add_eq] at hw
  refine ⟨c₁⁻¹ * c₂, c₁⁻¹ * (d₂ - d₁), mul_pos (inv_pos.2 hc₁) hc₂, ?_⟩
  have hc : fderiv ℝ (ofCube ∘ θ ∘ toCube) (S.arc (finSumFinEquiv a) t) =
      (spaceEquiv.symm : Space →L[ℝ] ℝ × ℝ × ℝ).comp ((fderiv ℝ θ (K a (t, 0))).comp
        (spaceEquiv : (ℝ × ℝ × ℝ) →L[ℝ] Space)) := by
    rw [← (h.toCube_arc a ht).1] at hd ⊢
    exact ((hasFDerivAt_ofCube _).comp _
      (hd.hasFDerivAt.comp _ (hasFDerivAt_toCube _))).fderiv
  rw [hc]
  show spaceEquiv.symm (fderiv ℝ θ (K a (t, 0)) (spaceEquiv (S.arcFrame (finSumFinEquiv a) t))) = _
  rw [ContinuousLinearEquiv.symm_apply_eq, ← smul_right_injective Space hc₁.ne' |>.eq_iff]
  simp only [hw, map_add, map_smul, smul_add, smul_smul, mul_inv_cancel_left₀ hc₁.ne']
  module

end IsRegularPresentation

/-- **The glue.**  Regular presentations with one speed of tangles presenting equivalent
cobordisms are glued onto one manifold by exterior maps that agree along the tangles. -/
theorem exists_gluings {C C' : Cobordism g f} (he : C.Equivalent C') (hC : B.Presents C)
    (hC' : B'.Presents C') (h : IsRegularPresentation S B K J c ρ)
    (h' : IsRegularPresentation S' B' K' J' c ρ') :
    ∃ (M : Canon.ClosedOrientedManifold 3) (L L₂ : SpatialFramedLink)
      (ψ ψ₂ : SphereThree → M.carrier) (θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      IsCirclesOf S L ∧ IsCirclesOf S' L₂ ∧ L.IsGluedBy M.orientation ψ ∧
      L₂.IsGluedBy M.orientation ψ₂ ∧ AgreeAlong S S' L L₂ ψ ψ₂ θ := by
  obtain ⟨F, hFp, -, hFt⟩ := BottomTopTangle.exists_homeomorph_of_presents he hC hC'
  obtain ⟨L, M, ψ, j, hL, hg⟩ := h.exists_capped
  obtain ⟨L₂, M', ψ', j', hL₂, hg'⟩ := h'.exists_capped
  obtain ⟨Θ, hext, htube⟩ := hg.exists_homeomorph hg' F hFp hFt
  obtain ⟨Φ, V, r, hΦo, hV, hBV, hΦV, hr0, hr, hr', hΦK⟩ :=
    h.exists_diffeomorph h' hL hL₂ hg hg' Θ hext htube
  obtain ⟨θ, -, -, hθ⟩ := h.exists_arcMap h' hr0 hr hr'
  refine ⟨M, L, L₂, ψ, Φ ∘ ψ', ofCube ∘ θ ∘ toCube, hL, hL₂, hg.glued,
    hg'.glued.comp_diffeomorph Φ hΦo, ?_, fun i t ht => ?_⟩
  · rw [h.soft.width, h.soft.height]
    filter_upwards [hV.mem_nhdsSet.2 hBV] with q hq using hΦV q hq
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨hθK, hθs⟩ := hθ a t ht
  have hpt : ofCube (θ (toCube (S.arc (finSumFinEquiv a) t))) = S'.arc (finSumFinEquiv a) t := by
    rw [(h.toCube_arc a ht).1, hθK.self_of_nhds, (h'.toCube_arc a ht).2]
  refine ⟨?_, hpt, h.exists_framing h' a ht (hθs.self_of_nhds.differentiableAt (by simp)) hθK⟩
  have hψ : ∀ᶠ x in 𝓝 (K a (t, 0)), Φ (ψ' (cubeSphere (θ x))) = ψ (cubeSphere x) := by
    rw [← h.map_nhds_arc a ht, eventually_map]
    filter_upwards [hθK, h.eventually_tube_or_outside h' hr0 hr hr' a ht] with p hp hp'
    rw [hp]
    rcases hp' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hΦK a p.1 h1 p.2 h2
    · rw [h2]
      exact (hΦV _ (hBV (cubeSphere_mem_boxExterior h1))).2.2
  have ht' : Tendsto toCube (𝓝 (S.arc (finSumFinEquiv a) t)) (𝓝 (K a (t, 0))) := by
    rw [← (h.toCube_arc a ht).1]
    exact (hasFDerivAt_toCube _).continuousAt
  filter_upwards [ht'.eventually hψ, ht'.eventually hθs] with p hp hps
  refine ⟨?_, ?_⟩
  · have h1 : ContDiff ℝ ∞ toCube := (spaceEquiv.contDiff.add contDiff_const :)
    have h2 : ContDiff ℝ ∞ ofCube :=
      (spaceEquiv.symm.contDiff.comp (contDiff_id.add contDiff_const) :)
    exact h2.contDiffAt.comp p (hps.comp p h1.contDiffAt)
  · rw [comp_apply, boxSphere_eq p, ← hp]
    exact congrArg (Φ ∘ ψ') (boxSphere_ofCube _)

end FiniteTypeFoundations.RelativeKirby

end
