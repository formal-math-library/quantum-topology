import Canon.CobordismGeneral.Generation.Proofs.Classes.CriticalOpen
import Canon.CobordismGeneral.Generation.Proofs.Legs.MorseReading

/-!
# The coordinates about a Morse centre are a critical frame chart

The points over vectors about the chosen point of a member are a frame chart there: their
derivative at the origin is a tangent vector with the given coordinates in the frame.  At a Morse
centre this chart is critical, its Hessian is the second derivative of the last time read in the
coordinates and its slopes are the derivatives of the lower times read there.

## Main results

* `CobordismGeneral.Generation.IsPatchedAround.isFrameChart_coordPoint`: the chart.
* `CobordismGeneral.Generation.HasMorseCentre.exists_chart_centre`: its data at a Morse centre.
-/

open CategoryTheory Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (value)
open CobordismGeneral.Sites (IsPatchOf frameCoords_combination)
open scoped ContDiff Topology

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

variable {n m : ℕ} {k₀ : Fin (n + 1) → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ a}
  {c : Canon.TopologicalSimplex a.len → Ambient (n + 1)}

/-- The coordinates about the chosen point of a point over a vector are the vector, also to first
order: the derivative of the points at the origin has the unit vectors as coordinates. -/
theorem IsPatchedAround.pointCoords_fibreDeriv (hσ : IsPatchedAround σ c)
    (s : Canon.TopologicalSimplex a.len) (v : Coord (n + 1)) :
    pointCoords σ c s
      (fibreDeriv (fun q ↦ projLinear (n + 1) (pointBound σ) (coordPoint σ c q)) (0, s) v) = v := by
  have h0 := hσ.zero_mem_coordDomain s
  have hd := ((pointCoords σ c s).hasFDerivAt.comp (0 : Coord (n + 1))
    (hσ.isSmoothAlongFibres_coordPoint.hasFDerivAt (q := (0, s)) h0)).sub_const
      (pointCoords σ c s (projLinear (n + 1) (pointBound σ) (c s)))
  have hev : (fun y : Coord (n + 1) ↦ y) =ᶠ[𝓝 0] fun y ↦
      pointCoords σ c s (projLinear (n + 1) (pointBound σ) (coordPoint σ c (y, s))) -
        pointCoords σ c s (projLinear (n + 1) (pointBound σ) (c s)) := by
    filter_upwards [(hσ.isOpen_coordDomain.preimage (Continuous.prodMk_left s)).mem_nhds h0]
      with y hy
    have e : coordAt σ c s (coordPoint σ c (y, s)) = y := (hσ.coordPoint_spec hy).2.1
    rw [← map_sub]
    exact e.symm
  exact congrArg (fun L : Coord (n + 1) →L[ℝ] Coord (n + 1) ↦ L v)
    ((hd.congr_of_eventuallyEq hev).unique (hasFDerivAt_id (0 : Coord (n + 1))))

/-- **The points over vectors are a frame chart** at the chosen point. -/
theorem IsPatchedAround.isFrameChart_coordPoint (hσ : IsPatchedAround σ c)
    (s : Canon.TopologicalSimplex a.len) :
    IsFrameChart (fibre σ.family.total s) (c s) (value σ ⟨(c s, s), hσ.mem s⟩).1 fun ξ ↦
      inclLinear (n + 1) (pointBound σ) (projLinear (n + 1) (pointBound σ)
        (coordPoint σ c (ξ, s))) := by
  have h0 := hσ.zero_mem_coordDomain s
  set sec := fun q ↦ projLinear (n + 1) (pointBound σ) (coordPoint σ c q)
  let E : Fin (n + 1) → Coord (n + 1) := fun j ↦ Pi.single j 1
  have hframe : frameMap E = ContinuousLinearMap.id ℝ (Coord (n + 1)) :=
    ContinuousLinearMap.ext fun ξ ↦ by simp [frameMap_apply, E, ← pi_eq_sum_univ']
  have hval : (pointValue σ c s).1 = (value σ ⟨(c s, s), hσ.mem s⟩).1 :=
    congrArg Prod.fst (pointValue_eq σ c (hσ.mem s))
  have hsec : inclLinear (n + 1) (pointBound σ) (sec (0, s)) = c s := by
    simp only [sec, hσ.coordPoint_zero]
    exact inclLinear_projLinear_pointBound (hσ.mem s)
  have hv : ∀ i, inclLinear (n + 1) (pointBound σ) (fibreDeriv sec (0, s) (E i)) =
      (value σ ⟨(c s, s), hσ.mem s⟩).1 i := by
    intro i
    obtain ⟨N, dom, φ, hφ⟩ := hσ.exists_patch
    obtain ⟨V, θ, hV, h0V, hθ, hall⟩ := hσ.exists_local_inverse hφ h0
    obtain ⟨-, hd, he, -⟩ := hall _ h0V
    have hd' : HasFDerivAt (fun y ↦ φ (θ (y, s), s))
        ((fibreDeriv φ (θ (0, s), s)).comp (fibreDeriv θ (0, s))) 0 :=
      HasFDerivAt.comp (g := fun x ↦ φ (x, s)) (0 : Coord (n + 1))
        (hφ.smooth.hasFDerivAt (q := (θ (0, s), s)) hd) (hθ.hasFDerivAt (q := (0, s)) h0V)
    let L := (projLinear (n + 1) (pointBound σ)).comp (inclLinear (n + 1) N)
    have hev : (fun y ↦ sec (y, s)) =ᶠ[𝓝 0] fun y ↦ L (φ (θ (y, s), s)) := by
      filter_upwards [(hV.preimage (Continuous.prodMk_left s)).mem_nhds h0V] with y hy
      change projLinear _ _ (coordPoint σ c (y, s)) = _
      rw [← (hall _ hy).2.2.1]
      rfl
    set t : Ambient (n + 1) := inclLinear (n + 1) N
      (fibreDeriv φ (θ (0, s), s) (fibreDeriv θ (0, s) (E i)))
    have ht : t ∈ verticalTangent σ.family.total (c s, s) := by
      rw [← show inclLinear (n + 1) N (φ (θ (0, s), s)) = c s from he.trans (hσ.coordPoint_zero s),
        ← inclPoint_eq (φ (θ (0, s), s), s), hφ.verticalTangent_eq hd]
      exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ _)
    have htd : fibreDeriv sec (0, s) (E i) = projLinear (n + 1) (pointBound σ) t :=
      DFunLike.congr_fun (hev.fderiv_eq.trans (L.hasFDerivAt.comp (0 : Coord (n + 1)) hd').fderiv) _
    have hvi : (pointValue σ c s).1 i ∈ verticalTangent σ.family.total (c s, s) := by
      rw [← (hσ.pointValue_fst s).2]
      exact Submodule.subset_span (mem_range_self i)
    rw [← hval, htd, inclLinear_projLinear_of_mem_tangent (hσ.mem s) ht]
    refine sub_eq_zero.1 ((hσ.isCoordSection_zero s).immersive 0 (by simp) _
      (Submodule.sub_mem _ ht hvi) ?_)
    have e₁ := hσ.pointCoords_fibreDeriv s (E i)
    have e₂ : pointCoords σ c s (projLinear (n + 1) (pointBound σ) ((pointValue σ c s).1 i)) =
        E i := by
      have := frameCoords_combination (hσ.pointValue_fst s).1 (E i)
      simpa [E, Pi.single_apply, pointCoords] using this
    rw [map_sub, map_sub, ← htd, e₁, e₂, sub_self]
  have h := isFrameChart_planeChart hσ.isSmoothAlongFibres_coordPoint hσ.isOpen_coordDomain h0
    (u := E) (S := fibre σ.family.total s) (fun e he ↦ by
      obtain ⟨hmem, -⟩ := hσ.coordPoint_spec he
      change inclLinear (n + 1) (pointBound σ) (sec (e, s)) ∈ fibre σ.family.total s
      rw [show inclLinear (n + 1) (pointBound σ) (sec (e, s)) = coordPoint σ c (e, s) from
        inclLinear_projLinear_pointBound hmem]
      exact hmem) hv
  rw [hsec] at h
  convert h using 1
  funext ξ
  simp [planeChart, hframe]

/-- **The data of the chart at a Morse centre.** It is critical; the Hessian is the second
derivative of the last time and the slopes are the derivatives of the lower times read in the
coordinates. -/
theorem HasMorseCentre.exists_chart_centre {k : ℕ} (h : HasMorseCentre σ c k)
    (s : Canon.TopologicalSimplex a.len) :
    ∃ c' : Coord (n + 1) → Ambient (n + 1),
      IsFrameChart (fibre σ.family.total s) (c s) (value σ ⟨(c s, s), (h.isCentre s).1⟩).1 c' ∧
      fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0 ∧
      ∀ lab : Fin (n + 1) → Coord (n + 1),
        (∀ v w, (criticalData c' lab).hessian v w =
          fibreDeriv (fibreDeriv (heightAt σ c)) (0, s) v w) ∧
        ∀ v (j : Fin n), (criticalData c' lab).slope v j.castSucc =
          fibreDeriv (lowerAt σ c) (0, s) v j := by
  have hσ := h.isPatchedAround
  refine ⟨_, hσ.isFrameChart_coordPoint s, ?_, fun lab ↦ ⟨fun v w ↦ ?_, fun v j ↦ ?_⟩⟩
  · change fderiv ℝ (fun ξ ↦ (coordPoint σ c (ξ, s)).2 (Fin.last n)) 0 = 0
    exact ((fderiv_sub_const ((c s).2 (Fin.last n))).symm.trans
      (show fderiv ℝ (fun y ↦ heightAt σ c (y, s)) 0 = 0 from h.isRowCriticalFamily.critical s))
  · rw [criticalData_eq_ofJet (hσ.isFrameChart_coordPoint s).contDiffAt_snd]
    change fderiv ℝ (fderiv ℝ fun η ↦ (coordPoint σ c (η, s)).2 (Fin.last n)) 0 v w =
      fderiv ℝ (fderiv ℝ fun y ↦ heightAt σ c (y, s)) 0 v w
    rw [show (fderiv ℝ fun y ↦ heightAt σ c (y, s)) =
      fderiv ℝ fun y ↦ (coordPoint σ c (y, s)).2 (Fin.last n) from
        funext fun y ↦ fderiv_sub_const ((c s).2 (Fin.last n))]
  · have hc : DifferentiableAt ℝ (fun ξ ↦ (coordPoint σ c (ξ, s)).2) 0 :=
      (hσ.isFrameChart_coordPoint s).contDiffAt_snd.differentiableAt (by simp)
    have hl : DifferentiableAt ℝ (fun y ↦ lowerAt σ c (y, s)) 0 :=
      (hσ.isSmoothAlongFibres_lowerAt.hasFDerivAt (q := (0, s))
        (hσ.zero_mem_coordDomain s)).differentiableAt
    change (fderiv ℝ (fun ξ ↦ (coordPoint σ c (ξ, s)).2) 0 v) j.castSucc =
      (fderiv ℝ (fun y ↦ lowerAt σ c (y, s)) 0 v) j
    have e₁ := congrArg (fun L : Coord (n + 1) →L[ℝ] ℝ ↦ L v) (fderiv_apply hc j.castSucc)
    have e₂ := congrArg (fun L : Coord (n + 1) →L[ℝ] ℝ ↦ L v) (fderiv_apply hl j)
    refine e₁.symm.trans (Eq.trans ?_ e₂)
    exact congrArg (fun L : Coord (n + 1) →L[ℝ] ℝ ↦ L v)
      (fderiv_sub_const ((c s).2 j.castSucc)).symm

end CobordismGeneral.Generation
