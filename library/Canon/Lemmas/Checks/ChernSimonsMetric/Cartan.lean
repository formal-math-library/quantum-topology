/-
The Levi-Civita connection of an orthonormal frame from Cartan's structure equations.
-/
import Canon.Lemmas.Manifold.FrameForm
import Canon.Manifold.GravitationalChernSimons

/-!
# Cartan's structure equations determine the connection forms

The forms of the coframe of a frame `e` are `Checks.ChernSimonsMetric.coframe`.  A skew matrix `ω`
of one-forms with `dθ k = - ∑ j, ω k j ∧ θ j` is the matrix of the Levi-Civita connection of the
metric for which the frame is orthonormal.

## Main results

* `Checks.ChernSimonsMetric.frameConnectionEntry_eq_of_structure`
-/

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Checks.ChernSimonsMetric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- The `k`-th form of the coframe. -/
def coframe (k : Fin 3) : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  ofFrame he fun i _ => if i = k then 1 else 0

/-- The coframe gives the coefficients in the frame. -/
theorem coframe_apply (k : Fin 3) (x : M) (v : TangentSpace (𝓡 3) x) :
    coframe he k x ![v] = he.coeff k x v := by
  rw [coframe, ofFrame_apply]
  simp

/-- The differentials of the coframe are given by the structure functions. -/
theorem extDeriv_coframe (i j k : Fin 3) (x : M) :
    extDeriv (𝓡 3) (coframe he k) x ![e i x, e j x] = -structureFunction he i j k x := by
  have hd : ∀ (i : Fin 3) (c : ℝ), frameDeriv e i (fun _ : M => c) x = 0 := fun i c => by
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  rw [coframe, extDeriv_ofFrame_apply he (fun _ => contMDiff_const), hd, hd]
  simp

/-- **Cartan's structure equations determine the connection.** -/
theorem frameConnectionEntry_eq_of_structure
    {A : Fin 3 → Fin 3 → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {x : M}
    (hskew : ∀ k j v, A k j x ![v] = -A j k x ![v])
    (h : ∀ k i j, extDeriv (𝓡 3) (coframe he k) x ![e i x, e j x] =
      -(A k j x ![e i x] - A k i x ![e j x])) (k j : Fin 3) :
    frameConnectionEntry he k j x = A k j x := by
  have hc : ∀ i j k, structureFunction he i j k x = A k j x ![e i x] - A k i x ![e j x] :=
    fun i j k => by
      have h1 := h k i j
      rw [extDeriv_coframe, neg_inj] at h1
      exact h1
  have hcoeff : ∀ i, frameLeviCivitaCoeff he i j k x = A k j x ![e i x] := fun i => by
    rw [frameLeviCivitaCoeff, hc, hc, hc, hskew i k, hskew j i, hskew j k]
    ring
  obtain ⟨L, hL⟩ : ∃ L : TangentSpace (𝓡 3) x →ₗ[ℝ] ℝ, ∀ u, A k j x ![u] = L u :=
    ⟨((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 3) x) ℝ (0 : Fin 1)).symm
      (A k j x)).toLinearMap, fun u => congrArg (A k j x) (funext fun i => by fin_cases i; rfl)⟩
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, hL]
  have hv : v 0 = ∑ i, he.coeff i x (v 0) • e i x :=
    he.coeff_sum_eq (fun y => (show TangentSpace (𝓡 3) y from v 0)) (mem_univ x)
  show (∑ i, frameLeviCivitaCoeff he i j k x • he.coeff i x) (v 0) = _
  refine (LinearMap.sum_apply _ _ _).trans (Eq.trans ?_ (congrArg L hv).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← hL, ← hcoeff, smul_eq_mul, mul_comm]
  rfl

end Checks.ChernSimonsMetric

end
