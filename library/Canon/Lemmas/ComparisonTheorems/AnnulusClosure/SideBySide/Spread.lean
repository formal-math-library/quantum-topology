/-
Maps of the thickened annulus that change the distance from the axis only.
-/
import Canon.Lemmas.Homfly.Annulus.Radial

/-!
# Changing the distance from the axis

The map `ComparisonTheorems.AnnulusClosure.spread ρ` takes the distance `r` from the vertical axis to
`ρ r` and keeps the angle and the height.

## Main results

* `ComparisonTheorems.AnnulusClosure.isEmbeddingPath_spread`: separated increasing families of distances
  give paths of embeddings of the thickened annulus into itself.
-/

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Set Homfly
open Homfly.Annulus (region axisDist radialMap mem_thickening_region_axisDist axisDist_mul_self)
open scoped ContDiff

/-- The map of three-space that takes the distance `r` from the vertical axis to `ρ r`, and keeps
the angle and the height. -/
def spread (ρ : ℝ → ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ρ (axisDist p) / axisDist p * p 0, ρ (axisDist p) / axisDist p * p 1, p 2]

/-- The image of a point at distance `r` from the axis is at distance `ρ r` from it. -/
theorem axisDist_spread {ρ : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < axisDist p)
    (h : 0 ≤ ρ (axisDist p)) : axisDist (spread ρ p) = ρ (axisDist p) := by
  rw [axisDist, show spread ρ p 0 * spread ρ p 0 + spread ρ p 1 * spread ρ p 1 =
      ρ (axisDist p) * ρ (axisDist p) by
    simp [spread]
    field_simp
    linear_combination -ρ (axisDist p) ^ 2 * axisDist_mul_self p]
  exact Real.sqrt_mul_self h

/-- Families of such maps are smooth off the axis. -/
theorem contDiffOn_spread {ρ : ℝ → ℝ → ℝ} (hρ : ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ q.1 q.2) :
    ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => spread (ρ q.1) q.2)
      (univ ×ˢ thickening region) := by
  intro q hq
  have hr : 0 < axisDist q.2 := by linarith [(mem_thickening_region_axisDist.1 hq.2).1]
  have h0 : q.2 0 * q.2 0 + q.2 1 * q.2 1 ≠ 0 := by
    rw [← axisDist_mul_self]
    positivity
  have hd : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => axisDist q.2) q :=
    ContDiffAt.sqrt (by fun_prop) h0
  have hφ : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) =>
      ρ q.1 (axisDist q.2) / axisDist q.2) q :=
    (hρ.contDiffAt.comp q (contDiffAt_fst.prodMk hd)).div hd hr.ne'
  refine ContDiffAt.contDiffWithinAt ((contDiffAt_piLp 2).2 fun i => ?_)
  fin_cases i
  · exact hφ.mul (by fun_prop)
  · exact hφ.mul (by fun_prop)
  · show ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 2) q
    fun_prop

/-- The Jacobian determinant: to first order the map is affine in the distance. -/
theorem det_fderiv_spread {ρ : ℝ → ℝ} {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : 0 < axisDist p)
    (hρ : HasDerivAt ρ a (axisDist p)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => fderiv ℝ (spread ρ) p (EuclideanSpace.single j (1 : ℝ))) =
      ρ (axisDist p) / axisDist p * a := by
  set b := ρ (axisDist p) - a * axisDist p with hb
  have hc : Continuous axisDist := by
    show Continuous fun q : EuclideanSpace ℝ (Fin 3) => Real.sqrt (q 0 * q 0 + q 1 * q 1)
    fun_prop
  have hO : {p | 0 < axisDist p} ∈ nhds p := (isOpen_lt continuous_const hc).mem_nhds hp
  have hr : DifferentiableAt ℝ (radialMap a b id) p :=
    (((Annulus.contDiffOn_radialMap (a := fun _ => a) (b := fun _ => b) (g := fun _ => id)
      contDiff_const contDiff_const contDiff_snd).comp ((contDiff_const (c := (0 : ℝ))).prodMk
        contDiff_id).contDiffOn (s := {p | 0 < axisDist p}) fun q hq => ⟨mem_univ _, hq⟩).contDiffAt
          hO).differentiableAt (by simp)
  have h0 : p 0 * p 0 + p 1 * p 1 ≠ 0 := by
    rw [← axisDist_mul_self]
    positivity
  have hd : DifferentiableAt ℝ axisDist p :=
    DifferentiableAt.sqrt (f := fun q : EuclideanSpace ℝ (Fin 3) => q 0 * q 0 + q 1 * q 1)
      (by fun_prop) h0
  have hψ : HasDerivAt (fun r => (ρ r - a * r - b) / r) 0 (axisDist p) := by
    refine (((hρ.sub ((hasDerivAt_id' _).const_mul a)).sub_const b).div (hasDerivAt_id' _)
      hp.ne').congr_deriv ?_
    simp [hb]
  have hw : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) =>
      (!₂[q 0, q 1, 0] : EuclideanSpace ℝ (Fin 3))) p := by
    refine (differentiableAt_piLp 2).2 fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  have hg := (hψ.comp_hasFDerivAt p hd.hasFDerivAt).smul hw.hasFDerivAt
  have e : fderiv ℝ (spread ρ) p = fderiv ℝ (radialMap a b id) p := by
    refine ((hr.hasFDerivAt.add hg).congr_of_eventuallyEq ?_).fderiv.trans ?_
    · filter_upwards [hO] with q hq
      have hq : axisDist q ≠ 0 := hq.ne'
      ext i
      fin_cases i <;> simp [spread, radialMap] <;> field_simp <;> ring
    · simp [hb]
  rw [e, Annulus.det_fderiv_radialMap hp (hasDerivAt_id _), hb]
  field_simp
  ring

/-- **Separated increasing families of distances** give paths of embeddings of the thickened annulus
into itself. -/
theorem isEmbeddingPath_spread {k : ℕ} {ρ : Fin k → ℝ → ℝ → ℝ}
    (hρ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => ρ i q.1 q.2)
    (hd : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r, 0 < deriv (ρ i u) r)
    (hm : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (1 : ℝ) 2, ρ i u r ∈ Ioo (1 : ℝ) 2)
    (hsep : ∀ i j, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1, ∀ r ∈ Ioo (1 : ℝ) 2, ∀ r' ∈ Ioo (1 : ℝ) 2,
      ρ i u r ≠ ρ j u r') : IsEmbeddingPath region region fun i u => spread (ρ i u) := by
  refine ⟨fun i => contDiffOn_spread (hρ i), fun u hu => ?_⟩
  have hpos : ∀ i, ∀ p ∈ thickening region, 0 < axisDist p ∧ axisDist p ∈ Ioo (1 : ℝ) 2 ∧
      axisDist (spread (ρ i u) p) = ρ i u (axisDist p) ∧ 0 < ρ i u (axisDist p) := fun i p hp => by
    have h := mem_thickening_region_axisDist.1 hp
    have h0 : 0 < axisDist p := by linarith [h.1]
    have h1 : 0 < ρ i u (axisDist p) := by linarith [(hm i u hu _ h).1]
    exact ⟨h0, h, axisDist_spread h0 h1.le, h1⟩
  refine ⟨fun i => ?_, fun i p hp => ?_, fun i j p hp q hq e => ?_, fun i p hp => ?_⟩
  · exact (contDiffOn_spread (hρ i)).comp ((contDiff_const (c := u)).prodMk contDiff_id).contDiffOn
      fun p hp => ⟨mem_univ _, hp⟩
  · obtain ⟨h0, -, -, h1⟩ := hpos i p hp
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos,
      det_fderiv_spread h0 (differentiableAt_of_deriv_ne_zero (hd i u hu _).ne').hasDerivAt]
    exact mul_pos (div_pos h1 h0) (hd i u hu _)
  · obtain ⟨h0, h1, h2, h3⟩ := hpos i p hp
    obtain ⟨h0', h1', h2', h3'⟩ := hpos j q hq
    have h4 : ρ i u (axisDist p) = ρ j u (axisDist q) := by rw [← h2, ← h2', e]
    obtain rfl : i = j := by
      by_contra hij
      exact hsep i j hij u hu _ h1 _ h1' h4
    have h5 := (strictMono_of_deriv_pos (hd i u hu)).injective h4
    have h6 := (div_pos h3 h0).ne'
    have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have e2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    simp only [spread, ← h5, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
    refine ⟨rfl, ?_⟩
    ext l
    fin_cases l
    exacts [mul_left_cancel₀ h6 e0, mul_left_cancel₀ h6 e1, e2]
  · obtain ⟨-, h1, h2, -⟩ := hpos i p hp
    rw [mem_thickening_region_axisDist, h2]
    exact hm i u hu _ h1

end ComparisonTheorems.AnnulusClosure
