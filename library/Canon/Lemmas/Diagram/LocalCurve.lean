/-
A smooth immersed plane curve is, near each of its points, a regular zero set.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Diagram.Plane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Local defining functions of an immersed plane curve

Near a point `c t₀` at which the smooth plane curve `c` has nonzero velocity, the part of the
curve with parameters close to `t₀` is the zero set of a smooth function with nonzero
differential.
-/

open Set Filter Topology
open scoped ContDiff

namespace Diagram.PlaneCurve

/-- The linear form `z ↦ v 0 * z 0 + v 1 * z 1` on the plane: the scalar product with `v`. -/
noncomputable def alongForm (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  v 0 • EuclideanSpace.proj 0 + v 1 • EuclideanSpace.proj 1

/-- The linear form `z ↦ planeDet v z` on the plane. -/
noncomputable def acrossForm (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  v 0 • EuclideanSpace.proj 1 - v 1 • EuclideanSpace.proj 0

/-- The value of the scalar product with `v`. -/
theorem alongForm_apply (v z : EuclideanSpace ℝ (Fin 2)) :
    alongForm v z = v 0 * z 0 + v 1 * z 1 := by
  simp [alongForm]

/-- The second linear form is the determinant with `v`. -/
theorem acrossForm_apply (v z : EuclideanSpace ℝ (Fin 2)) : acrossForm v z = planeDet v z := by
  simp [acrossForm, planeDet]

/-- A nonzero vector of the plane has positive square sum of coordinates. -/
theorem sq_add_sq_pos {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : 0 < v 0 ^ 2 + v 1 ^ 2 := by
  by_contra h
  have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  apply hv
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

/-- A vector of the plane on which the scalar product with `v ≠ 0` and the determinant with `v`
both vanish is zero. -/
theorem eq_zero_of_alongForm_eq_zero_of_planeDet_eq_zero {v w : EuclideanSpace ℝ (Fin 2)}
    (hv : v ≠ 0) (h1 : alongForm v w = 0) (h2 : planeDet v w = 0) : w = 0 := by
  have hpos := sq_add_sq_pos hv
  rw [alongForm_apply] at h1
  rw [planeDet] at h2
  have e0 : (v 0 ^ 2 + v 1 ^ 2) * w 0 = 0 := by linear_combination v 0 * h1 - v 1 * h2
  have e1 : (v 0 ^ 2 + v 1 ^ 2) * w 1 = 0 := by linear_combination v 1 * h1 + v 0 * h2
  have w0 : w 0 = 0 := (mul_eq_zero.1 e0).resolve_left hpos.ne'
  have w1 : w 1 = 0 := (mul_eq_zero.1 e1).resolve_left hpos.ne'
  ext i
  fin_cases i
  · simpa using w0
  · simpa using w1

/-- **A local defining function.**  Let `c` be a smooth curve in the plane with nonzero velocity
at the parameter `t₀`, and let `η > 0`.  For some `η'` with `0 < η' ≤ η`, on some open set `U`
that contains `c t₀` there is a smooth function `f` with nonzero differential at `c t₀` whose
zeros in `U` are exactly the points `c t` of `U` with `|t - t₀| < η'`. -/
theorem exists_local_definingFunction {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiff ℝ ∞ c)
    {t₀ : ℝ} (hd : deriv c t₀ ≠ 0) {η : ℝ} (hη : 0 < η) :
    ∃ (η' : ℝ) (U : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ),
      0 < η' ∧ η' ≤ η ∧ IsOpen U ∧ c t₀ ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f (c t₀) ≠ 0 ∧
      ∀ z ∈ U, f z = 0 ↔ ∃ t, |t - t₀| < η' ∧ c t = z := by
  set v : EuclideanSpace ℝ (Fin 2) := deriv c t₀
  have hpos := sq_add_sq_pos hd
  -- the curve read through the scalar product with its velocity
  set g : ℝ → ℝ := fun t => alongForm v (c t)
  have hgsmooth : ContDiff ℝ ∞ g := (alongForm v).contDiff.comp hc
  have hcd : HasDerivAt c v t₀ := ((hc.differentiable (by simp)) t₀).hasDerivAt
  have hgd : HasDerivAt g (alongForm v v) t₀ := (alongForm v).hasFDerivAt.comp_hasDerivAt t₀ hcd
  have hvv : alongForm v v = v 0 ^ 2 + v 1 ^ 2 := by rw [alongForm_apply]; ring
  have hgd' : deriv g t₀ ≠ 0 := by rw [hgd.deriv, hvv]; exact hpos.ne'
  obtain ⟨ε, hε, V, -, ψ, hψ, hψg⟩ :=
    IsotopyExtension.exists_local_inverse_of_deriv_ne_zero hgsmooth hgd'
  set η' : ℝ := min ε η
  have hη'pos : 0 < η' := lt_min hε hη
  set W : Set ℝ := g '' Metric.ball t₀ η'
  set U : Set (EuclideanSpace ℝ (Fin 2)) := alongForm v ⁻¹' interior W
  -- the points of `U` have their scalar product in the image of the short arc
  have key : ∀ z ∈ U, ∃ t, |t - t₀| < η' ∧ g t = alongForm v z ∧ ψ (alongForm v z) = t ∧
      alongForm v z ∈ V := by
    intro z hz
    obtain ⟨t, ht, hgt⟩ := interior_subset hz
    have ht' : |t - t₀| < η' := by simpa [Real.dist_eq] using ht
    have h := hψg t (lt_of_lt_of_le ht' (min_le_left _ _))
    exact ⟨t, ht', hgt, by rw [← hgt]; exact h.2, by rw [← hgt]; exact h.1⟩
  have hstrict : HasStrictDerivAt g (deriv g t₀) t₀ := hgsmooth.hasStrictDerivAt (by simp)
  have hmem : c t₀ ∈ U := by
    have h1 : W ∈ 𝓝 (g t₀) := by
      rw [← hstrict.map_nhds_eq hgd']
      exact image_mem_map (Metric.ball_mem_nhds t₀ hη'pos)
    exact mem_interior_iff_mem_nhds.2 h1
  have hUopen : IsOpen U := isOpen_interior.preimage (alongForm v).continuous
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => planeDet v (z - c (ψ (alongForm v z)))
  have hfsmooth : ContDiffOn ℝ ∞ f U := by
    have h1 : ContDiffOn ℝ ∞ (fun z => ψ (alongForm v z)) U :=
      hψ.comp (alongForm v).contDiff.contDiffOn fun z hz => by
        obtain ⟨t, -, -, -, h⟩ := key z hz
        exact h
    have h2 : ContDiffOn ℝ ∞ (fun z => z - c (ψ (alongForm v z))) U :=
      contDiffOn_id.sub (hc.comp_contDiffOn h1)
    have h3 : f = fun z => acrossForm v (z - c (ψ (alongForm v z))) := by
      funext z
      rw [acrossForm_apply]
    rw [h3]
    exact (acrossForm v).contDiff.comp_contDiffOn h2
  refine ⟨η', U, f, hη'pos, min_le_right _ _, hUopen, hmem, hfsmooth, ?_, ?_⟩
  · -- the differential does not vanish on the normal direction
    intro h0
    have hdiff : DifferentiableAt ℝ f (c t₀) :=
      (hfsmooth.contDiffAt (hUopen.mem_nhds hmem)).differentiableAt (by simp)
    have hF : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c t₀) := by
      rw [← h0]
      exact hdiff.hasFDerivAt
    set n : EuclideanSpace ℝ (Fin 2) := !₂[-v 1, v 0] with hn
    have hln : alongForm v n = 0 := by
      rw [alongForm_apply]
      simp [hn]
      ring
    have hmn : planeDet v n = v 0 ^ 2 + v 1 ^ 2 := by
      rw [planeDet]
      simp [hn]
      ring
    have hline : HasDerivAt (fun s : ℝ => c t₀ + s • n) n 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const n).const_add (c t₀)
    have hcomp : HasDerivAt (fun s : ℝ => f (c t₀ + s • n)) 0 0 := by
      have hF' : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
          ((fun s : ℝ => c t₀ + s • n) 0) := by simpa using hF
      simpa [Function.comp_def] using hF'.comp_hasDerivAt (0 : ℝ) hline
    have hval : (fun s : ℝ => f (c t₀ + s • n)) = fun s : ℝ => s * (v 0 ^ 2 + v 1 ^ 2) := by
      funext s
      have e1 : alongForm v (c t₀ + s • n) = g t₀ := by
        rw [map_add, map_smul, hln, smul_zero, add_zero]
      have e2 : ψ (g t₀) = t₀ := (hψg t₀ (by simpa using hε)).2
      show planeDet v (c t₀ + s • n - c (ψ (alongForm v (c t₀ + s • n)))) = _
      rw [e1, e2, add_sub_cancel_left, ← acrossForm_apply, map_smul, acrossForm_apply, hmn]
      rfl
    rw [hval] at hcomp
    have h2 : HasDerivAt (fun s : ℝ => s * (v 0 ^ 2 + v 1 ^ 2)) (v 0 ^ 2 + v 1 ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v 0 ^ 2 + v 1 ^ 2)
    exact hpos.ne' (h2.unique hcomp)
  · intro z hz
    obtain ⟨t, ht, hgt, hψt, -⟩ := key z hz
    constructor
    · intro hfz
      refine ⟨t, ht, ?_⟩
      have h1 : alongForm v (z - c t) = 0 := by
        rw [map_sub, ← hgt]
        exact sub_self _
      have h2 : planeDet v (z - c t) = 0 := by
        rw [← hψt]
        exact hfz
      exact (sub_eq_zero.1 (eq_zero_of_alongForm_eq_zero_of_planeDet_eq_zero hd h1 h2)).symm
    · rintro ⟨t', ht', rfl⟩
      have h := hψg t' (lt_of_lt_of_le ht' (min_le_left _ _))
      show planeDet v (c t' - c (ψ (alongForm v (c t')))) = 0
      rw [show ψ (alongForm v (c t')) = t' from h.2, sub_self]
      simp [planeDet]

end Diagram.PlaneCurve
