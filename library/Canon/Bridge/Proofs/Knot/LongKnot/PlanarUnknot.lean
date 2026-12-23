/-
Knots in a plane are unknotted.
-/
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.Other.Proofs.Lemmas.Knot.IsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.OneMaximum

/-!
# Knots in a plane

A knot in a horizontal plane through the origin is lifted by a height with one maximum, so it is an
unknot; the same holds for the vertical plane of the first and third coordinate.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Filter Real

namespace Canon.Knot

/-- A knot of the plane `z = 0` is an unknot. -/
theorem isUnknot_of_planar {K : Knot} (h : ∀ t, K.curve t 2 = 0) : K.1.IsUnknot := by
  set H : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u t => !₂[K.curve t 0, K.curve t 1, u * cos (2 * π * t)] with hH
  have hc := contDiff_euclidean.1 K.contDiff_curve
  have hHs : ContDiff ℝ ∞ (uncurry H) := contDiff_euclidean.2 fun i => by
    have := hc 0
    have := hc 1
    fin_cases i <;> simp [hH, Function.uncurry] <;> fun_prop
  have hmem : ∀ u, ∃ M : Knot, M.curve = H u := fun u => by
    have hs : ContDiff ℝ ∞ (H u) := hHs.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨Knot.ofCurve (H u) hs (fun t => ?_) (fun t e => K.deriv_curve_ne_zero t ?_)
      (fun a b e => K.coe_eq_of_curve_eq ?_), rfl⟩
    · simp [hH, K.periodic_curve t, mul_add, cos_add_two_pi]
    · have hd : ∀ i : Fin 3, ∀ f : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ f →
          HasDerivAt (fun s => f s i) (deriv f t i) t := fun i f hf =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
          (hf.differentiable (by simp) t).hasDerivAt
      ext i
      fin_cases i
      · have := (hd 0 _ K.contDiff_curve).unique ((hd 0 _ hs).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [hH]))
        simpa [e] using this
      · have := (hd 1 _ K.contDiff_curve).unique ((hd 1 _ hs).congr_of_eventuallyEq
          (Eventually.of_forall fun s => by simp [hH]))
        simpa [e] using this
      · have := (hd 2 _ K.contDiff_curve).unique
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall h))
        simpa using this
    · have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) e
      have h1 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) e
      simp [hH] at h0 h1
      ext i
      fin_cases i
      exacts [h0, h1, by simp [h]]
  obtain ⟨M, hM⟩ := hmem 1
  obtain ⟨M₀, hM₀⟩ := hmem 0
  have hK : K.type = M.type := by
    rw [← Knot.type_eq_of_family hHs (fun u _ => hmem u) hM₀ hM]
    refine Knot.type_eq_of_curve_eq (hM₀ ▸ funext fun t => ?_)
    ext i
    fin_cases i <;> simp [hH, h]
  have hf : Kontsevich.height ∘ M.curve = fun t => cos (2 * π * t) := by
    rw [hM]; funext t; simp [hH, Kontsevich.height]
  have hd : ∀ t, HasDerivAt (fun t => cos (2 * π * t)) (-(2 * π) * sin (2 * π * t)) t := fun t => by
    convert (hasDerivAt_cos _).comp t ((hasDerivAt_id' t).const_mul (2 * π)) using 1 <;>
      first | rfl | ring
  have hd2 : ∀ t, HasDerivAt (fun t => -(2 * π) * sin (2 * π * t))
      (-(2 * π) * (2 * π) * cos (2 * π * t)) t := fun t => by
    convert ((hasDerivAt_sin _).comp t ((hasDerivAt_id' t).const_mul (2 * π))).const_mul
      (-(2 * π)) using 1 <;> first | rfl | ring
  have hmorse : M.1.IsMorse := fun i s h1 h2 => by
    rw [show M.1.curve i = M.curve from M.curve_apply i, hf,
      show deriv (fun t => cos (2 * π * t)) = _ from funext fun t => (hd t).deriv] at h1 h2
    rw [(hd2 s).deriv] at h2
    have hs : sin (2 * π * s) = 0 := by simpa [pi_ne_zero] using h1
    have hcs : cos (2 * π * s) = 0 := by simpa [pi_ne_zero] using h2
    simpa [hs, hcs] using sin_sq_add_cos_sq (2 * π * s)
  have hone : M.numMaxima = 1 := by
    rw [Knot.numMaxima, hf, ncard_eq_one]
    refine ⟨0, eq_singleton_iff_unique_mem.2 ⟨⟨⟨le_rfl, one_pos⟩, ?_⟩, fun s ⟨⟨hs0, hs1⟩, hs⟩ => ?_⟩⟩
    · exact Eventually.of_forall fun t => by simp [cos_le_one]
    · have h0 := hs.deriv_eq_zero
      rw [(hd s).deriv, mul_eq_zero] at h0
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 (h0.resolve_left (by simp [pi_ne_zero]))
      have hn' : (n : ℝ) = 2 * s := mul_right_cancel₀ pi_ne_zero (by linarith)
      have a : (0 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ n by linarith)
      have b : n < 2 := by exact_mod_cast (show (n : ℝ) < 2 by linarith)
      interval_cases n
      · push_cast at hn'; linarith
      · exfalso
        obtain rfl : s = 1 / 2 := by push_cast at hn'; linarith
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hs
        have hε' : 0 < min ε 1 / 2 := by positivity
        have := hball (y := 1 / 2 + min ε 1 / 2) (by
          rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε']
          linarith [min_le_left ε 1])
        simp only [show 2 * π * (1 / 2 + min ε 1 / 2) = π * min ε 1 + π by ring,
          show 2 * π * (1 / 2) = π by ring, cos_pi, cos_add_pi] at this
        have hlt : cos (π * min ε 1) < cos 0 :=
          cos_lt_cos_of_nonneg_of_le_pi le_rfl
            (mul_le_of_le_one_right pi_pos.le (min_le_right _ _))
            (mul_pos pi_pos (by linarith [lt_min hε one_pos]))
        rw [cos_zero] at hlt
        linarith
  exact (Knot.type_eq_iff.1 hK).isIsotopicUnoriented.trans
    (isUnknot_of_numMaxima_eq_one hmorse hone)

/-- A knot of the plane `y = 0` is an unknot. -/
theorem isUnknot_of_vertical {K : Knot} (h : ∀ t, K.curve t 1 = 0) : K.1.IsUnknot := by
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos
    (Φ := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![1, 0, 0; 0, 0, -1; 0, 1, 0])
    (Ψ := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ) !![1, 0, 0; 0, 0, 1; 0, -1, 0])
    (ContinuousLinearMap.contDiff _) (ContinuousLinearMap.contDiff _)
    (fun x => by ext i; fin_cases i <;>
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    (fun x => by ext i; fin_cases i <;>
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
    (by rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.det,
      Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin,
      LinearMap.det_toLin, Matrix.det_fin_three]; simp)
  refine (K.isIsotopic_move ψ).isIsotopicUnoriented.trans (isUnknot_of_planar fun t => ?_)
  rw [move_curve_apply, hψ]
  simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, h]

end Canon.Knot
