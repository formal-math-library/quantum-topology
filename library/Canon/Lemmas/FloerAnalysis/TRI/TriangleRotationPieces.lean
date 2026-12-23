/-
Rotated triangles stay in pieces.
-/
import Canon.Lemmas.FloerAnalysis.TRI.GaugeTransfer
import Canon.Lemmas.FloerAnalysis.TRI.TrianglePieces
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegion
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Pieces of rotated triangles

The strip form of a rotated triangle is the strip form read in the coordinate at the puncture.
This coordinate carries the lower end to the upper one, the upper end to the puncture and the
puncture to the lower end; the decay of a piece becomes a decay at the new ends, so the rotated
triangle is in a piece.  Smoothness off the vertices is kept as well, so both statements apply to
a triangle rotated twice.

## Main results

* `FloerAnalysis.contMDiffOn_rotateTriangle`: rotated triangles are smooth off the vertices.
* `FloerAnalysis.IsPieceTriangle.exists_rotate`: rotated triangles are in pieces.
-/

open Complex Set Filter Metric Topology
open HeegaardFloer (strip diskExtension)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

/-- The automorphism of the disc preserves the complement of the vertices. -/
theorem mapsTo_vertexShiftFun_puncturedTriangle :
    MapsTo vertexShiftFun puncturedTriangle puncturedTriangle := by
  intro z hz
  have hz1 := mem_closedBall_zero_iff.1 hz.1
  refine ⟨mem_closedBall_zero_iff.2 (norm_vertexShiftFun_le hz1), fun h => hz.2 ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, vertexShiftFun z = (vertexPoint k : ℂ) := by
    rcases h with h | h | h
    · exact ⟨2, by simpa [vertexPoint] using h⟩
    · exact ⟨1, by simpa [vertexPoint] using h⟩
    · exact ⟨0, by simpa [vertexPoint] using h⟩
  have he : (⟨z, hz.1⟩ : closedBall (0 : ℂ) 1) = vertexPoint (k + 1 + 1) := by
    rw [← vertexShift_iterate_three ⟨z, hz.1⟩,
      show vertexShift ⟨z, hz.1⟩ = vertexPoint k from Subtype.ext hk, vertexShift_vertexPoint,
      vertexShift_vertexPoint]
  have hval : z = (vertexPoint (k + 1 + 1) : ℂ) := congrArg Subtype.val he
  rw [hval]
  fin_cases k <;> simp [vertexPoint]

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- **A rotated triangle is smooth off the vertices.** -/
theorem contMDiffOn_rotateTriangle {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (rotateTriangle u)) puncturedTriangle := by
  have hd : ContDiffOn ℝ ∞ vertexShiftFun puncturedTriangle := by
    refine ContDiffOn.restrict_scalars ℝ (𝕜' := ℂ) ?_
    exact (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).div
      (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)) fun z hz =>
        vertexShift_den_ne_zero (mem_closedBall_zero_iff.1 hz.1)
  exact (hsm.comp hd.contMDiffOn mapsTo_vertexShiftFun_puncturedTriangle).congr fun z hz =>
    diskExtension_rotateTriangle u hz.1

end Smooth

/-- The exponential of the height in the coordinate at the puncture. -/
theorem exp_pi_mul_cornerCoord_snd {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    Real.exp (π * (cornerCoord p).2) = ‖cornerExp 0 (equivRealProdCLM.symm p) - 1‖ := by
  have h : (cornerCoord p).2 = (cornerMap 0 (equivRealProdCLM.symm p)).im := rfl
  rw [h, im_cornerMap, mul_div_cancel₀ _ Real.pi_ne_zero,
    Real.exp_log (norm_pos_iff.2 (sub_ne_zero.2 (cornerExp_ne_one hp)))]

/-- Far down the strip the height in the coordinate at the puncture is high. -/
theorem neg_snd_sub_one_le_cornerCoord_snd {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (ht : p.2 ≤ -2) :
    -p.2 - 1 ≤ (cornerCoord p).2 ∧ ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖ ≤ 2 := by
  have hE := norm_cornerExp_zero p
  set N := ‖cornerExp 0 (equivRealProdCLM.symm p)‖
  have hN : (2 : ℝ) ≤ N := by
    rw [hE]
    nlinarith [Real.add_one_le_exp (-(π * p.2)), Real.pi_gt_three]
  have hsub : N / 2 ≤ ‖cornerExp 0 (equivRealProdCLM.symm p) - 1‖ := by
    have := norm_sub_norm_le (cornerExp 0 (equivRealProdCLM.symm p)) 1
    rw [norm_one] at this
    linarith
  refine ⟨le_of_mul_le_mul_left ?_ Real.pi_pos, ?_⟩
  · rw [← Real.exp_le_exp, exp_pi_mul_cornerCoord_snd hp]
    refine le_trans ?_ hsub
    rw [show π * (-p.2 - 1) = -(π * p.2) + -π by ring, Real.exp_add, ← hE, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    rw [Real.exp_neg]
    exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp π, Real.pi_gt_three])
  · rw [cornerDeriv, norm_div, norm_sub_rev, div_le_iff₀ (by linarith)]
    linarith

/-- Far up the strip the point in the coordinate at the puncture is near the puncture, at the
distance of the exponential of the height. -/
theorem norm_cornerCoord_bounds {p : ℝ × ℝ} (hp : p ∈ triangleStrip) (ht : 1 ≤ p.2) :
    ‖cornerCoord p‖ ≤ Real.exp (-(π * p.2)) ∧ Real.exp (-(π * p.2)) ≤ 20 * ‖cornerCoord p‖ ∧
      Real.exp (-(π * p.2)) ≤ 1 / 4 ∧
      ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖ ≤ 2 * Real.exp (-(π * p.2)) := by
  have hN := norm_cornerExp_zero p
  have hc := cornerExp_cornerCoord hp
  have hne := cornerExp_ne_one hp
  set e := cornerExp 0 (equivRealProdCLM.symm p)
  set N := Real.exp (-(π * p.2))
  have hN4 : N ≤ 1 / 4 := by
    have : 4 ≤ Real.exp (π * p.2) := by
      nlinarith [Real.add_one_le_exp (π * p.2), Real.pi_gt_three]
    rw [show N = (Real.exp (π * p.2))⁻¹ from Real.exp_neg _, one_div]
    exact inv_anti₀ (by norm_num) this
  have hd1 : 3 / 4 ≤ ‖1 - e‖ := by
    have := norm_sub_norm_le (1 : ℂ) e
    rw [norm_one, hN] at this
    linarith
  have hd2 : ‖1 - e‖ ≤ 5 / 4 := (norm_sub_le _ _).trans (by rw [norm_one, hN]; linarith)
  set w := equivRealProdCLM.symm (cornerCoord p)
  set z : ℂ := π * I * w
  have hz : cornerExp 0 w = Complex.exp z := by simp [cornerExp, z]
  set δ := ‖Complex.exp z - 1‖ with hδdef
  have hδ : δ = N / ‖1 - e‖ := by
    rw [hδdef, ← hz, hc, ← hN, ← norm_div]
    congr 1
    field_simp [sub_ne_zero.2 (Ne.symm hne)]
    ring
  have hδ1 : δ ≤ 4 / 3 * N := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg e, mul_nonneg (norm_nonneg e) (sub_nonneg.2 hd1)]
  have hδ2 : 4 / 5 * N ≤ δ := by
    rw [hδ, le_div_iff₀ (by linarith)]
    nlinarith [norm_nonneg e, mul_nonneg (norm_nonneg e) (sub_nonneg.2 hd2)]
  have hnz : ‖z‖ = π * ‖w‖ := by simp [z, Real.norm_of_nonneg Real.pi_pos.le]
  have hwre : w.re ∈ Icc (0 : ℝ) 1 := by
    simpa [w, equivRealProdCLM_symm_apply] using (cornerCoord_fst_mem hp)
  have him : z.im = π * w.re := by simp [z]
  have hlog : Complex.log (1 + (Complex.exp z - 1)) = z := by
    rw [add_sub_cancel, Complex.log_exp] <;> rw [him] <;>
      nlinarith [hwre.1, hwre.2, Real.pi_pos]
  have hup : ‖z‖ ≤ 3 / 2 * δ := by
    conv_lhs => rw [← hlog]
    exact Complex.norm_log_one_add_half_le_self (by rw [← hδdef]; linarith)
  have hlow : δ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le (by linarith)
  have hqw : ‖cornerCoord p‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖cornerCoord p‖ := by
    simp only [w, equivRealProdCLM_symm_apply, Prod.norm_def, Real.norm_eq_abs]
    refine ⟨max_le ?_ ?_, (norm_le_abs_re_add_abs_im _).trans ?_⟩
    · simpa using abs_re_le_norm (((cornerCoord p).1 : ℂ) + (cornerCoord p).2 * I)
    · simpa using abs_im_le_norm (((cornerCoord p).1 : ℂ) + (cornerCoord p).2 * I)
    · simp only [re_coord, im_coord]
      linarith [le_max_left |(cornerCoord p).1| |(cornerCoord p).2|,
        le_max_right |(cornerCoord p).1| |(cornerCoord p).2|]
  have hw3 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (norm_nonneg w)
  have hw4 := mul_le_mul_of_nonneg_right Real.pi_le_four (norm_nonneg w)
  refine ⟨?_, ?_, hN4, ?_⟩
  · linarith
  · linarith
  · rw [cornerDeriv, norm_div, hN, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg e]

/-- Near the puncture the height in the coordinate at the puncture is low, by the logarithm of
the distance. -/
theorem exp_pi_mul_cornerCoord_snd_bounds {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hsmall : ‖p‖ < 1 / 16) :
    Real.exp (π * (cornerCoord p).2) ≤ 16 * ‖p‖ ∧
      ‖p‖ * ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖ ≤ 2 := by
  rw [exp_pi_mul_cornerCoord_snd hp]
  set w := equivRealProdCLM.symm p
  set z : ℂ := π * I * w
  have he : cornerExp 0 w = Complex.exp z := by simp [cornerExp, z]
  have hnz : ‖z‖ = π * ‖w‖ := by simp [z, Real.norm_of_nonneg Real.pi_pos.le]
  have hpw : ‖p‖ ≤ ‖w‖ ∧ ‖w‖ ≤ 2 * ‖p‖ := by
    simp only [w, equivRealProdCLM_symm_apply, Prod.norm_def, Real.norm_eq_abs]
    refine ⟨max_le ?_ ?_, (norm_le_abs_re_add_abs_im _).trans ?_⟩
    · simpa using abs_re_le_norm ((p.1 : ℂ) + p.2 * I)
    · simpa using abs_im_le_norm ((p.1 : ℂ) + p.2 * I)
    · simp only [re_coord, im_coord]
      linarith [le_max_left |p.1| |p.2|, le_max_right |p.1| |p.2|]
  have hw3 := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (norm_nonneg w)
  have hw4 := mul_le_mul_of_nonneg_right Real.pi_le_four (norm_nonneg w)
  have hz1 : ‖z‖ ≤ 1 / 2 := by linarith
  have hA : ‖Complex.exp z - 1‖ ≤ 2 * ‖z‖ := Complex.norm_exp_sub_one_le (by linarith)
  have hB : ‖z‖ / 2 ≤ ‖Complex.exp z - 1‖ := by
    have h := Complex.norm_exp_sub_one_sub_id_le (x := z) (by linarith)
    have h' := norm_sub_norm_le z (Complex.exp z - 1)
    rw [norm_sub_rev z] at h'
    nlinarith [norm_nonneg z, mul_nonneg (norm_nonneg z) (sub_nonneg.2 hz1)]
  refine ⟨by rw [he]; linarith, ?_⟩
  have hne : 0 < ‖1 - cornerExp 0 w‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (cornerExp_ne_one hp).symm)
  rw [cornerDeriv, norm_div, mul_div, div_le_iff₀ hne, he, norm_sub_rev]
  have hE2 : ‖Complex.exp z‖ ≤ 2 := by
    linarith [norm_sub_norm_le (Complex.exp z) 1, norm_one (α := ℂ)]
  nlinarith [norm_nonneg p, mul_nonneg (norm_nonneg p) (sub_nonneg.2 hE2)]

section Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The open strip lies in the strip without the origin. -/
theorem interior_strip_subset_triangleStrip : interior strip ⊆ triangleStrip :=
  puncturedStrip_zero ▸ Punctured.interior_strip_subset (C := ({0} : Finset ℝ))

/-- An inequality between functions that are continuous on the punctured strip holds on an open
set if it holds at its interior points. -/
theorem le_of_le_interior_strip {F G : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContinuousOn F triangleStrip) (hG : ContinuousOn G triangleStrip)
    (h : ∀ q ∈ U ∩ interior strip, F q ≤ G q) {p : ℝ × ℝ} (hp : p ∈ triangleStrip)
    (hpU : p ∈ U) : F p ≤ G p := by
  have hsub : U ∩ interior strip ⊆ triangleStrip := fun q hq =>
    interior_strip_subset_triangleStrip hq.2
  refine ContinuousWithinAt.closure_le ?_ ((hF p hp).mono hsub) ((hG p hp).mono hsub) h
  refine hU.inter_closure ⟨hpU, ?_⟩
  rw [strip, interior_prod_eq, closure_prod_eq, interior_Icc, interior_univ, closure_univ,
    closure_Ioo zero_ne_one]
  exact ⟨hp.1.1, trivial⟩

/-- At interior points the gradient of a rotated triangle is at most that of the triangle times
twice the derivative of the coordinate at the puncture. -/
theorem norm_fderivWithin_rotateTriangle_le {e : X → W}
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle) {p : ℝ × ℝ}
    (hp : p ∈ interior strip) :
    p ∈ triangleStrip ∧ ‖fderivWithin ℝ (e ∘ stripForm (rotateTriangle u)) strip p‖ ≤
      ‖fderivWithin ℝ (e ∘ stripForm u) strip (cornerCoord p)‖ *
        (2 * ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖) := by
  have hT := interior_strip_subset_triangleStrip
  have hz := mem_interior_strip_iff.1 hp
  have hqi : cornerCoord p ∈ interior strip :=
    mem_interior_strip_iff.2 (by rw [symm_cornerCoord]; exact mapsTo_cornerMap hz)
  have hm : strip ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 hp
  have hmq : strip ∈ 𝓝 (cornerCoord p) := mem_interior_iff_mem_nhds.1 hqi
  have hf : HasFDerivAt (e ∘ stripForm u) (fderiv ℝ (e ∘ stripForm u) (cornerCoord p))
      (cornerCoord p) :=
    (((contDiffOn_comp_stripForm he hsm).contDiffAt
      (mem_of_superset (isOpen_interior.mem_nhds hqi) hT)).differentiableAt (by simp)).hasFDerivAt
  have hc : HasFDerivAt cornerCoord
      (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p))) p :=
    hasFDerivAt_holoMap (hasDerivAt_cornerMap hz)
  have hev : e ∘ stripForm (rotateTriangle u) =ᶠ[𝓝 p] (e ∘ stripForm u) ∘ cornerCoord := by
    filter_upwards [isOpen_interior.mem_nhds hp] with q hq
    simp [stripForm_rotateTriangle u (hT hq)]
  refine ⟨hT hp, ?_⟩
  rw [fderivWithin_of_mem_nhds hm, fderivWithin_of_mem_nhds hmq, hev.fderiv_eq,
    (hf.comp p hc).fderiv]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (Punctured.norm_planeMul_le _) (norm_nonneg _))

/-- **A rotated triangle of a piece is in a piece.** -/
theorem IsPieceTriangle.exists_rotate {e : X → W} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e)
    {x y v : X} {K : ℝ} {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) puncturedTriangle)
    (h : IsPieceTriangle e x y v K u) (hK : 0 < K) :
    ∃ K₂ > 0, IsPieceTriangle e v x y K₂ (rotateTriangle u) := by
  have hsm' := contMDiffOn_rotateTriangle hsm
  set D := fun p => ‖fderivWithin ℝ (e ∘ stripForm (rotateTriangle u)) strip p‖
  have hDc : ContinuousOn D triangleStrip := by
    have hT : UniqueDiffOn ℝ triangleStrip :=
      ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ).inter isClosed_singleton.isOpen_compl
    exact (((contDiffOn_comp_stripForm he hsm').continuousOn_fderivWithin hT (by simp)).congr
      fun p hp => (fderivWithin_inter (isClosed_singleton.isOpen_compl.mem_nhds hp.2)).symm).norm
  have hrot := fun (p : ℝ × ℝ) (hp : p ∈ interior strip) =>
    norm_fderivWithin_rotateTriangle_le he hsm hp
  have hmem : ∀ z : ℝ × ℝ, z.1 ∈ Icc (0 : ℝ) 1 → z.2 ≠ 0 → z ∈ triangleStrip := fun z hz hne =>
    ⟨⟨hz, trivial⟩, fun h0 => hne (by rw [mem_singleton_iff.1 h0]; rfl)⟩
  refine exists_isPieceTriangle_of_bounds he hsm' ?_ ?_ ?_
  · -- the lower end is carried to the upper one
    set C := K * Real.exp (1 / K)
    have hexp : ∀ p ∈ triangleStrip, p.2 ≤ -2 →
        K * Real.exp (-(cornerCoord p).2 / K) ≤ C * Real.exp (1 / K * p.2) := fun p hp ht => by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
      rw [show 1 / K + 1 / K * p.2 = (1 + p.2) / K by ring]
      exact (div_le_div_iff_of_pos_right hK).2
        (by linarith [(neg_snd_sub_one_le_cornerCoord_snd hp ht).1])
    refine ⟨1 / K, by positivity, 4 * C, 3, by positivity, by norm_num, fun z hz => ?_⟩
    have ht : z.2 ≤ -3 := hz.2
    have hzT := hmem z hz.1 (by linarith)
    refine ⟨?_, ?_⟩
    · rw [stripForm_rotateTriangle u hzT]
      refine (h.dist_right_le _ (cornerCoord_mem_triangleStrip hzT) ?_).trans ?_
      · linarith [(neg_snd_sub_one_le_cornerCoord_snd hzT (by linarith)).1]
      · exact (hexp z hzT (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ C by positivity])
            (Real.exp_pos _).le)
    refine le_of_le_interior_strip (U := {q | q.2 < -2})
      (G := fun p => 4 * C * Real.exp (1 / K * p.2)) (isOpen_lt continuous_snd continuous_const)
      hDc (by fun_prop) (fun p hp => ?_) hzT (show z.2 < -2 by linarith)
    obtain ⟨hpT, hle⟩ := hrot p hp.2
    have hp2 : p.2 ≤ -2 := le_of_lt hp.1
    obtain ⟨hq, hκ⟩ := neg_snd_sub_one_le_cornerCoord_snd hpT hp2
    have hw : punctureWeight (cornerCoord p) = 1 := min_eq_right <| by
      have := norm_snd_le (cornerCoord p)
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self (cornerCoord p).2]
    have hg := h.norm_fderiv_le _ (cornerCoord_mem_triangleStrip hpT)
    rw [hw, one_mul, Real.one_rpow, mul_one, abs_of_nonneg (by linarith)] at hg
    calc D p ≤ K * Real.exp (-(cornerCoord p).2 / K) * (2 * 2) :=
          hle.trans (mul_le_mul hg (by linarith) (by positivity) (by positivity))
      _ ≤ C * Real.exp (1 / K * p.2) * (2 * 2) :=
          mul_le_mul_of_nonneg_right (hexp p hpT hp2) (by norm_num)
      _ = _ := by ring
  · -- the puncture is carried to the lower end
    set a := 1 / (π * K)
    have ha : 0 < a := by positivity
    set C := K * (16 : ℝ) ^ a
    have hlow : ∀ p ∈ triangleStrip, ‖p‖ < Real.exp (-4) / 16 →
        (cornerCoord p).2 ≤ -1 ∧ K * Real.exp ((cornerCoord p).2 / K) ≤ C * ‖p‖ ^ a ∧
          ‖p‖ * ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖ ≤ 2 := fun p hp hn => by
      obtain ⟨h1, h2⟩ := exp_pi_mul_cornerCoord_snd_bounds hp (hn.trans_le (by
        linarith [Real.exp_le_one_iff.2 (show (-4 : ℝ) ≤ 0 by norm_num)]))
      refine ⟨?_, ?_, h2⟩
      · have : π * (cornerCoord p).2 ≤ -4 := Real.exp_le_exp.1 (h1.trans (by linarith))
        nlinarith [Real.pi_le_four, Real.pi_pos]
      · rw [mul_assoc, ← Real.mul_rpow (by norm_num) (norm_nonneg p)]
        refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
          (Real.rpow_le_rpow (Real.exp_pos _).le h1 ha.le)) hK.le
        rw [← Real.exp_mul]
        congr 1
        simp only [a]
        field_simp
    have hε : Real.exp (-4) / 16 ≤ 1 := by
      linarith [Real.exp_le_one_iff.2 (show (-4 : ℝ) ≤ 0 by norm_num), Real.exp_pos (-4)]
    refine ⟨a, ha, Real.exp (-4) / 16, by positivity, hε, 4 * C, by positivity,
      fun z hzT hz => ?_⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨hq, hb, -⟩ := hlow z hzT hz
      rw [stripForm_rotateTriangle u hzT]
      refine ((h.dist_left_le _ (cornerCoord_mem_triangleStrip hzT) (by linarith)).trans hb).trans ?_
      exact mul_le_mul_of_nonneg_right (by nlinarith [show 0 ≤ C by positivity])
        (Real.rpow_nonneg (norm_nonneg z) a)
    refine le_of_le_interior_strip (U := {q : ℝ × ℝ | ‖q‖ < Real.exp (-4) / 16})
      (F := fun p => ‖p‖ * D p) (G := fun p => 4 * C * ‖p‖ ^ a)
      (isOpen_lt continuous_norm continuous_const) (continuous_norm.continuousOn.mul hDc)
      (continuous_const.mul (continuous_norm.rpow_const fun _ => Or.inr ha.le)).continuousOn
      (fun p hp => ?_) hzT hz
    obtain ⟨hpT, hle⟩ := hrot p hp.2
    obtain ⟨hq, hb, hκ⟩ := hlow p hpT hp.1
    have hw : punctureWeight (cornerCoord p) = 1 := min_eq_right <| by
      have := norm_snd_le (cornerCoord p)
      rw [Real.norm_eq_abs] at this
      linarith [neg_le_abs (cornerCoord p).2]
    have hg := h.norm_fderiv_le _ (cornerCoord_mem_triangleStrip hpT)
    rw [hw, one_mul, Real.one_rpow, mul_one, abs_of_nonpos (by linarith), neg_neg] at hg
    calc ‖p‖ * D p
        ≤ ‖p‖ * (K * Real.exp ((cornerCoord p).2 / K) *
          (2 * ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖)) :=
          mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right hg (by positivity)))
            (norm_nonneg p)
      _ = 2 * (K * Real.exp ((cornerCoord p).2 / K)) *
          (‖p‖ * ‖cornerDeriv 0 (equivRealProdCLM.symm p)‖) := by ring
      _ ≤ 2 * (C * ‖p‖ ^ a) * 2 := mul_le_mul (mul_le_mul_of_nonneg_left hb two_pos.le) hκ
          (by positivity) (by positivity)
      _ = _ := by ring
  · -- the upper end is carried to the puncture
    have hpow : ∀ p ∈ triangleStrip, 1 ≤ p.2 →
        K * punctureWeight (cornerCoord p) ^ (1 / K) ≤ K * Real.exp (-(1 / K) * p.2) :=
      fun p hp ht => by
        obtain ⟨h1, -, -, -⟩ := norm_cornerCoord_bounds hp ht
        refine mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow
          (punctureWeight_pos (cornerCoord_mem_triangleStrip hp).2).le
          ((min_le_left _ _).trans h1) (by positivity)).trans ?_) hK.le
        rw [← Real.exp_mul]
        refine Real.exp_le_exp.2 ?_
        have h3 := mul_le_mul_of_nonneg_right
          (show 1 ≤ π by linarith [Real.pi_gt_three]) (show 0 ≤ p.2 * (1 / K) by positivity)
        linarith
    refine ⟨1 / K, by positivity, 80 * K, 2, by positivity, by norm_num, fun z hz => ?_⟩
    have ht : 2 ≤ z.2 := hz.2
    have hzT := hmem z hz.1 (by linarith)
    refine ⟨?_, ?_⟩
    · rw [stripForm_rotateTriangle u hzT]
      refine ((h.dist_corner_le _ (cornerCoord_mem_triangleStrip hzT)).trans
        (hpow z hzT (by linarith))).trans ?_
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    refine le_of_le_interior_strip (U := {q | 1 < q.2})
      (G := fun p => 80 * K * Real.exp (-(1 / K) * p.2)) (isOpen_lt continuous_const continuous_snd)
      hDc (by fun_prop) (fun p hp => ?_) hzT (show 1 < z.2 by linarith)
    obtain ⟨hpT, hle⟩ := hrot p hp.2
    have hp2 : 1 ≤ p.2 := le_of_lt hp.1
    obtain ⟨h1, h2, h4, hκ⟩ := norm_cornerCoord_bounds hpT hp2
    have hw : punctureWeight (cornerCoord p) = ‖cornerCoord p‖ := min_eq_left (by linarith)
    have hg := (h.norm_fderiv_le _ (cornerCoord_mem_triangleStrip hpT)).trans
      ((mul_le_of_le_one_right (mul_nonneg hK.le (Real.rpow_nonneg
        (punctureWeight_pos (cornerCoord_mem_triangleStrip hpT).2).le _))
        (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.2 (abs_nonneg _)) hK.le))).trans (hpow p hpT hp2))
    rw [hw] at hg
    calc D p ≤ ‖fderivWithin ℝ (e ∘ stripForm u) strip (cornerCoord p)‖ *
          (2 * (2 * (20 * ‖cornerCoord p‖))) :=
          hle.trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _))
      _ = 80 * (‖cornerCoord p‖ *
          ‖fderivWithin ℝ (e ∘ stripForm u) strip (cornerCoord p)‖) := by ring
      _ ≤ 80 * (K * Real.exp (-(1 / K) * p.2)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = _ := by ring

end Pieces

end FloerAnalysis
