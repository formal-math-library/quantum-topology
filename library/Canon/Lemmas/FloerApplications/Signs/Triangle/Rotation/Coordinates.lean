/-
The cyclic symmetry of the triangle in the coordinates of its three ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndFactors
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EndWeight
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.EndReparam
import Canon.Lemmas.FloerAnalysis.TRI.CornerRegion
import Canon.Lemmas.FloerAnalysis.TRI.PunctureCoordinate
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationRegion

/-!
# The cyclic symmetry of the triangle

The coordinate at the puncture is the automorphism `w ↦ 1 / (1 - w)` of the half plane, of order
three.  In the coordinates of the ends it is, up to errors that tend to zero exponentially, the
half turn from the end `t → -∞` to the end `t → +∞`, a half turn and translation from that end to
the middle corner, and a translation by `log 2 / π` from the middle corner to the end `t → -∞`.

## Main results

* `FarFloer.Signs.halfPlanePoint_cornerCoord`, `FarFloer.Signs.cornerCoord_iterate_three`: the
  automorphism.
* `FarFloer.Signs.exists_cornerCoord_left`, `FarFloer.Signs.exists_cornerCoord_right`,
  `FarFloer.Signs.exists_cornerCoord_corner`: the automorphism at the three ends.
* `FarFloer.Signs.hasFDerivWithinAt_cornerCoord`: its derivative up to the edges.
-/

open Set Complex FloerAnalysis FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FarFloer.ContactIndependence (halfPlanePoint cornerPoint one_lt_norm_halfPlanePoint
  norm_halfPlanePoint halfPlanePoint_cornerPoint add_one_ne_zero)
open scoped ContDiff Real Topology

noncomputable section

namespace FarFloer.Signs

/-- A point of the plane is determined by its half plane point and a window for its abscissa. -/
theorem eq_of_halfPlanePoint_eq {p q : ℝ × ℝ} (h : halfPlanePoint p = halfPlanePoint q)
    (hd : |p.1 - q.1| < 2) : p = q := by
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 h
  have hre := congrArg Complex.re hk
  have him := congrArg Complex.im hk
  simp at hre him
  have ht : p.2 = q.2 := by nlinarith [Real.pi_pos]
  have hs : p.1 - q.1 = 2 * (k : ℝ) := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linarith
  rw [hs, abs_mul, abs_two] at hd
  have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast (by linarith : |(k : ℝ)| < 1))
  exact Prod.ext (by rw [hk0] at hs; simp at hs; linarith) ht

/-- **The automorphism** is `w ↦ 1 / (1 - w)` on the half plane. -/
theorem halfPlanePoint_cornerCoord {p : ℝ × ℝ} (hp : p ∈ ContactIndependence.triangleStrip) :
    halfPlanePoint (cornerCoord p) = (1 - halfPlanePoint p)⁻¹ := by
  rw [← cornerExp_zero, ← cornerExp_zero]
  exact cornerExp_cornerCoord hp

/-- The automorphism keeps the triangle. -/
theorem mapsTo_cornerCoord : MapsTo cornerCoord ContactIndependence.triangleStrip
    ContactIndependence.triangleStrip :=
  fun _ hp => cornerCoord_mem_triangleStrip hp

/-- **It has order three.** -/
theorem cornerCoord_iterate_three {p : ℝ × ℝ} (hp : p ∈ ContactIndependence.triangleStrip) :
    cornerCoord (cornerCoord (cornerCoord p)) = p := by
  have h₁ := mapsTo_cornerCoord hp
  have h₂ := mapsTo_cornerCoord h₁
  have h₃ := mapsTo_cornerCoord h₂
  refine eq_of_halfPlanePoint_eq ?_ (abs_lt.2 ⟨by linarith [h₃.1.1.1, hp.1.1.2],
    by linarith [h₃.1.1.2, hp.1.1.1]⟩)
  rw [halfPlanePoint_cornerCoord h₂, halfPlanePoint_cornerCoord h₁, halfPlanePoint_cornerCoord hp]
  have h1 : 1 - halfPlanePoint p ≠ 0 := sub_ne_zero.2 (halfPlanePoint_ne_one hp).symm
  have h0 : halfPlanePoint p ≠ 0 := Complex.exp_ne_zero _
  have e : 1 - (1 - halfPlanePoint p)⁻¹ = -halfPlanePoint p / (1 - halfPlanePoint p) := by
    field_simp
    ring
  rw [e, inv_div, div_neg, sub_neg_eq_add]
  field_simp
  ring

/-- Late in the strip the half plane point tends to zero. -/
theorem endLimit_halfPlanePoint : EndLimit halfPlanePoint (fun _ => 0) 1 := by
  obtain ⟨T, δ, C, hδ, hb, hd⟩ :=
    (endLimit_inv_halfPlanePoint.comp_contDiff Complex.conjCLE.contDiff).exists_bounds
  have e : ∀ p : ℝ × ℝ, halfPlanePoint (Transverse.endMap 1 p) =
      Complex.conjCLE (halfPlanePoint (Transverse.endMap (-1) p))⁻¹ := fun p => by
    rw [Transverse.endMap_apply, Transverse.endMap_apply, inv_halfPlanePoint,
      ContactIndependence.halfPlanePoint_re_im]
    simp [← Complex.exp_conj, Complex.conj_ofReal]
  refine ⟨contDiffOn_const, T, δ, C, hδ, Transverse.hasBoundedDerivs_congr hb fun p _ => ?_,
    fun p hp => ?_⟩
  · simp only [Function.comp_apply, e]
  · simpa [e] using hd p hp

/-- A smooth function of a small quantity, divided by `iπ`, as a limit zero at an end. -/
theorem endLimit_log_one_add {f : ℝ × ℝ → ℂ} {σ : ℤˣ} (hf : EndLimit f (fun _ => 0) σ) (c : ℂ) :
    EndLimit (fun p => equivRealProdCLM (Complex.log (1 + c * f p) / (I * π))) (fun _ => 0) σ := by
  have hV : IsOpen {a : ℝ × ℂ | 1 + c * a.2 ∈ slitPlane} :=
    isOpen_slitPlane.preimage (by fun_prop)
  have hΦ : ContDiffOn ℝ ∞ (fun a : ℝ × ℂ => equivRealProdCLM (Complex.log (1 + c * a.2) / (I * π)))
      (Icc (0 : ℝ) 1 ×ˢ univ ∩ {a : ℝ × ℂ | 1 + c * a.2 ∈ slitPlane}) := fun a ha =>
    (equivRealProdCLM.contDiff.contDiffAt.comp a
      ((((contDiffAt_log (n := ∞) ha.2).restrict_scalars ℝ).comp a
        (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd))).div_const _)).contDiffWithinAt
  exact (hf.comp hV hΦ fun s _ => by simp [one_mem_slitPlane]).congr_limit fun s _ => by
    simp; rfl

/-- A number within one half of one has a logarithm of small argument and modulus. -/
theorem re_im_log_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    1 + z ≠ 0 ∧ |(equivRealProdCLM (Complex.log (1 + z) / (I * π))).1| ≤ 1 / 2 ∧
      |(equivRealProdCLM (Complex.log (1 + z) / (I * π))).2| ≤ Real.log 2 / π := by
  have hre : 1 / 2 ≤ (1 + z).re := by
    simp
    linarith [(abs_le.1 ((abs_re_le_norm z).trans hz)).1]
  have hne : 1 + z ≠ 0 := fun h => by simp [h] at hre; norm_num at hre
  refine ⟨hne, ?_, ?_⟩
  · show |(equivRealProd (Complex.log (1 + z) / (I * π))).1| ≤ 1 / 2
    rw [fst_equivRealProd_log, abs_div, abs_of_pos Real.pi_pos, div_le_iff₀ Real.pi_pos]
    linarith [abs_arg_le_pi_div_two_iff.2 ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans hre)]
  · show |(equivRealProd (Complex.log (1 + z) / (I * π))).2| ≤ Real.log 2 / π
    rw [snd_equivRealProd_log, abs_neg, abs_div, abs_of_pos Real.pi_pos,
      div_le_div_iff_of_pos_right Real.pi_pos]
    have h1 : 1 / 2 ≤ ‖1 + z‖ := hre.trans (re_le_norm _)
    have h2 : ‖1 + z‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [abs_le]
    constructor
    · rw [← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by linarith)
    · exact Real.log_le_log (norm_pos_iff.2 hne) (by linarith)

/-- The half plane point of a point moved by a logarithm divided by `iπ`. -/
theorem halfPlanePoint_add_log (p : ℝ × ℝ) {z : ℂ} (hz : z ≠ 0) :
    halfPlanePoint (p + equivRealProdCLM (Complex.log z / (I * π))) = halfPlanePoint p * z := by
  rw [halfPlanePoint, halfPlanePoint]
  conv_rhs => rw [← exp_log hz, ← Complex.exp_add]
  congr 1
  have hπ : I * (π : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
  have e : ((equivRealProdCLM (Complex.log z / (I * π))).1 : ℂ) +
      I * (equivRealProdCLM (Complex.log z / (I * π))).2 = Complex.log z / (I * π) := by
    refine Complex.ext ?_ ?_ <;> simp [equivRealProdCLM_apply]
  simp only [Prod.fst_add, Prod.snd_add, ofReal_add]
  linear_combination (I * π) * e + mul_div_cancel₀ (Complex.log z) hπ

/-- **The end `t → -∞`** goes to the end `t → +∞` by the half turn. -/
theorem exists_cornerCoord_left : ∃ e : ℝ × ℝ → ℝ × ℝ, ∃ T : ℝ, EndLimit e (fun _ => 0) (-1) ∧
    ∀ p ∈ strip, T ≤ -p.2 → p ∈ ContactIndependence.triangleStrip ∧
      cornerCoord p = -p + (1, 0) + e p := by
  refine ⟨fun p => -equivRealProdCLM (Complex.log (1 + (-1) * (halfPlanePoint p)⁻¹) / (I * π)), 1,
    ((endLimit_log_one_add endLimit_inv_halfPlanePoint (-1)).comp_contDiff
      contDiff_neg).congr_limit fun s _ => by simp, fun p hp ht => ?_⟩
  have hpt : p ∈ ContactIndependence.triangleStrip :=
    ⟨hp, fun h => by rw [mem_singleton_iff.1 h] at ht; norm_num at ht⟩
  refine ⟨hpt, ?_⟩
  set u := (halfPlanePoint p)⁻¹ with hu
  have hu2 : ‖-1 * u‖ ≤ 1 / 2 := by
    rw [hu, neg_one_mul, norm_neg, norm_inv, norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
    refine (Real.exp_le_exp.2 (show π * p.2 ≤ -1 by nlinarith [Real.two_le_pi])).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact Real.add_one_le_exp 1 |>.trans' (by norm_num)
  obtain ⟨hne, h1, -⟩ := re_im_log_one_add hu2
  have hmem := (mapsTo_cornerCoord hpt).1.1
  refine eq_of_halfPlanePoint_eq ?_ ?_
  · have hsum : -p + ((1 : ℝ), (0 : ℝ)) + -equivRealProdCLM (Complex.log (1 + -1 * u) / (I * π)) =
        -(p + equivRealProdCLM (Complex.log (1 + -1 * u) / (I * π))) + ((1 : ℝ), (0 : ℝ)) := by
      abel
    have hflip : ∀ q : ℝ × ℝ, halfPlanePoint (-q + ((1 : ℝ), (0 : ℝ))) =
        -(halfPlanePoint q)⁻¹ := fun q => by
      rw [halfPlanePoint, halfPlanePoint, ← Complex.exp_neg, ← neg_one_mul (cexp _),
        ← exp_pi_mul_I, ← Complex.exp_add]
      congr 1
      simp
      ring
    show halfPlanePoint (cornerCoord p) = halfPlanePoint _
    rw [hsum, hflip, halfPlanePoint_add_log p hne, halfPlanePoint_cornerCoord hpt, hu]
    have h0 : halfPlanePoint p ≠ 0 := Complex.exp_ne_zero _
    rw [← inv_neg]
    congr 1
    field_simp
    ring
  · simp only [Prod.fst_add, Prod.fst_neg]
    rw [abs_lt]
    constructor <;> linarith [hmem.1, hmem.2, hp.1.1, hp.1.2, (abs_le.1 h1).1, (abs_le.1 h1).2]

/-- **The end `t → +∞`** goes to the middle corner by a half turn and a translation. -/
theorem exists_cornerCoord_right : ∃ e : ℝ × ℝ → ℝ × ℝ, ∃ T : ℝ, EndLimit e (fun _ => 0) 1 ∧
    ∀ p ∈ strip, T ≤ p.2 → p ∈ ContactIndependence.triangleStrip ∧
      -p + (1, -(Real.log 2 / π)) + e p ∈ strip ∧
      (-p + (1, -(Real.log 2 / π)) + e p).2 < 0 ∧
      cornerCoord p = cornerPoint (-p + (1, -(Real.log 2 / π)) + e p) := by
  refine ⟨fun p => equivRealProdCLM (Complex.log (1 + (-1 / 2) * halfPlanePoint p) / (I * π)), 1,
    endLimit_log_one_add endLimit_halfPlanePoint _, fun p hp ht => ?_⟩
  have hpt : p ∈ ContactIndependence.triangleStrip :=
    ⟨hp, fun h => by rw [mem_singleton_iff.1 h] at ht; norm_num at ht⟩
  refine ⟨hpt, ?_⟩
  set w := halfPlanePoint p with hw
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hw, norm_halfPlanePoint, Real.exp_le_one_iff]
    nlinarith [Real.pi_pos]
  have hw2 : ‖-1 / 2 * w‖ ≤ 1 / 2 := by
    rw [norm_mul, show ‖(-1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linarith
  obtain ⟨hne, h1, h2⟩ := re_im_log_one_add hw2
  set Φ := -p + ((1 : ℝ), -(Real.log 2 / π)) +
    equivRealProdCLM (Complex.log (1 + -1 / 2 * w) / (I * π)) with hΦ
  have hw0 : w ≠ 0 := Complex.exp_ne_zero _
  have hwΦ : halfPlanePoint Φ = 1 - 2 / w := by
    rw [hΦ, halfPlanePoint_add_log _ hne]
    have : halfPlanePoint (-p + ((1 : ℝ), -(Real.log 2 / π))) = -2 / w := by
      have e2 : ((Real.exp (Real.log 2) : ℝ) : ℂ) = 2 := by
        rw [Real.exp_log two_pos]; norm_num
      rw [hw, halfPlanePoint, halfPlanePoint, ← e2, ofReal_exp, ← neg_one_mul (cexp _),
        ← exp_pi_mul_I, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      simp
      field_simp
      linear_combination (-Complex.log 2) * I_sq
    rw [this]
    field_simp
    ring
  have hΦs : Φ ∈ strip := by
    refine ⟨?_, mem_univ _⟩
    have hz : ((Φ.1 : ℂ) + Φ.2 * I).re ∈ Icc (0 : ℝ) 1 := by
      refine re_mem_of_im_exp_nonneg ?_ ?_ ?_
      · have e : cexp (π * I * (Φ.1 + Φ.2 * I)) = halfPlanePoint Φ := by
          rw [halfPlanePoint]
          ring_nf
        rw [e, hwΦ, sub_im, one_im, div_im]
        simp only [re_ofNat, im_ofNat, zero_mul, zero_div, zero_sub, neg_neg]
        exact div_nonneg (mul_nonneg zero_le_two (halfPlanePoint_im_nonneg hp)) (normSq_nonneg _)
      all_goals
        simp only [add_re, mul_re, ofReal_re, I_re, ofReal_im, I_im, mul_zero, zero_mul,
          sub_zero, add_zero, hΦ, Prod.fst_add, Prod.fst_neg]
        linarith [hp.1.1, hp.1.2, (abs_le.1 h1).1, (abs_le.1 h1).2]
    simpa using hz
  have hΦ2 : Φ.2 < 0 := by
    simp only [hΦ, Prod.snd_add, Prod.snd_neg]
    linarith [(abs_le.1 h2).2]
  refine ⟨hΦs, hΦ2, eq_of_halfPlanePoint_eq ?_ ?_⟩
  · rw [halfPlanePoint_cornerCoord hpt, halfPlanePoint_cornerPoint hΦ2, hwΦ]
    have h1w : 1 - w ≠ 0 := sub_ne_zero.2 (halfPlanePoint_ne_one hpt).symm
    rw [show (1 - 2 / w - 1) / (1 - 2 / w + 1) = (1 - w)⁻¹ by
      rw [show 1 - 2 / w + 1 = -(2 * (1 - w)) / w by field_simp; ring,
        show 1 - 2 / w - 1 = -2 / w by ring, div_div_div_cancel_right₀ hw0]
      field_simp]
  · have hm := (mapsTo_cornerCoord hpt).1.1
    have hm' := (cornerPoint_mem hΦs hΦ2).1.1.1
    rw [abs_lt]
    constructor <;> linarith [hm.1, hm.2, hm'.1, hm'.2]

/-- **The middle corner** goes to the end `t → -∞` by a translation. -/
theorem exists_cornerCoord_corner : ∃ e : ℝ × ℝ → ℝ × ℝ, ∃ T : ℝ, EndLimit e (fun _ => 0) (-1) ∧
    ∀ q ∈ strip, T ≤ -q.2 → cornerPoint q ∈ ContactIndependence.triangleStrip ∧
      cornerCoord (cornerPoint q) = q + (0, Real.log 2 / π) + e q := by
  refine ⟨fun q => equivRealProdCLM (Complex.log (1 + 1 * (halfPlanePoint q)⁻¹) / (I * π)), 1,
    endLimit_log_one_add endLimit_inv_halfPlanePoint 1, fun q hq ht => ?_⟩
  have hq2 : q.2 < 0 := by linarith
  have hpt := (cornerPoint_mem hq hq2).1
  refine ⟨hpt, ?_⟩
  set u := (halfPlanePoint q)⁻¹ with hu
  have hu2 : ‖1 * u‖ ≤ 1 / 2 := by
    rw [hu, one_mul, norm_inv, norm_halfPlanePoint, ← Real.exp_neg, neg_neg]
    refine (Real.exp_le_exp.2 (show π * q.2 ≤ -1 by nlinarith [Real.two_le_pi])).trans ?_
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), one_div, inv_inv]
    exact Real.add_one_le_exp 1 |>.trans' (by norm_num)
  obtain ⟨hne, h1, -⟩ := re_im_log_one_add hu2
  refine eq_of_halfPlanePoint_eq ?_ ?_
  · have ht2 : halfPlanePoint (q + ((0 : ℝ), Real.log 2 / π)) = halfPlanePoint q / 2 := by
      have e2 : ((Real.exp (Real.log 2) : ℝ) : ℂ) = 2 := by
        rw [Real.exp_log two_pos]; norm_num
      rw [halfPlanePoint, halfPlanePoint, ← e2, ofReal_exp, ← Complex.exp_sub]
      congr 1
      simp
      field_simp
      linear_combination Complex.log 2 * I_sq
    rw [halfPlanePoint_cornerCoord hpt, halfPlanePoint_cornerPoint hq2,
      halfPlanePoint_add_log _ hne, ht2, hu]
    have h0 : halfPlanePoint q ≠ 0 := Complex.exp_ne_zero _
    have h2 := add_one_ne_zero hq2
    rw [show 1 - (halfPlanePoint q - 1) / (halfPlanePoint q + 1) = 2 / (halfPlanePoint q + 1) by
      field_simp; ring, inv_div]
    field_simp
  · have hm := (mapsTo_cornerCoord hpt).1.1
    simp only [Prod.fst_add]
    rw [abs_lt]
    constructor <;> linarith [hm.1, hm.2, hq.1.1, hq.1.2, (abs_le.1 h1).1, (abs_le.1 h1).2]

/-- The derivative of the automorphism up to the edges. -/
theorem hasFDerivWithinAt_cornerCoord {p : ℝ × ℝ} (hp : p ∈ ContactIndependence.triangleStrip) :
    HasFDerivWithinAt cornerCoord (planeMul (cornerDeriv 0 (equivRealProdCLM.symm p))) strip p := by
  set z := equivRealProdCLM.symm p
  set g : ℂ → ℂ := fun z => 1 + I / π * (Complex.log (-I * (cornerExp 0 z - 1)) + π / 2 * I)
  obtain ⟨hre, hsz⟩ := equivRealProd_symm_mem hp
  have hne : cornerExp 0 z - 1 ≠ 0 := fun h => hsz (by simp [cornerSize, z, h])
  have hslit : -I * (cornerExp 0 z - 1) ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases (show 0 ≤ (cornerExp 0 z - 1).im by simpa using im_cornerExp_nonneg hre).lt_or_eq with
      h | h
    · exact Or.inl (by simpa using h)
    · refine Or.inr fun h0 => hne (Complex.ext ?_ h.symm)
      simp at h0 ⊢
      linarith
  have hd : HasDerivAt g (cornerDeriv 0 z) z := by
    have h : HasDerivAt (cornerExp 0) (cornerExp 0 z * (π * I)) z := by
      have e : cornerExp 0 = fun z => cexp (π * I * (z - 0)) := funext fun z => by simp [cornerExp]
      rw [e]
      simpa using! (((hasDerivAt_id z).sub_const (0 : ℂ)).const_mul (π * I : ℂ)).cexp
    refine (((((h.sub_const 1).const_mul (-I)).clog hslit).add_const _).const_mul
      (I / π : ℂ)).const_add 1 |>.congr_deriv ?_
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have hne' : (1 : ℂ) - cornerExp 0 z ≠ 0 := fun h => hne (by linear_combination -h)
    rw [cornerDeriv]
    field_simp
    linear_combination (cornerExp 0 z - cornerExp 0 z * cornerExp 0 z) * I_mul_I
  have he : ∀ x ∈ ContactIndependence.triangleStrip, cornerCoord x = holoMap g x := fun x hx => by
    obtain ⟨hr, hs⟩ := equivRealProd_symm_mem hx
    simp only [cornerCoord, holoMap, g, cornerMap]
    rw [log_eq_log_neg_I_mul (by simpa using im_cornerExp_nonneg hr)
      fun h => hs (by simp [cornerSize, h])]
  refine ((hasFDerivAt_holoMap hd).hasFDerivWithinAt).congr_of_eventuallyEq ?_ (he p hp)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hp.2)] with x hx hx0
  exact he x ⟨hx, hx0⟩

end FarFloer.Signs
