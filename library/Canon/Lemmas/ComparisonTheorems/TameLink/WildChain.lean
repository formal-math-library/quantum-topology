/-
A simple closed curve of the 3-sphere with infinitely many wild points.
-/
import Canon.Lemmas.ComparisonTheorems.TameLink.PeriodicArc
import Canon.Lemmas.ComparisonTheorems.TameLink.Unknotted

/-!
# A chain of wild arcs

The wild knot of `Canon.Lemmas.Knot.WildKnot` passes a great circle that it does not meet once.  Its
preimage under the universal covering `ℂ × ℝ` of the complement of this circle is a periodic arc.
Closed up by half a great circle it is a simple closed curve with infinitely many wild points, each
of which is a limit of unknotted points.  So this curve is no union of edges of a triangulation.

## Main results

* `ComparisonTheorems.TameLink.exists_isEmbedding_iUnion_edges_ne`: such a simple closed curve exists.
-/

open Set Topology Knot.WildKnot
open Knot.SphereTrefoil (pt zOne zTwo zOne_pt zTwo_pt zOne_smul zTwo_smul pt_zOne_zTwo
  continuous_zOne continuous_zTwo)

noncomputable section

namespace ComparisonTheorems.TameLink

/-! ### The universal covering of the complement of a great circle -/

/-- The point of the 3-sphere in the direction of `(w, exp (it))`. -/
def wind (p : ℂ × ℝ) : Sphere₃ := direction₄ (pt p.1 (Circle.exp p.2))

/-- The vector `(w, exp (it))` does not vanish. -/
theorem pt_exp_ne_zero (w : ℂ) (t : ℝ) : pt w (Circle.exp t) ≠ 0 := fun h => by
  have := congrArg zTwo h
  rw [zTwo_pt] at this
  exact (Circle.exp t).coe_ne_zero (this.trans (by simp [zTwo, Complex.ext_iff]))

/-- The map is continuous. -/
theorem continuous_wind : Continuous wind :=
  continuous_direction₄_comp (Knot.SphereTrefoil.continuous_pt continuous_fst
    (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd)))
    fun _ => pt_exp_ne_zero _ _

/-- A point of the sphere is its own direction. -/
theorem direction₄_coe (x : Sphere₃) : direction₄ x.1 = x := Subtype.ext <| by
  rw [coe_direction₄ (ne_zero_of_mem_unit_sphere x), mem_sphere_zero_iff_norm.1 x.2, inv_one,
    one_smul]

/-- The preimages of a point. -/
theorem wind_eq_iff {p : ℂ × ℝ} {x : Sphere₃} (hx : zTwo x.1 ≠ 0) :
    wind p = x ↔ p.1 = zOne x.1 / ‖zTwo x.1‖ ∧ (Circle.exp p.2 : ℂ) = zTwo x.1 / ‖zTwo x.1‖ := by
  constructor
  · rintro rfl
    have hn : (‖pt p.1 (Circle.exp p.2)‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (pt_exp_ne_zero _ _))
    rw [wind, coe_direction₄ (pt_exp_ne_zero _ _), zOne_smul, zTwo_smul, zOne_pt, zTwo_pt, norm_mul,
      Circle.norm_coe, mul_one, Complex.norm_real, norm_inv, norm_norm, Complex.ofReal_inv]
    constructor <;> field_simp
  · rintro ⟨h1, h2⟩
    have hn := inv_pos.2 (norm_pos_iff.2 hx)
    rw [wind, h1, h2, div_eq_inv_mul, div_eq_inv_mul, ← Complex.ofReal_inv,
      Knot.SphereTrefoil.pt_smul, pt_zOne_zTwo, direction₄_smul hn, direction₄_coe]

/-! ### The periodic arc over the wild knot -/

/-- Placed points of the open unit disc have a positive third coordinate. -/
theorem re_zTwo_place_pos {p : ℂ × ℝ} (hp : ‖p.1‖ < 1) : 0 < (zTwo (place p).1).re := by
  have hw : Complex.normSq p.1 < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hp two_ne_zero
  have h := norm_pos_iff.2 (stereo_add_ne_zero p.1 p.2)
  have hd : 0 < 1 + Complex.normSq p.1 := by linarith [Complex.normSq_nonneg p.1]
  rw [place, coe_direction₄ (stereo_add_ne_zero _ _), zTwo_smul, Complex.re_ofReal_mul]
  refine mul_pos (inv_pos.2 h) ?_
  simp only [zTwo, stereo, e₃]
  simp
  exact mul_pos (inv_pos.2 hd) (by linarith)

/-- The half great circle in complex coordinates. -/
theorem zTwo_semicircle (c : Circle) : zTwo (semicircle c).1 = Real.sqrt 2 * c := by
  apply Complex.ext <;> simp [zTwo, semicircle]

/-- The wild knot turns once about the great circle that it does not meet. -/
theorem zTwo_curve_div_mem_slitPlane (c : Circle) :
    zTwo (curve c).1 / c ∈ Complex.slitPlane := by
  rcases le_or_gt (c : ℂ).re 0 with hc | hc
  · rw [curve, if_pos hc, zTwo_semicircle, mul_div_cancel_right₀ _ c.coe_ne_zero]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  · rw [curve_of_pos hc]
    have h := re_zTwo_place_pos (p := line ((c : ℂ).im / (c : ℂ).re))
      ((Knot.Pattern.norm_knottedCoreCurve_snd_le _).trans_lt (by norm_num))
    rw [Complex.mem_slitPlane_iff]
    by_contra! hu
    rw [← div_mul_cancel₀ (zTwo _) c.coe_ne_zero, Complex.mul_re, hu.2, zero_mul, sub_zero] at h
    exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hu.1 hc.le)

/-- The second complex coordinate does not vanish on the wild knot. -/
theorem zTwo_curve_ne_zero (c : Circle) : zTwo (curve c).1 ≠ 0 := fun h => by
  simpa [h] using zTwo_curve_div_mem_slitPlane c

/-- The plane coordinate of the periodic arc. -/
def wildPlane : C(Circle, ℂ) where
  toFun c := zOne (curve c).1 / ‖zTwo (curve c).1‖
  continuous_toFun := by
    have h := continuous_subtype_val.comp continuous_curve
    exact (continuous_zOne.comp h).div
      (Complex.continuous_ofReal.comp (continuous_zTwo.comp h).norm)
      fun c => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (zTwo_curve_ne_zero c))

/-- The angle of the periodic arc, less the parameter. -/
def wildShift : C(Circle, ℝ) where
  toFun c := Complex.arg (zTwo (curve c).1 / c)
  continuous_toFun := continuous_iff_continuousAt.2 fun c =>
    (Complex.continuousAt_arg (zTwo_curve_div_mem_slitPlane c)).comp
      (f := fun c : Circle => zTwo (curve c).1 / (c : ℂ))
      ((continuous_zTwo.comp (continuous_subtype_val.comp continuous_curve)).div
        continuous_subtype_val Circle.coe_ne_zero).continuousAt

/-- The periodic arc over the wild knot. -/
abbrev wildArc : ℝ → ℂ × ℝ := periodicArc wildPlane wildShift

/-- The arc lies over the wild knot. -/
theorem wind_wildArc (s : ℝ) : wind (wildArc s) = curve (Circle.exp s) := by
  refine (wind_eq_iff (zTwo_curve_ne_zero _)).2 ⟨rfl, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (zTwo (curve (Circle.exp s)).1 / Circle.exp s)
  have hz := (Circle.exp s).coe_ne_zero
  have hn : (‖zTwo (curve (Circle.exp s)).1‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (zTwo_curve_ne_zero _))
  rw [norm_div, Circle.norm_coe, div_one] at h
  change (Circle.exp (s + Complex.arg (zTwo (curve (Circle.exp s)).1 / Circle.exp s)) : ℂ) = _
  rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp (Complex.arg _)]
  field_simp at h ⊢
  linear_combination h

/-- The arc is injective. -/
theorem injective_wildArc : Function.Injective wildArc := fun s s' h => by
  have h1 : Circle.exp s = Circle.exp s' := injective_curve <| by
    rw [← wind_wildArc, ← wind_wildArc, h]
  simpa [periodicArc, h1] using congrArg Prod.snd h

/-- The arc consists of all points over the wild knot. -/
theorem mem_range_wildArc_iff {p : ℂ × ℝ} : p ∈ range wildArc ↔ wind p ∈ carrier := by
  rw [← range_curve]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (wind_wildArc s).symm⟩
  · rintro ⟨c, hc⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective c
    have h := (wind_eq_iff (zTwo_curve_ne_zero _)).1 hc.symm
    have h' := (wind_eq_iff (zTwo_curve_ne_zero _)).1 (wind_wildArc s)
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective (h.2.trans h'.2.symm))
    have he : Circle.exp (s + m * (2 * Real.pi)) = Circle.exp s := Circle.exp_eq_exp.2 ⟨m, rfl⟩
    refine ⟨s + m * (2 * Real.pi), Prod.ext ?_ ?_⟩
    · rw [h.1, wildArc, periodicArc, he]
      rfl
    · rw [hm, wildArc, periodicArc, periodicArc, he]
      ring

/-! ### The closed curve -/

/-- The periodic arc, closed up by the half great circle. -/
def chain : Set Sphere₃ := range (closedArc wildPlane wildShift)

/-- The half great circle is part of the closed curve. -/
theorem halfCircle_subset_chain : halfCircle ⊆ chain := by
  rw [chain, range_closedArc]
  exact subset_union_right

/-- A placed point is on the closed curve when it lies over the wild knot. -/
theorem place_mem_chain_iff {p : ℂ × ℝ} : place p ∈ chain ↔ wind p ∈ carrier := by
  rw [chain, range_closedArc, ← mem_range_wildArc_iff]
  constructor
  · rintro (⟨q, hq, hqp⟩ | h)
    · rwa [← injective_place hqp]
    · exact absurd h (coords_place p).1
  · exact fun h => .inl ⟨p, h, rfl⟩

/-- The coordinates of a point off the half great circle. -/
def coords (x : Sphere₃) : ℂ × ℝ := (planeCoord x.1, heightCoord x.1)

/-- The half great circle is closed. -/
theorem isClosed_halfCircle : IsClosed halfCircle :=
  isClosed_le ((continuous_rad.comp continuous_subtype_val).add
    ((PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val)) continuous_const

/-- The coordinates are continuous off the half great circle. -/
theorem continuousOn_coords : ContinuousOn coords halfCircleᶜ := by
  have hco (i : Fin 4) : ContinuousOn (fun x : Sphere₃ => x.1 i) halfCircleᶜ :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).continuousOn
  have hr : ContinuousOn (fun x : Sphere₃ => rad x.1) halfCircleᶜ :=
    (continuous_rad.comp continuous_subtype_val).continuousOn
  refine ContinuousOn.prodMk ?_ ((hco 3).div hr fun x hx => (rad_pos_of_notMem hx).ne')
  exact (Complex.equivRealProdCLM.symm.continuous.comp_continuousOn ((hco 0).prodMk (hco 1))).div
    (Complex.continuous_ofReal.comp_continuousOn (hr.add (hco 2)))
    fun x hx => Complex.ofReal_ne_zero.2 (show 0 < rad x.1 + x.1 2 from not_le.1 hx).ne'

/-- The map of the complement of the closed curve to the complement of the wild knot. -/
def unwind : C(↥chainᶜ, ↥carrierᶜ) where
  toFun x := ⟨wind (coords x), fun h => x.2 <| by
    rw [← place_coords fun hx => x.2 (halfCircle_subset_chain hx)]
    exact place_mem_chain_iff.2 h⟩
  continuous_toFun := (continuous_wind.comp (continuousOn_coords.comp_continuous
    continuous_subtype_val fun (x : ↥chainᶜ) hx => x.2 (halfCircle_subset_chain hx))).subtype_mk _

/-- The wild knot is knotted at its pole. -/
theorem not_isUnknottedAt_pole : ¬ IsUnknottedAt carrier pole := by
  rintro ⟨O, hO, hcomm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 / ε))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : 2 / ε < n := (le_max_right _ _).trans_lt hn
  have hin (p : ℂ × ℝ) (hp : (n : ℝ) ≤ p.2) : place p ∈ O := by
    refine hball ((dist_place_pole_le (hn1.le.trans hp)).trans_lt ?_)
    rw [div_lt_comm₀ (by linarith) hε]
    exact hn2.trans_le hp
  refine not_homotopic_map_loops n (homotopic_trans_comm_of_map ⟨collapse, continuous_collapse⟩
    (hcomm _ ((loopP n).map continuous_placeCompl) ((loopQ n).map continuous_placeCompl)
      (fun s => hin _ (le_height_loops n s).1) fun s => hin _ (le_height_loops n s).2)
    (fun s => collapse_placeCompl _) fun s => collapse_placeCompl _)

/-! ### The wild points -/

/-- The angles at which the arc passes the pole of the wild knot. -/
def wildAngle (n : ℕ) : ℝ := Real.pi / 2 + n * (2 * Real.pi)

/-- These angles are all the quarter turn. -/
theorem coe_exp_wildAngle_add (n : ℕ) (t : ℝ) :
    (Circle.exp (wildAngle n + t) : ℂ) = Complex.I * Circle.exp t := by
  have h : Circle.exp (wildAngle n) = Circle.exp (Real.pi / 2) :=
    Circle.exp_eq_exp.2 ⟨n, by simp [wildAngle]⟩
  rw [Circle.exp_add, Circle.coe_mul, h, Circle.coe_exp]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

/-- The inverse of `wind` near the pole that takes the angle `wildAngle n`. -/
def nearPole (n : ℕ) (x : Sphere₃) : ℂ × ℝ :=
  (zOne x.1 / ‖zTwo x.1‖, wildAngle n + Complex.arg (zTwo x.1 / Complex.I))

/-- It is an inverse. -/
theorem wind_nearPole (n : ℕ) {x : Sphere₃} (hx : zTwo x.1 ≠ 0) : wind (nearPole n x) = x := by
  refine (wind_eq_iff hx).2 ⟨rfl, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I (zTwo x.1 / Complex.I)
  have hn : (‖zTwo x.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  have hI := Complex.I_ne_zero
  rw [norm_div, Complex.norm_I, div_one] at h
  rw [nearPole, coe_exp_wildAngle_add, Circle.coe_exp]
  field_simp at h ⊢
  linear_combination h

/-- The second complex coordinate of the pole. -/
theorem zTwo_pole : zTwo pole.1 / Complex.I = Real.sqrt 2 := by
  rw [div_eq_iff Complex.I_ne_zero]
  apply Complex.ext <;> simp [zTwo, pole, e₃]

/-- The inverse takes the pole to a point of the axis. -/
theorem nearPole_pole (n : ℕ) : nearPole n pole = (0, wildAngle n) := by
  rw [nearPole, zTwo_pole, Complex.arg_ofReal_of_nonneg (Real.sqrt_nonneg 2), add_zero]
  congr 1
  rw [div_eq_zero_iff]
  left
  apply Complex.ext <;> simp [zOne, pole, e₃]

/-- The inverse is continuous at the pole. -/
theorem eventually_continuousAt_nearPole (n : ℕ) :
    ∀ᶠ x in 𝓝 pole, zTwo x.1 ≠ 0 ∧ ContinuousAt (nearPole n) x := by
  have h2 : Continuous fun x : Sphere₃ => zTwo x.1 := continuous_zTwo.comp continuous_subtype_val
  have h : ∀ᶠ x : Sphere₃ in 𝓝 pole, zTwo x.1 / Complex.I ∈ Complex.slitPlane := by
    refine (h2.div_const _).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
    change zTwo pole.1 / Complex.I ∈ Complex.slitPlane
    rw [zTwo_pole]
    exact Complex.ofReal_mem_slitPlane.2 (by positivity)
  filter_upwards [h] with x hx
  have h0 : zTwo x.1 ≠ 0 := fun h0 => by simp [h0] at hx
  refine ⟨h0, ContinuousAt.prodMk ?_ (continuousAt_const.add ?_)⟩
  · exact (continuous_zOne.comp continuous_subtype_val).continuousAt.div
      (Complex.continuous_ofReal.comp h2.norm).continuousAt
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0))
  · exact (Complex.continuousAt_arg hx).comp (f := fun x : Sphere₃ => zTwo x.1 / Complex.I)
      (h2.div_const _).continuousAt

/-- The coordinates of a placed point. -/
theorem coords_place' (p : ℂ × ℝ) : coords (place p) = p :=
  Prod.ext (coords_place p).2.1 (coords_place p).2.2

/-- **Wild points.** The closed curve is knotted at each of the points over the pole. -/
theorem not_isUnknottedAt_place (n : ℕ) : ¬ IsUnknottedAt chain (place (0, wildAngle n)) := by
  rintro ⟨O, hO, hcomm⟩
  have hc := eventually_continuousAt_nearPole n
  have hO' : ∀ᶠ x in 𝓝 pole, place (nearPole n x) ∈ O :=
    (continuous_place.continuousAt.comp hc.self_of_nhds.2).eventually
      (by rwa [Function.comp_apply, nearPole_pole])
  refine not_isUnknottedAt_pole ⟨_, hc.and hO', fun y a b ha hb => ?_⟩
  have hmem (x : ↥carrierᶜ) (hx : zTwo x.1.1 ≠ 0) : place (nearPole n x.1) ∈ chainᶜ := fun h =>
    x.2 (wind_nearPole n hx ▸ place_mem_chain_iff.1 h)
  have hy : zTwo y.1.1 ≠ 0 := by simpa using (ha 0).1.1
  let lift (c : Path y y) (hc : ∀ s, (zTwo (c s).1.1 ≠ 0 ∧ ContinuousAt (nearPole n) (c s).1) ∧
      place (nearPole n (c s).1) ∈ O) : Path (⟨_, hmem y hy⟩ : ↥chainᶜ) ⟨_, hmem y hy⟩ :=
    { toFun := fun s => ⟨_, hmem (c s) (hc s).1.1⟩
      continuous_toFun := Continuous.subtype_mk (continuous_place.comp
        (continuous_iff_continuousAt.2 fun s => (hc s).1.2.comp (f := fun s => (c s).1)
          (continuous_subtype_val.comp c.continuous).continuousAt)) _
      source' := by simp
      target' := by simp }
  refine homotopic_trans_comm_of_map unwind (hcomm _ (lift a ha) (lift b hb) (fun s => (ha s).2)
    fun s => (hb s).2) (fun s => Subtype.ext ?_) fun s => Subtype.ext ?_
  · exact (congrArg wind (coords_place' _)).trans (wind_nearPole n (ha s).1.1)
  · exact (congrArg wind (coords_place' _)).trans (wind_nearPole n (hb s).1.1)

/-! ### Unknotted points -/

/-- The sheet of the covering over the open half of the sphere around the half great circle. -/
def sheet (n : ℕ) : Set Sphere₃ :=
  halfCircleᶜ ∩ coords ⁻¹' (univ ×ˢ Ioo (wildAngle n) (wildAngle n + Real.pi))

/-- The sheet is open. -/
theorem isOpen_sheet (n : ℕ) : IsOpen (sheet n) :=
  continuousOn_coords.isOpen_inter_preimage isClosed_halfCircle.isOpen_compl
    (isOpen_univ.prod isOpen_Ioo)

/-- The half great circle in complex coordinates. -/
theorem mem_halfCircle_iff {x : Sphere₃} :
    x ∈ halfCircle ↔ zOne x.1 = 0 ∧ (zTwo x.1).re ≤ 0 := by
  have h0 : zOne x.1 = 0 ↔ x.1 0 = 0 ∧ x.1 1 = 0 := by simp [zOne, Complex.ext_iff]
  have h2 : (zTwo x.1).re ≤ 0 ↔ x.1 2 ≤ 0 := not_iff_not.1 (by simp [zTwo])
  have hr : rad x.1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ rad x.1 := Real.sqrt_nonneg _
  rw [h0, h2]
  constructor
  · intro (h : rad x.1 + x.1 2 ≤ 0)
    have hle : rad x.1 ^ 2 ≤ x.1 2 ^ 2 := by nlinarith
    refine ⟨⟨?_, ?_⟩, by linarith⟩ <;> refine pow_eq_zero_iff two_ne_zero |>.1 ?_ <;>
      nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)]
  · rintro ⟨⟨h0, h1⟩, h2⟩
    rw [h0, h1] at hr
    change rad x.1 + x.1 2 ≤ 0
    nlinarith

/-- In the sheet the closed curve is the axis. -/
theorem place_mem_chain_iff_of_mem_Ioo {n : ℕ} {p : ℂ × ℝ}
    (hp : p.2 ∈ Ioo (wildAngle n) (wildAngle n + Real.pi)) : place p ∈ chain ↔ p.1 = 0 := by
  have hv := pt_exp_ne_zero p.1 p.2
  have hn := inv_pos.2 (norm_pos_iff.2 hv)
  have hre : (zTwo (wind p).1).re < 0 := by
    rw [wind, coe_direction₄ hv, zTwo_smul, zTwo_pt, Complex.re_ofReal_mul]
    refine mul_neg_of_pos_of_neg hn ?_
    rw [← add_sub_cancel (wildAngle n) p.2, coe_exp_wildAngle_add, Circle.coe_exp, Complex.I_mul_re,
      Complex.exp_ofReal_mul_I_im, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hp.1) (by linarith [hp.2])
  have h1 : zOne (wind p).1 = 0 ↔ p.1 = 0 := by
    rw [wind, coe_direction₄ hv, zOne_smul, zOne_pt, mul_eq_zero, Complex.ofReal_eq_zero,
      or_iff_right hn.ne']
  rw [place_mem_chain_iff, carrier, mem_union, mem_halfCircle_iff, h1]
  refine ⟨?_, fun h => .inr ⟨h, hre.le⟩⟩
  rintro (⟨_, ⟨s, rfl⟩, hs⟩ | h)
  · rw [← hs] at hre
    exact absurd (re_zTwo_place_pos ((Knot.Pattern.norm_knottedCoreCurve_snd_le _).trans_lt
      (by norm_num))) hre.not_gt
  · exact h.1

/-- The complement of the closed curve in the sheet is `ℂˣ × ℝ`, with commutative fundamental
group.  So the curve is unknotted at its points in the sheet. -/
theorem isUnknottedAt_of_mem_sheet {n : ℕ} {x : Sphere₃} (hx : x ∈ sheet n) :
    IsUnknottedAt chain x := by
  refine ⟨sheet n, (isOpen_sheet n).mem_nhds hx, fun y a b ha hb => ?_⟩
  let m := wildAngle n + Real.pi / 2
  let U : Set ↥chainᶜ := {z | z.1 ∈ sheet n}
  have hc : Continuous fun z : U => coords z.1.1 := continuousOn_coords.comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun z => z.2.1
  have h0 (z : U) : (coords z.1.1).1 ≠ 0 := fun h => z.1.2 <| place_coords z.2.1 ▸
    (place_mem_chain_iff_of_mem_Ioo z.2.2.2).2 h
  have hm (z : U) : (coords z.1.1).2 - m ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> simp only [m] <;> linarith [z.2.2.2.1, z.2.2.2.2]
  have hI (t : ℝ) : m + Real.arctan t ∈ Ioo (wildAngle n) (wildAngle n + Real.pi) := by
    constructor <;> simp only [m] <;>
      linarith [Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t]
  have hu : Continuous fun z : U => Units.mk0 _ (h0 z) :=
    Units.isEmbedding_val₀.continuous_iff.2 (continuous_fst.comp hc)
  let f : C(U, ℂˣ × Multiplicative ℝ) :=
    ⟨fun z => (Units.mk0 _ (h0 z), .ofAdd (Real.tan ((coords z.1.1).2 - m))),
      hu.prodMk (Real.continuousOn_tan_Ioo.comp_continuous
        ((continuous_snd.comp hc).sub continuous_const) hm)⟩
  let g : C(ℂˣ × Multiplicative ℝ, U) :=
    ⟨fun q => ⟨⟨place (q.1, m + Real.arctan q.2.toAdd), fun h => q.1.ne_zero
      ((place_mem_chain_iff_of_mem_Ioo (hI _)).1 h)⟩, (coords_place _).1, by
        rw [mem_preimage, coords_place']
        exact ⟨mem_univ _, hI _⟩⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_place.comp ?_) _) _
      exact (Units.continuous_val.comp continuous_fst).prodMk (continuous_const.add
        (Real.continuous_arctan.comp continuous_snd))⟩
  refine FundamentalGroup.homotopic_trans_comm_of_forall_mem (U := U) (by simpa [U] using ha 0)
    (FundamentalGroup.mul_comm_of_leftInverse f g (fun z => ?_)
      (FundamentalGroup.mul_comm_of_isTopologicalGroup _)) a b ha hb
  refine Subtype.ext (Subtype.ext ?_)
  change place ((coords z.1.1).1, m + Real.arctan (Real.tan ((coords z.1.1).2 - m))) = _
  rw [Real.arctan_tan (hm z).1 (hm z).2, add_sub_cancel]
  exact place_coords z.2.1

/-- **A curve that is no union of edges.** Some simple closed curve of the 3-sphere is not a union
of edges of any triangulation. -/
theorem exists_isEmbedding_iUnion_edges_ne : ∃ f : Circle → Sphere₃, IsEmbedding f ∧
    ∀ (T : TriangulationB Sphere₃) (P : Finset (Finset (Fin T.numVertices))),
      (∀ e ∈ P, e.card = 2) → ⋃ e ∈ P, T.simplex e ≠ range f := by
  refine ⟨closedArc wildPlane wildShift, isEmbedding_closedArc injective_wildArc, fun T P hP =>
    iUnion_edges_ne hP (E := range fun n => place (0, wildAngle n)) (infinite_range_of_injective ?_)
      ?_ ?_⟩
  · intro m n h
    have h := congrArg Prod.snd (injective_place h)
    simpa [wildAngle, Real.pi_ne_zero] using h
  · rintro _ ⟨n, rfl⟩
    refine place_mem_chain_iff.2 ?_
    rw [← nearPole_pole, wind_nearPole n (eventually_continuousAt_nearPole n).self_of_nhds.1]
    exact pole_mem_carrier
  · rintro _ ⟨n, rfl⟩
    refine ⟨not_isUnknottedAt_place n, map_mem_closure (f := fun t => place (0, t))
      (s := Ioo (wildAngle n) (wildAngle n + Real.pi)) (continuous_place.comp (by fun_prop)) ?_
      fun t ht => ?_⟩
    · rw [closure_Ioo (by simp [Real.pi_ne_zero])]
      exact left_mem_Icc.2 (by simp [Real.pi_pos.le])
    · exact ⟨(place_mem_chain_iff_of_mem_Ioo ht).2 rfl, isUnknottedAt_of_mem_sheet (n := n)
        ⟨(coords_place _).1, by rw [mem_preimage, coords_place']; exact ⟨mem_univ _, ht⟩⟩⟩

end ComparisonTheorems.TameLink
