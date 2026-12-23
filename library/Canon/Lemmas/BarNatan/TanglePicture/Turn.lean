/-
Isotopies of tangle diagrams turn the darts of the crossings.
-/
import Canon.Lemmas.BarNatan.ArcPicture.CirclePoints
import Canon.Lemmas.BarNatan.TanglePicture.Parts
import Canon.Lemmas.Topology.StarGerm

/-!
# Isotopies turn the darts of the crossings

Four pieces of strands begin at a crossing of a tangle diagram, and between them one sees four
regions. An isotopy of tangle diagrams carries the darts of a crossing, with these pieces and
regions, to the darts of a crossing, up to a rotation of their numbers.

## Main definitions

* `BarNatan.crossingAngle`, `BarNatan.crossingDart`: the directions of the strands at a crossing.

## Main results

* `BarNatan.TangleDiagram.Drawing.seesComponents`: the parts of the diagram at a crossing.
* `BarNatan.TangleDiagram.Drawing.exists_turn`: an isotopy turns the darts of a crossing.
-/

open Set Metric Filter Topology
open scoped Real

noncomputable section

/-- A homeomorphism of the plane that is isotopic to the identity preserves orientation. -/
theorem isOrientationPreservingAt_of_isotopicB_refl {ψ : ℂ ≃ₜ ℂ}
    (h : (Homeomorph.refl ℂ).IsotopicB ψ) (z : ℂ) : IsOrientationPreservingAt ψ z := by
  obtain ⟨H, h₀, h₁, hH⟩ := Homeomorph.isotopic_iff.1 h
  let s : ℝ → unitInterval := fun t => unitInterval.symm (projIcc 0 1 zero_le_one t)
  have hs : Continuous s := unitInterval.continuous_symm.comp continuous_projIcc
  have hs0 : s 0 = 1 := by simp [s]
  have hs1 : s 1 = 0 := by simp [s]
  refine isOrientationPreservingAt_of_homotopy ψ.continuous.continuousAt one_pos
    (fun t w => H (s t, w) - H (s t, z)) (by fun_prop) (fun w _ => ?_) (fun w _ => ?_)
    fun t _ w hw h' => hw.2 ((hH (s t)).injective (sub_eq_zero.1 h'))
  · rw [hs0, h₁, h₁]
  · rw [hs1, h₀, h₀]
    rfl

namespace BarNatan

/-- The angles of the strands at a crossing, numbered clockwise, where `a` is the angle of the base
point of the hole around the crossing. -/
def crossingAngle (a : ℝ) (i : ℤ) : ℝ := a + π / 4 - i * (π / 2)

/-- The dart at the ray number `i`. -/
def crossingDart (i : ℤ) : Fin 4 := ⟨(-i % 4).toNat, by omega⟩

theorem crossingDart_add (i j : ℤ) : crossingDart (i + j) = crossingDart i + crossingDart j := by
  ext
  rw [Fin.val_add]
  simp only [crossingDart]
  omega

theorem exists_crossingDart_eq (q : Fin 4) : ∃ i, crossingDart i = q :=
  ⟨-q, by ext; simp only [crossingDart]; omega⟩

theorem markAngle_four (q : Fin 4) : markAngle 4 q = π / 4 + q * (π / 2) := by
  rw [markAngle]
  push_cast
  ring

theorem exp_crossingAngle_sub (a : ℝ) (i : ℤ) :
    Circle.exp (crossingAngle a i - a) = Circle.exp (markAngle 4 (crossingDart i)) := by
  rw [Circle.exp_eq_exp]
  obtain ⟨m, hm⟩ : ∃ m : ℤ, i = -((crossingDart i : ℕ) + 4 * m : ℤ) :=
    ⟨-i / 4, by simp only [crossingDart]; omega⟩
  have h : (i : ℝ) = -((crossingDart i : ℕ) + 4 * m) := by exact_mod_cast hm
  exact ⟨m, by rw [crossingAngle, markAngle_four, h]; ring⟩

/-- The two strands at a crossing. -/
theorem re_exp_markAngle_iff (q : Fin 4) (b : Bool) : (Circle.exp (markAngle 4 q) : ℂ).re =
    (if b then -(Circle.exp (markAngle 4 q) : ℂ).im else (Circle.exp (markAngle 4 q) : ℂ).im) ↔
    b = decide (q = 1 ∨ q = 3) := by
  have h0 : 0 < √2 := by positivity
  have h1 : π / 4 + 2 * (π / 2) = π / 4 + π := by ring
  have h3 : π / 4 + 3 * (π / 2) = π / 4 + π / 2 + π := by ring
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, markAngle_four]
  fin_cases q <;> cases b <;>
    simp [h1, h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two] <;> linarith

namespace TangleDiagram.Drawing

variable {k : ℕ} {T T' : TangleDiagram k} {P : T.Drawing} {c : T.Crossing}

theorem mark_eq_point (q : Fin 4) : P.mark (.inr ⟨c, q⟩) = P.point (some c) (markAngle 4 q) :=
  congrArg (P.point (some c)) (P.isCollared.angle_eq (some c) q)

variable {a : ℝ} (ha : Circle.exp a = P.start (some c))
include ha

theorem centre_add (r t : ℝ) : P.centre c + r * Complex.exp (t * Complex.I) =
    P.coord c ((r / P.radius c : ℝ) * Circle.exp (t - a)) := by
  have h2 : (P.radius c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (P.radius_pos c).ne'
  have h3 : Complex.exp (t * Complex.I) = P.start (some c) * Circle.exp (t - a) := by
    rw [← ha, ← Circle.coe_mul, ← Circle.exp_add, add_sub_cancel, Circle.coe_exp]
  rw [HoledDisc.coord, h3]
  push_cast
  field_simp

/-- Near a crossing the strands are four rays. -/
theorem isStarGerm_curve : IsStarGerm P.curve (P.centre c) 4 (crossingAngle a) where
  strictAnti i j hij := by
    have h : (i : ℝ) < j := by exact_mod_cast hij
    unfold crossingAngle
    nlinarith [Real.pi_pos]
  add_eq i := by
    unfold crossingAngle
    push_cast
    ring
  eventually_iff := by
    obtain ⟨δ, h⟩ := P.exists_hasCollar
    filter_upwards [Ioo_mem_nhdsGT (P.radius_pos c)] with r hr t
    have hr' : 0 < r / P.radius c := div_pos hr.1 (P.radius_pos c)
    have hr1 : r / P.radius c ≤ 1 := (div_le_one (P.radius_pos c)).2 hr.2.le
    rw [centre_add ha, coord_mem_curve_iff h (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr'.le]
      linarith [h.pos]), Complex.re_ofReal_mul, Complex.im_ofReal_mul, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ← mul_neg, mul_right_inj' hr'.ne',
      mul_right_inj' hr'.ne', ← sq_eq_sq_iff_eq_or_eq_neg, Real.sin_sq, eq_sub_iff_add_eq,
      ← two_mul, ← sub_eq_zero, ← Real.cos_two_mul, Real.cos_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      rw [crossingAngle]
      push_cast
      linarith
    · rintro ⟨i, rfl⟩
      refine ⟨-i, ?_⟩
      rw [crossingAngle]
      push_cast
      ring

theorem retract_centre_add {r : ℝ} (hr : r ∈ Ioo 0 (P.radius c)) (t : ℝ) :
    P.retract (P.centre c + r * Complex.exp (t * Complex.I)) = P.point (some c) (t - a) ∧
      ∀ C, P.centre c + r * Complex.exp (t * Complex.I) ∈ P.spread C ↔
        P.point (some c) (t - a) ∈ C := by
  have hr' : 0 < r / P.radius c := div_pos hr.1 (P.radius_pos c)
  have hn : ‖((r / P.radius c : ℝ) * Circle.exp (t - a) : ℂ)‖ = r / P.radius c := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr'.le]
  have h0 := norm_pos_iff.1 (hn.symm ▸ hr')
  have h1 := hn.trans_le ((div_le_one (P.radius_pos c)).2 hr.2.le)
  have h2 := mul_div_cancel_left₀ (Circle.exp (t - a) : ℂ) (Complex.ofReal_ne_zero.2 hr'.ne')
  rw [centre_add ha, P.point_eq_coord, HoledDisc.retract_coord c h0 h1, hn, h2]
  exact ⟨rfl, fun C => by rw [HoledDisc.coord_mem_spread_iff c h0 h1, hn, h2]⟩

/-- The pieces of strands and the regions that one sees from a crossing. -/
theorem seesComponents {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ}
    (h : P.IsNumbering T.outside L R) :
    SeesComponents (P.curve \ range P.centre) (closedBall 0 1 \ P.curve) (P.centre c)
      (crossingAngle a) (fun i => P.piece (.inr ⟨c, crossingDart i⟩))
      fun i => P.spread (R (T.region (.inr ⟨c, crossingDart i⟩))) := by
  refine (isStarGerm_curve ha).seesComponents ?_ ?_ (fun i => Eventually.frequently ?_) fun i =>
    ⟨crossingAngle a i - π / 4, ?_, Eventually.frequently ?_⟩
  · have h1 : (range P.centre \ {P.centre c})ᶜ ∈ 𝓝 (P.centre c) :=
      ((finite_range P.centre).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with w hw hw'
    exact and_iff_left fun h => hw ⟨h, hw'⟩
  · have h1 : closedBall (0 : ℂ) 1 ∈ 𝓝 (P.centre c) :=
      mem_of_superset (isOpen_ball.mem_nhds (P.picture.crossings_subset ⟨c, rfl⟩))
        ball_subset_closedBall
    filter_upwards [nhdsWithin_le_nhds h1] with w hw
    exact and_iff_right hw
  · filter_upwards [Ioo_mem_nhdsGT (P.radius_pos c)] with r hr
    obtain ⟨h1, h2⟩ := retract_centre_add ha hr (crossingAngle a i)
    have h3 : P.point (some c) (crossingAngle a i - a) = P.mark (.inr ⟨c, crossingDart i⟩) := by
      rw [P.point_eq_coord, exp_crossingAngle_sub, mark_eq_point, P.point_eq_coord]
    rw [piece, curve_sdiff, ← h3, ← h1]
    exact connectedComponentIn_eq (HoledDisc.retract_mem_connectedComponentIn
      ((h2 _).2 (h3 ▸ P.exists_arc _)))
  · rw [crossingAngle, crossingAngle]
    push_cast
    constructor <;> linarith [Real.pi_pos]
  · filter_upwards [Ioo_mem_nhdsGT (P.radius_pos c)] with r hr
    refine (connectedComponentIn_of_mem_regions (h.regions.mapsTo (mem_univ _))
      (((retract_centre_add ha hr _).2 _).2 ?_)).2
    have h1 : P.point (some c) (crossingAngle a i - π / 4 - a) =
        P.point (some c) (markAngle 4 (crossingDart i) - π / 4) := by
      rw [sub_right_comm, P.point_eq_coord, P.point_eq_coord, Circle.exp_sub, exp_crossingAngle_sub,
        ← Circle.exp_sub]
    rw [h1]
    have h2 : ∀ q : Fin 4, P.angle (endOn (some c) q) = markAngle 4 q :=
      P.isCollared.angle_eq (some c)
    refine h.point_mem_hole ?_ ?_ fun (q : Fin 4) => ?_
    · rw [markAngle_four, add_sub_cancel_left]
      positivity
    · exact (sub_lt_self _ (by positivity)).trans_eq (h2 _).symm
    · rintro ⟨h4, h5⟩
      have h6 : ((q : ℕ) : ℝ) + 1 ≤ (crossingDart i : ℕ) := by
        exact_mod_cast Nat.succ_le_of_lt ((P.angle_hole c).lt_iff_lt.1 h5)
      rw [h2, markAngle_four, markAngle_four] at h4
      nlinarith [Real.pi_pos]

/-- The strands near a crossing are rays from there. -/
theorem tip_eq (i : ℤ) : P.tip (.inr ⟨c, crossingDart i⟩) = map (fun r : ℝ =>
    P.centre c + r * Complex.exp (crossingAngle a i * Complex.I)) (𝓝[>] 0) := by
  have h1 : map (P.radius c * ·) (𝓝[>] 0) = 𝓝[>] 0 := by
    conv_lhs => rw [← comap_mulLeft_nhdsGT_zero (P.radius_pos c)]
    exact map_comap_of_surjective (mul_left_surjective₀ (P.radius_pos c).ne') _
  rw [← h1, map_map, tip]
  congr 1 with r
  rw [Function.comp_apply, centre_add ha, exp_crossingAngle_sub,
    mul_div_cancel_left₀ _ (P.radius_pos c).ne']

omit ha

theorem tip_le_nhds (q : Fin 4) : P.tip (.inr ⟨c, q⟩) ≤ 𝓝 (P.centre c) :=
  (Continuous.tendsto' ((P.coordHomeo c).continuous.comp (by fun_prop)) 0 _
    (by simp [HoledDisc.coordHomeo])).mono_left nhdsWithin_le_nhds

/-- The strand that passes over at a crossing. -/
theorem eventually_mem_overpasses_iff (q : Fin 4) : ∀ᶠ z in P.tip (.inr ⟨c, q⟩),
    z ∈ P.picture.overpasses ↔ T.oddOver c = decide (q = 1 ∨ q = 3) := by
  obtain ⟨δ, h⟩ := P.exists_hasCollar
  rw [tip, eventually_map]
  filter_upwards [Ioo_mem_nhdsGT one_pos] with r hr
  have hn : ‖(r * Circle.exp (markAngle 4 q) : ℂ)‖ ≤ 1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2.le
  rw [← re_exp_markAngle_iff]
  change _ ∈ ⋃ c, P.strand c (T.oddOver c) ↔ _
  simp only [mem_iUnion, coord_mem_strand_iff h (hn.trans (by linarith [h.pos] : (1 : ℝ) ≤ 1 + δ)),
    exists_eq_left', hn, true_and]
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, ← mul_neg, ← mul_ite, mul_right_inj' hr.1.ne']

/-- **An isotopy of tangle diagrams turns the darts of every crossing.** -/
theorem exists_turn {L : Fin T.arcs.loops → Set ℂ} {R : Fin T.regions → Set ℂ}
    (h : P.IsNumbering T.outside L R) {P' : T'.Drawing} {L' : Fin T'.arcs.loops → Set ℂ}
    {R' : Fin T'.regions → Set ℂ} (h' : P'.IsNumbering T'.outside L' R') {ψ : ℂ ≃ₜ ℂ}
    (hψ : (Homeomorph.refl ℂ).IsotopicB ψ) (hG : ψ '' P.curve = P'.curve)
    (hS : ψ '' (P.curve \ range P.centre) = P'.curve \ range P'.centre)
    (hO : ψ '' (closedBall 0 1 \ P.curve) = closedBall 0 1 \ P'.curve) {c' : T'.Crossing}
    (hc : ψ (P.centre c) = P'.centre c')
    (ho : ∀ᶠ z in 𝓝 (P.centre c), ψ z ∈ P'.picture.overpasses ↔ z ∈ P.picture.overpasses) :
    ∃ r : Fin 4, (∀ q, Tendsto ψ (P.tip (.inr ⟨c, q⟩)) (P'.tip (.inr ⟨c', q + r⟩)) ∧
      ψ '' P.piece (.inr ⟨c, q⟩) = P'.piece (.inr ⟨c', q + r⟩) ∧
      ψ '' P.spread (R (T.region (.inr ⟨c, q⟩))) =
        P'.spread (R' (T'.region (.inr ⟨c', q + r⟩)))) ∧
      T'.oddOver c' = (T.oddOver c != decide (r = 1 ∨ r = 3)) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (P.start (some c))
  obtain ⟨a', ha'⟩ := Circle.exp_surjective (P'.start (some c'))
  obtain ⟨k, hk⟩ := (seesComponents ha h).exists_shift (isStarGerm_curve ha)
    (hc ▸ isStarGerm_curve ha') (isOrientationPreservingAt_of_isotopicB_refl hψ _) hG hS hO
    (hc ▸ seesComponents ha' h')
  have hr : ∀ q, Tendsto ψ (P.tip (.inr ⟨c, q⟩)) (P'.tip (.inr ⟨c', q + crossingDart k⟩)) ∧
      ψ '' P.piece (.inr ⟨c, q⟩) = P'.piece (.inr ⟨c', q + crossingDart k⟩) ∧
      ψ '' P.spread (R (T.region (.inr ⟨c, q⟩))) =
        P'.spread (R' (T'.region (.inr ⟨c', q + crossingDart k⟩))) := fun q => by
    obtain ⟨i, rfl⟩ := exists_crossingDart_eq q
    rw [← crossingDart_add, tip_eq ha, tip_eq ha', ← hc]
    exact ⟨tendsto_map'_iff.2 (hk i).1, (hk i).2⟩
  refine ⟨crossingDart k, hr, ?_⟩
  obtain ⟨z, h1, h2, h3⟩ := ((eventually_mem_overpasses_iff 0).and ((ho.filter_mono
    (tip_le_nhds 0)).and ((hr 0).1.eventually (eventually_mem_overpasses_iff _)))).exists
  rw [h1, h3, zero_add, show decide ((0 : Fin 4) = 1 ∨ (0 : Fin 4) = 3) = false by decide] at h2
  revert h2
  cases T.oddOver c <;> cases T'.oddOver c' <;>
    cases decide (crossingDart k = 1 ∨ crossingDart k = 3) <;> simp

end TangleDiagram.Drawing

end BarNatan
