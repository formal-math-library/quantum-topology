/-
The pictures of drawn tangle diagrams.
-/
import Canon.BarNatan.Bracket.DiskBracket
import Canon.Lemmas.BarNatan.ArcPicture.CollaredIsotopy
import Canon.Lemmas.BarNatan.DiskCob3.Rays
import Canon.Lemmas.BarNatan.TanglePicture.Basic
import Canon.Lemmas.Jordan.LocallyFlat

/-!
# The picture that a record of a tangle diagram draws

In a drawing of a record there is a small round disc around every crossing.  The two strands of the
crossing are diameters of this disc, which join opposite marked points.

## Main definitions

* `BarNatan.TangleDiagram.Drawing.picture`: the tangle diagram that is drawn.
-/

open Set Metric Topology
open TopManifold (HasFlatChartAt)

noncomputable section

namespace BarNatan

theorem div_norm_mem_circlePoints_four {w : ℂ} (hw : w ≠ 0) :
    w / ‖w‖ ∈ circlePoints 4 ↔ w.re = w.im ∨ w.re = -w.im := by
  have h : (w ^ 2).re = (w.re - w.im) * (w.re + w.im) := by
    rw [pow_two, Complex.mul_re]
    ring
  rw [← mem_rays_iff hw, mem_rays_circlePoints_four, h, mul_eq_zero, sub_eq_zero,
    add_eq_zero_iff_eq_neg]

theorem exp_markAngle_injective (k : ℕ) :
    Function.Injective fun q : Fin k => (Circle.exp (markAngle k q) : ℂ) := fun p q h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.coe_injective h)
  have hp := markAngle_mem p
  have hq := markAngle_mem q
  have h1 : (m : ℝ) < 1 := by nlinarith [hp.1, hp.2, hq.1, hq.2, Real.pi_pos]
  have h2 : (-1 : ℝ) < m := by nlinarith [hp.1, hp.2, hq.1, hq.2, Real.pi_pos]
  obtain rfl : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  rw [Int.cast_zero, zero_mul, add_zero] at hm
  exact (strictMono_markAngle k).injective hm

theorem one_notMem_circlePoints (k : ℕ) : (1 : ℂ) ∉ circlePoints k := by
  rintro ⟨q, hq⟩
  have hq' : Circle.exp (markAngle k q) = Circle.exp 0 := Circle.coe_injective (by simpa using hq)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hq'
  have h := markAngle_mem q
  rw [hm, zero_add] at h
  have h1 : (m : ℝ) < 1 := by nlinarith [h.1, h.2, Real.pi_pos]
  have h2 : (0 : ℝ) < m := by nlinarith [h.1, h.2, Real.pi_pos]
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : 0 < m := by exact_mod_cast h2
  omega

namespace TangleDiagram.Drawing

variable {k : ℕ} {T : TangleDiagram k} (P : T.Drawing)

/-- The diameter of the disc around the crossing `c` that joins the darts `1` and `3` if `b` is
true, and the darts `0` and `2` otherwise. -/
def strand (c : T.Crossing) (b : Bool) : Set ℂ :=
  P.coord c '' {w | ‖w‖ ≤ 1 ∧ w.re = if b then -w.im else w.im}

/-- The points of the strands that the drawing `P` of a record shows. -/
def curve : Set ℂ := ⋃₀ P.arcs ∪ ⋃ c, ⋃ b, P.strand c b

variable {P} {δ : ℝ} (h : P.HasCollar δ)
include h

theorem coord_mem_strand_iff {c c' : T.Crossing} {b : Bool} {w : ℂ} (hw : ‖w‖ ≤ 1 + δ) :
    P.coord c w ∈ P.strand c' b ↔ c = c' ∧ ‖w‖ ≤ 1 ∧ w.re = if b then -w.im else w.im := by
  constructor
  · rintro ⟨w', hw', e⟩
    obtain rfl := h.eq_of_coord_eq (hw'.1.trans (by linarith [h.pos])) hw e
    exact ⟨rfl, P.injective_coord _ e ▸ hw'⟩
  · rintro ⟨rfl, hw'⟩
    exact mem_image_of_mem _ hw'

theorem coord_mem_curve_iff {c : T.Crossing} {w : ℂ} (hw : ‖w‖ ≤ 1 + δ) :
    P.coord c w ∈ P.curve ↔ w.re = w.im ∨ w.re = -w.im := by
  have h1 : P.coord c w ∈ ⋃ c, ⋃ b, P.strand c b ↔ ‖w‖ ≤ 1 ∧ (w.re = w.im ∨ w.re = -w.im) := by
    simp only [mem_iUnion, coord_mem_strand_iff h hw, Bool.exists_bool, exists_or, exists_and_right,
      exists_eq', true_and, Bool.false_eq_true, if_false, if_true, and_or_left]
  rw [curve, mem_union, h1]
  rcases lt_or_ge ‖w‖ 1 with hw1 | hw1
  · have h2 : P.coord c w ∉ ⋃₀ P.arcs := fun h' =>
      (P.mem_surface_iff_coord.1 (P.sUnion_arcs_subset h')).2 c w hw1 rfl
    rw [or_iff_right h2, and_iff_right hw1.le]
  · have hw0 : w ≠ 0 := fun h0 => by
      rw [h0, norm_zero] at hw1
      linarith
    rw [h.coord_mem_iff c w hw1 hw, div_norm_mem_circlePoints_four hw0]
    exact or_iff_left_of_imp And.right

theorem mem_curve_iff_of_le {z : ℂ} (hz : 1 - δ ≤ ‖z‖) :
    z ∈ P.curve ↔ ‖z‖ ≤ 1 ∧ z / ‖z‖ ∈ circlePoints k := by
  have h1 : z ∉ ⋃ c, ⋃ b, P.strand c b := fun h' => by
    simp only [mem_iUnion] at h'
    obtain ⟨c, b, w, hw, rfl⟩ := h'
    exact (h.norm_coord_lt c (hw.1.trans (by linarith [h.pos]))).not_ge hz
  rw [curve, mem_union, or_iff_left h1]
  constructor
  · intro h'
    have h2 := (P.mem_surface_iff_coord.1 (P.sUnion_arcs_subset h')).1
    exact ⟨h2, (h.mem_iff z hz h2).1 h'⟩
  · exact fun h' => (h.mem_iff z hz h'.1).2 h'.2

omit h in
variable (P) in
theorem isClosed_curve : IsClosed P.curve := by
  refine (P.isClosed_sUnion subset_rfl).union (isClosed_iUnion_of_finite fun c =>
    isClosed_iUnion_of_finite fun b => ?_)
  have hcl : IsClosed {w : ℂ | ‖w‖ ≤ 1 ∧ w.re = if b then -w.im else w.im} := by
    refine (isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq Complex.continuous_re ?_)
    split_ifs
    exacts [Complex.continuous_im.neg, Complex.continuous_im]
  exact (P.coordHomeo c).isClosedMap _ hcl

omit h

/-- The coordinate in which the strand `b` of a crossing is the real axis and the other strand is
the imaginary axis. -/
def axes (P : T.Drawing) (c : T.Crossing) (b : Bool) : ℂ ≃ₜ ℂ :=
  (P.coordHomeo c).symm.trans (Homeomorph.mulLeft₀ (if b then 1 + Complex.I else 1 - Complex.I)
    (by split_ifs <;> simp [Complex.ext_iff]))

theorem axes_coord (c : T.Crossing) (b : Bool) (w : ℂ) :
    P.axes c b (P.coord c w) = (if b then 1 + Complex.I else 1 - Complex.I) * w :=
  congrArg ((if b then 1 + Complex.I else 1 - Complex.I) * ·) ((P.coordHomeo c).symm_apply_apply w)

theorem axes_coord_im (c : T.Crossing) (b : Bool) (w : ℂ) :
    (P.axes c b (P.coord c w)).im = 0 ↔ w.re = if b then -w.im else w.im := by
  rw [axes_coord]
  cases b
  · simp [← sub_eq_add_neg, sub_eq_zero, eq_comm]
  · simp [add_comm, add_eq_zero_iff_eq_neg]

theorem axes_coord_re (c : T.Crossing) (b : Bool) (w : ℂ) :
    (P.axes c b (P.coord c w)).re = 0 ↔ w.re = if b then w.im else -w.im := by
  rw [axes_coord]
  cases b
  · simp [add_eq_zero_iff_eq_neg]
  · simp [sub_eq_zero]

theorem isOpen_image_coord (c : T.Crossing) (r : ℝ) : IsOpen (P.coord c '' ball 0 r) :=
  (P.coordHomeo c).isOpenMap _ isOpen_ball

include h

theorem coord_mem_curve_iff_axes {c : T.Crossing} (b : Bool) {w : ℂ} (hw : ‖w‖ ≤ 1 + δ) :
    P.coord c w ∈ P.curve ↔
      (P.axes c b (P.coord c w)).im = 0 ∨ (P.axes c b (P.coord c w)).re = 0 := by
  rw [coord_mem_curve_iff h hw, axes_coord_im, axes_coord_re]
  cases b
  exacts [Iff.rfl, or_comm]

theorem hasFlatChartAt_coord {c : T.Crossing} {w : ℂ} (hw : ‖w‖ < 1 + δ) (hw0 : w ≠ 0) :
    HasFlatChartAt 2 1 P.curve (P.coord c w) := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, (P.axes c b (P.coord c w)).re ≠ 0 := by
    by_contra! h0
    have h1 := (axes_coord_re c true w).1 (h0 true)
    have h2 := (axes_coord_re c false w).1 (h0 false)
    simp only [if_true, Bool.false_eq_true, if_false] at h1 h2
    exact hw0 (Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith))
  refine Jordan.hasFlatChartAt_of_im (P.axes c b)
    (U := P.coord c '' ball 0 (1 + δ) ∩ {z | (P.axes c b z).re ≠ 0})
    ((isOpen_image_coord c _).inter (isOpen_ne_fun (by fun_prop) continuous_const))
    ⟨mem_image_of_mem _ (mem_ball_zero_iff.2 hw), hb⟩ ?_
  rintro _ ⟨⟨w', hw', rfl⟩, h0⟩
  rw [coord_mem_curve_iff_axes h b (mem_ball_zero_iff.1 hw').le]
  exact or_iff_left h0

theorem hasFlatChartAt_curve {z : ℂ} (hz : z ∈ P.curve) (hz1 : ‖z‖ < 1) (hzc : z ∉ range P.centre) :
    HasFlatChartAt 2 1 P.curve z := by
  by_cases h1 : ∃ c w, ‖w‖ < 1 + δ ∧ P.coord c w = z
  · obtain ⟨c, w, hw, rfl⟩ := h1
    refine hasFlatChartAt_coord h hw fun h0 => hzc ⟨c, ?_⟩
    rw [h0, HoledDisc.coord, mul_zero, add_zero]
  have h2 : ∀ c, z ∉ P.coord c '' closedBall 0 1 := fun c hz' => by
    obtain ⟨w, hw, rfl⟩ := hz'
    exact h1 ⟨c, w, by linarith [mem_closedBall_zero_iff.1 hw, h.pos], rfl⟩
  have h3 : ⋃ c, ⋃ b, P.strand c b ⊆ ⋃ c, P.coord c '' closedBall 0 1 :=
    iUnion_mono fun c => iUnion_subset fun b =>
      image_mono fun w hw => mem_closedBall_zero_iff.2 hw.1
  obtain ⟨A, hA, hzA⟩ := hz.resolve_right fun h' => by
    obtain ⟨c, hc⟩ := mem_iUnion.1 (h3 h')
    exact h2 c hc
  have hmark : ∀ x, z ≠ P.mark x := by
    rintro (q | ⟨c, p⟩) rfl
    · refine hz1.ne ?_
      rw [ArcPicture.mark, HoledDisc.point]
      simp [ArcDiagram.circle, Circle.norm_coe]
    · refine h1 ⟨c, Circle.exp (P.angle (.inr ⟨c, p⟩)), ?_, (P.point_eq_coord c _).symm⟩
      rw [Circle.norm_coe]
      linarith [h.pos]
  have hflat : HasFlatChartAt 2 1 A z := by
    rcases P.closed_or_ends A hA with ⟨hA', -⟩ | ⟨x, y, hA', -⟩
    · exact hA'.hasFlatChartAt hzA
    · exact hA'.hasFlatChartAt hzA (hmark x) (hmark y)
  refine hflat.of_inter_eq (W := (⋃₀ (P.arcs \ {A}) ∪ ⋃ c, P.coord c '' closedBall 0 1)ᶜ)
    ((P.isClosed_sUnion sdiff_subset).union (isClosed_iUnion_of_finite fun c =>
      (P.coordHomeo c).isClosedMap _ isClosed_closedBall)).isOpen_compl ?_ ?_
  · rintro (⟨A', hA', hz'⟩ | hz')
    · exact hA'.2 (P.disjoint_arcs.elim_set hA'.1 hA z hz' hzA)
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hz'
      exact h2 c hc
  · ext w
    refine and_congr_left fun hw => ⟨fun hwA => .inl ⟨A, hA, hwA⟩, ?_⟩
    rintro (⟨A', hA', hwA⟩ | hw')
    · by_contra hwA'
      exact hw (.inl ⟨A', ⟨hA', fun h' => hwA' (h' ▸ hwA)⟩, hwA⟩)
    · exact absurd (.inr (h3 hw')) hw

theorem exists_axes_centre (c : T.Crossing) : ∃ e : OpenPartialHomeomorph ℂ ℂ,
    P.centre c ∈ e.source ∧ e (P.centre c) = 0 ∧ ∀ z ∈ e.source,
      (z ∈ P.curve ↔ (e z).im = 0 ∨ (e z).re = 0) ∧
        (z ∈ ⋃ c, P.strand c (T.oddOver c) ↔ (e z).im = 0) := by
  have h0 : P.coord c 0 = P.centre c := by rw [HoledDisc.coord, mul_zero, add_zero]
  refine ⟨(P.axes c (T.oddOver c)).toOpenPartialHomeomorph.restrOpen (P.coord c '' ball 0 1)
    (isOpen_image_coord c 1), ⟨trivial, 0, mem_ball_self one_pos, h0⟩, ?_, ?_⟩
  · change P.axes c _ (P.centre c) = 0
    rw [← h0, axes_coord, mul_zero]
  · rintro _ ⟨-, w, hw, rfl⟩
    have hw1 := (mem_ball_zero_iff.1 hw).le
    have hw2 : ‖w‖ ≤ 1 + δ := by linarith [h.pos]
    refine ⟨coord_mem_curve_iff_axes h _ hw2, ?_⟩
    change _ ↔ (P.axes c _ (P.coord c w)).im = 0
    simp only [mem_iUnion, coord_mem_strand_iff h hw2, exists_eq_left', axes_coord_im, hw1,
      true_and]

theorem exists_halfAxis_end {p : ℂ} (hp : p ∈ P.curve) (hp1 : ‖p‖ = 1) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, p ∈ e.source ∧ e p = 0 ∧ ∀ z ∈ e.source,
      (z ∈ closedBall 0 1 ↔ 0 ≤ (e z).im) ∧ (z ∈ P.curve ↔ 0 ≤ (e z).im ∧ (e z).re = 0) := by
  have hp0 : p ≠ 0 := norm_ne_zero_iff.1 (hp1.trans_ne one_ne_zero)
  have hpB : p ∈ circlePoints k := by
    have := ((mem_curve_iff_of_le h (by linarith [h.pos])).1 hp).2
    rwa [hp1, Complex.ofReal_one, div_one] at this
  have hW : IsOpen ({z : ℂ | 1 - δ < ‖z‖} ∩ (rays (circlePoints k \ {p}))ᶜ) :=
    (isOpen_lt continuous_const continuous_norm).inter
      (isClosed_rays ((finite_range _).subset sdiff_subset)).isOpen_compl
  let e : OpenPartialHomeomorph ℂ ℂ := ((Homeomorph.mulLeft₀ p⁻¹ (inv_ne_zero hp0)
    ).toOpenPartialHomeomorph.trans (Complex.expOpenPartialHomeomorph.symm.trans
      (Homeomorph.mulLeft₀ (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)).toOpenPartialHomeomorph)
    ).restrOpen _ hW
  have he : ∀ z, e z = -Complex.I * Complex.log (p⁻¹ * z) := fun _ => rfl
  refine ⟨e, ⟨⟨trivial, ?_, trivial⟩, ?_, ?_⟩, ?_, fun z hz => ?_⟩
  · change p⁻¹ * p ∈ Complex.slitPlane
    rw [inv_mul_cancel₀ hp0]
    exact Complex.one_mem_slitPlane
  · change 1 - δ < ‖p‖
    linarith [h.pos]
  · intro h'
    rw [mem_rays_iff hp0, hp1, Complex.ofReal_one, div_one] at h'
    exact h'.2 rfl
  · rw [he, inv_mul_cancel₀ hp0, Complex.log_one, mul_zero]
  have hz' : 1 - δ < ‖z‖ ∧ z ∉ rays (circlePoints k \ {p}) := hz.2
  have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_trans (by linarith [h.lt_one]) hz'.1)
  have him : (e z).im = -Real.log ‖z‖ := by
    rw [he]
    simp [Complex.log_re, hp1]
  have hre : (e z).re = (p⁻¹ * z).arg := by
    rw [he]
    simp [Complex.log_im]
  have h1 : z ∈ closedBall 0 1 ↔ 0 ≤ (e z).im := by
    rw [him, mem_closedBall_zero_iff, neg_nonneg, Real.log_nonpos_iff (norm_nonneg z)]
  refine ⟨h1, ?_⟩
  rw [mem_curve_iff_of_le h hz'.1.le, ← h1, mem_closedBall_zero_iff, hre]
  refine and_congr_right fun _ => ?_
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
  have h2 : z / ‖z‖ ∈ circlePoints k ↔ z / ‖z‖ = p := by
    refine ⟨fun h' => by_contra fun hne => hz'.2 ((mem_rays_iff hz0).2 ⟨h', hne⟩), ?_⟩
    rintro h'
    rwa [h']
  rw [h2, div_eq_iff hn, Complex.arg_eq_zero_iff]
  constructor
  · intro h'
    have h3 : p⁻¹ * z = ‖z‖ := by
      conv_lhs => rw [h']
      rw [inv_mul_cancel_left₀ hp0]
    rw [h3]
    exact ⟨norm_nonneg z, rfl⟩
  · rintro ⟨h3, h4⟩
    have h5 : p⁻¹ * z = ((p⁻¹ * z).re : ℂ) := Complex.ext rfl h4
    have h6 : ‖z‖ = (p⁻¹ * z).re := by
      have := congrArg norm h5
      rwa [norm_mul, norm_inv, hp1, inv_one, one_mul, Complex.norm_real, Real.norm_of_nonneg h3]
        at this
    rw [h6, ← h5, mul_inv_cancel_left₀ hp0]

omit h in
theorem exists_hasCollar (P : T.Drawing) : ∃ δ, P.HasCollar δ :=
  P.isCollared.eventually_hasCollar.exists

theorem curve_inter_sphere : P.curve ∩ sphere 0 1 = circlePoints k := by
  ext z
  rw [mem_inter_iff, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨h', hz⟩
    have := ((mem_curve_iff_of_le h (by linarith [h.pos])).1 h').2
    rwa [hz, Complex.ofReal_one, div_one] at this
  · intro h'
    have hz : ‖z‖ = 1 := by
      obtain ⟨q, rfl⟩ := h'
      exact Circle.norm_coe _
    refine ⟨(mem_curve_iff_of_le h (by linarith [h.pos])).2 ⟨hz.le, ?_⟩, hz⟩
    rwa [hz, Complex.ofReal_one, div_one]

omit h

/-- The tangle diagram that the drawing `P` of a record shows. -/
def picture (P : T.Drawing) : TanglePicture k where
  curve := P.curve
  crossings := range P.centre
  overpasses := ⋃ c, P.strand c (T.oddOver c)
  isClosed_curve := P.isClosed_curve
  curve_subset := by
    refine union_subset (P.sUnion_arcs_subset.trans sdiff_subset) (iUnion_subset fun c =>
      iUnion_subset fun b => ?_)
    rintro _ ⟨w, hw, rfl⟩
    exact ball_subset_closedBall (P.closedBall_subset c ((P.coord_mem_closedBall c).2 hw.1))
  encard_ends := by
    obtain ⟨δ, h⟩ := P.exists_hasCollar
    rw [curve_inter_sphere h, circlePoints, ← image_univ, (exp_markAngle_injective k).encard_image,
      encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  one_notMem_curve h1 := by
    obtain ⟨δ, h⟩ := P.exists_hasCollar
    exact one_notMem_circlePoints k (curve_inter_sphere h ▸ ⟨h1, by simp⟩)
  finite_crossings := finite_range _
  crossings_subset := by
    rintro _ ⟨c, rfl⟩
    exact P.closedBall_subset c (mem_closedBall_self (P.radius_pos c).le)
  hasFlatChartAt z hz hzc := by
    obtain ⟨δ, h⟩ := P.exists_hasCollar
    exact hasFlatChartAt_curve h hz.1 (mem_ball_zero_iff.1 hz.2) hzc
  exists_axes := by
    obtain ⟨δ, h⟩ := P.exists_hasCollar
    rintro _ ⟨c, rfl⟩
    exact exists_axes_centre h c
  exists_halfAxis p hp := by
    obtain ⟨δ, h⟩ := P.exists_hasCollar
    exact exists_halfAxis_end h hp.1 (mem_sphere_zero_iff_norm.1 hp.2)

end TangleDiagram.Drawing

end BarNatan
