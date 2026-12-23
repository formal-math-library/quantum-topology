/-
Chains of curve diagrams in the plane, for the examples of loops of chains and of gons.
-/
import Canon.Skein.Diagram.KChain
import Canon.Lemmas.CurveDiagram.ChainExamples
import Canon.Lemmas.FundamentalGroup.VanKampen
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Chains of some curve diagrams in the plane

The material for the examples of loops of chains and of gons.

* General tools: concatenations of paths at their half times (`CurveDiagram.trans_half_left`,
  `CurveDiagram.trans_half_right`), injective concatenations (`CurveDiagram.injective_trans`,
  `CurveDiagram.trans_simple`), straight paths of the plane (`CurveDiagram.linePath`).
* The monogon `CurveDiagram.monogonArc`: the arcs `CurveDiagram.monogonTurn` at its puncture,
  the `1`-chain `CurveDiagram.monogonChain t` of its arc with a turn `t`, and the loop
  `CurveDiagram.monogonLoop T` along an arc `T` at the puncture.
* Four arcs at the puncture of the monogon: the chord `CurveDiagram.chordArc`, along which the
  loop is simple, contracts away from the puncture and runs round the frontier of a half disc;
  the chord with a curl `CurveDiagram.curlArc`; the chord run backwards
  `CurveDiagram.backArc`; the arc `CurveDiagram.roundArc` once round the puncture, along any
  arc of whose turn the loop does not contract (`CurveDiagram.not_exists_homotopy_monogonLoop`).
* Circle components: a circle component run once, `CurveDiagram.onceRound`, and as a `0`-chain,
  `CurveDiagram.loopChain`; the discs `CurveDiagram.farDisc` and `CurveDiagram.coreDisc` that
  the far loop and the core loop bound.
-/

open Set Topology
open scoped Manifold

namespace CurveDiagram

/-! ### Paths -/

/-- The concatenation of two injective paths is injective when the two paths meet only where the
first one ends and the second one starts. -/
theorem injective_trans {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) (hp : Function.Injective p) (hq : Function.Injective q)
    (h : ∀ s t, p s = q t → s = 1 ∧ t = 0) : Function.Injective (p.trans q) := by
  intro s t hst
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with h1 h2 h2
  · have e := congrArg Subtype.val (hp hst)
    exact Subtype.ext (by linarith [show 2 * (s : ℝ) = 2 * t from e])
  · have e := congrArg Subtype.val (h _ _ hst).2
    exact absurd (show 2 * (t : ℝ) - 1 = 0 from e) (by linarith [not_le.1 h2])
  · have e := congrArg Subtype.val (h _ _ hst.symm).2
    exact absurd (show 2 * (s : ℝ) - 1 = 0 from e) (by linarith [not_le.1 h1])
  · have e := congrArg Subtype.val (hq hst)
    exact Subtype.ext (by linarith [show 2 * (s : ℝ) - 1 = 2 * t - 1 from e])

/-- The first half of a concatenation of paths is the first path at double speed. -/
theorem trans_half_left {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) (t s : unitInterval) (h : (s : ℝ) = t / 2) : (p.trans q) s = p t := by
  have hs : (s : ℝ) ≤ 1 / 2 := by linarith [t.2.2]
  rw [Path.trans_apply, dif_pos hs]
  exact congrArg p (Subtype.ext (by change 2 * (s : ℝ) = t; linarith))

/-- The second half of a concatenation of paths is the second path at double speed. -/
theorem trans_half_right {X : Type*} [TopologicalSpace X] {x y z : X} (p : Path x y)
    (q : Path y z) (t s : unitInterval) (h : (s : ℝ) = (1 + t) / 2) : (p.trans q) s = q t := by
  rw [Path.trans_apply]
  split_ifs with hs
  · have ht : t = 0 := Subtype.ext (by change (t : ℝ) = 0; linarith [t.2.1])
    have h1 : (⟨2 * (s : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨s.2.1, hs⟩⟩ :
        unitInterval) = 1 := Subtype.ext (by change 2 * (s : ℝ) = 1; rw [h, ht]; norm_num)
    rw [h1, ht, p.target, q.source]
  · exact congrArg q (Subtype.ext (by change 2 * (s : ℝ) - 1 = t; linarith))

/-- The middle path of an injective concatenation of three paths is injective. -/
theorem injective_of_injective_trans_trans {X : Type*} [TopologicalSpace X] {w x y z : X}
    (p : Path w x) (q : Path x y) (r : Path y z)
    (h : Function.Injective (p.trans (q.trans r))) : Function.Injective q := by
  intro u v huv
  have hu : ∀ u : unitInterval, (u : ℝ) / 2 ∈ unitInterval := fun u ↦
    ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  have hu' : ∀ u : unitInterval, ((1 : ℝ) + u / 2) / 2 ∈ unitInterval := fun u ↦
    ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  have e : ∀ u : unitInterval, (p.trans (q.trans r)) ⟨_, hu' u⟩ = q u := fun u ↦ by
    rw [trans_half_right p (q.trans r) ⟨_, hu u⟩ ⟨_, hu' u⟩ rfl,
      trans_half_left q r u ⟨_, hu u⟩ rfl]
  have h1 := congrArg Subtype.val (h ((e u).trans (huv.trans (e v).symm)))
  exact Subtype.ext (by
    change ((1 : ℝ) + u / 2) / 2 = (1 + v / 2) / 2 at h1
    linarith)

/-- A loop made of two injective paths that meet only at their two common ends has no double
point, except that it ends where it starts. -/
theorem trans_simple {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y) (q : Path y x)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (h : ∀ s t, p s = q t → s = 1 ∧ t = 0 ∨ s = 0 ∧ t = 1) {s t : unitInterval}
    (hst : (p.trans q) s = (p.trans q) t) : s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  rw [Path.trans_apply, Path.trans_apply] at hst
  split_ifs at hst with h1 h2 h2
  · have e := congrArg Subtype.val (hp hst)
    exact .inl (Subtype.ext (by linarith [show 2 * (s : ℝ) = 2 * t from e]))
  · rcases h _ _ hst with ⟨-, e⟩ | ⟨e, e'⟩
    · have e1 := congrArg Subtype.val e
      exact absurd (show 2 * (t : ℝ) - 1 = 0 from e1) (by linarith [not_le.1 h2])
    · have e1 := congrArg Subtype.val e
      have e2 := congrArg Subtype.val e'
      exact .inr (.inl ⟨Subtype.ext (by linarith [show 2 * (s : ℝ) = 0 from e1]),
        Subtype.ext (by linarith [show 2 * (t : ℝ) - 1 = 1 from e2])⟩)
  · rcases h _ _ hst.symm with ⟨-, e⟩ | ⟨e, e'⟩
    · have e1 := congrArg Subtype.val e
      exact absurd (show 2 * (s : ℝ) - 1 = 0 from e1) (by linarith [not_le.1 h1])
    · have e1 := congrArg Subtype.val e
      have e2 := congrArg Subtype.val e'
      exact .inr (.inr ⟨Subtype.ext (by linarith [show 2 * (s : ℝ) - 1 = 1 from e2]),
        Subtype.ext (by linarith [show 2 * (t : ℝ) = 0 from e1])⟩)
  · have e := congrArg Subtype.val (hq hst)
    exact .inl (Subtype.ext (by linarith [show 2 * (s : ℝ) - 1 = 2 * t - 1 from e]))

/-- The straight path from `a` to `b` in the plane. -/
noncomputable def linePath (a b : ℂ) : Path a b where
  toFun t := a + (t : ℝ) • (b - a)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- A straight path between two points of a convex set stays in the set. -/
theorem linePath_mem {s : Set ℂ} (hs : Convex ℝ s) {a b : ℂ} (ha : a ∈ s) (hb : b ∈ s)
    (t : unitInterval) : linePath a b t ∈ s :=
  hs.add_smul_sub_mem ha hb t.2

/-- A straight path between two different points is injective. -/
theorem injective_linePath {a b : ℂ} (h : a ≠ b) : Function.Injective (linePath a b) := by
  intro s t hst
  have e : ((s : ℝ) - t) • (b - a) = 0 := by
    have h1 : a + (s : ℝ) • (b - a) = a + (t : ℝ) • (b - a) := hst
    rw [sub_smul, add_left_cancel h1, sub_self]
  rcases smul_eq_zero.1 e with h0 | h0
  · exact Subtype.ext (sub_eq_zero.1 h0)
  · exact absurd (sub_eq_zero.1 h0).symm h

/-! ### The monogon: its arc -/

/-- A quarter of the way round, the arc of the monogon passes through `1 + i`. -/
theorem curve_monogonArc_quarter (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) :
    monogonArc.curve c (1 / 4) = 1 + Complex.I := by
  rw [curve_monogonArc c ⟨by norm_num, by norm_num⟩, exp_two_pi_I_mul_eq,
    show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- Three quarters of the way round, the arc of the monogon passes through `1 - i`. -/
theorem curve_monogonArc_three_quarters (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) :
    monogonArc.curve c (3 / 4) = 1 - Complex.I := by
  rw [curve_monogonArc c ⟨by norm_num, by norm_num⟩, exp_two_pi_I_mul_eq,
    show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
    Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp
  ring

/-- The real part of a point of the arc of the monogon. -/
theorem re_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (monogonArc.curve c s).re = 1 + Real.cos (2 * Real.pi * s) := by
  rw [curve_monogonArc c hs, exp_two_pi_I_mul_eq]
  simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

/-- The imaginary part of a point of the arc of the monogon. -/
theorem im_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (monogonArc.curve c s).im = Real.sin (2 * Real.pi * s) := by
  rw [curve_monogonArc c hs, exp_two_pi_I_mul_eq]
  simp only [Complex.add_im, Complex.one_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add, add_zero]

/-- The arc of the monogon has no double point before its end. -/
theorem injOn_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) :
    InjOn (monogonArc.curve c) (Ico (0 : ℝ) 1) := by
  intro s hs t ht h
  rw [curve_monogonArc c (Ico_subset_Icc_self hs), curve_monogonArc c (Ico_subset_Icc_self ht)]
    at h
  exact exp_two_pi_I_mul_injOn_Ico hs ht (add_left_cancel h)

/-- The first half of the arc of the monogon lies above the real axis. -/
theorem im_curve_monogonArc_pos (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < (monogonArc.curve c s).im := by
  rw [im_curve_monogonArc c ⟨hs.1.le, by linarith [hs.2]⟩]
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
    (by nlinarith [Real.pi_pos, hs.2])

/-- The second half of the arc of the monogon lies below the real axis. -/
theorem im_curve_monogonArc_neg (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Ioo (1 / 2 : ℝ) 1) : (monogonArc.curve c s).im < 0 := by
  rw [im_curve_monogonArc c ⟨by linarith [hs.1], hs.2.le⟩, ← Real.sin_sub_two_pi]
  exact Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos, hs.2])
    (by nlinarith [Real.pi_pos, hs.1])

/-- The first half of the arc of the monogon meets the line `re z = 1` at the parameter `1 / 4`
only. -/
theorem eq_quarter_of_re_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) (1 / 2)) (h : (monogonArc.curve c s).re = 1) : s = 1 / 4 := by
  rw [re_curve_monogonArc c ⟨hs.1.le, by linarith [hs.2]⟩] at h
  have h1 : Real.cos (2 * Real.pi * s) = Real.cos (Real.pi / 2) := by
    rw [Real.cos_pi_div_two]
    linarith
  have h2 := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, hs.1], by nlinarith [Real.pi_pos, hs.2]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
  nlinarith [Real.pi_pos]

/-- The second half of the arc of the monogon meets the line `re z = 1` at the parameter `3 / 4`
only. -/
theorem eq_three_quarters_of_re_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL)
    {s : ℝ} (hs : s ∈ Ioo (1 / 2 : ℝ) 1) (h : (monogonArc.curve c s).re = 1) : s = 3 / 4 := by
  rw [re_curve_monogonArc c ⟨by linarith [hs.1], hs.2.le⟩, ← Real.cos_two_pi_sub] at h
  have h1 : Real.cos (2 * Real.pi - 2 * Real.pi * s) = Real.cos (Real.pi / 2) := by
    rw [Real.cos_pi_div_two]
    linarith
  have h2 := Real.injOn_cos ⟨by nlinarith [Real.pi_pos, hs.2], by nlinarith [Real.pi_pos, hs.1]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1
  nlinarith [Real.pi_pos]

/-- Between the parameters `1 / 4` and `3 / 4` the arc of the monogon lies on the left of the
line `re z = 1`. -/
theorem re_curve_monogonArc_le_one (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s : ℝ}
    (hs : s ∈ Icc (1 / 4 : ℝ) (3 / 4)) : (monogonArc.curve c s).re ≤ 1 := by
  rw [re_curve_monogonArc c ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  have := Real.cos_nonpos_of_pi_div_two_le_of_le
    (by nlinarith [Real.pi_pos, hs.1] : Real.pi / 2 ≤ 2 * Real.pi * s)
    (by nlinarith [Real.pi_pos, hs.2] : 2 * Real.pi * s ≤ Real.pi + Real.pi / 2)
  linarith

/-- A stretch of a component between two parameters of a convex set of parameters has all its
parameters in this set. -/
theorem strandParam_mem {J : Set ℝ} (hJ : Convex ℝ J) {a b : ℝ} (ha : a ∈ J) (hb : b ∈ J)
    (t : unitInterval) : a + t * (b - a) ∈ J :=
  hJ.add_smul_sub_mem ha hb t.2

/-- A stretch of the arc of the monogon between two different parameters other than the ends of
the arc is an injective path. -/
theorem injective_strandPath_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≠ b) :
    Function.Injective (monogonArc.strandPath c a b) := by
  intro s t hst
  have h := injOn_curve_monogonArc c
    (Ioo_subset_Ico_self (strandParam_mem (convex_Ioo 0 1) ha hb s))
    (Ioo_subset_Ico_self (strandParam_mem (convex_Ioo 0 1) ha hb t)) hst
  exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hab.symm) (add_left_cancel h))

/-! ### The monogon: arcs at the puncture -/

/-- The part of the closed disc of centre `2` and radius `2` on the left of the line
`re z = 3 / 2`. -/
def leftDisc : Set ℂ := Metric.closedBall 2 2 ∩ {z | z.re ≤ 3 / 2}

/-- The set `CurveDiagram.leftDisc` is convex. -/
theorem convex_leftDisc : Convex ℝ leftDisc :=
  (convex_closedBall 2 2).inter (convex_halfSpace_re_le _)

/-- A criterion for a point to lie in `CurveDiagram.leftDisc`. -/
theorem mem_leftDisc {z : ℂ} (h : |z.re - 2| + |z.im| ≤ 2) (h' : z.re ≤ 3 / 2) :
    z ∈ leftDisc := by
  refine ⟨mem_closedBall_iff_norm.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_), h'⟩
  simpa using h

/-- The set `CurveDiagram.leftDisc` lies in the closed disc, away from its centre. -/
theorem mem_closedBall_of_mem_leftDisc {z : ℂ} (h : z ∈ leftDisc) :
    z ∈ Metric.closedBall (2 : ℂ) 2 ∧ z ≠ 2 :=
  ⟨h.1, fun e ↦ by
    have h2 : z.re ≤ 3 / 2 := h.2
    rw [e] at h2
    norm_num at h2⟩

/-- An arc at the puncture `2` of the monogon, from the end of its arc to the start, in the
closed disc of centre `2` and radius `2`: it leaves the arc of the monogon at the parameter `a`
and comes back to it at the parameter `b`, along a given path in the punctured disc. -/
noncomputable def monogonTurn (a b : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (arc : Path (monogonArc.curve monogonSeg.comp a) (monogonArc.curve monogonSeg.comp b))
    (harc : ∀ t, arc t ∈ Metric.closedBall (2 : ℂ) 2 ∧ arc t ≠ 2) :
    monogonSeg.TurnArc monogonSeg true false :=
  .mk (Metric.closedBall 2 2) a b arc
    ⟨isClosedDisc_closedBall 2 two_pos, by
      rw [show monogonArc.curve monogonSeg.comp (monogonSeg.endpoint true) = 2 from
        curve_monogonArc_one _]
      exact Metric.closedBall_mem_nhds _ two_pos, by
      rw [show monogonArc.curve monogonSeg.comp (monogonSeg.endpoint true) = 2 from
        curve_monogonArc_one _]
      exact fun x hx ↦ Finset.mem_singleton.1 hx.1,
      (curve_monogonArc_zero _).trans (curve_monogonArc_one _).symm, by
      change a ∈ uIcc (0 : ℝ) 1 \ {1}
      rw [uIcc_of_le zero_le_one]
      exact ⟨Ioo_subset_Icc_self ha, ha.2.ne⟩, by
      change b ∈ uIcc (0 : ℝ) 1 \ {0}
      rw [uIcc_of_le zero_le_one]
      exact ⟨Ioo_subset_Icc_self hb, hb.1.ne'⟩,
      image_subset_iff.2 fun s _ ↦ curve_monogonArc_mem_closedBall _ s,
      image_subset_iff.2 fun s _ ↦ curve_monogonArc_mem_closedBall _ s, by
      rintro _ ⟨t, rfl⟩
      exact ⟨(harc t).1, fun h ↦ (harc t).2 (Finset.mem_singleton.1 h)⟩⟩

/-- The loop made of the stretch of the arc of the monogon from the end of an arc at the
puncture to the start of this arc, followed by the arc. -/
noncomputable def monogonLoop (T : monogonSeg.TurnArc monogonSeg true false) :
    Path (monogonArc.curve monogonSeg.comp T.snd) (monogonArc.curve monogonSeg.comp T.snd) :=
  (monogonArc.strandPath monogonSeg.comp T.snd T.fst).trans T.arc

/-- The arc of the monogon with a turn at the marked point, from its end to its start, as a
`1`-chain. -/
noncomputable def monogonChain (t : monogonSeg.Turn monogonSeg true false) :
    monogonArc.KChain 1 where
  seg _ := monogonSeg
  loop h := absurd h one_ne_zero
  junction _ := (curve_monogonArc_one _).trans (curve_monogonArc_zero _).symm
  turn _ _ := t
  isSegment _ := Or.inl rfl
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The end of the arc of the monogon lies over the marked point. -/
theorem curve_monogonSeg_tgt_mem :
    monogonArc.curve monogonSeg.comp monogonSeg.tgt ∈ ({2} : Finset ℂ) := by
  rw [show monogonArc.curve monogonSeg.comp monogonSeg.tgt = 2 from curve_monogonArc_one _]
  exact Finset.mem_singleton_self _

/-- The real part of a point of a straight path. -/
theorem re_linePath (a b : ℂ) (t : unitInterval) :
    (linePath a b t).re = a.re + t * (b.re - a.re) := by
  change (a + (t : ℝ) • (b - a)).re = _
  simp

/-- A corner on the monogon without double point: a stretch of the arc of the monogon up to the
parameter `a`, then a path on the line `re z = 1`, then a stretch of the arc from the parameter
`b` on, when the two stretches meet the line only at their ends `a` and `b` and lie at
different heights. -/
theorem injective_corner (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {a b a₀ b₀ : ℝ}
    (L : Path (monogonArc.curve c a) (monogonArc.curve c b)) (hL : Function.Injective L)
    (hre : ∀ t, (L t).re = 1) (ha : a ∈ Ioo (0 : ℝ) 1) (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hne : a₀ ≠ a)
    (hb : b ∈ Ioo (0 : ℝ) 1) (hb₀ : b₀ ∈ Ioo (0 : ℝ) 1) (hne' : b ≠ b₀)
    (h1 : ∀ t : unitInterval, (monogonArc.curve c (a₀ + t * (a - a₀))).re = 1 →
      a₀ + t * (a - a₀) = a)
    (h3 : ∀ t : unitInterval, (monogonArc.curve c (b + t * (b₀ - b))).re = 1 →
      b + t * (b₀ - b) = b)
    (him : ∀ s t : unitInterval, (monogonArc.curve c (a₀ + s * (a - a₀))).im ≠
      (monogonArc.curve c (b + t * (b₀ - b))).im) :
    Function.Injective ((monogonArc.strandPath c a₀ a).trans
      (L.trans (monogonArc.strandPath c b b₀))) := by
  have i1 := injective_strandPath_monogonArc c ha₀ ha hne
  have i3 := injective_strandPath_monogonArc c hb hb₀ hne'
  refine injective_trans _ _ i1 (injective_trans _ _ hL i3 fun s t h ↦ ?_) fun s t h ↦ ?_
  · have ht : b + t * (b₀ - b) = b := h3 t (by
      rw [← hre s]
      exact congrArg Complex.re h.symm)
    have ht0 : t = 0 := Subtype.ext ((mul_eq_zero.1 (by linarith :
      (t : ℝ) * (b₀ - b) = 0)).resolve_right (sub_ne_zero.2 hne'.symm))
    refine ⟨hL (h.trans ?_), ht0⟩
    rw [ht0, Path.source, Path.target]
  · rw [Path.trans_apply] at h
    split_ifs at h with ht
    · have hs : a₀ + s * (a - a₀) = a := h1 s (by
        rw [← hre ⟨2 * t, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩]
        exact congrArg Complex.re h)
      have hs1 : s = 1 := Subtype.ext (sub_eq_zero.1 ((mul_eq_zero.1 (by
        change ((s : ℝ) - 1) * (a - a₀) = 0
        linarith)).resolve_right (sub_ne_zero.2 hne.symm)))
      have h2 := congrArg Subtype.val (hL (h.symm.trans (by rw [hs1, Path.target, Path.source])))
      exact ⟨hs1, Subtype.ext (by
        change 2 * (t : ℝ) = 0 at h2
        change (t : ℝ) = 0
        linarith)⟩
    · exact absurd (congrArg Complex.im h) (him s _)

/-! ### The monogon: the chord -/

/-- The point `1 - i` lies in `CurveDiagram.leftDisc`. -/
theorem one_sub_I_mem_leftDisc : (1 - Complex.I : ℂ) ∈ leftDisc :=
  mem_leftDisc (by norm_num [abs_of_neg]) (by norm_num)

/-- The point `1 + i` lies in `CurveDiagram.leftDisc`. -/
theorem one_add_I_mem_leftDisc : (1 + Complex.I : ℂ) ∈ leftDisc :=
  mem_leftDisc (by norm_num [abs_of_neg]) (by norm_num)

/-- The arc at the puncture of the monogon along the chord from `1 - i` to `1 + i`: the short
way from the end of the arc of the monogon to its start, on the left of the puncture. -/
noncomputable def chordArc : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurn (3 / 4) (1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ((linePath (1 - Complex.I) (1 + Complex.I)).cast (curve_monogonArc_three_quarters _)
      (curve_monogonArc_quarter _))
    fun t ↦ mem_closedBall_of_mem_leftDisc
      (linePath_mem convex_leftDisc one_sub_I_mem_leftDisc one_add_I_mem_leftDisc t)

/-- The chord leaves the arc of the monogon at the parameter `3 / 4`. -/
theorem fst_chordArc : chordArc.fst = 3 / 4 :=
  rfl

/-- The chord comes back to the arc of the monogon at the parameter `1 / 4`. -/
theorem snd_chordArc : chordArc.snd = 1 / 4 :=
  rfl

/-- The chord lies on the line `re z = 1`. -/
theorem re_chordArc (t : unitInterval) : (chordArc.arc t).re = 1 := by
  change (linePath (1 - Complex.I) (1 + Complex.I) t).re = 1
  rw [re_linePath]
  simp

/-- The corner of the monogon rounded along the chord has no double point: the stretch of the
arc from the parameter `5 / 8` to the chord, the chord, and the stretch of the arc from the chord
to the parameter `3 / 8`. -/
theorem injective_corner_chordArc :
    Function.Injective ((monogonArc.strandPath monogonSeg.comp (5 / 8) chordArc.fst).trans
      (chordArc.arc.trans (monogonArc.strandPath monogonSeg.comp chordArc.snd (3 / 8)))) := by
  have hJ : ∀ t : unitInterval, (5 / 8 : ℝ) + t * (3 / 4 - 5 / 8) ∈ Ioo (1 / 2 : ℝ) 1 := fun t ↦
    strandParam_mem (convex_Ioo _ _) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ t
  have hJ' : ∀ t : unitInterval, (1 / 4 : ℝ) + t * (3 / 8 - 1 / 4) ∈ Ioo (0 : ℝ) (1 / 2) :=
    fun t ↦ strandParam_mem (convex_Ioo _ _) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ t
  have hne : (1 - Complex.I : ℂ) ≠ 1 + Complex.I := fun h ↦ by
    have h1 := congrArg Complex.im h
    norm_num at h1
  exact injective_corner _ chordArc.arc (injective_linePath hne) re_chordArc
    (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num : (5 / 8 : ℝ) ≠ 3 / 4)
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num : (1 / 4 : ℝ) ≠ 3 / 8)
    (fun t h ↦ eq_three_quarters_of_re_curve_monogonArc _ (hJ t) h)
    (fun t h ↦ eq_quarter_of_re_curve_monogonArc _ (hJ' t) h)
    fun s t ↦ ((im_curve_monogonArc_neg _ (hJ s)).trans (im_curve_monogonArc_pos _ (hJ' t))).ne

/-- The chord comes back to the arc of the monogon before the point where it leaves it. -/
theorem snd_chordArc_mem : chordArc.snd ∈ uIcc (0 : ℝ) chordArc.fst \ {chordArc.fst} := by
  rw [fst_chordArc, snd_chordArc, uIcc_of_le (by norm_num)]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The corner of the monogon can be rounded along the chord without double point, between two
parameters of the arc of the monogon on the two sides of the chord. -/
theorem exists_injective_corner_chordArc :
    ∃ c ∈ uIcc chordArc.snd chordArc.fst \ {chordArc.fst},
      ∃ d ∈ uIcc chordArc.snd chordArc.fst \ {chordArc.snd}, Function.Injective
        ((monogonArc.strandPath monogonSeg.comp c chordArc.fst).trans
          (chordArc.arc.trans (monogonArc.strandPath monogonSeg.comp chordArc.snd d))) := by
  refine ⟨5 / 8, ?_, 3 / 8, ?_, injective_corner_chordArc⟩
  · rw [fst_chordArc, snd_chordArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · rw [fst_chordArc, snd_chordArc, uIcc_of_le (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- The loop of the monogon along the chord contracts away from the marked point: it lies on
the left of the line `re z = 1`. -/
theorem exists_homotopy_monogonLoop_chordArc :
    ∃ F : Path.Homotopy (monogonLoop chordArc) (Path.refl _),
      ∀ q, F q ∉ ({2} : Finset ℂ) := by
  have h1 : ∀ t, (monogonArc.strandPath monogonSeg.comp chordArc.snd chordArc.fst t).re ≤ 1 :=
    fun t ↦ by
      change (monogonArc.curve monogonSeg.comp ((1 / 4 : ℝ) + t * (3 / 4 - 1 / 4))).re ≤ 1
      exact re_curve_monogonArc_le_one _ (strandParam_mem (convex_Icc _ _)
        ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t)
  have h2 : (monogonArc.curve monogonSeg.comp chordArc.snd).re ≤ 1 :=
    re_curve_monogonArc_le_one _ (⟨le_rfl, by norm_num⟩ : (1 / 4 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4))
  obtain ⟨F, hF⟩ := exists_homotopy_of_convex (convex_halfSpace_re_le 1) (monogonLoop chordArc)
    (Path.refl _) (Path.trans_mem h1 fun t ↦ (re_chordArc t).le) fun _ ↦ h2
  refine ⟨F, fun q h ↦ ?_⟩
  have h3 : (F q).re ≤ 1 := hF q
  rw [Finset.mem_singleton.1 h] at h3
  norm_num at h3

/-! ### The monogon: the half disc -/

/-- The left half of the closed disc of centre `1` and radius `1`. -/
def halfDisc : Set ℂ := Metric.closedBall 1 1 ∩ {z | z.re ≤ 1}

/-- The half disc is convex. -/
theorem convex_halfDisc : Convex ℝ halfDisc :=
  (convex_closedBall 1 1).inter (convex_halfSpace_re_le _)

/-- The half disc is compact. -/
theorem isCompact_halfDisc : IsCompact halfDisc :=
  (isCompact_closedBall 1 1).inter_right (isClosed_le Complex.continuous_re continuous_const)

/-- The interior of the half disc. -/
theorem interior_halfDisc : interior halfDisc = Metric.ball 1 1 ∩ {z | z.re < 1} := by
  rw [halfDisc, interior_inter, interior_closedBall _ one_ne_zero,
    Complex.interior_setOfPred_re_le]

/-- The half disc has interior points. -/
theorem nonempty_interior_halfDisc : (interior halfDisc).Nonempty := by
  refine ⟨1 / 2, ?_⟩
  rw [interior_halfDisc]
  refine ⟨mem_ball_iff_norm.2 ?_, ?_⟩
  · rw [show (1 / 2 : ℂ) - 1 = -(1 / 2) by ring, norm_neg]
    norm_num
  · change (1 / 2 : ℂ).re < 1
    norm_num

/-- The frontier of the half disc: half a circle and a diameter. -/
theorem frontier_halfDisc :
    frontier halfDisc = {z | z ∈ halfDisc ∧ (‖z - 1‖ = 1 ∨ z.re = 1)} := by
  rw [frontier, isCompact_halfDisc.isClosed.closure_eq, interior_halfDisc]
  ext z
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra hc
    rw [not_or] at hc
    exact hn ⟨mem_ball_iff_norm.2 (lt_of_le_of_ne (mem_closedBall_iff_norm.1 hz.1) hc.1),
      lt_of_le_of_ne hz.2 hc.2⟩
  · rintro ⟨hz, h | h⟩
    · exact ⟨hz, fun hn ↦ (mem_ball_iff_norm.1 hn.1).ne h⟩
    · exact ⟨hz, fun hn ↦ (show z.re < 1 from hn.2).ne h⟩

/-- The half disc does not contain the marked point of the monogon. -/
theorem two_notMem_halfDisc : (2 : ℂ) ∉ halfDisc := fun h ↦ by
  have h2 : (2 : ℂ).re ≤ 1 := h.2
  norm_num at h2

/-- Each point of the unit circle is `exp (2πis)` for some `s` in `[0, 1)`. -/
theorem exists_mem_Ico_exp_two_pi_I_mul_eq {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ u ∈ Ico (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * u) = w := by
  obtain ⟨s, hs⟩ := exists_exp_two_pi_I_mul_eq hw
  refine ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, ?_⟩
  rw [← hs]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨-⌊s⌋, by
    rw [← Int.self_sub_floor]
    push_cast
    ring⟩

/-- Between the parameters `1 / 4` and `3 / 4` the arc of the monogon meets the line
`re z = 1` at its two ends only. -/
theorem eq_or_eq_of_re_curve_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {u : ℝ}
    (hu : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) (h : (monogonArc.curve c u).re = 1) :
    u = 1 / 4 ∨ u = 3 / 4 := by
  rcases lt_trichotomy u (1 / 2) with h1 | h1 | h1
  · exact .inl (eq_quarter_of_re_curve_monogonArc c ⟨by linarith [hu.1], h1⟩ h)
  · rw [h1, curve_monogonArc_half] at h
    norm_num at h
  · exact .inr (eq_three_quarters_of_re_curve_monogonArc c ⟨h1, by linarith [hu.2]⟩ h)

/-- The loop of the monogon along the chord has no double point, except that it ends where it
starts. -/
theorem monogonLoop_chordArc_simple {s t : unitInterval}
    (h : monogonLoop chordArc s = monogonLoop chordArc t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have hne : (1 - Complex.I : ℂ) ≠ 1 + Complex.I := fun h ↦ by
    have h1 := congrArg Complex.im h
    norm_num at h1
  have hq : Function.Injective chordArc.arc := injective_linePath hne
  refine trans_simple _ _ (injective_strandPath_monogonArc _
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1) (by norm_num)) hq
    (fun a b hab ↦ ?_) h
  have hu : (1 / 4 : ℝ) + a * (3 / 4 - 1 / 4) ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ a
  have hre : (monogonArc.curve monogonSeg.comp ((1 / 4 : ℝ) + a * (3 / 4 - 1 / 4))).re = 1 :=
    (congrArg Complex.re hab).trans (re_chordArc b)
  rcases eq_or_eq_of_re_curve_monogonArc _ hu hre with e | e
  · have ha : a = 0 := Subtype.ext (by
      change (a : ℝ) = 0
      linarith)
    exact .inr ⟨ha, hq (hab.symm.trans ((congrArg _ ha).trans
      ((Path.source _).trans (Path.target chordArc.arc).symm)))⟩
  · have ha : a = 1 := Subtype.ext (by
      change (a : ℝ) = 1
      linarith)
    exact .inl ⟨ha, hq (hab.symm.trans ((congrArg _ ha).trans
      ((Path.target _).trans (Path.source chordArc.arc).symm)))⟩

/-- The loop of the monogon along the chord runs round the frontier of the half disc. -/
theorem range_monogonLoop_chordArc : range (monogonLoop chordArc) = frontier halfDisc := by
  rw [monogonLoop, Path.trans_range, frontier_halfDisc]
  ext z
  constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · have hu : (1 / 4 : ℝ) + t * (3 / 4 - 1 / 4) ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
        strandParam_mem (convex_Icc _ _) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ t
      have hn : ‖monogonArc.curve monogonSeg.comp ((1 / 4 : ℝ) + t * (3 / 4 - 1 / 4)) - 1‖ = 1 := by
        rw [curve_monogonArc _ ⟨by linarith [hu.1], by linarith [hu.2]⟩, add_sub_cancel_left,
          norm_exp_two_pi_I_mul]
      exact ⟨⟨mem_closedBall_iff_norm.2 hn.le, show (monogonArc.curve monogonSeg.comp
        ((1 / 4 : ℝ) + t * (3 / 4 - 1 / 4))).re ≤ 1 from re_curve_monogonArc_le_one _ hu⟩,
        .inl hn⟩
    · have hre := re_chordArc t
      have hn : ‖chordArc.arc t - 1‖ ≤ 1 := by
        change ‖(1 - Complex.I : ℂ) + (t : ℝ) • ((1 + Complex.I) - (1 - Complex.I)) - 1‖ ≤ 1
        rw [Complex.real_smul, show (1 - Complex.I : ℂ) + (t : ℝ) * ((1 + Complex.I) -
          (1 - Complex.I)) - 1 = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
      exact ⟨⟨mem_closedBall_iff_norm.2 hn, hre.le⟩, .inr hre⟩
  · rintro ⟨⟨hz1, hz2⟩, h | h⟩
    · obtain ⟨u, hu, hexp⟩ := exists_mem_Ico_exp_two_pi_I_mul_eq h
      have hz : z = 1 + Complex.exp (2 * Real.pi * Complex.I * u) := by
        rw [hexp]
        ring
      have hcos : Real.cos (2 * Real.pi * u) ≤ 0 := by
        have h1 : z.re ≤ 1 := hz2
        rw [hz, exp_two_pi_I_mul_eq] at h1
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
          add_zero] at h1
        linarith
      have hu' : u ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
        constructor
        · by_contra hlt
          have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * u)
            ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, not_le.1 hlt]⟩
          linarith
        · by_contra hlt
          have := Real.cos_pos_of_mem_Ioo (x := 2 * Real.pi * u - 2 * Real.pi)
            ⟨by nlinarith [Real.pi_pos, not_le.1 hlt], by nlinarith [Real.pi_pos, hu.2]⟩
          rw [Real.cos_sub_two_pi] at this
          linarith
      refine .inl ⟨⟨2 * (u - 1 / 4), by linarith [hu'.1], by linarith [hu'.2]⟩, ?_⟩
      change monogonArc.curve monogonSeg.comp ((1 / 4 : ℝ) + (2 * (u - 1 / 4)) * (3 / 4 - 1 / 4))
        = z
      rw [show (1 / 4 : ℝ) + (2 * (u - 1 / 4)) * (3 / 4 - 1 / 4) = u by ring,
        curve_monogonArc _ ⟨hu.1, hu.2.le⟩, hz]
    · have him : |z.im| ≤ 1 := by
        have h1 : ‖z - 1‖ ≤ 1 := mem_closedBall_iff_norm.1 hz1
        have h3 := Complex.abs_im_le_norm (z - 1)
        rw [Complex.sub_im, Complex.one_im, sub_zero] at h3
        exact h3.trans h1
      refine .inr ⟨⟨(z.im + 1) / 2, by linarith [(abs_le.1 him).1], by
        linarith [(abs_le.1 him).2]⟩, ?_⟩
      change (1 - Complex.I : ℂ) + ((z.im + 1) / 2 : ℝ) • ((1 + Complex.I) - (1 - Complex.I)) = z
      apply Complex.ext
      · simp [h]
      · simp

/-! ### The monogon: the chord with a curl -/

/-- A path from `1 - i` to `1 + i` with a curl: four straight pieces, through `1 + i / 2`,
`1 / 2` and `3 / 2`, the third of which crosses the first at the point `1`. -/
noncomputable def curlPath : Path (1 - Complex.I) (1 + Complex.I) :=
  ((linePath (1 - Complex.I) (1 + Complex.I / 2)).trans
    (linePath (1 + Complex.I / 2) (1 / 2))).trans
      ((linePath (1 / 2) (3 / 2)).trans (linePath (3 / 2) (1 + Complex.I)))

/-- The path with a curl stays in `CurveDiagram.leftDisc`. -/
theorem curlPath_mem (t : unitInterval) : curlPath t ∈ leftDisc := by
  have hB : (1 + Complex.I / 2 : ℂ) ∈ leftDisc :=
    mem_leftDisc (by norm_num [abs_of_neg]) (by norm_num)
  have hC : (1 / 2 : ℂ) ∈ leftDisc := mem_leftDisc (by norm_num [abs_of_neg]) (by norm_num)
  have hD : (3 / 2 : ℂ) ∈ leftDisc := mem_leftDisc (by norm_num [abs_of_neg]) (by norm_num)
  exact Path.trans_mem
    (Path.trans_mem (linePath_mem convex_leftDisc one_sub_I_mem_leftDisc hB)
      (linePath_mem convex_leftDisc hB hC))
    (Path.trans_mem (linePath_mem convex_leftDisc hC hD)
      (linePath_mem convex_leftDisc hD one_add_I_mem_leftDisc)) t

/-- The path with a curl passes through `1` at the time `1 / 6`. -/
theorem curlPath_one_sixth : curlPath ⟨1 / 6, by norm_num, by norm_num⟩ = 1 := by
  rw [curlPath, trans_half_left _ _ ⟨1 / 3, by norm_num, by norm_num⟩ _ (by norm_num),
    trans_half_left _ _ ⟨2 / 3, by norm_num, by norm_num⟩ _ (by norm_num)]
  change (1 - Complex.I : ℂ) + ((2 / 3 : ℝ)) • ((1 + Complex.I / 2) - (1 - Complex.I)) = 1
  rw [Complex.real_smul]
  push_cast
  ring

/-- The path with a curl passes through `1` again at the time `5 / 8`. -/
theorem curlPath_five_eighths : curlPath ⟨5 / 8, by norm_num, by norm_num⟩ = 1 := by
  rw [curlPath, trans_half_right _ _ ⟨1 / 4, by norm_num, by norm_num⟩ _ (by norm_num),
    trans_half_left _ _ ⟨1 / 2, by norm_num, by norm_num⟩ _ (by norm_num)]
  change (1 / 2 : ℂ) + ((1 / 2 : ℝ)) • ((3 / 2 : ℂ) - 1 / 2) = 1
  rw [Complex.real_smul]
  push_cast
  ring

/-- The arc at the puncture of the monogon along the path with a curl, between the same two
points as the chord. -/
noncomputable def curlArc : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurn (3 / 4) (1 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (curlPath.cast (curve_monogonArc_three_quarters _) (curve_monogonArc_quarter _))
    fun t ↦ mem_closedBall_of_mem_leftDisc (curlPath_mem t)

/-- The arc with a curl has a double point. -/
theorem not_injective_curlArc : ¬ Function.Injective curlArc.arc := fun h ↦ by
  have h1 := congrArg Subtype.val (@h ⟨1 / 6, by norm_num, by norm_num⟩
    ⟨5 / 8, by norm_num, by norm_num⟩ (curlPath_one_sixth.trans curlPath_five_eighths.symm))
  norm_num at h1

/-- The arc with a curl comes back to the arc of the monogon before the point where it leaves
it. -/
theorem snd_curlArc_mem : curlArc.snd ∈ uIcc (0 : ℝ) curlArc.fst \ {curlArc.fst} := by
  change (1 / 4 : ℝ) ∈ uIcc (0 : ℝ) (3 / 4) \ {3 / 4}
  rw [uIcc_of_le (by norm_num)]
  exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-! ### The monogon: the chord run backwards -/

/-- The arc at the puncture of the monogon along the chord from `1 + i` to `1 - i`: it leaves
the arc of the monogon at the parameter `1 / 4` and comes back to it at the parameter `3 / 4`,
so that the stretch of the arc of the monogon between its two ends is left out. -/
noncomputable def backArc : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurn (1 / 4) (3 / 4) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    ((linePath (1 + Complex.I) (1 - Complex.I)).cast (curve_monogonArc_quarter _)
      (curve_monogonArc_three_quarters _))
    fun t ↦ mem_closedBall_of_mem_leftDisc
      (linePath_mem convex_leftDisc one_add_I_mem_leftDisc one_sub_I_mem_leftDisc t)

/-- The chord run backwards leaves the arc of the monogon at the parameter `1 / 4`. -/
theorem fst_backArc : backArc.fst = 1 / 4 :=
  rfl

/-- The chord run backwards comes back to the arc of the monogon at the parameter `3 / 4`. -/
theorem snd_backArc : backArc.snd = 3 / 4 :=
  rfl

/-- The corner of the monogon along the chord run backwards has no double point either: the
stretch of the arc backwards from the parameter `3 / 8` to the chord, the chord, and the stretch
of the arc backwards from the chord to the parameter `5 / 8`. -/
theorem injective_corner_backArc :
    Function.Injective ((monogonArc.strandPath monogonSeg.comp (3 / 8) backArc.fst).trans
      (backArc.arc.trans (monogonArc.strandPath monogonSeg.comp backArc.snd (5 / 8)))) := by
  have hJ : ∀ t : unitInterval, (3 / 8 : ℝ) + t * (1 / 4 - 3 / 8) ∈ Ioo (0 : ℝ) (1 / 2) := fun t ↦
    strandParam_mem (convex_Ioo _ _) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ t
  have hJ' : ∀ t : unitInterval, (3 / 4 : ℝ) + t * (5 / 8 - 3 / 4) ∈ Ioo (1 / 2 : ℝ) 1 :=
    fun t ↦ strandParam_mem (convex_Ioo _ _) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ t
  have hne : (1 + Complex.I : ℂ) ≠ 1 - Complex.I := fun h ↦ by
    have h1 := congrArg Complex.im h
    norm_num at h1
  refine injective_corner _ backArc.arc (injective_linePath hne) (fun t ↦ ?_)
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (3 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num : (3 / 8 : ℝ) ≠ 1 / 4)
    (⟨by norm_num, by norm_num⟩ : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (⟨by norm_num, by norm_num⟩ : (5 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (by norm_num : (3 / 4 : ℝ) ≠ 5 / 8)
    (fun t h ↦ eq_quarter_of_re_curve_monogonArc _ (hJ t) h)
    (fun t h ↦ eq_three_quarters_of_re_curve_monogonArc _ (hJ' t) h)
    fun s t ↦ ((im_curve_monogonArc_neg _ (hJ' t)).trans (im_curve_monogonArc_pos _ (hJ s))).ne'
  change (linePath (1 + Complex.I) (1 - Complex.I) t).re = 1
  rw [re_linePath]
  simp

/-- The corner of the monogon along the chord run backwards is without double point between two
parameters of the arc of the monogon on the two sides of the chord. -/
theorem exists_injective_corner_backArc :
    ∃ c ∈ uIcc backArc.snd backArc.fst \ {backArc.fst},
      ∃ d ∈ uIcc backArc.snd backArc.fst \ {backArc.snd}, Function.Injective
        ((monogonArc.strandPath monogonSeg.comp c backArc.fst).trans
          (backArc.arc.trans (monogonArc.strandPath monogonSeg.comp backArc.snd d))) := by
  refine ⟨3 / 8, ?_, 5 / 8, ?_, injective_corner_backArc⟩
  · rw [fst_backArc, snd_backArc, uIcc_of_ge (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  · rw [fst_backArc, snd_backArc, uIcc_of_ge (by norm_num)]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩

/-! ### The monogon: winding round the puncture -/

/-- The arcs at the puncture `2` of the monogon avoid `2`. -/
theorem turnArc_monogonArc_ne (T : monogonSeg.TurnArc monogonSeg true false)
    (t : unitInterval) : T.arc t ≠ 2 :=
  fun h ↦ (T.range_arc ⟨t, rfl⟩).2 (by rw [h]; exact Finset.mem_singleton_self _)

/-- An arc at the puncture of the monogon leaves the arc of the monogon strictly between its
two ends. -/
theorem fst_turnArc_monogonArc_mem (T : monogonSeg.TurnArc monogonSeg true false) :
    T.fst ∈ Ioo (0 : ℝ) 1 := by
  have h := T.fst_mem
  change T.fst ∈ uIcc (0 : ℝ) 1 \ {1} at h
  rw [uIcc_of_le zero_le_one] at h
  refine ⟨lt_of_le_of_ne h.1.1 fun h0 ↦ turnArc_monogonArc_ne T 0 ?_, lt_of_le_of_ne h.1.2 h.2⟩
  rw [T.arc.source, ← h0, curve_monogonArc_zero]

/-- An arc at the puncture of the monogon comes back to the arc of the monogon strictly between
its two ends. -/
theorem snd_turnArc_monogonArc_mem (T : monogonSeg.TurnArc monogonSeg true false) :
    T.snd ∈ Ioo (0 : ℝ) 1 := by
  have h := T.snd_mem
  change T.snd ∈ uIcc (0 : ℝ) 1 \ {0} at h
  rw [uIcc_of_le zero_le_one] at h
  refine ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.2), lt_of_le_of_ne h.1.2 fun h1 ↦
    turnArc_monogonArc_ne T 1 ?_⟩
  rw [T.arc.target, h1, curve_monogonArc_one]

/-- A stretch of the arc of the monogon strictly between its ends lies to the left of the
marked point. -/
theorem re_strandPath_monogonArc_lt (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) {s s' : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hs' : s' ∈ Ioo (0 : ℝ) 1) (t : unitInterval) :
    (monogonArc.strandPath c s s' t).re < (2 : ℂ).re :=
  re_curve_monogonArc_lt c (strandParam_mem (convex_Ioo 0 1) hs hs' t)

/-- The winding round the puncture of the monogon does not change under a move between arcs. -/
theorem windAt_eq_of_slides {T T' : monogonSeg.TurnArc monogonSeg true false}
    (h : T.Slides T') :
    Winding.windAt 2 T.arc (turnArc_monogonArc_ne T) =
      Winding.windAt 2 T'.arc (turnArc_monogonArc_ne T') := by
  obtain ⟨-, F, hF⟩ := h
  exact Winding.windAt_eq_of_homotopy_trans 2 T.arc T'.arc _ _ (turnArc_monogonArc_ne T)
    (turnArc_monogonArc_ne T')
    (re_strandPath_monogonArc_lt _ (fst_turnArc_monogonArc_mem T) (fst_turnArc_monogonArc_mem T'))
    (re_strandPath_monogonArc_lt _ (snd_turnArc_monogonArc_mem T') (snd_turnArc_monogonArc_mem T))
    F (fun q e ↦ (hF q).2 (by rw [e]; exact Finset.mem_singleton_self _))

/-- The winding round the puncture of the monogon is an invariant of the turn. -/
theorem windAt_eq_of_mk_eq {T T' : monogonSeg.TurnArc monogonSeg true false}
    (h : (Quot.mk _ T : monogonSeg.Turn monogonSeg true false) = Quot.mk _ T') :
    Winding.windAt 2 T.arc (turnArc_monogonArc_ne T) =
      Winding.windAt 2 T'.arc (turnArc_monogonArc_ne T') := by
  have key : ∀ T T' : monogonSeg.TurnArc monogonSeg true false,
      Relation.EqvGen WeakSegment.TurnArc.Slides T T' →
        Winding.windAt 2 T.arc (turnArc_monogonArc_ne T) =
          Winding.windAt 2 T'.arc (turnArc_monogonArc_ne T') := by
    intro T T' hT
    induction hT with
    | rel x y hxy => exact windAt_eq_of_slides hxy
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key _ _ (Quot.eqvGen_exact h)

/-- The arc at the puncture of the monogon that runs once round the puncture, from the point `0`
of the arc of the monogon back to this point. -/
noncomputable def roundArc : monogonSeg.TurnArc monogonSeg true false :=
  monogonTurn (1 / 2) (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (roundPath.cast (curve_monogonArc_half _) (curve_monogonArc_half _))
    fun t ↦ ⟨mem_closedBall_iff_norm.2 (norm_roundPath_sub t).le, roundPath_ne t⟩

/-- The round arc winds once round the puncture of the monogon. -/
theorem windAt_roundArc :
    Winding.windAt 2 roundArc.arc (turnArc_monogonArc_ne roundArc) =
      2 * Real.pi * Complex.I :=
  (Winding.windAt_cast 2 roundPath (curve_monogonArc_half _) (curve_monogonArc_half _)
    roundPath_ne).trans windAt_roundPath

/-- The loop of the monogon along an arc at the puncture avoids the puncture. -/
theorem monogonLoop_ne (T : monogonSeg.TurnArc monogonSeg true false) (t : unitInterval) :
    monogonLoop T t ≠ 2 :=
  Path.trans_mem (s := {z | z ≠ 2}) (fun t ↦ Winding.ne_of_re_lt (re_strandPath_monogonArc_lt _
    (snd_turnArc_monogonArc_mem T) (fst_turnArc_monogonArc_mem T) t)) (turnArc_monogonArc_ne T) t

/-- The loop of the monogon along an arc at the puncture winds round the puncture as the arc
does. -/
theorem windAt_monogonLoop (T : monogonSeg.TurnArc monogonSeg true false) :
    Winding.windAt 2 (monogonLoop T) (monogonLoop_ne T) =
      Winding.windAt 2 T.arc (turnArc_monogonArc_ne T) := by
  have hre := re_strandPath_monogonArc_lt monogonSeg.comp (snd_turnArc_monogonArc_mem T)
    (fst_turnArc_monogonArc_mem T)
  have h := Winding.windAt_trans 2 (monogonArc.strandPath monogonSeg.comp T.snd T.fst) T.arc
    (fun t ↦ Winding.ne_of_re_lt (hre t)) (turnArc_monogonArc_ne T) (monogonLoop_ne T)
  rw [Winding.windAt_eq_zero_of_re_lt 2 _ _ hre, zero_add] at h
  exact h

/-- The loop of the monogon along an arc that represents the turn once round the puncture does
not contract away from the puncture. -/
theorem not_exists_homotopy_monogonLoop {T : monogonSeg.TurnArc monogonSeg true false}
    (h : (Quot.mk _ T : monogonSeg.Turn monogonSeg true false) = Quot.mk _ roundArc) :
    ¬ ∃ F : Path.Homotopy (monogonLoop T) (Path.refl _), ∀ q, F q ∉ ({2} : Finset ℂ) := by
  rintro ⟨F, hF⟩
  have hx : (monogonArc.curve monogonSeg.comp T.snd).re < (2 : ℂ).re :=
    re_curve_monogonArc_lt _ (snd_turnArc_monogonArc_mem T)
  have h1 := Winding.windAt_eq_of_homotopy 2 F
    (fun q e ↦ hF q (by rw [e]; exact Finset.mem_singleton_self _)) (monogonLoop_ne T)
    (fun _ ↦ Winding.ne_of_re_lt hx)
  rw [windAt_monogonLoop, windAt_eq_of_mk_eq h, windAt_roundArc,
    Winding.windAt_eq_zero_of_re_lt 2 _ _ (fun _ ↦ hx)] at h1
  exact Complex.two_pi_I_ne_zero h1

/-! ### Circle components -/

section Loop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] {P : Finset S}

/-- The circle component `j` of a curve diagram, run once, as a loop of the surface. -/
noncomputable def onceRound (D : CurveDiagram I S P) (j : Fin D.nL) :
    Path (D.path (.inr j) 0) (D.path (.inr j) 0) where
  toFun t := D.path (.inr j) t
  continuous_toFun := (D.curve (.inr j)).continuous.comp continuous_subtype_val
  source' := by rw [Icc.coe_zero]
  target' := by
    have h := D.periodic j 0
    rw [zero_add] at h
    rw [Icc.coe_one, h]

/-- The circle component `j` of a curve diagram as a `0`-chain. -/
def loopChain (D : CurveDiagram I S P) (j : Fin D.nL) : D.KChain 0 where
  seg := Fin.elim0
  loop _ := j
  junction i := i.elim0
  turn i := i.elim0
  isSegment i := i.elim0
  disjoint i := i.elim0

end Loop

/-- The circle `t ↦ c + r exp (2πit)`, for `t` in `[0, 1]`, has no double point, except that it
ends where it starts. -/
theorem circle_simple {c r : ℂ} (hr : r ≠ 0) {s t : unitInterval}
    (h : c + r * Complex.exp (2 * Real.pi * Complex.I * (s : ℝ)) =
      c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  have h' := mul_left_cancel₀ hr (add_left_cancel h)
  have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have e1 : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  rcases s.2.2.lt_or_eq with hs | hs <;> rcases t.2.2.lt_or_eq with ht | ht
  · exact .inl (Subtype.ext (exp_two_pi_I_mul_injOn_Ico ⟨s.2.1, hs⟩ ⟨t.2.1, ht⟩ h'))
  · rw [ht, e1] at h'
    exact .inr (.inl ⟨Subtype.ext (exp_two_pi_I_mul_injOn_Ico ⟨s.2.1, hs⟩ h0 h'),
      Subtype.ext ht⟩)
  · rw [hs, e1] at h'
    exact .inr (.inr ⟨Subtype.ext hs,
      Subtype.ext (exp_two_pi_I_mul_injOn_Ico ⟨t.2.1, ht⟩ h0 h'.symm)⟩)
  · exact .inl (Subtype.ext (hs.trans ht.symm))

/-- The chart `z ↦ c + r z` of the closed disc with centre `c` and radius `‖r‖` maps the unit
circle onto the circle `t ↦ c + r exp (2πit)`. -/
theorem image_discChart_sphere (c r : ℂ) :
    discChart c (r / 2) '' {z | ‖(z : ℂ)‖ = 1} =
      range fun t : unitInterval ↦ c + r * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ := exists_exp_two_pi_I_mul_eq hz
    refine ⟨⟨Int.fract s, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have e : Complex.exp (2 * Real.pi * Complex.I * (Int.fract s : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * s) :=
      Complex.exp_eq_exp_iff_exists_int.2 ⟨-⌊s⌋, by
        rw [← Int.self_sub_floor]
        push_cast
        ring⟩
    change c + r * Complex.exp (2 * Real.pi * Complex.I * (Int.fract s : ℝ)) =
      c + 2 * (r / 2) * z
    rw [e, hs]
    ring
  · rintro ⟨t, rfl⟩
    refine ⟨⟨Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)),
      mem_closedBall_zero_iff.2 (norm_exp_two_pi_I_mul t).le⟩, norm_exp_two_pi_I_mul t, ?_⟩
    change c + 2 * (r / 2) * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) = _
    ring

/-! ### The far loop and the core loop -/

/-- The far loop, run once, is the circle `t ↦ -1 + exp (2πit) / 2`. -/
theorem onceRound_farLoop (j : Fin farLoop.nL) (t : unitInterval) :
    onceRound farLoop j t = -1 + 1 / 2 * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) :=
  rfl

/-- The core loop, run once, is the circle `t ↦ 1 + exp (2πit)`. -/
theorem onceRound_coreLoop (j : Fin coreLoop.nL) (t : unitInterval) :
    onceRound coreLoop j t = 1 + 1 * Complex.exp (2 * Real.pi * Complex.I * (t : ℝ)) :=
  rfl

/-- The far loop, run once, has no double point, except that it ends where it starts. -/
theorem onceRound_farLoop_simple (j : Fin farLoop.nL) {s t : unitInterval}
    (h : onceRound farLoop j s = onceRound farLoop j t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 :=
  circle_simple (by norm_num) h

/-- The core loop, run once, has no double point, except that it ends where it starts. -/
theorem onceRound_coreLoop_simple (j : Fin coreLoop.nL) {s t : unitInterval}
    (h : onceRound coreLoop j s = onceRound coreLoop j t) :
    s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 :=
  circle_simple one_ne_zero h

/-- The closed disc with centre `-1` and radius `1 / 2`, which the far loop bounds, as the image
of the closed unit disc. -/
noncomputable def farDisc : Metric.closedBall (0 : ℂ) 1 → ℂ :=
  discChart (-1) (1 / 2 / 2)

/-- The map `CurveDiagram.farDisc` is an embedding. -/
theorem isEmbedding_farDisc : IsEmbedding farDisc :=
  isEmbedding_discChart _ (by norm_num)

/-- The disc bounded by the far loop does not contain the marked point `1`. -/
theorem farDisc_notMem (z : Metric.closedBall (0 : ℂ) 1) : farDisc z ∉ ({1} : Finset ℂ) :=
  fun h ↦ by
    have h1 := norm_discChart_sub (-1) (1 / 2 / 2) z
    rw [show discChart (-1) (1 / 2 / 2) z = 1 from Finset.mem_singleton.1 h] at h1
    have hz : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    norm_num at h1
    linarith

/-- The far loop runs round the rim of the disc `CurveDiagram.farDisc`. -/
theorem image_farDisc (j : Fin farLoop.nL) :
    farDisc '' {z | ‖(z : ℂ)‖ = 1} = range (onceRound farLoop j) :=
  image_discChart_sphere (-1) (1 / 2)

/-- The closed disc with centre `1` and radius `1`, which the core loop bounds and which
contains the marked point, as the image of the closed unit disc. -/
noncomputable def coreDisc : Metric.closedBall (0 : ℂ) 1 → ℂ :=
  discChart 1 (1 / 2)

/-- The map `CurveDiagram.coreDisc` is an embedding. -/
theorem isEmbedding_coreDisc : IsEmbedding coreDisc :=
  isEmbedding_discChart _ (by norm_num)

/-- The core loop runs round the rim of the disc `CurveDiagram.coreDisc`. -/
theorem image_coreDisc (j : Fin coreLoop.nL) :
    coreDisc '' {z | ‖(z : ℂ)‖ = 1} = range (onceRound coreLoop j) :=
  image_discChart_sphere 1 1

end CurveDiagram
