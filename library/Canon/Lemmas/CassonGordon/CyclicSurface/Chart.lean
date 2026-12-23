/-
The complex chart of the triangulated Fermat surface around a vertex.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# The chart around a vertex

A point of a triangle with weights `lₖ` gives the euclidean triangle with sides `sₖ = 1 - lₖ`.
Its sides `u`, `-1 - u`, `1` as complex numbers, with `u` in the upper half plane for the level
`0` and in the lower one for the level `1`, give the number `u`; an `N`-th root of `u`, turned
by the number of the vertex of the last colour, is the complex coordinate around a vertex of the
first colour.  It maps the open star onto the plane less the `N` rays on which `w ^ N ≤ -1`.

## Main definitions

* `Knot.CassonGordon.CyclicSurface.shape`: the number `u`.
* `Knot.CassonGordon.CyclicSurface.vertexChart`: the chart on the open star.
-/

open Set Function Filter
open scoped Topology ComplexConjugate

noncomputable section

namespace Knot.CassonGordon.CyclicSurface

/-- The real part of the shape of a triangle with weights `l`. -/
def shapeRe (l : Fin 3 → ℝ) : ℝ :=
  ((1 - l 1) ^ 2 - (1 - l 0) ^ 2 - (1 - l 2) ^ 2) / (2 * (1 - l 2) ^ 2)

/-- The shape of a triangle with weights `l`: the complex number `u` with nonnegative imaginary
part such that `|u|` and `|1 + u|` are the ratios of the first two sides to the last one. -/
def shape (l : Fin 3 → ℝ) : ℂ :=
  ⟨shapeRe l, Real.sqrt (((1 - l 0) / (1 - l 2)) ^ 2 - shapeRe l ^ 2)⟩

variable {l : Fin 3 → ℝ}

/-- In a star the last side is not zero. -/
theorem one_sub_pos (hl : l ∈ stdSimplex ℝ (Fin 3)) (h : 0 < l 0) :
    0 < 1 - l 1 ∧ 0 < 1 - l 2 := by
  have hs := hl.2
  rw [Fin.sum_univ_three] at hs
  have := hl.1 1; have := hl.1 2
  constructor <;> linarith

/-- The first modulus of the shape. -/
theorem norm_shape (hl : l ∈ stdSimplex ℝ (Fin 3)) (h : 0 < l 0) :
    ‖shape l‖ = (1 - l 0) / (1 - l 2) := by
  have h2 := (one_sub_pos hl h).2
  have hs := hl.2
  rw [Fin.sum_univ_three] at hs
  have h0 := hl.1 0; have h1 := hl.1 1; have h2' := hl.1 2
  have key : shapeRe l ^ 2 ≤ ((1 - l 0) / (1 - l 2)) ^ 2 := by
    rw [shapeRe, div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have e : (2 * (1 - l 2) ^ 2) ^ 2 = 4 * (1 - l 2) ^ 2 * (1 - l 2) ^ 2 := by ring
    rw [e, ← mul_assoc ((1 - l 0) ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hfac : (1 - l 0) ^ 2 * (4 * (1 - l 2) ^ 2) -
        ((1 - l 1) ^ 2 - (1 - l 0) ^ 2 - (1 - l 2) ^ 2) ^ 2 = 16 * (l 0 * l 1 * l 2) := by
      have e0 : l 2 = 1 - l 0 - l 1 := by linarith
      rw [e0]; ring
    nlinarith [hfac, mul_nonneg (mul_nonneg h0 h1) h2']
  refine (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (by linarith) h2.le)).1 ?_
  rw [Complex.sq_norm, Complex.normSq_apply, shape]
  simp only
  rw [Real.mul_self_sqrt (sub_nonneg.2 key)]
  ring

/-- The second modulus of the shape. -/
theorem norm_one_add_shape (hl : l ∈ stdSimplex ℝ (Fin 3)) (h : 0 < l 0) :
    ‖1 + shape l‖ = (1 - l 1) / (1 - l 2) := by
  obtain ⟨h1, h2⟩ := one_sub_pos hl h
  refine (sq_eq_sq₀ (norm_nonneg _) (div_nonneg h1.le h2.le)).1 ?_
  have hn := congrArg (· ^ 2) (norm_shape hl h)
  simp only [Complex.sq_norm, Complex.normSq_apply] at hn
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, zero_add]
  have hre : (shape l).re = shapeRe l := rfl
  rw [hre] at hn ⊢
  rw [show (1 + shapeRe l) * (1 + shapeRe l) + (shape l).im * (shape l).im =
    1 + 2 * shapeRe l + (shapeRe l * shapeRe l + (shape l).im * (shape l).im) by ring, hn, shapeRe]
  field_simp
  ring

variable {N : ℕ} [NeZero N]

/-- The turn by the `x`-th root of unity. -/
def rootPower (x : ZMod N) : ℂ := (ZMod.toCircle x : ℂ)

/-- The coordinate of a point of a triangle around the vertex of the first colour. -/
def coordinate (t : Triangle N) (l : Fin 3 → ℝ) : ℂ :=
  rootPower (t.vertex 2) *
    (bif t.2 then conj (shape l ^ ((N : ℂ)⁻¹)) else shape l ^ ((N : ℂ)⁻¹))

/-- The sign of the imaginary part of the shape at a level. -/
def signedShape (t : Triangle N) (l : Fin 3 → ℝ) : ℂ := bif t.2 then conj (shape l) else shape l

/-- The `N`-th power of the coordinate is the shape with its sign. -/
theorem coordinate_pow (t : Triangle N) (l : Fin 3 → ℝ) :
    coordinate t l ^ N = signedShape t l := by
  have h1 : rootPower (t.vertex 2) ^ N = 1 := by
    rw [rootPower, ← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow]
    simp
  rw [coordinate, mul_pow, h1, one_mul, signedShape]
  cases t.2 <;> simp [Complex.cpow_nat_inv_pow _ (NeZero.ne N), ← map_pow]

/-- Edges with the opposite vertex of the middle colour, and of the last colour, in coordinates. -/
theorem shape_im_eq_zero (hl : l ∈ stdSimplex ℝ (Fin 3)) (h : 0 < l 0) :
    (l 1 = 0 → (shape l).im = 0 ∧ 0 ≤ (shape l).re) ∧
      (l 2 = 0 → (shape l).im = 0 ∧ (shape l).re ≤ 0) := by
  obtain ⟨-, p⟩ := one_sub_pos hl h
  have hn := norm_shape hl h
  have hs := hl.2
  rw [Fin.sum_univ_three] at hs
  have h0 := hl.1 0; have h1 := hl.1 1; have h2 := hl.1 2
  constructor <;> intro hk <;>
  · have him : (shape l).im = 0 := by
      show Real.sqrt _ = 0
      rw [shapeRe]
      have e : ((1 - l 0) / (1 - l 2)) ^ 2 - (((1 - l 1) ^ 2 - (1 - l 0) ^ 2 - (1 - l 2) ^ 2) /
          (2 * (1 - l 2) ^ 2)) ^ 2 = 0 := by
        have e2 : l 0 = 1 - l 1 - l 2 := by linarith
        rw [e2, hk]
        field_simp
        ring
      rw [e, Real.sqrt_zero]
    refine ⟨him, ?_⟩
    show _ ≤ _
    rw [show (shape l).re = shapeRe l from rfl, shapeRe]
    first
      | exact div_nonneg (by rw [hk]; nlinarith) (by positivity)
      | exact div_nonpos_of_nonpos_of_nonneg (by rw [hk]; nlinarith) (by positivity)

/-- The primitive root turns the two roots of a negative number into each other. -/
theorem rootPower_one_mul_conj {r : ℝ} (hr : r ≤ 0) :
    rootPower (1 : ZMod N) * conj ((r : ℂ) ^ ((N : ℂ)⁻¹)) = (r : ℂ) ^ ((N : ℂ)⁻¹) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [Complex.zero_cpow, NeZero.ne N]
  · rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hr.ne), ← Complex.exp_conj,
      rootPower, ← Int.cast_one, ZMod.toCircle_intCast, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, Complex.arg_ofReal_of_neg hr]
    ring

/-- **The coordinate depends only on the point.** -/
theorem coordinate_eq_of_vertices [Fact (1 < N)] {t t' : Triangle N} (hl : l ∈ stdSimplex ℝ (Fin 3))
    (h : 0 < l 0) (hv : ∀ k, l k ≠ 0 → t.vertex k = t'.vertex k) :
    coordinate t l = coordinate t' l := by
  have hv0 : t.vertex 0 = t'.vertex 0 := hv 0 h.ne'
  obtain ⟨he1, he2⟩ := shape_im_eq_zero hl h
  by_cases h2 : l 2 = 0
  · by_cases h1 : l 1 = 0
    · have hl0 : l 0 = 1 := by
        have hs := hl.2
        rw [Fin.sum_univ_three, h1, h2] at hs
        linarith
      have hz : shape l = 0 := norm_eq_zero.1 (by rw [norm_shape hl h, hl0]; simp)
      simp [coordinate, hz, Complex.zero_cpow, NeZero.ne N]
    · obtain ⟨him, hre⟩ := he2 h2
      have hv1 := hv 1 h1
      have hu : shape l = ((shape l).re : ℂ) := Complex.ext rfl (by simpa using him)
      have key : ∀ s : Triangle N, coordinate s l =
          rootPower (-(s.vertex 0) - s.vertex 1) * (shape l ^ ((N : ℂ)⁻¹)) := fun s => by
        rw [coordinate]
        cases hs : s.2 with
        | false =>
          simp only [cond_false]
          congr 2
          simp [Triangle.vertex, Triangle.level, hs]
        | true =>
          simp only [cond_true]
          rw [show s.vertex 2 = (-(s.vertex 0) - s.vertex 1) + 1 by
            simp [Triangle.vertex, Triangle.level, hs]; ring]
          rw [rootPower, AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
          congr 1
          rw [hu]
          exact rootPower_one_mul_conj hre
      rw [key, key, hv0, hv1]
  · have hv2 := hv 2 h2
    by_cases h1 : l 1 = 0
    · obtain ⟨him, hre⟩ := he1 h1
      have hu : shape l = ((shape l).re : ℂ) := Complex.ext rfl (by simpa using him)
      have hc : conj (shape l ^ ((N : ℂ)⁻¹)) = shape l ^ ((N : ℂ)⁻¹) := by
        rw [hu, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow hre,
          Complex.conj_ofReal]
      rw [coordinate, coordinate, hv2, hc]
      cases t.2 <;> cases t'.2 <;> rfl
    · have htt : t = t' := Triangle.ext_vertex hv0 (hv 1 h1) (by
        have e := hv 2 h2
        rcases hb : t.2 <;> rcases hb' : t'.2 <;> first | rfl | exfalso
        all_goals
          simp only [Triangle.vertex, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
            at hv0 e
          have hv1 := hv 1 h1
          simp only [Triangle.vertex, Matrix.cons_val_zero, Matrix.cons_val_one] at hv0 hv1
          rw [hv0, hv1] at e
          simp only [Triangle.level, hb, hb', cond_true, cond_false, sub_left_inj] at e
          first | exact zero_ne_one e | exact one_ne_zero e)
      rw [htt]

/-- The coordinate as a function on the surface; meaningful on the stars of the first colour. -/
def coordinateFun (p : CyclicSurface N) : ℂ :=
  coordinate (surjective_point p).choose.1 p.weight

variable [Fact (1 < N)]

/-- The coordinate of a point of a triangle in a star of the first colour. -/
theorem coordinateFun_point (t : Triangle N) (l : stdSimplex ℝ (Fin 3)) (h : 0 < l.1 0) :
    coordinateFun (point t l) = coordinate t l.1 := by
  have hc : point (surjective_point (point t l)).choose.1 (surjective_point (point t l)).choose.2 =
      point t l := (surjective_point (point t l)).choose_spec
  obtain ⟨-, hv⟩ := point_eq_point_iff.1 hc.symm
  rw [coordinateFun, show (point t l).weight = l.1 from funext (weight_point t l)]
  exact (coordinate_eq_of_vertices l.2 h hv).symm

omit [Fact (1 < N)] in
/-- The principal root is continuous on the closed upper half plane. -/
theorem continuousWithinAt_root {u : ℂ} :
    ContinuousWithinAt (fun z : ℂ => z ^ ((N : ℂ)⁻¹)) {z | 0 ≤ z.im} u := by
  have hN : ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by simp
  have hpos : 0 < ((N : ℝ)⁻¹) := inv_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  by_cases hu : u.re < 0 ∧ u.im = 0
  · have hlog := Complex.continuousWithinAt_log_of_re_neg_of_im_zero hu.1 hu.2
    have hne : u ≠ 0 := fun h => by simp [h] at hu
    refine ((hlog.mul_const ((N : ℂ)⁻¹)).cexp).congr_of_eventuallyEq ?_
      (Complex.cpow_def_of_ne_zero hne _)
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hne)] with z hz
    exact Complex.cpow_def_of_ne_zero hz _
  · rcases eq_or_ne u 0 with rfl | hne
    · rw [hN]
      exact (Complex.continuousAt_cpow_const_of_re_pos (Or.inl le_rfl)
        (by rw [Complex.ofReal_re]; exact hpos)).continuousWithinAt
    · refine (continuousAt_cpow_const (Complex.mem_slitPlane_iff.2 ?_)).continuousWithinAt
      by_contra h
      push Not at h
      exact hu ⟨lt_of_le_of_ne h.1 fun e => hne (Complex.ext e h.2), h.2⟩

omit [Fact (1 < N)] in
/-- The coordinate of one triangle is continuous away from the weight `1` of the last colour. -/
theorem continuousAt_coordinate (t : Triangle N) {l : Fin 3 → ℝ} (h : l 2 ≠ 1) :
    ContinuousAt (coordinate t) l := by
  have h2 : 1 - l 2 ≠ 0 := sub_ne_zero.2 h.symm
  have hc : ∀ i : Fin 3, Continuous fun m : Fin 3 → ℝ => 1 - m i := fun i =>
    continuous_const.sub (continuous_apply i)
  have hre : ContinuousAt shapeRe l :=
    (((((hc 1).pow 2).sub ((hc 0).pow 2)).sub ((hc 2).pow 2)).continuousAt).div
      ((continuous_const.mul ((hc 2).pow 2)).continuousAt) (by positivity)
  have him : ContinuousAt
      (fun m : Fin 3 → ℝ => Real.sqrt (((1 - m 0) / (1 - m 2)) ^ 2 - shapeRe m ^ 2)) l :=
    Real.continuous_sqrt.continuousAt.comp
      ((((hc 0).continuousAt.div (hc 2).continuousAt h2).pow 2).sub (hre.pow 2))
  have hshape : ContinuousAt shape l := by
    have : shape = fun m => Complex.equivRealProdCLM.symm
        (shapeRe m, Real.sqrt (((1 - m 0) / (1 - m 2)) ^ 2 - shapeRe m ^ 2)) :=
      funext fun m => Complex.ext (by simp [shape])
        (by simp [shape])
    rw [this]
    exact Complex.equivRealProdCLM.symm.continuous.continuousAt.comp (hre.prodMk him)
  have hroot : ContinuousAt (fun m => shape m ^ ((N : ℂ)⁻¹)) l :=
    (continuousWithinAt_root (N := N)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨hshape, Eventually.of_forall fun m => Real.sqrt_nonneg _⟩)
  unfold coordinate
  cases t.2
  · exact continuousAt_const.mul hroot
  · exact continuousAt_const.mul (Complex.continuous_conj.continuousAt.comp hroot)

/-- The coordinate is continuous on each star of the first colour. -/
theorem continuousOn_coordinateFun (x : ZMod N) :
    ContinuousOn coordinateFun (star 0 x : Set (CyclicSurface N)) := by
  have hcover : (star 0 x : Set (CyclicSurface N)) ⊆
      ⋃ t : Triangle N, Set.range (point t) ∩ star 0 x := fun p hp => by
    obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
    exact Set.mem_iUnion.2 ⟨t, ⟨l, rfl⟩, hp⟩
  intro p hp
  suffices H : ∀ t : Triangle N,
      ContinuousWithinAt coordinateFun (Set.range (point t) ∩ star 0 x) p by
    refine ContinuousWithinAt.mono ?_ hcover
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    exact H
  intro t
  by_cases hpt : p ∈ Set.range (point t)
  · obtain ⟨l, rfl⟩ := hpt
    have hl0 : 0 < l.1 0 := (point_mem_star.1 hp).2
    have hcont : ContinuousAt (fun q : CyclicSurface N => coordinate t q.weight) (point t l) := by
      refine ContinuousAt.comp (g := coordinate t)
        (continuousAt_coordinate t (l := (point t l).weight) ?_)
        (continuous_pi continuous_weight).continuousAt
      rw [weight_point]
      intro h1
      linarith [(one_sub_pos l.2 hl0).2]
    refine hcont.continuousWithinAt.congr (fun q hq => ?_) ?_
    · obtain ⟨⟨m, rfl⟩, hq⟩ := hq
      rw [coordinateFun_point t m (point_mem_star.1 hq).2,
        show (point t m).weight = m.1 from funext (weight_point t m)]
    · rw [coordinateFun_point t l hl0, show (point t l).weight = l.1 from funext (weight_point t l)]
  · have hcl : IsClosed (Set.range (point t) : Set (CyclicSurface N)) := by
      have : CompactSpace (stdSimplex ℝ (Fin 3)) :=
        isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin 3))
      exact (isCompact_range (continuous_point.comp continuous_sigmaMk)).isClosed
    exact continuousWithinAt_of_notMem_closure fun hc =>
      hpt (hcl.closure_subset ((closure_mono Set.inter_subset_left) hc))

variable (N) in
/-- The range of the chart around a vertex: the plane less the rays on which `w ^ N ≤ -1`. -/
def chartRange : Set ℂ := {w | ¬ ((w ^ N).im = 0 ∧ (w ^ N).re ≤ -1)}

omit [NeZero N] [Fact (1 < N)] in
/-- The range is open. -/
theorem isOpen_chartRange : IsOpen (chartRange N) :=
  ((isClosed_eq (Complex.continuous_im.comp (continuous_pow N)) continuous_const).inter
    (isClosed_le (Complex.continuous_re.comp (continuous_pow N)) continuous_const)).isOpen_compl

omit [NeZero N] [Fact (1 < N)] in
/-- Outside the rays the triangle with the sides of the shape is not degenerate at the first
vertex. -/
theorem norm_lt_of_mem_chartRange {w : ℂ} (hw : w ∈ chartRange N) :
    ‖w ^ N‖ < ‖1 + w ^ N‖ + 1 := by
  have h : ‖w ^ N‖ ≤ ‖1 + w ^ N‖ + 1 := by
    simpa using norm_sub_le (1 + w ^ N) 1
  refine h.lt_of_ne fun he => hw ?_
  have h1 : SameRay ℝ (1 + w ^ N) (-1 : ℂ) := by
    rw [sameRay_iff_norm_add, norm_neg, norm_one, add_neg_cancel_comm]
    exact he
  obtain ⟨r, hr, hr'⟩ := h1.exists_nonneg_right (neg_ne_zero.2 one_ne_zero)
  have hu : w ^ N = ((-1 - r : ℝ) : ℂ) := by
    push_cast
    linear_combination (norm := (simp [Complex.real_smul]; ring_nf)) hr'
  rw [hu, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by linarith⟩

/-- The weights of the point with a given coordinate. -/
def weightsOf (N : ℕ) (w : ℂ) : Fin 3 → ℝ :=
  ![1 - 2 * ‖w ^ N‖ / (‖w ^ N‖ + ‖1 + w ^ N‖ + 1),
    1 - 2 * ‖1 + w ^ N‖ / (‖w ^ N‖ + ‖1 + w ^ N‖ + 1),
    1 - 2 / (‖w ^ N‖ + ‖1 + w ^ N‖ + 1)]

omit [NeZero N] [Fact (1 < N)] in
/-- In the range the weights are those of a point with positive weight at the first colour. -/
theorem weightsOf_mem {w : ℂ} (hw : w ∈ chartRange N) :
    weightsOf N w ∈ stdSimplex ℝ (Fin 3) ∧ 0 < weightsOf N w 0 := by
  set a := ‖w ^ N‖ with ha
  set b := ‖1 + w ^ N‖ with hb
  have hlt : a < b + 1 := norm_lt_of_mem_chartRange hw
  have h1 : b ≤ 1 + a := (norm_add_le (1 : ℂ) (w ^ N)).trans_eq (by rw [norm_one])
  have h2 : 1 ≤ b + a := by
    have := norm_sub_le (1 + w ^ N) (w ^ N)
    rwa [add_sub_cancel_right, norm_one] at this
  have hD : 0 < a + b + 1 := by positivity
  refine ⟨⟨fun k => ?_, ?_⟩, ?_⟩
  · fin_cases k <;>
      simp only [weightsOf, ← ha, ← hb, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, sub_nonneg, div_le_one hD] <;> linarith
  · rw [Fin.sum_univ_three]
    simp only [weightsOf, ← ha, ← hb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    field_simp
    ring
  · simp only [weightsOf, ← ha, ← hb, Matrix.cons_val_zero, sub_pos, div_lt_one hD]
    linarith

omit [Fact (1 < N)] in
/-- The weights of a point of a star are read from its coordinate. -/
theorem weightsOf_coordinate {t : Triangle N} {l : Fin 3 → ℝ} (hl : l ∈ stdSimplex ℝ (Fin 3))
    (h : 0 < l 0) : weightsOf N (coordinate t l) = l ∧ coordinate t l ∈ chartRange N := by
  obtain ⟨p1, p2⟩ := one_sub_pos hl h
  have hs := hl.2
  rw [Fin.sum_univ_three] at hs
  have ha : ‖coordinate t l ^ N‖ = (1 - l 0) / (1 - l 2) := by
    rw [coordinate_pow, signedShape, ← norm_shape hl h]
    cases t.2 <;> simp
  have hb : ‖1 + coordinate t l ^ N‖ = (1 - l 1) / (1 - l 2) := by
    rw [coordinate_pow, signedShape, ← norm_one_add_shape hl h]
    cases t.2
    · rfl
    · rw [cond_true, ← Complex.norm_conj (1 + shape l), map_add, map_one]
  refine ⟨?_, fun ⟨him, hre⟩ => ?_⟩
  · have hsum : (1 - l 0) / (1 - l 2) + (1 - l 1) / (1 - l 2) + 1 = 2 / (1 - l 2) := by
      field_simp
      linarith
    funext k
    fin_cases k <;>
      simp only [weightsOf, ha, hb, hsum, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;> field_simp <;> ring
  · have hu : coordinate t l ^ N = (((coordinate t l ^ N).re : ℝ) : ℂ) :=
      Complex.ext rfl (by simpa using him)
    rw [hu, Complex.norm_real, Real.norm_of_nonpos (by linarith)] at ha
    rw [hu, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonpos (by linarith)] at hb
    rw [eq_div_iff p2.ne'] at ha hb
    nlinarith

/-- The coordinate is injective on a star of the first colour. -/
theorem eq_of_coordinateFun_eq {x : ZMod N} {p q : CyclicSurface N} (hp : p ∈ star 0 x)
    (hq : q ∈ star 0 x) (h : coordinateFun p = coordinateFun q) : p = q := by
  obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
  obtain ⟨⟨t', l'⟩, rfl⟩ := surjective_point q
  obtain ⟨hv0, hl⟩ := point_mem_star.1 hp
  obtain ⟨hv0', hl'⟩ := point_mem_star.1 hq
  rw [coordinateFun_point t l hl, coordinateFun_point t' l' hl'] at h
  have hll : l = l' := Subtype.ext <| by
    rw [← (weightsOf_coordinate (t := t) l.2 hl).1, h, (weightsOf_coordinate (t := t') l'.2 hl').1]
  subst hll
  refine point_eq_point_iff.2 ⟨rfl, ?_⟩
  have hv : t.vertex 0 = t'.vertex 0 := hv0.symm.trans hv0'
  obtain ⟨he1, he2⟩ := shape_im_eq_zero l.2 hl
  by_cases hz : shape l.1 = 0
  · have hn := norm_shape l.2 hl
    rw [hz, norm_zero, eq_comm, div_eq_zero_iff] at hn
    have hl0 : l.1 0 = 1 := by
      rcases hn with hn | hn
      · linarith
      · linarith [(one_sub_pos l.2 hl).2]
    intro k hk
    fin_cases k
    · exact hv
    all_goals
      exfalso
      have hs := l.2.2
      rw [Fin.sum_univ_three, hl0] at hs
      have := l.2.1 1
      have := l.2.1 2
      first
        | exact hk (show l.1 1 = 0 by linarith)
        | exact hk (show l.1 2 = 0 by linarith)
  · have hR : shape l.1 ^ ((N : ℂ)⁻¹) ≠ 0 := fun h0 => hz <| by
      rw [← Complex.cpow_nat_inv_pow (shape l.1) (NeZero.ne N), h0, zero_pow (NeZero.ne N)]
    -- the number of the vertex of the last colour determines the root
    have hinj : ∀ {a b : ZMod N}, rootPower a = rootPower b → a = b := fun {a b} e =>
      ZMod.injective_toCircle (Circle.coe_injective e)
    suffices H : ∀ s s' : Triangle N, s.vertex 0 = s'.vertex 0 → s.2 = false →
        coordinate s l.1 = coordinate s' l.1 → ∀ k, l.1 k ≠ 0 → s.vertex k = s'.vertex k by
      cases hb : t.2
      · exact H t t' hv hb h
      · cases hb' : t'.2
        · exact fun k hk => (H t' t hv.symm hb' h.symm k hk).symm
        · intro k _
          rw [coordinate, coordinate, hb, hb', cond_true] at h
          have e2 := hinj (mul_right_cancel₀ ((map_ne_zero _).2 hR) h)
          exact congrArg (fun s : Triangle N => s.vertex k)
            (Triangle.eq_of_two_vertices (by decide : (0 : Fin 3) ≠ 2) hv e2 (hb.trans hb'.symm))
    intro s s' hs hb h k hk
    cases hb' : s'.2
    · rw [coordinate, coordinate, hb, hb', cond_false] at h
      have e2 := hinj (mul_right_cancel₀ hR h)
      exact congrArg (fun s : Triangle N => s.vertex k)
        (Triangle.eq_of_two_vertices (by decide : (0 : Fin 3) ≠ 2) hs e2 (hb.trans hb'.symm))
    · -- the two levels meet only along an edge
      have him : (shape l.1).im = 0 := by
        have e := congrArg (· ^ N) h
        simp only [coordinate_pow, signedShape, hb, hb', cond_false, cond_true] at e
        exact Complex.conj_eq_iff_im.1 e.symm
      have hu : shape l.1 = ((shape l.1).re : ℂ) := Complex.ext rfl (by simpa using him)
      rcases le_or_gt 0 (shape l.1).re with hre | hre
      · have hl1 : l.1 1 = 0 := by
          have hb1 := norm_one_add_shape l.2 hl
          have ha := norm_shape l.2 hl
          have hs1 := l.2.2
          rw [Fin.sum_univ_three] at hs1
          rw [hu, Complex.norm_real, Real.norm_of_nonneg hre] at ha
          rw [hu, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)] at hb1
          rw [eq_div_iff (one_sub_pos l.2 hl).2.ne'] at ha hb1
          nlinarith
        have hc : conj (shape l.1 ^ ((N : ℂ)⁻¹)) = shape l.1 ^ ((N : ℂ)⁻¹) := by
          rw [hu, show ((N : ℂ)⁻¹) = (((N : ℝ)⁻¹ : ℝ) : ℂ) by simp, ← Complex.ofReal_cpow hre,
            Complex.conj_ofReal]
        rw [coordinate, coordinate, hb, hb', cond_false, cond_true, hc] at h
        have e2 := hinj (mul_right_cancel₀ hR h)
        fin_cases k
        · exact hs
        · exact absurd hl1 hk
        · exact e2
      · have hl2 : l.1 2 = 0 := by
          have hb1 := norm_one_add_shape l.2 hl
          have ha := norm_shape l.2 hl
          have hr1 : -1 < (shape l.1).re := by
            by_contra hle
            push Not at hle
            have := (weightsOf_coordinate (t := s) l.2 hl).2
            refine this ?_
            rw [coordinate_pow, signedShape, hb, cond_false]
            exact ⟨him, hle⟩
          have hs1 := l.2.2
          rw [Fin.sum_univ_three] at hs1
          rw [hu, Complex.norm_real, Real.norm_of_nonpos hre.le] at ha
          rw [hu, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
            Real.norm_of_nonneg (by linarith)] at hb1
          rw [eq_div_iff (one_sub_pos l.2 hl).2.ne'] at ha hb1
          nlinarith
        have hn : rootPower (1 : ZMod N) * conj (shape l.1 ^ ((N : ℂ)⁻¹)) =
            shape l.1 ^ ((N : ℂ)⁻¹) := by
          rw [hu]
          exact rootPower_one_mul_conj hre.le
        rw [coordinate, coordinate, hb, hb', cond_false, cond_true] at h
        nth_rw 1 [← hn] at h
        rw [← mul_assoc] at h
        rw [show rootPower (s.vertex 2) * rootPower (1 : ZMod N) = rootPower (s.vertex 2 + 1) by
          simp only [rootPower, AddChar.map_add_eq_mul, Circle.coe_mul]] at h
        have e2 := hinj (mul_right_cancel₀ ((map_ne_zero _).2 hR) h)
        fin_cases k
        · exact hs
        · simp only [Triangle.vertex, Triangle.level, hb, hb', cond_true, cond_false,
            Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e2 hs
          show s.1.2 = s'.1.2
          linear_combination -e2 - hs
        · exact absurd hl2 hk

/-- Every number in the range is the coordinate of a point of the star. -/
theorem exists_coordinateFun_eq (x : ZMod N) {w : ℂ} (hw : w ∈ chartRange N) :
    ∃ p ∈ (star 0 x : Set (CyclicSurface N)), coordinateFun p = w := by
  obtain ⟨hl, h0⟩ := weightsOf_mem hw
  set l : stdSimplex ℝ (Fin 3) := ⟨weightsOf N w, hl⟩ with hldef
  set u : ℂ := if 0 ≤ (w ^ N).im then w ^ N else conj (w ^ N) with hu
  have hshape : shape l.1 = u := by
    obtain ⟨-, p2⟩ := one_sub_pos hl h0
    have hD : 0 < ‖w ^ N‖ + ‖1 + w ^ N‖ + 1 := by positivity
    have ha : (1 - weightsOf N w 0) / (1 - weightsOf N w 2) = ‖w ^ N‖ := by
      simp [weightsOf]
      field_simp
    have hb : (1 - weightsOf N w 1) / (1 - weightsOf N w 2) = ‖1 + w ^ N‖ := by
      simp [weightsOf]
      field_simp
    have hre : shapeRe l.1 = (w ^ N).re := by
      have e : ((1 - weightsOf N w 1) / (1 - weightsOf N w 2)) ^ 2 -
          ((1 - weightsOf N w 0) / (1 - weightsOf N w 2)) ^ 2 - 1 = 2 * (w ^ N).re := by
        rw [ha, hb, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
        simp
        ring
      have p2' : 1 - l.1 2 ≠ 0 := p2.ne'
      have e' : ((1 - l.1 1) / (1 - l.1 2)) ^ 2 - ((1 - l.1 0) / (1 - l.1 2)) ^ 2 - 1 =
          2 * (w ^ N).re := e
      rw [shapeRe, ← mul_right_inj' (two_ne_zero' ℝ), ← e']
      field_simp
    apply Complex.ext
    · rw [show (shape l.1).re = shapeRe l.1 from rfl, hre, hu]
      split_ifs
      · rfl
      · rw [Complex.conj_re]
    · show Real.sqrt _ = u.im
      rw [show ((1 - l.1 0) / (1 - l.1 2)) = ‖w ^ N‖ from ha, hre, Complex.sq_norm,
        Complex.normSq_apply, ← sq, ← sq, add_sub_cancel_left, Real.sqrt_sq_eq_abs, hu]
      split_ifs with h
      · exact abs_of_nonneg h
      · rw [Complex.conj_im]
        exact abs_of_neg (not_le.1 h)
  set σ : Bool := !decide (0 ≤ (w ^ N).im) with hσ
  set R : ℂ := bif σ then conj (shape l.1 ^ ((N : ℂ)⁻¹)) else shape l.1 ^ ((N : ℂ)⁻¹) with hR
  have hRN : R ^ N = w ^ N := by
    rw [hR, hσ, hshape, hu]
    by_cases h : 0 ≤ (w ^ N).im
    · simp [h, Complex.cpow_nat_inv_pow _ (NeZero.ne N)]
    · simp [h, Complex.cpow_nat_inv_pow _ (NeZero.ne N), ← map_pow]
  obtain ⟨c, hc⟩ : ∃ c : ZMod N, rootPower c * R = w := by
    by_cases hR0 : R = 0
    · refine ⟨0, ?_⟩
      rw [hR0, zero_pow (NeZero.ne N), eq_comm] at hRN
      rw [hR0, pow_eq_zero_iff (NeZero.ne N) |>.1 hRN, mul_zero]
    · obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp N (NeZero.ne N)).eq_pow_of_pow_eq_one
        (ξ := w / R) (by rw [div_pow, ← hRN, div_self (pow_ne_zero _ hR0)])
      refine ⟨(i : ℤ), ?_⟩
      rw [rootPower, ZMod.toCircle_intCast,
        show 2 * (Real.pi : ℂ) * Complex.I * ((i : ℤ) : ℂ) / N =
          i * (2 * Real.pi * Complex.I / N) by push_cast; ring, Complex.exp_nat_mul, hi,
        div_mul_cancel₀ _ hR0]
  set t : Triangle N := ((x, (bif σ then (1 : ZMod N) else 0) - x - c), σ) with ht
  refine ⟨point t l, point_mem_star.2 ⟨rfl, h0⟩, ?_⟩
  rw [coordinateFun_point t l h0, coordinate]
  have hv : t.vertex 2 = c := by simp [ht, Triangle.vertex, Triangle.level]
  rw [hv]
  exact hc

instance : Nonempty (CyclicSurface N) :=
  ⟨point ((0, 0), false) ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩

/-- **The chart around a vertex of the first colour.** -/
def vertexChart (x : ZMod N) : OpenPartialHomeomorph (CyclicSurface N) ℂ where
  toFun := coordinateFun
  invFun := invFunOn coordinateFun (star 0 x)
  source := star 0 x
  target := chartRange N
  map_source' p hp := by
    obtain ⟨⟨t, l⟩, rfl⟩ := surjective_point p
    rw [coordinateFun_point t l (point_mem_star.1 hp).2]
    exact (weightsOf_coordinate l.2 (point_mem_star.1 hp).2).2
  map_target' w hw := invFunOn_mem (exists_coordinateFun_eq x hw)
  left_inv' p hp :=
    eq_of_coordinateFun_eq (invFunOn_mem ⟨p, hp, rfl⟩) hp (invFunOn_eq ⟨p, hp, rfl⟩)
  right_inv' w hw := invFunOn_eq (exists_coordinateFun_eq x hw)
  open_source := isOpen_star 0 x
  open_target := isOpen_chartRange
  continuousOn_toFun := continuousOn_coordinateFun x
  continuousOn_invFun := by
    intro w hw
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) fun p _ hp => ?_
    obtain ⟨U, hUle, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hp
    have hUO : ∀ᶠ v in (U : Filter ℂ), v ∈ chartRange N := hUle self_mem_nhdsWithin
    have hUw : Tendsto id (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 (hUle.trans nhdsWithin_le_nhds)
    have hstar : ∀ᶠ v in (U : Filter ℂ), invFunOn coordinateFun (star 0 x) v ∈ star 0 x :=
      hUO.mono fun v hv => invFunOn_mem (exists_coordinateFun_eq x hv)
    have hweight : p.1 0 x = weightsOf N w 0 := by
      have hev : Continuous fun q : CyclicSurface N => q.1 0 x :=
        (continuous_apply x).comp ((continuous_apply (0 : Fin 3)).comp continuous_subtype_val)
      have h1 : Tendsto (fun v => (invFunOn coordinateFun (star 0 x) v).1 0 x)
          (U : Filter ℂ) (𝓝 (p.1 0 x)) :=
        (hev.tendsto p).comp hUt
      have h2 : Tendsto (fun v => weightsOf N v 0) (U : Filter ℂ) (𝓝 (weightsOf N w 0)) := by
        have hc : Continuous fun v : ℂ => weightsOf N v 0 := by
          simp only [weightsOf, Matrix.cons_val_zero]
          exact continuous_const.sub ((continuous_const.mul (continuous_pow N).norm).div
            (((continuous_pow N).norm.add (continuous_const.add (continuous_pow N)).norm).add
              continuous_const) fun v => by positivity)
        exact (hc.tendsto w).comp hUw
      refine tendsto_nhds_unique h1 (h2.congr' ?_)
      filter_upwards [hUO, hstar] with v hv hs
      obtain ⟨⟨t, l⟩, he⟩ := surjective_point (invFunOn coordinateFun (star 0 x) v)
      have hi := invFunOn_eq (exists_coordinateFun_eq x hv)
      rw [← he] at hi hs ⊢
      obtain ⟨hx, hl⟩ := point_mem_star.1 hs
      rw [coordinateFun_point t l hl] at hi
      rw [← hi, (weightsOf_coordinate l.2 hl).1, point_apply, if_pos hx]
    have hp0 : p ∈ star 0 x := by
      show 0 < p.1 0 x
      rw [hweight]
      exact (weightsOf_mem hw).2
    have hval : coordinateFun p = w := by
      have h1 : Tendsto (fun v => coordinateFun (invFunOn coordinateFun (star 0 x) v))
          (U : Filter ℂ) (𝓝 (coordinateFun p)) :=
        ((continuousOn_coordinateFun x).continuousAt ((isOpen_star 0 x).mem_nhds hp0)).tendsto.comp
          hUt
      exact tendsto_nhds_unique (h1.congr' (hUO.mono fun v hv =>
        invFunOn_eq (exists_coordinateFun_eq x hv))) hUw
    exact eq_of_coordinateFun_eq hp0 (invFunOn_mem (exists_coordinateFun_eq x hw))
      (hval.trans (invFunOn_eq (exists_coordinateFun_eq x hw)).symm)

end Knot.CassonGordon.CyclicSurface
