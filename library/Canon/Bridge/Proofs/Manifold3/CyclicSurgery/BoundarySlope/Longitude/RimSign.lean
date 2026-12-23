/-
Circles of one parity bound a piece of the straight surface with one sign.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DiscRow
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SignGlue
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Presentation.TubedType
import Canon.Lemmas.Topology.LocalDegree

/-!
# One sign on the circles of one parity

Let a piece of the straight surface of a tubed position in an orientable manifold be read on the
plane off a row of discs, with the circles at the ends of the straight strips on the rims.  The
collar of the tubed surface times this reading is a parametrisation with one sign.  At a circle
the tubed surface goes on into the tube, where it is straight in the angle of the torus; so the
sign of the rim is that of the collar of the circle, and this is the sign of the chart about the
torus with the parity of the circle.  So circles of one parity have their rims run round alike.

## Main results

* `CyclicSurgery.TubedPosition.units_eq_of_parity`
-/

open Set Function Metric Topology Real Surface

noncomputable section

namespace CyclicSurgery

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- An invertible matrix as a change of the coordinates of space. -/
private theorem exists_coordChange (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : A.det ≠ 0) :
    ∃ L : E3 ≃L[ℝ] E3, (L : E3 →L[ℝ] E3).det = A.det ∧
      ∀ w i, L w i = ∑ j, A i j * w j := by
  refine ⟨(Matrix.toEuclideanCLM (𝕜 := ℝ) A).toContinuousLinearEquivOfDetNeZero
    (by rwa [Matrix.det_toEuclideanCLM]), ?_, fun w i => ?_⟩
  · rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero, Matrix.det_toEuclideanCLM]
  · simp [Matrix.mulVec, dotProduct]

/-- The open box about the middle of a circle, between two levels of the second coordinate. -/
private def box (lo hi : ℝ) : Set E3 :=
  {w | |w 0| < 1 ∧ (lo < w 1 ∧ w 1 < hi) ∧ |w 2| < 1 / 4}

private theorem isOpen_box (lo hi : ℝ) : IsOpen (box lo hi) :=
  (isOpen_lt (by fun_prop : Continuous fun w : E3 => |w 0|) continuous_const).inter
    (((isOpen_lt continuous_const (by fun_prop : Continuous fun w : E3 => w 1)).inter
      (isOpen_lt (by fun_prop : Continuous fun w : E3 => w 1) continuous_const)).inter
      (isOpen_lt (by fun_prop : Continuous fun w : E3 => |w 2|) continuous_const))

private theorem isPreconnected_box (lo hi : ℝ) : IsPreconnected (box lo hi) := by
  have hlin : ∀ i, IsLinearMap ℝ fun w : E3 => w i := fun i =>
    ⟨fun u v => rfl, fun r u => rfl⟩
  have habs : ∀ i (r : ℝ), Convex ℝ {w : E3 | |w i| < r} := fun i r => by
    simp only [abs_lt, Set.ofPred_and]
    exact (convex_halfSpace_gt (hlin i) _).inter (convex_halfSpace_lt (hlin i) _)
  exact ((habs 0 1).inter (((convex_halfSpace_gt (hlin 1) lo).inter
    (convex_halfSpace_lt (hlin 1) hi)).inter (habs 2 _))).isPreconnected

/-- Nearby angles with one point of the circle are equal. -/
private theorem eq_of_exp_eq {x y : ℝ} (h : Circle.exp x = Circle.exp y) (hxy : |x - y| < 2) :
    x = y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  obtain ⟨h1, h2⟩ := abs_lt.1 hxy
  have hπ := Real.two_le_pi
  rcases lt_trichotomy m 0 with h0 | rfl | h0
  · have : (m : ℝ) ≤ -1 := by
      have h : m ≤ -1 := by omega
      exact_mod_cast h
    nlinarith
  · simpa using hm
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h0
    nlinarith

/-- Two numbers of absolute value below `r` are less than `2 r` apart. -/
private theorem abs_sub_lt_two_mul {a b r : ℝ} (ha : |a| < r) (hb : |b| < r) :
    |a - b| < 2 * r := by
  rw [abs_lt] at ha hb ⊢
  constructor <;> linarith

/-- Coordinates within a ball. -/
private theorem abs_apply_sub_lt {a b q : E3} {r : ℝ} (ha : a ∈ ball q r) (hb : b ∈ ball q r)
    (j : Fin 3) : |a j - b j| < 2 * r := by
  have h1 := (PiLp.norm_apply_le (a - q) j).trans_lt (mem_ball_iff_norm.1 ha)
  have h2 := (PiLp.norm_apply_le (b - q) j).trans_lt (mem_ball_iff_norm.1 hb)
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h1 h2
  simpa using abs_sub_lt_two_mul h1 h2

/-- The plane with the round discs of a row taken out. -/
private abbrev offDiscs (n : ℕ) : Set ℂ :=
  (⋃ i : Fin n, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ

/-- The points above the discs are off them. -/
private theorem mem_offDiscs_of_le_im {n : ℕ} {z : ℂ} (hz : rowRadius ≤ z.im) :
    z ∈ offDiscs n := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  have := (Complex.abs_im_le_norm (z - ((3 * j : ℕ) : ℂ))).trans_lt (mem_ball_iff_norm.1 hj)
  simp only [Complex.sub_im, Complex.natCast_im, sub_zero] at this
  linarith [le_abs_self z.im]

/-- The points between one disc and the next are off the discs. -/
private theorem mem_offDiscs_of_re {n : ℕ} (l : Fin n) {z : ℂ}
    (h1 : ((3 * l : ℕ) : ℝ) + rowRadius ≤ z.re) (h2 : z.re ≤ ((3 * l : ℕ) : ℝ) + 2) :
    z ∈ offDiscs n := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  have h3 := abs_lt.1 ((Complex.abs_re_le_norm (z - ((3 * j : ℕ) : ℂ))).trans_lt
    (mem_ball_iff_norm.1 hj))
  have := rowRadius_lt
  simp only [Complex.sub_re, Complex.natCast_re] at h3
  rcases Nat.lt_or_ge (l : ℕ) j with h | h
  · have : (((l : ℕ) : ℝ) + 1) ≤ (j : ℕ) := by exact_mod_cast h
    push_cast at h1 h2 h3
    linarith
  · have : (((j : ℕ) : ℝ)) ≤ (l : ℕ) := by exact_mod_cast h
    push_cast at h1 h2 h3
    linarith

namespace TubedPosition

variable {W : Type} [TopologicalSpace W] (P : TubedPosition W) {C : Canon.TwoSidedCut W}

/-- The chart about the torus in angles and height. -/
private def chartMap (w : E3) : W :=
  P.chart ((Circle.exp (w 0), Circle.exp (π * w 1 / P.num)), w 2)

private theorem continuous_chartMap : Continuous P.chartMap :=
  P.isOpenEmbedding_chart.continuous.comp (by fun_prop)

private theorem eq_of_chartMap_eq {a b : E3} (h0 : |a 0 - b 0| < 2) (h1 : |a 1 - b 1| < 2 / π)
    (h : P.chartMap a = P.chartMap b) : a = b := by
  obtain ⟨⟨e0, e1⟩, e2⟩ :=
    (by simpa [chartMap, Prod.ext_iff] using P.isOpenEmbedding_chart.injective h :
      (Circle.exp (a 0) = Circle.exp (b 0) ∧
        Circle.exp (π * a 1 / P.num) = Circle.exp (π * b 1 / P.num)) ∧ a 2 = b 2)
  have hd : |π * a 1 / P.num - π * b 1 / P.num| < 2 := by
    rw [show π * a 1 / P.num - π * b 1 / P.num = π * (a 1 - b 1) / P.num by ring, abs_div,
      abs_mul, abs_of_pos pi_pos, Nat.abs_cast, div_lt_iff₀ (by exact_mod_cast P.num_pos)]
    have h1' := (lt_div_iff₀ pi_pos).1 h1
    have : (1 : ℝ) ≤ P.num := by exact_mod_cast P.num_pos
    nlinarith
  have e1' := eq_of_exp_eq e1 hd
  have hn : (P.num : ℝ) ≠ 0 := Nat.cast_ne_zero.2 P.num_pos.ne'
  ext j
  fin_cases j
  · exact eq_of_exp_eq e0 h0
  · show a 1 = b 1
    field_simp at e1'
    exact e1'
  · exact e2

private theorem injOn_chartMap_ball (q : E3) : InjOn P.chartMap (ball q (1 / 4)) :=
  fun a ha b hb h => by
    refine P.eq_of_chartMap_eq ((abs_apply_sub_lt ha hb 0).trans (by norm_num))
      ((abs_apply_sub_lt ha hb 1).trans ?_) h
    rw [lt_div_iff₀ pi_pos]
    linarith [Real.pi_lt_four]

/-- The collar of a circle in the tubed surface times the collar of the surface. -/
private def collarMap (hC : C.surface = P.tubed) (k : ℕ) (w : E3) : W :=
  C.collar (⟨P.rimCollar k (Circle.exp (w 0), w 1), hC.symm ▸ P.rimCollar_mem_tubed k _⟩, w 2)

private theorem continuous_collarMap (hC : C.surface = P.tubed) (k : ℕ) :
    Continuous (P.collarMap hC k) :=
  C.isOpenEmbedding.continuous.comp (Continuous.prodMk
    (((P.continuous_rimCollar k).comp (by fun_prop)).subtype_mk _) (by fun_prop))

private theorem eq_of_collarMap_eq (hC : C.surface = P.tubed) {k : ℕ} (hk : k < 2 * P.num)
    {a b : E3} (h0 : |a 0 - b 0| < 2) (h : P.collarMap hC k a = P.collarMap hC k b) : a = b := by
  obtain ⟨e01, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 (P.rimCollar_inj hk hk (congrArg Subtype.val e01)).2
  ext j
  fin_cases j
  exacts [eq_of_exp_eq e0 h0, e1, e2]

private theorem injOn_collarMap_box (hC : C.surface = P.tubed) {k : ℕ} (hk : k < 2 * P.num)
    (lo hi : ℝ) : InjOn (P.collarMap hC k) (box lo hi) := fun a ha b hb h =>
  P.eq_of_collarMap_eq hC hk (by simpa using abs_sub_lt_two_mul ha.1 hb.1) h

private theorem pos_collarMap_iff (Pos : Canon.GluedSign W) (hC : C.surface = P.tubed) {k : ℕ}
    (hk : k < 2 * P.num) (x y : E3) :
    Pos.pos (P.collarMap hC k) x ↔ Pos.pos (P.collarMap hC k) y :=
  Pos.pos_iff_of_locallyInjective (P.continuous_collarMap hC k) (fun z => ⟨1, one_pos,
    fun a ha b hb h => P.eq_of_collarMap_eq hC hk (by simpa using abs_apply_sub_lt ha hb 0) h⟩) x y

/-- The collar of a circle has the sign of the chart about the torus with the parity of the
circle. -/
private theorem pos_collarMap_iff_chartMap (Pos : Canon.GluedSign W) (hC : C.surface = P.tubed)
    (hone : ∀ s t, t ≤ 0 → C.collar (s, t) ∈ P.pieceOne) {k : ℕ} (hk : k < 2 * P.num) (x : E3) :
    Pos.pos (P.collarMap hC k) x ↔ (Odd k ↔ Pos.pos P.chartMap 0) := by
  set s : ℝ := (-1) ^ k with hs
  have hs0 : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hsabs : |s| = 1 := by rw [hs, abs_neg_one_pow]
  obtain ⟨L, hLd, hL⟩ := exists_coordChange !![1, 0, 0; 0, 0, s; 0, 1, 0]
    (by simp [Matrix.det_fin_three, hs0])
  let c : E3 := !₂[0, (k : ℝ), 0]
  have hLv : ∀ w : E3, (L w + c) 0 = w 0 ∧ (L w + c) 1 = s * w 2 + k ∧ (L w + c) 2 = w 1 :=
    fun w => by simp [hL, c, Fin.sum_univ_three]
  let a : E3 := !₂[0, 1 / 2, -1 / 8]
  let b : E3 := !₂[0, 1 / 2, 1 / 8]
  have h₁ : Pos.pos (P.collarMap hC k) a ↔ Pos.pos (fun w => P.chartMap (L w + c)) b := by
    refine Pos.pos_iff_of_glue 2 (isOpen_box 0 1) (isPreconnected_box 0 1)
      (P.continuous_collarMap hC k).continuousOn
      ((P.injOn_collarMap_box hC hk 0 1).mono inter_subset_left)
      (P.continuous_chartMap.comp (by fun_prop)).continuousOn ?_ ?_ ?_ a ?_ ?_ b ?_ ?_
    · intro u hu v hv h
      obtain ⟨u0, u1, u2⟩ := hLv u
      obtain ⟨v0, v1, v2⟩ := hLv v
      refine L.injective (add_right_cancel (P.eq_of_chartMap_eq
        (by rw [u0, v0]; simpa using abs_sub_lt_two_mul hu.1.1 hv.1.1) ?_ h))
      rw [u1, v1, show s * u 2 + k - (s * v 2 + k) = s * (u 2 - v 2) by ring, abs_mul, hsabs,
        one_mul, lt_div_iff₀ pi_pos]
      nlinarith [Real.pi_lt_four, pi_pos, abs_sub_lt_two_mul hu.1.2.2 hv.1.2.2,
        abs_nonneg (u 2 - v 2)]
    · intro u hu hu2
      obtain ⟨u0, u1, u2⟩ := hLv u
      show C.collar _ = P.chart _
      rw [hu2, C.collar_zero, u0, u1, u2, hu2]
      simp [rimCollar, tubeDepth_of_nonneg hu.2.1.1.le, max_eq_left hu.2.1.1.le]
    · intro u hu hu2 v hv hv2 h
      obtain ⟨v0, v1, v2⟩ := hLv v
      have h1 : P.collarMap hC k u ∈ P.pieceOne := hone _ _ hu2.le
      have h2 : P.chartMap (L v + c) ∈ P.outer := (P.chart_mem_outer _).2 <| .inr <| by
        show 0 ≤ ((Circle.exp (π * (L v + c) 1 / P.num) : ℂ) ^ P.num).im
        rw [P.im_exp_pow_rim, v1,
          show π * (s * v 2 + k) = π * (s * v 2) + k * π by ring, sin_add_nat_mul_pi, ← hs]
        have hv2' := (abs_lt.1 hv.2.2).2
        rcases neg_one_pow_eq_or ℝ k with h' | h' <;> rw [← hs] at h' <;> rw [h']
        · simpa using sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hv2)
            (mul_le_of_le_one_right pi_pos.le (by linarith))
        · simpa using sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hv2)
            (mul_le_of_le_one_right pi_pos.le (by linarith))
      have h3 : P.collarMap hC k u ∈ C.surface := by
        rw [hC, tubed_eq_inter]
        exact ⟨h1, by rw [h]; exact h2⟩
      exact hu2.ne (congrArg Prod.snd
        (C.isOpenEmbedding.injective (C.collar_zero ⟨_, h3⟩))).symm
    all_goals norm_num [box, a, b, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  rw [P.pos_collarMap_iff Pos hC hk x a, h₁, Pos.pos_comp_affine isOpen_ball
    P.continuous_chartMap.continuousOn (P.injOn_chartMap_ball (L b + c)) L c b
    (mem_ball_self (by norm_num)), hLd, Pos.pos_iff_of_locallyInjective P.continuous_chartMap
    (fun z => ⟨1 / 4, by norm_num, P.injOn_chartMap_ball z⟩) (L b + c) 0]
  refine iff_congr ?_ Iff.rfl
  rw [show (!![1, 0, 0; 0, 0, s; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ).det = -s by
    simp [Matrix.det_fin_three], hs]
  rcases Nat.even_or_odd k with h | h
  · simp [h.neg_one_pow, Nat.not_odd_iff_even.2 h]
  · simp [h.neg_one_pow, h]

/-- The piece of the straight surface times the collar of the tubed surface. -/
private def pieceMap (C : Canon.TwoSidedCut W) (F : ℂ → C.surface) (w : E3) : W :=
  C.collar (F ⟨w 0, w 1⟩, w 2)

/-- The piece in polar coordinates about one disc, times the collar of the tubed surface. -/
private def rimMap (C : Canon.TwoSidedCut W) (F : ℂ → C.surface) (j : ℕ) (e : ℤˣ) (w : E3) : W :=
  C.collar (F (((3 * j : ℕ) : ℂ) + (rowRadius * (1 + w 1)) •
    (Circle.exp (((e : ℤ) : ℝ) * w 0) : ℂ)), w 2)

private theorem continuousOn_injOn_pieceMap {n : ℕ} {F : ℂ → C.surface}
    (hFc : ContinuousOn F (offDiscs n)) (hFi : InjOn F (offDiscs n)) {V : Set E3}
    (hV : ∀ w ∈ V, (⟨w 0, w 1⟩ : ℂ) ∈ offDiscs n) :
    ContinuousOn (pieceMap C F) V ∧ InjOn (pieceMap C F) V := by
  refine ⟨C.isOpenEmbedding.continuous.comp_continuousOn ((hFc.comp ?_ hV).prodMk ?_),
    fun a ha b hb h => ?_⟩
  · exact (Complex.equivRealProdCLM.symm.continuous.comp
      (by fun_prop : Continuous fun w : E3 => (w 0, w 1))).continuousOn
  · exact (by fun_prop : Continuous fun w : E3 => w 2).continuousOn
  · obtain ⟨e, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
    have := hFi (hV a ha) (hV b hb) e
    rw [Complex.mk.injEq] at this
    ext j
    fin_cases j
    exacts [this.1, this.2, e2]

private theorem polar_mem_offDiscs {n : ℕ} (l : Fin n) {t : ℝ} (h1 : t < 1) (h0 : 0 ≤ t)
    (u : Circle) :
    ((3 * l : ℕ) : ℂ) + (rowRadius * (1 + t)) • (u : ℂ) ∈ offDiscs n := fun h => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  have := rowRadius_lt
  have := rowRadius_pos
  refine notMem_ball_row (i := l) ?_ ?_ j hj <;>
    rw [add_sub_cancel_left, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (by positivity)]
  · nlinarith
  · nlinarith

private theorem continuousOn_injOn_rimMap {n : ℕ} {F : ℂ → C.surface}
    (hFc : ContinuousOn F (offDiscs n)) (hFi : InjOn F (offDiscs n)) (l : Fin n) (e : ℤˣ)
    {V : Set E3} (hV : ∀ w ∈ V, w 1 < 1 ∧ 0 ≤ w 1 ∧ |w 0| < 1) :
    ContinuousOn (rimMap C F l e) V ∧ InjOn (rimMap C F l e) V := by
  have hz : ∀ w ∈ V, ((3 * l : ℕ) : ℂ) + (rowRadius * (1 + w 1)) •
      (Circle.exp (((e : ℤ) : ℝ) * w 0) : ℂ) ∈ offDiscs n := fun w hw =>
    polar_mem_offDiscs l (hV w hw).1 (hV w hw).2.1 _
  refine ⟨C.isOpenEmbedding.continuous.comp_continuousOn ((hFc.comp ?_ hz).prodMk ?_),
    fun a ha b hb h => ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · exact (by fun_prop : Continuous fun w : E3 => w 2).continuousOn
  obtain ⟨ha1, ha1', ha0⟩ := hV a ha
  obtain ⟨hb1, hb1', hb0⟩ := hV b hb
  have hrp := rowRadius_pos
  obtain ⟨eF, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
  have hab := add_left_cancel (hFi (hz a ha) (hz b hb) eF)
  have hr := congrArg norm hab
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hr
  have e1 : a 1 = b 1 := by linarith [mul_left_cancel₀ hrp.ne' hr]
  have he : |((e : ℤ) : ℝ)| = 1 ∧ ((e : ℤ) : ℝ) ≠ 0 := by
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  have e0 : ((e : ℤ) : ℝ) * a 0 = ((e : ℤ) : ℝ) * b 0 := by
    rw [e1] at hab
    refine eq_of_exp_eq (Circle.ext ?_) ?_
    · exact smul_right_injective ℂ (by positivity : rowRadius * (1 + b 1) ≠ 0) hab
    · rw [← mul_sub, abs_mul, he.1, one_mul]
      simpa using abs_sub_lt_two_mul ha0 hb0
  ext j
  fin_cases j
  exacts [mul_left_cancel₀ he.2 e0, e1, e2]

/-- Round the rim of a disc the piece has the sign of the piece with the sense of the rim. -/
private theorem pos_rimMap_iff_pieceMap (Pos : Canon.GluedSign W) {n : ℕ} {F : ℂ → C.surface}
    (hFc : ContinuousOn F (offDiscs n)) (hFi : InjOn F (offDiscs n)) (l : Fin n) (e : ℤˣ)
    {z₀ : E3} (hz₀ : ((3 * l : ℕ) : ℝ) + rowRadius < z₀ 0 ∧ z₀ 0 < ((3 * l : ℕ) : ℝ) + 2)
    {x : E3} (hx : x ∈ box 0 1) :
    Pos.pos (rimMap C F l e) x ↔ (e = -1 ↔ Pos.pos (pieceMap C F) z₀) := by
  have hrp := rowRadius_pos
  have hrl := rowRadius_lt
  have he2 : ((e : ℤ) : ℝ) = 1 ∧ e = 1 ∨ ((e : ℤ) : ℝ) = -1 ∧ e = -1 := by
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  obtain ⟨L, hLd, hL⟩ := exists_coordChange
    !![0, rowRadius, 0; rowRadius * ((e : ℤ) : ℝ), 0, 0; 0, 0, 1] (by
      rcases he2 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [Matrix.det_fin_three, h, hrp.ne'])
  let c : E3 := !₂[((3 * l : ℕ) : ℝ) + rowRadius, 0, 0]
  have hLv : ∀ w : E3, (L w + c) 0 = ((3 * l : ℕ) : ℝ) + rowRadius * (1 + w 1) ∧
      (L w + c) 1 = rowRadius * ((e : ℤ) : ℝ) * w 0 ∧ (L w + c) 2 = w 2 := fun w => by
    simp [hL, c, Fin.sum_univ_three]
    ring
  let a : E3 := !₂[-1 / 2, 1 / 2, 0]
  let b : E3 := !₂[1 / 2, 1 / 2, 0]
  have hV : ∀ w ∈ box 0 1, w 1 < 1 ∧ 0 ≤ w 1 ∧ |w 0| < 1 := fun w hw =>
    ⟨hw.2.1.2, hw.2.1.1.le, hw.1⟩
  have hbox : ∀ w ∈ box 0 1, (⟨(L w + c) 0, (L w + c) 1⟩ : ℂ) ∈ offDiscs n := fun w hw => by
    obtain ⟨w0, -, -⟩ := hLv w
    refine mem_offDiscs_of_re l ?_ ?_ <;> show _ ≤ _ <;> simp only [w0] <;>
      nlinarith [hw.2.1.1, hw.2.1.2]
  obtain ⟨hRc, hRi⟩ := continuousOn_injOn_rimMap hFc hFi l e hV
  have hsmall : ∀ w ∈ (fun w => L w + c) '' (box 0 1 ∩ {w | 0 ≤ w 0}),
      (⟨w 0, w 1⟩ : ℂ) ∈ offDiscs n := by
    rintro _ ⟨w, hw, rfl⟩
    exact hbox w hw.1
  have h₁ : Pos.pos (rimMap C F l e) a ↔ Pos.pos (fun w => pieceMap C F (L w + c)) b := by
    refine Pos.pos_iff_of_glue 0 (isOpen_box 0 1) (isPreconnected_box 0 1)
      (hRc.mono inter_subset_left) (hRi.mono inter_subset_left) ?_ ?_ ?_ ?_ a ?_ ?_ b ?_ ?_
    · exact (continuousOn_injOn_pieceMap hFc hFi hsmall).1.comp
        (by fun_prop : Continuous fun w => L w + c).continuousOn (mapsTo_image _ _)
    · exact (continuousOn_injOn_pieceMap hFc hFi hsmall).2.comp
        (fun u _ v _ h => L.injective (add_right_cancel h)) (mapsTo_image _ _)
    · intro u _ hu0
      obtain ⟨u0, u1, u2⟩ := hLv u
      show C.collar _ = C.collar _
      rw [u2]
      refine congrArg (fun q => C.collar (F q, u 2)) (Complex.ext ?_ ?_)
      · show _ = (L u + c) 0
        simp [u0, hu0]
      · show _ = (L u + c) 1
        simp [u1, hu0]
    · intro u hu hu0 v hv hv0 h
      obtain ⟨eF, -⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
      obtain ⟨-, v1, -⟩ := hLv v
      have him := congrArg Complex.im
        (hFi (polar_mem_offDiscs l (hV u hu).1 (hV u hu).2.1 _) (hbox v hv) eF)
      rw [show ((⟨(L v + c) 0, (L v + c) 1⟩ : ℂ)).im =
        rowRadius * ((e : ℤ) : ℝ) * v 0 from v1] at him
      have hsin : sin (u 0) < 0 :=
        sin_neg_of_neg_of_neg_pi_lt hu0 (by linarith [(abs_lt.1 hu.1).1, Real.two_le_pi])
      rcases he2 with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at him <;>
        simp only [Complex.add_im, Complex.natCast_im, Complex.smul_im, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_im, smul_eq_mul, zero_add, one_mul, mul_one, neg_mul,
          mul_neg, Real.sin_neg] at him <;>
        nlinarith [mul_nonneg hrp.le hv0, mul_pos hrp (neg_pos.2 hsin),
          mul_pos (mul_pos hrp (neg_pos.2 hsin)) hu.2.1.1]
    all_goals norm_num [box, a, b, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  set U : Set E3 := {w | ((3 * l : ℕ) : ℝ) + rowRadius < w 0 ∧ w 0 < ((3 * l : ℕ) : ℝ) + 2}
  have hUo : IsOpen U := isOpen_Ioo.preimage (by fun_prop : Continuous fun w : E3 => w 0)
  have hUc : IsPreconnected U := ((convex_Ioo _ _).is_linear_preimage
    (f := fun w : E3 => w 0) ⟨fun u v => rfl, fun r u => rfl⟩).isPreconnected
  have hmem : L b + c ∈ U := by
    constructor <;> rw [(hLv b).1] <;> norm_num [b] <;> nlinarith
  obtain ⟨hGc, hGinj⟩ := continuousOn_injOn_pieceMap hFc hFi (V := U)
    fun w hw => mem_offDiscs_of_re l hw.1.le hw.2.le
  rw [Pos.pos_iff_of_isPreconnected (isOpen_box 0 1) (isPreconnected_box 0 1) hRc hRi x hx a
    (by norm_num [box, a, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]), h₁,
    Pos.pos_comp_affine hUo hGc hGinj L c b hmem, hLd,
    Pos.pos_iff_of_isPreconnected hUo hUc hGc hGinj _ hmem _ hz₀]
  refine iff_congr ?_ Iff.rfl
  rw [show (!![0, rowRadius, 0; rowRadius * ((e : ℤ) : ℝ), 0, 0; 0, 0, 1] :
    Matrix (Fin 3) (Fin 3) ℝ).det = -(rowRadius * rowRadius * ((e : ℤ) : ℝ)) by
      simp [Matrix.det_fin_three]; ring]
  have hp : 0 < rowRadius * rowRadius := mul_pos hrp hrp
  rcases he2 with ⟨h, h'⟩ | ⟨h, h'⟩
  · simp [h', hp.le]
  · simp [h', hp]

/-- The collar of a circle has the sign of the piece with the sense of the rim. -/
private theorem pos_collarMap_iff_pieceMap (Pos : Canon.GluedSign W) (hC : C.surface = P.tubed)
    {n : ℕ} {F : ℂ → C.surface} (hFc : ContinuousOn F (offDiscs n)) (hFi : InjOn F (offDiscs n))
    (hFs : ∀ z ∈ offDiscs n, (F z : W) ∈ P.surface) (l : Fin n) (e : ℤˣ) {k : ℕ}
    (hk : k < 2 * P.num)
    (hF : ∀ u, (F ((3 * l : ℕ) + rowRadius • ((u ^ (e : ℤ) : Circle) : ℂ)) : W) = P.rimPoint k u)
    {z₀ : E3} (hz₀ : ((3 * l : ℕ) : ℝ) + rowRadius < z₀ 0 ∧ z₀ 0 < ((3 * l : ℕ) : ℝ) + 2)
    (x : E3) :
    Pos.pos (P.collarMap hC k) x ↔ (e = -1 ↔ Pos.pos (pieceMap C F) z₀) := by
  let a : E3 := !₂[0, -1 / 2, 0]
  let b : E3 := !₂[0, 1 / 2, 0]
  have hV : ∀ w ∈ box (-1) 1 ∩ {w | 0 ≤ w 1}, w 1 < 1 ∧ 0 ≤ w 1 ∧ |w 0| < 1 := fun w hw =>
    ⟨hw.1.2.1.2, hw.2, hw.1.1⟩
  obtain ⟨hRc, hRi⟩ := continuousOn_injOn_rimMap hFc hFi l e hV
  have h₁ : Pos.pos (P.collarMap hC k) a ↔ Pos.pos (rimMap C F l e) b := by
    refine Pos.pos_iff_of_glue 1 (isOpen_box (-1) 1) (isPreconnected_box (-1) 1)
      (P.continuous_collarMap hC k).continuousOn
      ((P.injOn_collarMap_box hC hk (-1) 1).mono inter_subset_left) hRc hRi ?_ ?_ a ?_ ?_ b ?_ ?_
    · intro u _ hu1
      refine congrArg (fun q => C.collar (q, u 2)) (Subtype.ext ?_)
      show P.rimCollar k _ = (F _ : W)
      rw [hu1, add_zero, mul_one, Circle.exp_intCast_mul, hF]
      show _ = P.chart _
      simp [rimCollar, tubeDepth_of_nonneg le_rfl]
    · intro u hu hu1 v hv hv1 h
      obtain ⟨eF, -⟩ := Prod.ext_iff.1 (C.isOpenEmbedding.injective h)
      have hs' : P.rimCollar k (Circle.exp (u 0), u 1) ∈ P.surface := by
        have hv' : P.rimCollar k (Circle.exp (u 0), u 1) = _ := congrArg Subtype.val eF
        rw [hv']
        exact hFs _ (polar_mem_offDiscs l hv.2.1.2 hv1 _)
      rw [rimCollar, P.chart_mem_surface, P.im_exp_pow_rim] at hs'
      have hd := tubeDepth_pos hu1
      have hd' := tubeDepth_lt (u 1)
      rcases neg_one_pow_eq_or ℝ (k + 1) with hk | hk <;>
        rw [hk, show π * ((k : ℝ) + _ * tubeDepth (u 1)) = π * (_ * tubeDepth (u 1)) + k * π by
          rw [mul_add, add_comm, mul_comm π (k : ℝ)], sin_add_nat_mul_pi, mul_eq_zero] at hs'
      all_goals
        have hsin : sin (π * tubeDepth (u 1)) ≠ 0 :=
          (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
        rcases hs'.2 with h' | h'
        · exact absurd h' (pow_ne_zero _ (by norm_num))
        · simp [hsin] at h'
    all_goals norm_num [box, a, b, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  rw [P.pos_collarMap_iff Pos hC hk x a, h₁]
  exact pos_rimMap_iff_pieceMap Pos hFc hFi l e hz₀
    (by norm_num [box, b, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail])

/-- **One sign for one parity.** -/
theorem units_eq_of_parity (hor : Canon.IsOrientableManifold 3 W) (hC : C.surface = P.tubed)
    (hone : ∀ s t, t ≤ 0 → C.collar (s, t) ∈ P.pieceOne) {n : ℕ} {F : ℂ → C.surface}
    (hFc : ContinuousOn F (⋃ i : Fin n, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ)
    (hFi : InjOn F (⋃ i : Fin n, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ)
    (hFs : ∀ z ∈ (⋃ i : Fin n, ball ((3 * i : ℕ) : ℂ) rowRadius)ᶜ, (F z : W) ∈ P.surface)
    {idx : Fin n → ℕ} (hidx : ∀ i, idx i < 2 * P.num) {ε : Fin n → ℤˣ}
    (hF : ∀ (i : Fin n) u, (F ((3 * i : ℕ) + rowRadius • ((u ^ (ε i : ℤ) : Circle) : ℂ)) : W) =
      P.rimPoint (idx i) u) {i i' : Fin n} (hpar : Odd (idx i) ↔ Odd (idx i')) :
    ε i = ε i' := by
  obtain ⟨Pos⟩ := Canon.nonempty_gluedSign hor
  have hrl := rowRadius_lt
  let z : Fin n → E3 := fun l => !₂[((3 * l : ℕ) : ℝ) + 1, 1, 0]
  have key : ∀ l, (Odd (idx l) ↔ Pos.pos P.chartMap 0) ↔
      (ε l = -1 ↔ Pos.pos (pieceMap C F) (z l)) := fun l =>
    (P.pos_collarMap_iff_chartMap Pos hC hone (hidx l) 0).symm.trans
      (P.pos_collarMap_iff_pieceMap Pos hC hFc hFi hFs l (ε l) (hidx l) (hF l)
        (z₀ := z l) (by constructor <;> simp [z]; linarith) 0)
  have hup : ∀ l, z l ∈ {w : E3 | rowRadius < w 1} := fun l => by simp [z]; linarith
  obtain ⟨hGc, hGinj⟩ := continuousOn_injOn_pieceMap hFc hFi
    (V := {w : E3 | rowRadius < w 1}) fun w hw => mem_offDiscs_of_le_im (le_of_lt hw)
  have hsame : Pos.pos (pieceMap C F) (z i) ↔ Pos.pos (pieceMap C F) (z i') :=
    Pos.pos_iff_of_isPreconnected (isOpen_lt continuous_const (by fun_prop))
      (convex_halfSpace_gt (f := fun w : E3 => w 1) ⟨fun u v => rfl, fun r u => rfl⟩
        _).isPreconnected hGc hGinj _ (hup i) _ (hup i')
  have h := (key i).symm.trans ((iff_congr hpar Iff.rfl).trans (key i'))
  rw [hsame] at h
  rcases Int.units_eq_one_or (ε i) with h1 | h1 <;>
    rcases Int.units_eq_one_or (ε i') with h2 | h2 <;> simp [h1, h2] at h ⊢

end TubedPosition

end CyclicSurgery
