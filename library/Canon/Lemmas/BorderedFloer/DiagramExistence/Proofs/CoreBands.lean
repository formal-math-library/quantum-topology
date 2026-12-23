/-
Rectangles about the cores of the handles in the surface of a pointed matched circle.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.BandStrips
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.DiagramCurves
import Canon.Lemmas.BorderedFloer.Gluing.Proofs.SeamDiscs
import Canon.Lemmas.Topology.BallGluing

/-!
# Rectangles about the cores

A band about a core is the image of a square, its middle line going onto the core and its two ends
onto the marked circle.  Outside the open marked disc and the open bands there is a disc, so its
product with an interval is a ball.

## Main definitions

* `BorderedFloer.PointedMatchedCircle.bandPoint`,
  `BorderedFloer.PointedMatchedCircle.bandRest`.

## Main results

* `BorderedFloer.PointedMatchedCircle.planePoint_mem_handleCore_iff`,
  `BorderedFloer.PointedMatchedCircle.radii_half`,
  `BorderedFloer.PointedMatchedCircle.exists_homeomorph_bandRest_prod`.
-/

open scoped Real
open Set Complex Metric Function

noncomputable section

namespace BorderedFloer.PointedMatchedCircle

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} (Z : PointedMatchedCircle k)

/-- The point of the square `b` in the band of half width `ε` across the side `p`. -/
def bandPoint (p : Fin (4 * k)) (ε : ℝ) (b : ℝ × ℝ) : Z.Surface :=
  Z.sideMap p ((Real.log 2 * b.1 : ℝ) + (ε * b.2 : ℝ) * I)

/-- What the open marked disc and the open bands leave. -/
def bandRest (rep : Fin (2 * k) → Fin (4 * k)) (ε : ℝ) : Set Z.Surface :=
  {x | x ∉ Z.planePoint '' ball 0 (1 / 2) ∧ ∀ i, x ∉ Z.bandStrip (rep i) ε}

/-- A point of a strip comes from the point of the disc whose radius is the exponential of minus
the distance from the axis. -/
theorem exists_planePoint_sideMap (p : Fin (4 * k)) (w : ℂ) :
    ∃ z : ℂ, ‖z‖ = Real.exp (-|w.re|) ∧ Z.sideMap p w = Z.planePoint z := by
  rcases le_or_gt w.re 0 with h | h
  · exact ⟨_, by rw [norm_sectorPoint, abs_of_nonpos h, neg_neg], if_pos h⟩
  · exact ⟨_, by rw [norm_sectorPoint, neg_re, abs_of_pos h], if_neg h.not_ge⟩

theorem re_bandPoint (ε : ℝ) (b : ℝ × ℝ) :
    ((Real.log 2 * b.1 : ℝ) + (ε * b.2 : ℝ) * I : ℂ).re = Real.log 2 * b.1 := by
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero,
    add_zero]

theorem im_bandPoint (ε : ℝ) (b : ℝ × ℝ) :
    ((Real.log 2 * b.1 : ℝ) + (ε * b.2 : ℝ) * I : ℂ).im = ε * b.2 := by
  simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
    add_zero]

theorem bandPoint_mem_sideBox {ε : ℝ} (hε : ε ∈ Ioo 0 (π / (4 * k))) {b : ℝ × ℝ}
    (hb : b ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ((Real.log 2 * b.1 : ℝ) + (ε * b.2 : ℝ) * I : ℂ) ∈ sideBox k := by
  refine ⟨?_, ?_⟩
  · rw [re_bandPoint, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
    calc Real.log 2 * |b.1| ≤ Real.log 2 * 1 :=
          mul_le_mul_of_nonneg_left (abs_le.2 hb.1) (Real.log_pos one_lt_two).le
      _ < 1 := by linarith [Real.log_two_lt_d9]
  · rw [im_bandPoint, abs_mul, abs_of_pos hε.1]
    calc ε * |b.2| ≤ ε * 1 := mul_le_mul_of_nonneg_left (abs_le.2 hb.2) hε.1.le
      _ < π / (4 * k) := by linarith [hε.2]

theorem continuousOn_bandPoint (p : Fin (4 * k)) {ε : ℝ} (hε : ε ∈ Ioo 0 (π / (4 * k))) :
    ContinuousOn (Z.bandPoint p ε) (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine ((Z.isOpenEmbedding_sideEmb p).continuous.comp
    (Continuous.subtype_mk (f := fun b : ↥(Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =>
      ((Real.log 2 * b.1.1 : ℝ) + (ε * b.1.2 : ℝ) * I : ℂ)) (by fun_prop)
      fun b => bandPoint_mem_sideBox hε b.2)).congr fun b => rfl

theorem bandPoint_eq {p q : Fin (4 * k)} {ε : ℝ} (hε : ε ∈ Ioo 0 (π / (4 * k))) {b b' : ℝ × ℝ}
    (hb : b ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) (hb' : b' ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (h : Z.bandPoint p ε b = Z.bandPoint q ε b') :
    Z.matching p = Z.matching q ∧ (p = q → b = b') := by
  refine ⟨by_contra fun hne => disjoint_left.1 (Z.disjoint_range_sideEmb hne)
    ⟨⟨_, bandPoint_mem_sideBox hε hb⟩, rfl⟩ ⟨⟨_, bandPoint_mem_sideBox hε hb'⟩, h.symm⟩, ?_⟩
  rintro rfl
  have hw := congrArg Subtype.val ((Z.isOpenEmbedding_sideEmb p).injective
    (a₁ := ⟨_, bandPoint_mem_sideBox hε hb⟩) (a₂ := ⟨_, bandPoint_mem_sideBox hε hb'⟩) h)
  refine Prod.ext (mul_left_cancel₀ (Real.log_pos one_lt_two).ne' ?_)
    (mul_left_cancel₀ hε.1.ne' ?_)
  · simpa only [re_bandPoint] using congrArg Complex.re hw
  · simpa only [im_bandPoint] using congrArg Complex.im hw

/-- The band lies outside the open marked disc, and its ends are on the marked circle. -/
theorem bandPoint_mem_iff (p : Fin (4 * k)) (ε : ℝ) {b : ℝ × ℝ} (hb : b.1 ∈ Icc (-1 : ℝ) 1) :
    Z.bandPoint p ε b ∉ Z.planePoint '' ball 0 (1 / 2) ∧
      (Z.bandPoint p ε b ∈ Z.planePoint '' sphere 0 (1 / 2) ↔ |b.1| = 1) := by
  obtain ⟨z, hz, he⟩ := Z.exists_planePoint_sideMap p
    ((Real.log 2 * b.1 : ℝ) + (ε * b.2 : ℝ) * I)
  rw [re_bandPoint, abs_mul, abs_of_pos (Real.log_pos one_lt_two)] at hz
  have hhalf : Real.exp (-(Real.log 2 * 1)) = 1 / 2 := by
    rw [mul_one, Real.exp_neg, Real.exp_log two_pos, one_div]
  have hz2 : 1 / 2 ≤ ‖z‖ := by
    rw [hz, ← hhalf, Real.exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (abs_le.2 hb) (Real.log_pos one_lt_two).le
  have hz1 : ‖z‖ ≤ 1 := by
    rw [hz, Real.exp_le_one_iff]
    exact neg_nonpos.2 (mul_nonneg (Real.log_pos one_lt_two).le (abs_nonneg _))
  rw [bandPoint, he]
  refine ⟨?_, ?_, fun h1 => ⟨z, mem_sphere_zero_iff_norm.2 (by rw [hz, h1, hhalf]), rfl⟩⟩
  · rintro ⟨w, hw, h⟩
    rw [mem_ball_zero_iff] at hw
    rw [← Z.eq_of_planePoint_eq (hw.trans (by norm_num)) hz1 h] at hz2
    exact hz2.not_gt hw
  · rintro ⟨w, hw, h⟩
    rw [mem_sphere_zero_iff_norm] at hw
    rw [← Z.eq_of_planePoint_eq (by rw [hw]; norm_num) hz1 h, hw, ← hhalf,
      Real.exp_eq_exp, neg_inj] at hz
    exact (mul_left_cancel₀ (Real.log_pos one_lt_two).ne' hz).symm

/-- The open band is the open square. -/
theorem mem_bandStrip_iff_bandPoint (p : Fin (4 * k)) {ε : ℝ} (hε : 0 < ε) {x : Z.Surface} :
    x ∈ Z.bandStrip p ε ↔
      ∃ b : ℝ × ℝ, b.1 ∈ Icc (-1 : ℝ) 1 ∧ |b.2| < 1 ∧ Z.bandPoint p ε b = x := by
  have hl := Real.log_pos one_lt_two
  constructor
  · rintro ⟨w, ⟨hre, him⟩, rfl⟩
    refine ⟨(w.re / Real.log 2, w.im / ε), abs_le.1 ?_, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hl]
      exact (div_le_one hl).2 hre
    · show |w.im / ε| < 1
      rw [abs_div, abs_of_pos hε, div_lt_one hε]
      exact him
    · show Z.sideMap p _ = _
      rw [mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hε.ne', re_add_im]
  · rintro ⟨b, hb1, hb2, rfl⟩
    refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · rw [re_bandPoint, abs_mul, abs_of_pos hl]
      exact mul_le_of_le_one_right hl.le (abs_le.2 hb1)
    · rw [im_bandPoint, abs_mul, abs_of_pos hε]
      exact mul_lt_of_lt_one_right hε hb2

/-- The middle line of a band is the core. -/
theorem mem_handleCore_iff_bandPoint (p : Fin (4 * k)) (ε : ℝ) {x : Z.Surface} :
    x ∈ Surface.handleCore Z (Z.matching p) ↔
      ∃ u ∈ Icc (-1 : ℝ) 1, Z.bandPoint p ε (u, 0) = x := by
  have hl := Real.log_pos one_lt_two
  rw [Z.handleCore_eq rfl]
  have hpt : ∀ u : ℝ, ((Real.log 2 * u : ℝ) + (ε * 0 : ℝ) * I : ℂ) = (Real.log 2 * u : ℝ) := by
    intro u; simp
  constructor
  · rintro ⟨⟨w, hw⟩, ⟨him, hre⟩, rfl⟩
    refine ⟨w.re / Real.log 2, abs_le.1 ?_, ?_⟩
    · rw [abs_div, abs_of_pos hl]
      exact (div_le_one hl).2 hre
    · show Z.sideMap p _ = Z.sideMap p w
      rw [hpt, mul_div_cancel₀ _ hl.ne']
      exact congrArg _ (Complex.ext (ofReal_re _) ((ofReal_im _).trans him.symm))
  · rintro ⟨u, hu, rfl⟩
    have habs : |Real.log 2 * u| ≤ Real.log 2 := by
      rw [abs_mul, abs_of_pos hl]
      exact mul_le_of_le_one_right hl.le (abs_le.2 hu)
    refine ⟨⟨_, ofReal_mem_sideBox p habs⟩,
      ⟨ofReal_im _, (congrArg _ (ofReal_re _)).trans_le habs⟩, ?_⟩
    show Z.sideMap p _ = Z.sideMap p _
    rw [hpt]

/-- Inside the disc a core is a pair of radial segments. -/
theorem planePoint_mem_handleCore_iff {i : Fin (2 * k)} {w : ℂ} (hw : ‖w‖ ∈ Ico (1 / 2 : ℝ) 1) :
    Z.planePoint w ∈ Surface.handleCore Z i ↔
      ∃ q, Z.matching q = i ∧ w = (‖w‖ : ℂ) * sidePoint q (1 / 2) := by
  have hn : ∀ {r : ℝ} (q : Fin (4 * k)), 0 ≤ r → ‖(r : ℂ) * sidePoint q (1 / 2)‖ = r :=
    fun q hr => by rw [norm_mul, norm_sidePoint_eq, mul_one, Complex.norm_of_nonneg hr]
  constructor
  · rintro ⟨q, r, hq, hr, he⟩
    have hr0 : (0 : ℝ) ≤ r := by linarith [hr.1]
    rw [Z.polar_eq_mul_sidePoint ⟨hr0, hr.2⟩] at he
    have h := Z.eq_of_planePoint_eq hw.2 ((hn q hr0).trans_le hr.2) he
    exact ⟨q, hq, by rw [h, hn q hr0]⟩
  · rintro ⟨q, hq, he⟩
    refine ⟨q, ‖w‖, hq, ⟨hw.1, hw.2.le⟩, ?_⟩
    rw [Z.polar_eq_mul_sidePoint ⟨norm_nonneg w, hw.2.le⟩, ← he]

/-- The radial segment at the basepoint is on no core. -/
theorem planePoint_ofReal_notMem_handleCore (i : Fin (2 * k)) {r : ℝ}
    (hr : r ∈ Ico (1 / 2 : ℝ) 1) : Z.planePoint r ∉ Surface.handleCore Z i := by
  have hr0 : 0 < r := by linarith [hr.1]
  rw [Z.planePoint_mem_handleCore_iff (by rwa [Complex.norm_of_nonneg hr0.le])]
  rintro ⟨q, -, hq⟩
  rw [Complex.norm_of_nonneg hr0.le] at hq
  have h1 : sidePoint q (1 / 2) = 1 :=
    mul_left_cancel₀ (ofReal_ne_zero.2 hr0.ne') (hq.symm.trans (mul_one _).symm)
  exact sidePoint_pow_ne_one q (u := 1 / 2) ⟨by norm_num, by norm_num⟩ (by rw [h1, one_pow])

/-- A core lies outside the open marked disc. -/
theorem handleCore_notMem_ball {i : Fin (2 * k)} {x : Z.Surface}
    (hx : x ∈ Surface.handleCore Z i) : x ∉ Z.planePoint '' ball 0 (1 / 2) := by
  obtain ⟨q, r, -, hr, rfl⟩ := hx
  rw [← mem_compl_iff, ← markedComplement_eq]
  exact ⟨r, _, hr, rfl⟩

/-- The radii with the closed marked disc are that disc and the cores. -/
theorem radii_half : Z.radii (1 / 2) =
    Z.planePoint '' closedBall 0 (1 / 2) ∪ ⋃ i, Surface.handleCore Z i := by
  ext x
  constructor
  · rintro (hx | ⟨q, r, hr, rfl⟩)
    · exact .inl hx
    rcases le_total r (1 / 2) with h | h
    · refine .inl ⟨_, ?_, (Z.polar_eq_mul_sidePoint hr q (1 / 2)).symm⟩
      rw [mem_closedBall_zero_iff, norm_mul, norm_sidePoint_eq, mul_one,
        Complex.norm_of_nonneg hr.1]
      exact h
    · exact .inr (mem_iUnion.2 ⟨Z.matching q, q, r, rfl, ⟨h, hr.2⟩, rfl⟩)
  · rintro (hx | hx)
    · exact .inl hx
    · obtain ⟨i, q, r, -, hr, rfl⟩ := mem_iUnion.1 hx
      exact .inr ⟨q, r, ⟨by linarith [hr.1], hr.2⟩, rfl⟩

/-- **Outside the open disc and bands there is a disc.** -/
theorem exists_homeomorph_bandRest {rep : Fin (2 * k) → Fin (4 * k)}
    (hrep : ∀ i, Z.matching (rep i) = i) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    Nonempty (Z.bandRest rep (bandWidth k a) ≃ₜ closedBall (0 : ℂ) 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨κ, e, hκ, himg, -, -⟩ := Gluing.exists_outsideSeamDisc Z
    have heq : Z.bandRest rep (bandWidth 0 a) = Surface.markedComplement Z := by
      ext x
      rw [markedComplement_eq]
      exact ⟨fun h => h.1, fun h => ⟨h, fun i => i.elim0⟩⟩
    have : CompactSpace (closedBall (0 : E2) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    let g : closedBall (0 : E2) 1 → Surface.markedComplement Z := fun x =>
      ⟨κ x, himg.le ⟨x, x.2, rfl⟩⟩
    have hg : Continuous g := hκ.continuousOn_map.domRestrict.subtype_mk _
    have hgi : Injective g := fun x y h => by
      rcases hκ.eq_or_of_apply_eq x.2 y.2 (congrArg Subtype.val h) with h | ⟨s, -⟩
      · exact Subtype.ext h
      · exact s.elim0
    have hgs : Surjective g := fun ⟨y, hy⟩ => by
      obtain ⟨x, hx, rfl⟩ := himg.ge hy
      exact ⟨⟨x, hx⟩, rfl⟩
    let L : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : E2) 1 :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
        simp
    exact ⟨(Homeomorph.setCongr heq).trans ((Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective g ⟨hgi, hgs⟩) hg).symm.trans L.symm)⟩
  · obtain ⟨Φ, -⟩ := Z.exists_homeomorph_bandComplement hk ha
    exact ⟨(Homeomorph.setCongr (Set.ext fun x => (Z.mem_bandComplement_iff hk ha hrep).symm)).trans
      Φ⟩

/-- **So its product with an interval is a ball.** -/
theorem exists_homeomorph_bandRest_prod {rep : Fin (2 * k) → Fin (4 * k)}
    (hrep : ∀ i, Z.matching (rep i) = i) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    Nonempty (Z.bandRest rep (bandWidth k a) × Icc (0 : ℝ) 1 ≃ₜ closedBall (0 : E3) 1) := by
  obtain ⟨Φ⟩ := Z.exists_homeomorph_bandRest hrep ha
  obtain ⟨e, -⟩ := Convex.exists_homeomorph_of_finrank_eq (E := ℂ × ℝ) (F := E3)
    (by simp [Complex.finrank_real_complex])
    ((convex_closedBall (0 : ℂ) 1).prod (convex_Icc (0 : ℝ) 1))
    ((isCompact_closedBall _ _).prod isCompact_Icc)
    (by rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_Icc]
        exact (nonempty_ball.2 one_pos).prod (nonempty_Ioo.2 one_pos))
    (convex_closedBall (0 : E3) 1) (isCompact_closedBall _ _)
    (by rw [interior_closedBall _ one_ne_zero]; exact nonempty_ball.2 one_pos)
  exact ⟨(Φ.prodCongr (Homeomorph.refl _)).trans ((Homeomorph.Set.prod _ _).symm.trans e)⟩

end BorderedFloer.PointedMatchedCircle
