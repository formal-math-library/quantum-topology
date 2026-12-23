/-
The four corners of a rectangle and their coordinates, uniformly on compact sets of moduli.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerNeck
import Canon.Lemmas.FloerAnalysis.TRI.RectangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RectangleFlip
import Canon.Lemmas.FloerAnalysis.TRI.VertexCoordinate

/-!
# The coordinates at the corners of a rectangle

The rectangle of height `h` has the vertices `-i`, `-1`, `heightPoint h`, `i`.  At each of them it
has a coordinate with values in `[0, 1]`: at `±i` the strip coordinate, at `-1` that of a triangle,
and at `heightPoint h` that of a triangle moved up by `h`, composed with a translation `δ h` of
the half plane.  For heights in a compact interval of `(0, ∞)` the four coordinates are defined
and smooth on discs of one radius about the vertices, which are disjoint.

## Main results

* `FloerAnalysis.rectangleCorner`, `FloerAnalysis.rectangleAbscissa`: the vertices, the
  coordinates.
* `FloerAnalysis.rectangleDomain`: the heights and the points of the rectangles off the vertices.
* `FloerAnalysis.exists_radius_rectangleAbscissa`: one radius on a compact interval of heights.
* `FloerAnalysis.exists_radius_of_eq`: maps that take fixed values at moving points stay near them.
-/

open Complex Set Metric HeegaardFloer
open scoped Real ContDiff Topology

noncomputable section

namespace FloerAnalysis

/-- The vertices of the rectangle of height `h` as complex numbers, in their order along the
boundary. -/
def rectangleCorner (h : ℝ) : Fin 4 → ℂ :=
  ![-I, -1, heightPoint h, I]

/-- The coordinates at the four vertices of the rectangle of height `h`, the third moved by
`δ h`. -/
def rectangleAbscissa (δ : ℝ → ℝ) (h : ℝ) : Fin 4 → ℂ → ℝ :=
  ![stripCoordinate, fun z => stripCoordinate (I * z),
    fun z => vertexCoordinate (δ h) (I * stripShift (-h) z), stripCoordinate]

/-- The pairs of a positive height and a point of the rectangle that is no vertex. -/
def rectangleDomain : Set (ℝ × ℂ) :=
  {p | 0 < p.1 ∧ p.2 ∈ closedBall (0 : ℂ) 1 \ rectangleCorners p.1}

/-- The point at the height `c` is the translate of `-1` by `c`. -/
theorem heightPoint_eq_stripShift (c : ℝ) : (heightPoint c : ℂ) = stripShift c (-1) := by
  show stripMap (c * I) = _
  rw [← zero_add ((c : ℂ) * I), stripMap_add_mul_I c (by simp) (by simp), stripMap_zero_eq]
  rfl

/-- The point at the height zero is `-1`. -/
theorem coe_heightPoint_zero : (heightPoint 0 : ℂ) = -1 := by
  rw [heightPoint_eq_stripShift, stripShift_zero]

/-- The four vertices are the set of vertices. -/
theorem rectangleCorners_eq (h : ℝ) : rectangleCorners h = range (rectangleCorner h) := by
  ext z
  rw [rectangleCorners, coe_heightPoint_zero]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  · rintro ⟨k, rfl⟩
    fin_cases k <;> simp [rectangleCorner]

/-- The vertices lie in the closed disc. -/
theorem norm_rectangleCorner_le (h : ℝ) (k : Fin 4) : ‖rectangleCorner h k‖ ≤ 1 := by
  fin_cases k <;> simp [rectangleCorner, heightPoint_eq_stripShift, norm_stripShift_le]

/-- The vertices are smooth in the height. -/
theorem contDiff_rectangleCorner (k : Fin 4) : ContDiff ℝ ∞ fun h => rectangleCorner h k := by
  fin_cases k
  · exact contDiff_const
  · exact contDiff_const
  · show ContDiff ℝ ∞ fun h => (heightPoint h : ℂ)
    simp only [heightPoint_eq_stripShift]
    rw [← contDiffOn_univ]
    exact ContDiffOn.comp (g := fun q : ℝ × ℂ => stripShift q.1 q.2)
      (f := fun h : ℝ => (h, (-1 : ℂ))) contDiffOn_stripShift_prod
      (contDiff_id.prodMk contDiff_const).contDiffOn fun R _ => ⟨mem_univ _, by simp⟩
  · exact contDiff_const

/-- Maps that take fixed values at points moving continuously over a compact set of parameters
stay near them on discs of one radius. -/
theorem exists_radius_of_eq {φ : ℝ × ℂ → ℂ} {v : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hφ : ContinuousOn φ (K ×ˢ closedBall 0 1)) (hv : ∀ R ∈ K, ‖v R‖ ≤ 1) {c : ℂ}
    (hc : ∀ R ∈ K, φ (R, v R) = c) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ R ∈ K, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - v R‖ < ε → ‖φ (R, z) - c‖ < η := by
  obtain ⟨ε, hε, h⟩ := Metric.uniformContinuousOn_iff.1
    ((hK.prod (isCompact_closedBall 0 1)).uniformContinuousOn_of_continuous hφ) η hη
  refine ⟨ε, hε, fun R hR z hz hd => ?_⟩
  have := h (R, z) ⟨hR, mem_closedBall_zero_iff.2 hz⟩ (R, v R)
    ⟨hR, mem_closedBall_zero_iff.2 (hv R hR)⟩ (by
      rw [Prod.dist_eq, dist_self, dist_eq_norm]
      exact max_lt hε hd)
  rwa [hc R hR, dist_eq_norm] at this

/-- The coordinates of a turned translate near `-1`. -/
theorem exists_radius_turned_stripShift {σ : ℝ → ℝ} {v : ℝ → ℂ} {K : Set ℝ} (hK : IsCompact K)
    (hσ : ContinuousOn σ K) (hv : ∀ R ∈ K, ‖v R‖ ≤ 1)
    (hc : ∀ R ∈ K, stripShift (σ R) (v R) = -1) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ R ∈ K, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z - v R‖ < ε → ‖I * stripShift (σ R) z + I‖ < η := by
  have hcont : ContinuousOn (fun p : ℝ × ℂ => I * stripShift (σ p.1) p.2)
      (K ×ˢ closedBall 0 1) :=
    continuousOn_const.mul (ContinuousOn.comp (g := fun q : ℝ × ℂ => stripShift q.1 q.2)
      (f := fun p : ℝ × ℂ => (σ p.1, p.2)) contDiffOn_stripShift_prod.continuousOn
      ((hσ.comp continuousOn_fst fun p hp => hp.1).prodMk continuousOn_snd)
      fun p hp => ⟨mem_univ _, hp.2⟩)
  obtain ⟨ε, hε, h⟩ := exists_radius_of_eq hK hcont hv (c := -I)
    (fun R hR => by rw [hc R hR, mul_neg_one]) hη
  exact ⟨ε, hε, fun R hR z hz hd => by simpa using h R hR z hz hd⟩

/-- The third vertex moved back is `-1`. -/
theorem stripShift_neg_rectangleCorner (h : ℝ) : stripShift (-h) (rectangleCorner h 2) = -1 := by
  show stripShift (-h) (heightPoint h : ℂ) = -1
  rw [heightPoint_eq_stripShift, stripShift_neg_stripShift h (by simp)]

/-- A point of the rectangle that is no vertex is sent to none of `±i` by the coordinates at the
middle vertices, next to their vertex. -/
theorem turned_stripShift_ne {σ : ℝ} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hv : z ≠ stripShift (-σ) (-1)) (h : ‖I * stripShift σ z + I‖ < 1) :
    ‖I * stripShift σ z‖ ≤ 1 ∧ I * stripShift σ z ≠ -I ∧ I * stripShift σ z ≠ I := by
  refine ⟨by simpa using norm_stripShift_le σ hz, fun e => hv ?_, fun e => ?_⟩
  · rw [← mul_left_cancel₀ I_ne_zero (e.trans (mul_neg_one I).symm), stripShift_neg_stripShift _ hz]
  · rw [e, ← two_mul, norm_mul, norm_I, mul_one, Complex.norm_ofNat] at h
    norm_num at h

/-- On a compact interval of positive heights there is one radius for which the discs about the
vertices are disjoint and carry the four coordinates, smooth and with values in `[0, 1]`. -/
theorem exists_radius_rectangleAbscissa {δ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hδ : ContDiffOn ℝ ∞ δ (Icc a b)) :
    ∃ ε > 0, (∀ h ∈ Icc a b, ∀ i j, i ≠ j → 3 * ε ≤ ‖rectangleCorner h i - rectangleCorner h j‖) ∧
      ∀ k, ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => rectangleAbscissa δ p.1 k p.2)
          (rectangleDomain ∩ {p | p.1 ∈ Icc a b ∧ ‖p.2 - rectangleCorner p.1 k‖ < 2 * ε}) ∧
        ∀ p ∈ rectangleDomain, p.1 ∈ Icc a b → ‖p.2 - rectangleCorner p.1 k‖ < 2 * ε →
          rectangleAbscissa δ p.1 k p.2 ∈ Icc (0 : ℝ) 1 := by
  set K := Icc a b
  have hK : IsCompact K := isCompact_Icc
  set t₀ := Real.tanh (π * a)
  set t₁ := Real.tanh (π * b)
  have ht0 : 0 < t₀ := tanh_pos_of_pos (mul_pos Real.pi_pos ha)
  have ht1 : 0 < 1 - t₁ := sub_pos.2 (Real.tanh_lt_one _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hδ.continuousOn
  have hM0 : (0 : ℝ) < |M| + 1 := by positivity
  obtain ⟨e2, he2, h2⟩ := exists_radius_turned_stripShift hK (σ := fun R => -R) continuousOn_id.neg
    (fun R _ => norm_rectangleCorner_le R 2) (fun R _ => stripShift_neg_rectangleCorner R)
    (one_div_pos.2 hM0)
  set ε := min (min 1 e2 / 2) (min t₀ (1 - t₁) / 3) with hεdef
  have hε : 0 < ε := lt_min (half_pos (lt_min one_pos he2)) (div_pos (lt_min ht0 ht1) three_pos)
  have hεs : 2 * ε ≤ 1 ∧ 2 * ε ≤ e2 ∧ 3 * ε ≤ t₀ ∧ 3 * ε ≤ 1 - t₁ := by
    have l1 := min_le_left (min 1 e2 / 2) (min t₀ (1 - t₁) / 3)
    have l2 := min_le_right (min 1 e2 / 2) (min t₀ (1 - t₁) / 3)
    have := min_le_left (1 : ℝ) e2
    have := min_le_right (1 : ℝ) e2
    have := min_le_left t₀ (1 - t₁)
    have := min_le_right t₀ (1 - t₁)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hεdef] <;> linarith
  refine ⟨ε, hε, fun R hR i j hij => ?_, ?_⟩
  · have hR0 : t₀ ≤ Real.tanh (π * R) ∧ Real.tanh (π * R) ≤ t₁ :=
      ⟨strictMono_tanh.monotone (mul_le_mul_of_nonneg_left hR.1 Real.pi_pos.le),
        strictMono_tanh.monotone (mul_le_mul_of_nonneg_left hR.2 Real.pi_pos.le)⟩
    have him : ∀ k, (rectangleCorner R k).im = ![-1, 0, Real.tanh (π * R), 1] k := by
      intro k
      fin_cases k <;>
        simp [rectangleCorner, heightPoint_eq_stripShift, stripShift_neg_one, -ofReal_tanh,
          -ofReal_cosh]
    refine le_trans ?_ (abs_im_le_norm _)
    rw [sub_im, him, him, le_abs']
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.cons_val, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        ne_eq, not_true_eq_false] at hij ⊢ <;>
      first | (left; linarith [hεs.2.2.1, hεs.2.2.2]) | (right; linarith [hεs.2.2.1, hεs.2.2.2])
  intro k
  have hmem : ∀ p ∈ rectangleDomain, p.1 ∈ K → ‖p.2 - rectangleCorner p.1 k‖ < 2 * ε →
      (‖p.2‖ ≤ 1 ∧ p.2 ≠ -I ∧ p.2 ≠ I) ∧
      (k = 1 → ‖I * p.2‖ ≤ 1 ∧ I * p.2 ≠ -I ∧ I * p.2 ≠ I) ∧
      (k = 2 → ‖I * stripShift (-p.1) p.2‖ ≤ 1 ∧ I * stripShift (-p.1) p.2 ≠ -I ∧
        halfPlanePoint (I * stripShift (-p.1) p.2) + (δ p.1 : ℂ) ≠ 0) := by
    intro p hp hR hd
    obtain ⟨-, hz, hv⟩ := hp
    have hzc := mem_closedBall_zero_iff.1 hz
    simp only [rectangleCorners, coe_heightPoint_zero, mem_insert_iff, mem_singleton_iff,
      not_or] at hv
    refine ⟨⟨hzc, hv.1, hv.2.2.2⟩, fun hk => ?_, fun hk => ?_⟩
    · subst hk
      have hd1 : ‖p.2 + 1‖ < 1 := by
        simpa [rectangleCorner] using hd.trans_le hεs.1
      have hrw : stripShift 0 p.2 = p.2 := stripShift_zero _
      have := turned_stripShift_ne (σ := 0) hzc (by rw [neg_zero, stripShift_zero]; exact hv.2.1)
        (by rwa [hrw, ← mul_add_one, norm_mul, norm_I, one_mul])
      rwa [hrw] at this
    · subst hk
      have hlt : ‖I * stripShift (-p.1) p.2 + I‖ < 1 / (|M| + 1) :=
        h2 _ hR _ hzc (hd.trans_le hεs.2.1)
      obtain ⟨f1, f2, -⟩ := turned_stripShift_ne (σ := -p.1) hzc
        (by rw [neg_neg, ← heightPoint_eq_stripShift]; exact hv.2.2.1)
        (hlt.trans_le ((div_le_one hM0).2 (by linarith [abs_nonneg M])))
      refine ⟨f1, f2, halfPlanePoint_add_ne_zero_of_norm_lt f2 ?_⟩
      have hb : |δ p.1| + 1 ≤ |M| + 1 := by
        linarith [(hM _ hR).trans (le_abs_self M), Real.norm_eq_abs (δ p.1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) ((lt_div_iff₀ hM0).1 hlt)
  have hdisc : ∀ p ∈ rectangleDomain, p.2 ∈ closedBall (0 : ℂ) 1 := fun p hp => hp.2.1
  have hstrip : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => stripCoordinate p.2) rectangleDomain :=
    contDiffOn_stripCoordinate.comp contDiff_snd.contDiffOn fun p hp => by
      obtain ⟨-, hz, hv⟩ := hp
      simp only [rectangleCorners, mem_insert_iff, mem_singleton_iff, not_or] at hv
      exact ⟨mem_closedBall_zero_iff.1 hz, hv.1, hv.2.2.2⟩
  have hneg : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => stripShift (-p.1) p.2) (univ ×ˢ closedBall 0 1) :=
    ContDiffOn.comp (g := fun q : ℝ × ℂ => stripShift q.1 q.2)
      (f := fun p : ℝ × ℂ => (-p.1, p.2)) contDiffOn_stripShift_prod
      (contDiff_fst.neg.contDiffOn.prodMk contDiff_snd.contDiffOn) fun p hp => ⟨mem_univ _, hp.2⟩
  constructor
  · fin_cases k
    · exact hstrip.mono inter_subset_left
    · exact ContDiffOn.comp (g := stripCoordinate) (f := fun p : ℝ × ℂ => I * p.2)
        contDiffOn_stripCoordinate (contDiff_const.mul contDiff_snd).contDiffOn
        fun p hp => (hmem p hp.1 hp.2.1 hp.2.2).2.1 rfl
    · exact ContDiffOn.comp (g := fun q : ℝ × ℂ => vertexCoordinate q.1 q.2)
        (f := fun p : ℝ × ℂ => (δ p.1, I * stripShift (-p.1) p.2)) contDiffOn_vertexCoordinate
        ((ContDiffOn.comp (g := δ) (f := Prod.fst) hδ contDiff_fst.contDiffOn
          fun p hp => hp.2.1).prodMk
          (contDiffOn_const.mul (hneg.mono fun p hp => ⟨mem_univ _, hdisc p hp.1⟩)))
        fun p hp => (hmem p hp.1 hp.2.1 hp.2.2).2.2 rfl
    · exact hstrip.mono inter_subset_left
  · intro p hp hR hd
    obtain ⟨g0, g1, g2⟩ := hmem p hp hR hd
    fin_cases k
    · exact stripCoordinate_mem_Icc_of_norm_le g0.1 g0.2.1 g0.2.2
    · exact stripCoordinate_mem_Icc_of_norm_le (g1 rfl).1 (g1 rfl).2.1 (g1 rfl).2.2
    · exact vertexCoordinate_mem_Icc _ (g2 rfl).1
    · exact stripCoordinate_mem_Icc_of_norm_le g0.1 g0.2.1 g0.2.2

end FloerAnalysis
