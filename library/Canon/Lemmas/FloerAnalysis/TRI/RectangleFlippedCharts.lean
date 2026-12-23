/-
The chart of a rectangle magnified at its first middle vertex.
-/
import Canon.Lemmas.FloerAnalysis.EN.DiscBound
import Canon.Lemmas.FloerAnalysis.TRI.RectangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.RectangleEndModels
import Canon.Lemmas.FloerAnalysis.TRI.RectangleNeckLimit
import Canon.Lemmas.FloerAnalysis.TRI.RectangleTurnModel
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity

/-!
# Rectangles magnified at `-1`

For `1 / cosh (π R) = tanh (π h)` the automorphism `ζ ↦ -i · stripShift (-R) ζ` carries `-i` and
`-1` to the middle vertices `-1` and `heightPoint h` of the rectangle of height `h`; as `h` tends
to zero it magnifies at `-1`.  Read through it a rectangle solves the equation of the strip with
the tori of a triangle up to the time `R`, the modulus of the flipped model, where its structures
are those of the first family of the model (Ozsváth and Szabó, §8.4.3).

## Main definitions

* `FloerAnalysis.flippedPoint`, `FloerAnalysis.flippedShift`: the automorphism.

## Main results

* `FloerAnalysis.IsHolomorphicRectangle.isStripSolution_flipped`,
  `FloerAnalysis.IsHolomorphicRectangle.isStripSolution_flipped_corner`: the equation.
* `FloerAnalysis.flippedFamily_eq_lower`, `FloerAnalysis.flippedFamily_eq_upper`: the structures.
* `FloerAnalysis.energy_comp_flippedShift_le`: the energy.
-/

open Complex Set Filter Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerAnalysis

/-- The magnification at `-1`. -/
def flippedPoint (R : ℝ) (z : ℂ) : ℂ :=
  -I * stripShift (-R) z

/-- It keeps the closed disc. -/
theorem norm_flippedPoint_le (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖flippedPoint R z‖ ≤ 1 := by
  rw [flippedPoint, norm_mul, norm_neg, norm_I, one_mul]
  exact norm_stripShift_le _ hz

/-- It keeps the open disc. -/
theorem norm_flippedPoint_lt (R : ℝ) {z : ℂ} (hz : ‖z‖ < 1) : ‖flippedPoint R z‖ < 1 := by
  rw [flippedPoint, norm_mul, norm_neg, norm_I, one_mul]
  exact norm_stripShift_lt _ hz

/-- The magnification as a map of the disc. -/
def flippedShift (R : ℝ) : C(closedBall (0 : ℂ) 1, closedBall (0 : ℂ) 1) :=
  ⟨fun z => ⟨-I * (diskShift (-R) z : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_mul, norm_neg, norm_I, one_mul]
    exact mem_closedBall_zero_iff.1 (diskShift (-R) z).2)⟩,
    (continuous_const.mul (continuous_subtype_val.comp (diskShift (-R)).continuous)).subtype_mk _⟩

/-- Its values are those of the magnification. -/
theorem coe_flippedShift (R : ℝ) (z : closedBall (0 : ℂ) 1) :
    (flippedShift R z : ℂ) = flippedPoint R z := by
  simp [flippedShift, flippedPoint, coe_diskShift_eq_stripShift]

/-- Maps read through the magnification. -/
theorem diskExtension_comp_flippedShift {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) (R : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    diskExtension (u.comp (flippedShift R)) z = diskExtension u (flippedPoint R z) := by
  rw [StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 hz), ContinuousMap.comp_apply,
    StripDisc.diskExtension_apply (mem_closedBall_zero_iff.2 (norm_flippedPoint_le R hz))]
  exact congrArg u (Subtype.ext (coe_flippedShift R _))

/-- On the strip it is a quarter turn of a translate. -/
theorem flippedPoint_stripMap (R : ℝ) {w : ℂ} (hw : w.re ∈ Icc (0 : ℝ) 1) :
    flippedPoint R (stripMap w) = -I * stripMap (w - R * I) := by
  rw [flippedPoint, show w - R * I = w + ((-R : ℝ) : ℂ) * I by push_cast; ring,
    stripMap_add_mul_I (-R) hw.1 hw.2]
  rfl

/-- A point strictly left on the circle is at the height given by its imaginary part. -/
theorem exists_eq_stripMap_of_re_neg {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re < 0) :
    ∃ s : ℝ, z = stripMap (s * I) ∧ z.im = Real.tanh (π * s) :=
  exists_eq_stripMap_of_re_nonpos hz hre.le (fun e => by simp [e] at hre)
    fun e => by simp [e] at hre

/-- A quarter turn of the left side of the strip. -/
theorem negI_mul_stripMap_left (t : ℝ) :
    (-I * stripMap (t * I)).re = Real.tanh (π * t) ∧
      (-I * stripMap (t * I)).im = 1 / Real.cosh (π * t) := by
  rw [show stripMap (t * I) = stripShift t (-1) from heightPoint_eq_stripShift t,
    stripShift_neg_one]
  simp [-ofReal_tanh, -ofReal_cosh, -ofReal_div, -ofReal_neg, -one_div]

/-- A quarter turn of the right side of the strip. -/
theorem negI_mul_stripMap_right (t : ℝ) :
    (-I * stripMap (1 + t * I)).im < 0 ∧
      (t < 0 → (-I * stripMap (1 + t * I)).re < 0) := by
  have hre : (1 + (t : ℂ) * I).re = 1 := by simp
  refine ⟨?_, fun ht => ?_⟩
  · have := re_stripMap_pos_of_re_eq_one hre
    simp only [mul_im, neg_re, I_re, neg_zero, zero_mul, neg_im, I_im, zero_add]
    linarith
  · have him : (1 + (t : ℂ) * I).im = t := by simp
    rw [show (-I * stripMap (1 + t * I)).re = (stripMap (1 + t * I)).im by simp]
    rw [im_stripMap (by rw [hre]; exact ⟨zero_le_one, le_rfl⟩), him]
    refine div_neg_of_neg_of_pos ?_ (normSq_pos.2 (exp_pi_I_mul_add_I_ne_zero
      (by rw [hre]; exact zero_le_one) hre.le))
    have h1 : 1 < Real.exp (-(π * t)) :=
      Real.one_lt_exp_iff.2 (neg_pos.2 (mul_neg_of_pos_of_neg Real.pi_pos ht))
    nlinarith

/-- The modulus of the flipped model is dual to the height. -/
theorem one_div_cosh_two_dualModulus {h : ℝ} (hh : 0 < h) :
    1 / Real.cosh (π * (2 * dualModulus (h / 2))) = Real.tanh (π * h) := by
  have e : Real.tanh (π * dualModulus (h / 2)) = Real.exp (-(2 * (π * (h / 2)))) := by
    rw [tanh_dualModulus (half_pos hh), ← mul_assoc]
  have h2 := (tanh_two_mul_of_tanh_eq_exp e).2
  rwa [mul_left_comm, show 2 * (π * (h / 2)) = π * h by ring] at h2

/-- It carries `-i` and `-1` to the two middle vertices. -/
theorem flippedPoint_vertices {h R : ℝ} (hR : 0 < R)
    (hdual : 1 / Real.cosh (π * R) = Real.tanh (π * h)) :
    flippedPoint R (-I) = -1 ∧ flippedPoint R (-1) = (heightPoint h : ℂ) := by
  refine ⟨by rw [flippedPoint, stripShift_neg_I, neg_mul_neg, I_mul_I], ?_⟩
  have e : flippedPoint R (-1) = -I * stripMap (((-R : ℝ) : ℂ) * I) := by
    rw [flippedPoint]
    exact congrArg (-I * ·) (heightPoint_eq_stripShift (-R)).symm
  rw [e]
  obtain ⟨hre, him⟩ := negI_mul_stripMap_left (-R)
  have hn : ‖-I * stripMap (((-R : ℝ) : ℂ) * I)‖ = 1 := by
    rw [norm_mul, norm_neg, norm_I, one_mul]
    exact norm_stripMap_of_re_eq_zero (by simp)
  have hneg : (-I * stripMap (((-R : ℝ) : ℂ) * I)).re < 0 := by
    rw [hre, mul_neg, Real.tanh_neg, neg_lt_zero]
    exact tanh_pos_of_pos (mul_pos Real.pi_pos hR)
  obtain ⟨s, es, hs⟩ := exists_eq_stripMap_of_re_neg hn hneg
  rw [him, mul_neg, Real.cosh_neg, hdual] at hs
  obtain rfl : h = s := mul_left_cancel₀ Real.pi_ne_zero (strictMono_tanh.injective hs)
  exact es

namespace IsHolomorphicRectangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {Ta Tb Tc Td T₀ : Set X} {h R : ℝ}
  {J : ℂ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {f : ℂ → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The edges below the time `R`: left of the neck the two upper tori, on the right the lower. -/
theorem flipped_edges (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f)
    (hdual : 1 / Real.cosh (π * R) = Real.tanh (π * h)) (t : ℝ) :
    ((t < 0 → 0 < R → flippedPoint R (stripMap (t * I)) ∉ rectangleCorners h ∧
        f (flippedPoint R (stripMap (t * I))) ∈ Tc) ∧
      (0 < t → t < R → flippedPoint R (stripMap (t * I)) ∉ rectangleCorners h ∧
        f (flippedPoint R (stripMap (t * I))) ∈ Td)) ∧
      (t < R → flippedPoint R (stripMap (1 + t * I)) ∉ rectangleCorners h ∧
        f (flippedPoint R (stripMap (1 + t * I))) ∈ Tb) := by
  have hleft : t < R → ∃ s : ℝ, flippedPoint R (stripMap (t * I)) = stripMap (s * I) ∧
      Real.tanh (π * s) = 1 / Real.cosh (π * (t - R)) := fun ht => by
    rw [flippedPoint_stripMap R (by simp), show (t : ℂ) * I - R * I = ((t - R : ℝ) : ℂ) * I by
      push_cast; ring]
    obtain ⟨hre, him⟩ := negI_mul_stripMap_left (t - R)
    obtain ⟨s, es, hs⟩ := exists_eq_stripMap_of_re_neg (z := -I * stripMap (((t - R : ℝ) : ℂ) * I))
      (by rw [norm_mul, norm_neg, norm_I, one_mul]; exact norm_stripMap_of_re_eq_zero (by simp))
      (by
        rw [hre]
        simpa [Real.tanh_zero] using
          strictMono_tanh (mul_neg_of_pos_of_neg Real.pi_pos (sub_neg.2 ht)))
    exact ⟨s, es, hs ▸ him⟩
  have hmono : ∀ a b : ℝ, |a| < |b| → 1 / Real.cosh (π * b) < 1 / Real.cosh (π * a) :=
    fun a b hab => one_div_lt_one_div_of_lt (Real.cosh_pos _) (Real.cosh_lt_cosh.2 (by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
      exact mul_lt_mul_of_pos_left hab Real.pi_pos))
  have hlt : ∀ a b : ℝ, Real.tanh (π * a) < Real.tanh (π * b) → a < b := fun a b hab =>
    lt_of_mul_lt_mul_left (strictMono_tanh.lt_iff_lt.1 hab) Real.pi_pos.le
  have hcorner : ∀ s : ℝ, s ≠ 0 → s ≠ h → stripMap ((s : ℂ) * I) ∉ rectangleCorners h :=
    fun s h0 h1 => by
      simpa using stripMap_notMem_rectangleCorners (h := h) (p := (0, s)) (by simp)
        fun _ => ⟨h0, h1⟩
  refine ⟨⟨fun ht hR => ?_, fun ht ht' => ?_⟩, fun ht => ?_⟩
  · obtain ⟨s, es, hs⟩ := hleft (ht.trans hR)
    have h1 : s < h := hlt _ _ (by
      rw [hs, ← hdual]
      exact hmono _ _ (by
        rw [abs_of_pos hR, abs_of_neg (by linarith)]
        linarith))
    have h2 : 0 < s := hlt _ _ (by rw [hs, mul_zero, Real.tanh_zero]; positivity)
    rw [es]
    exact ⟨hcorner s h2.ne' h1.ne, hf.edge_middle s h2.le h1.le⟩
  · obtain ⟨s, es, hs⟩ := hleft ht'
    have h1 : h < s := hlt _ _ (by
      rw [hs, ← hdual]
      exact hmono _ _ (by
        rw [abs_of_pos (ht.trans ht'), abs_of_neg (by linarith)]
        linarith))
    rw [es]
    exact ⟨hcorner s (hf.height_nonneg.trans_lt h1).ne' h1.ne', hf.edge_upper s h1.le⟩
  · rw [flippedPoint_stripMap R (by simp), show 1 + (t : ℂ) * I - R * I =
      1 + ((t - R : ℝ) : ℂ) * I by push_cast; ring]
    obtain ⟨him, hre⟩ := negI_mul_stripMap_right (t - R)
    obtain ⟨s, es, hs⟩ := exists_eq_stripMap_of_re_neg
      (z := -I * stripMap (1 + ((t - R : ℝ) : ℂ) * I))
      (by rw [norm_mul, norm_neg, norm_I, one_mul]; exact norm_stripMap_of_re_eq_one (by simp))
      (hre (sub_neg.2 ht))
    have h1 : s < 0 := hlt _ _ (by rw [mul_zero, Real.tanh_zero, ← hs]; exact him)
    rw [es]
    exact ⟨hcorner s h1.ne (h1.trans_le hf.height_nonneg).ne, hf.edge_lower s h1.le⟩

/-- **Magnified, a rectangle solves the equation with the tori of a triangle** on open sets of
times less than `R` on the edges that avoid the middle vertex. -/
theorem isStripSolution_flipped (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f)
    (hdual : 1 / Real.cosh (π * R) = Real.tanh (π * h)) {D : Set (ℝ × ℝ)} (hD : IsOpen D)
    (hleft : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D →
      t < 0 ∧ 0 < R ∧ T₀ = Tc ∨ 0 < t ∧ t < R ∧ T₀ = Td)
    (hright : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → t < R) :
    IsStripSolution T₀ Tb (fun p => J (flippedPoint R (discChart 1 (p.1 + p.2 * I)))) D
      fun p => f (flippedPoint R (discChart 1 (p.1 + p.2 * I))) := by
  have hl : ∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D →
      flippedPoint R (stripMap ((0 : ℝ) + t * I)) ∉ rectangleCorners h ∧
        f (flippedPoint R (stripMap ((0 : ℝ) + t * I))) ∈ T₀ := fun t ht => by
    rw [ofReal_zero, zero_add]
    rcases hleft t ht with ⟨h1, h2, rfl⟩ | ⟨h1, h2, rfl⟩
    · exact (hf.flipped_edges hdual t).1.1 h1 h2
    · exact (hf.flipped_edges hdual t).1.2 h1 h2
  have hr : ∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D →
      flippedPoint R (stripMap ((1 : ℝ) + t * I)) ∉ rectangleCorners h ∧
        f (flippedPoint R (stripMap ((1 : ℝ) + t * I))) ∈ Tb := fun t ht => by
    rw [ofReal_one]
    exact (hf.flipped_edges hdual t).2 (hright t ht)
  refine isStripSolution_comp_chart (κ := fun w => flippedPoint R (discChart 1 w))
    (disjoint_ball_rectangleCorners h) hf.sq hf.smooth hf.holomorphic hD ?_ (fun p hp => ?_)
    (fun p hp => ?_) (fun t ht => ?_) fun t ht => ?_
  · exact ((contDiffOn_const (c := -I)).mul (contDiffOn_stripShift (-R))).comp
      (fun p hp => (contDiffAt_discChart_coord hp.2.1).contDiffWithinAt) fun p hp =>
        mem_closedBall_zero_iff.2 (norm_discChart_le norm_one (re_coord_mem hp.2))
  · refine ⟨mem_closedBall_zero_iff.2
      (norm_flippedPoint_le R (norm_discChart_le norm_one (re_coord_mem hp.2))), ?_⟩
    obtain ⟨x, t⟩ := p
    obtain ⟨hpD, ⟨hx0, hx1⟩, -⟩ := hp
    rcases hx0.lt_or_eq with h0 | h0
    · rcases hx1.lt_or_eq with h1 | h1
      · exact disjoint_left.1 (disjoint_ball_rectangleCorners h) (mem_ball_zero_iff.2
          (norm_flippedPoint_lt R (norm_discChart_lt norm_one (by rw [re_coord]; exact ⟨h0, h1⟩))))
      · simp only at h1
        subst h1
        simpa [discChart] using (hr t hpD).1
    · simp only at h0
      subst h0
      simpa [discChart] using (hl t hpD).1
  · have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hp.2.1
    have hin := norm_discChart_lt norm_one hre
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart norm_one (Ioo_subset_Icc_self hre)
    obtain ⟨c', -, hc'⟩ := exists_hasDerivAt_stripShift (-R) hin.le
    exact ⟨mem_ball_zero_iff.2 (norm_flippedPoint_lt R hin),
      ((hc'.comp _ hc).const_mul (-I)).differentiableAt⟩
  · simpa [discChart] using (hl t ht).2
  · simpa [discChart] using (hr t ht).2

/-- At the vertex `-1` a magnified rectangle solves the equation of an end. -/
theorem isStripSolution_flipped_corner (hf : IsHolomorphicRectangle Ta Tb Tc Td h J f)
    (hdual : 1 / Real.cosh (π * R) = Real.tanh (π * h)) (hR : 1 ≤ R) {T : ℝ} (hT : 1 ≤ T) :
    IsStripSolution Td Tc (fun p => J (flippedPoint R (discChart (-I) (p.1 + p.2 * I))))
      {p | T < -1 * p.2} fun p => f (flippedPoint R (discChart (-I) (p.1 + p.2 * I))) := by
  have hopen : IsOpen {p : ℝ × ℝ | T < -1 * p.2} :=
    isOpen_lt continuous_const (continuous_const.mul continuous_snd)
  have hIn : ‖(-I : ℂ)‖ = 1 := by simp
  have key : ∀ x t : ℝ, (x = 0 ∨ x = 1) → T < -1 * t →
      ∃ s : ℝ, |s| < 1 ∧ discChart (-I) (x + t * I) = stripMap (s * I) ∧
        (x = 0 → 0 < s) ∧ (x = 1 → s < 0) := fun x t hx ht => by
    have hw : ((x : ℂ) + t * I).re ∈ Icc (0 : ℝ) 1 := by rcases hx with rfl | rfl <;> simp
    have hlt := abs_im_stripInv_negI_mul_stripMap_lt hw (by simp; linarith)
    have hn : ‖-I * stripMap ((x : ℂ) + t * I)‖ = 1 := by
      rw [norm_mul, hIn, one_mul]
      rcases hx with rfl | rfl
      · exact norm_stripMap_of_re_eq_zero (by simp)
      · exact norm_stripMap_of_re_eq_one (by simp)
    have hre : (-I * stripMap ((x : ℂ) + t * I)).re < 0 := by
      rcases hx with rfl | rfl
      · rw [ofReal_zero, zero_add, (negI_mul_stripMap_left t).1]
        simpa [Real.tanh_zero] using
          strictMono_tanh (mul_neg_of_pos_of_neg Real.pi_pos (by linarith : t < 0))
      · rw [ofReal_one]
        exact (negI_mul_stripMap_right t).2 (by linarith)
    obtain ⟨s, es, hs⟩ := exists_eq_stripMap_of_re_neg hn hre
    rw [es, stripInv_stripMap (by simp)] at hlt
    refine ⟨s, by simpa using hlt, es, fun hx0 => ?_, fun hx1 => ?_⟩
    · subst hx0
      rw [ofReal_zero, zero_add, (negI_mul_stripMap_left t).2] at hs
      refine lt_of_mul_lt_mul_left (strictMono_tanh.lt_iff_lt.1 ?_) Real.pi_pos.le
      rw [← hs, mul_zero, Real.tanh_zero]
      positivity
    · subst hx1
      rw [ofReal_one] at hs
      refine lt_of_mul_lt_mul_left (strictMono_tanh.lt_iff_lt.1 ?_) Real.pi_pos.le
      rw [← hs, mul_zero, Real.tanh_zero]
      exact (negI_mul_stripMap_right t).1
  have hl : ∀ t : ℝ, T < -1 * t →
      flippedPoint R (discChart (-I) ((0 : ℝ) + t * I)) ∉ rectangleCorners h ∧
        f (flippedPoint R (discChart (-I) ((0 : ℝ) + t * I))) ∈ Td := fun t ht => by
    obtain ⟨s, hs, es, h0, -⟩ := key 0 t (Or.inl rfl) ht
    rw [es]
    exact (hf.flipped_edges hdual s).1.2 (h0 rfl) ((abs_lt.1 hs).2.trans_le hR)
  have hr : ∀ t : ℝ, T < -1 * t →
      flippedPoint R (discChart (-I) ((1 : ℝ) + t * I)) ∉ rectangleCorners h ∧
        f (flippedPoint R (discChart (-I) ((1 : ℝ) + t * I))) ∈ Tc := fun t ht => by
    obtain ⟨s, -, es, -, h1⟩ := key 1 t (Or.inr rfl) ht
    rw [es]
    exact (hf.flipped_edges hdual s).1.1 (h1 rfl) (one_pos.trans_le hR)
  refine isStripSolution_comp_chart (κ := fun w => flippedPoint R (discChart (-I) w))
    (disjoint_ball_rectangleCorners h) hf.sq hf.smooth hf.holomorphic hopen ?_ (fun p hp => ?_)
    (fun p hp => ?_) (fun t ht => (hl t ht).2) fun t ht => (hr t ht).2
  · exact ((contDiffOn_const (c := -I)).mul (contDiffOn_stripShift (-R))).comp
      (fun p hp => (contDiffAt_discChart_coord hp.2.1).contDiffWithinAt) fun p hp =>
        mem_closedBall_zero_iff.2 (norm_discChart_le hIn (re_coord_mem hp.2))
  · refine ⟨mem_closedBall_zero_iff.2
      (norm_flippedPoint_le R (norm_discChart_le hIn (re_coord_mem hp.2))), ?_⟩
    obtain ⟨x, t⟩ := p
    obtain ⟨hpD, ⟨hx0, hx1⟩, -⟩ := hp
    rcases hx0.lt_or_eq with h0 | h0
    · rcases hx1.lt_or_eq with h1 | h1
      · exact disjoint_left.1 (disjoint_ball_rectangleCorners h) (mem_ball_zero_iff.2
          (norm_flippedPoint_lt R (norm_discChart_lt hIn (by rw [re_coord]; exact ⟨h0, h1⟩))))
      · simp only at h1
        subst h1
        exact (hr t hpD).1
    · simp only at h0
      subst h0
      exact (hl t hpD).1
  · have hre : ((p.1 : ℂ) + p.2 * I).re ∈ Ioo (0 : ℝ) 1 := by rw [re_coord]; exact hp.2.1
    have hin := norm_discChart_lt hIn hre
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_discChart hIn (Ioo_subset_Icc_self hre)
    obtain ⟨c', -, hc'⟩ := exists_hasDerivAt_stripShift (-R) hin.le
    exact ⟨mem_ball_zero_iff.2 (norm_flippedPoint_lt R hin),
      ((hc'.comp _ hc).const_mul (-I)).differentiableAt⟩

end IsHolomorphicRectangle

/-! ### The structures -/

section Model

variable {α : Type*} {T h : ℝ} {F₃ F₄ : ℂ → α} {P : ℝ → α}

/-- Below the time `R - T`, `R` twice the dual modulus, the flipped model is magnified the
first family. -/
theorem flippedFamily_eq_lower (hdual : T < dualModulus (h / 2))
    (hp : IsPlumbable T puncturedTriangle ((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) F₃
      (fun ζ => F₄ (-I * ζ)) P)
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) (hq : (h, flippedPoint (2 * dualModulus (h / 2)) ζ) ∈ rectangleDomain)
    (hin : ζ ∈ incomingEnd (T - 2 * dualModulus (h / 2))) :
    flippedFamily h F₃ F₄ (flippedPoint (2 * dualModulus (h / 2)) ζ) = F₃ ζ := by
  set R' := dualModulus (h / 2) with hR'
  have hw : I * flippedPoint (2 * R') ζ = stripShift (-(2 * R')) ζ := by
    rw [flippedPoint]
    linear_combination (-stripShift (-(2 * R')) ζ) * I_mul_I
  have e : stripShift R' (I * flippedPoint (2 * R') ζ) = stripShift (-R') ζ := by
    rw [hw, stripShift_add _ _ hζ]
    ring_nf
  have hb : Real.exp (π * (T - R')) * ‖1 - I * stripShift (-R') ζ‖ <
      ‖1 + I * stripShift (-R') ζ‖ := by
    refine (incoming_stripShift_iff (-R') (T - R') hζ).2 ?_
    rwa [show T - R' + -R' = T - 2 * R' by ring]
  have hdom := flipped_mem_plumbDomain T hq
  rw [flippedFamily, ← hR', e]
  dsimp only at hdom
  rw [← hR', e] at hdom
  rw [plumb_eq_left hdual hp hdom hb, stripShift_add _ _ hζ, add_neg_cancel, stripShift_zero]

/-- Beyond the time `T - R` of the turned point, `R` twice the dual modulus, the flipped model
is the second family. -/
theorem flippedFamily_eq_upper (hdual : T < dualModulus (h / 2))
    (hp : IsPlumbable T puncturedTriangle ((fun ζ => -I * ζ) ⁻¹' puncturedTriangle) F₃
      (fun ζ => F₄ (-I * ζ)) P)
    {z : ℂ} (hq : (h, z) ∈ rectangleDomain)
    (hout : I * z ∈ outgoingEnd (T - 2 * dualModulus (h / 2))) :
    flippedFamily h F₃ F₄ z = F₄ z := by
  set R' := dualModulus (h / 2) with hR'
  have hn : ‖I * z‖ ≤ 1 := by
    rw [norm_mul, norm_I, one_mul]
    exact mem_closedBall_zero_iff.1 hq.2.1
  have ha : Real.exp (π * (T - R')) * ‖1 + I * stripShift R' (I * z)‖ <
      ‖1 - I * stripShift R' (I * z)‖ := by
    refine (outgoing_stripShift_iff R' (T - R') hn).2 ?_
    rwa [show T - R' - R' = T - 2 * R' by ring]
  have hdom := flipped_mem_plumbDomain T hq
  dsimp only at hdom
  rw [← hR'] at hdom
  rw [flippedFamily, ← hR', plumb_eq_right hdual hp hdom ha]
  refine congrArg F₄ ?_
  rw [stripShift_neg_stripShift _ hn]
  linear_combination (-z) * I_mul_I

end Model

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E fun x : X => TangentSpace 𝓘(ℝ, E) x)

omit [FiniteDimensional ℝ E] in
/-- Magnified maps are smooth inside and have no more energy. -/
theorem energy_comp_flippedShift_le (u : C(closedBall (0 : ℂ) 1, X)) (R : ℝ)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (ball 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension (u.comp (flippedShift R))) (ball 0 1) ∧
      energy G (ball 0 1) (diskExtension (u.comp (flippedShift R))) ≤
        energy G (ball 0 1) (diskExtension u) := by
  have heq : EqOn (diskExtension (u.comp (flippedShift R)))
      (diskExtension u ∘ flippedPoint R) (ball 0 1) := fun z hz =>
    diskExtension_comp_flippedShift u R (mem_ball_zero_iff.1 hz).le
  have hmaps : MapsTo (flippedPoint R) (ball 0 1) (ball 0 1) := fun z hz =>
    mem_ball_zero_iff.2 (norm_flippedPoint_lt R (mem_ball_zero_iff.1 hz))
  have hsm : ContDiffOn ℝ ∞ (flippedPoint R) (ball 0 1) :=
    (contDiffOn_const.mul (contDiffOn_stripShift (-R))).mono ball_subset_closedBall
  refine ⟨(hu.comp hsm.contMDiffOn hmaps).congr heq, ?_⟩
  have hd : ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
      (flippedPoint R z) := fun z hz =>
    (hu.contMDiffAt (isOpen_ball.mem_nhds (hmaps hz))).mdifferentiableAt (by simp)
  have hder : ∀ z ∈ ball (0 : ℂ) 1, ∃ c, HasDerivAt (flippedPoint R) c z := fun z hz => by
    obtain ⟨c, -, hc⟩ := exists_hasDerivAt_stripShift (-R) (mem_ball_zero_iff.1 hz).le
    exact ⟨_, hc.const_mul (-I)⟩
  have hinj : InjOn (flippedPoint R) (ball 0 1) := fun a ha b hb e => by
    rw [← stripShift_neg_stripShift (-R) (mem_ball_zero_iff.1 ha).le,
      mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) e,
      stripShift_neg_stripShift (-R) (mem_ball_zero_iff.1 hb).le]
  rw [energy_congr_of_eqOn G isOpen_ball heq, EN.energy_comp_of_hasDerivAt measurableSet_ball
    (φ' := fun z => deriv (flippedPoint R) z)
    (fun z hz => (hder z hz).choose_spec.differentiableAt.hasDerivAt) hinj hd]
  exact energy_mono hmaps.image_subset _

end Energy

end FloerAnalysis
