/-
A placed link bent by a finger at one further point.
-/
import Canon.Lemmas.FloerAnalysis.BP.FreeStabilisation
import Canon.Lemmas.FloerAnalysis.BP.Proofs.ArcPlacedStraight
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FingerShadows
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.FreeFinger
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.Successor

/-!
# A placed link with a finger

A placed link runs down a box at one further point and a second link is bent there.  Only the two
arcs at that point enter the box, so the other arcs, marks and crossings stay.  The long arcs of
the finger are the carried old arcs at the point, and the short ones run between the three new
crossings.

This is bookkeeping of the proof that free stabilisations keep diagrams placed.

## Main definitions and results

* `FloerAnalysis.Link.LinkPointed.IsFingered`: the data of a finger.
* `FloerAnalysis.Link.LinkPointed.IsFingered.lower_arc_mem`, `.upper_arc_mem`: the arcs in the box.
* `FloerAnalysis.Link.LinkPointed.IsFingered.hasShadow_longLower`, `.hasShadow_longUpper`: the
  long arcs.
* `FloerAnalysis.Link.LinkPointed.IsFingered.hasShadow_shortLower`, `.hasShadow_shortUpper`: the
  short arcs.
-/

open Set Filter Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open Canon MOV Finger

variable {M : Canon.ClosedOrientedManifold 3} {r k : ℕ} {P : LinkPointed k}
  {L : Knot.Link (𝓡 3) M.carrier r} {comp : Fin k → Fin r} {U : Set M.carrier}
  {e : P.D.Surface → M.carrier} {i : Fin k} {L' : Knot.Link (𝓡 3) M.carrier r}
  {ψ : ℂ → P.D.Surface} {R : ℝ} {h : ℂ → ℂ} {q : ℂ × ℝ → M.carrier} {g : ℝ → ℝ} {θ₀ a b : ℝ}

/-- A component shifted by periods. -/
theorem link_add_periods (L : Knot.Link (𝓡 3) M.carrier r) (j : Fin r) (x : ℝ) (n : ℤ) :
    L j (x + n * (2 * Real.pi)) = L j x := by
  simpa using ((L.periodic j).sub_int_mul_eq (x := x + n * (2 * Real.pi)) n).symm

/-- The side of a placed diagram is open. -/
theorem IsPlacedFor.isOpen (hP : P.IsPlacedFor L comp U e) : IsOpen U := by
  obtain ⟨N, rfl⟩ := BP.exists_node_lowSide_eq hP.isSide
  exact N.middle.isOpen_lowSide

/-- An arc with distinct ends at marks and interior off the frontier is shorter than a period. -/
theorem IsPlacedFor.lt_add_period (hP : P.IsPlacedFor L comp U e) {j : Fin r} {θ θ' : ℝ}
    {x y : P.D.Surface} (hx : L j θ = e x) (hy : L j θ' = e y) (hne : x ≠ y)
    (hin : ∀ s ∈ Ioo θ θ', L j s ∉ range e) : θ' < θ + 2 * Real.pi := by
  by_contra! hle
  rcases hle.eq_or_lt with he | hlt
  · exact hne (hP.isEmbedding.injective (by rw [← hx, ← hy, ← he, L.periodic j]))
  · exact hin _ ⟨by linarith [Real.two_pi_pos], hlt⟩ (by rw [L.periodic j, hx]; exact mem_range_self x)

/-- The link `L'` is the finger at the further point of the pair `i` of the placed link `L`, in
the disc `ψ`: the component runs down the box at the height `g` between the parameters `a`, `b`
and crosses at `θ₀`, and `L'` is bent there. -/
structure IsFingered (P : LinkPointed k) (L L' : Knot.Link (𝓡 3) M.carrier r) (comp : Fin k → Fin r)
    (U : Set M.carrier) (e : P.D.Surface → M.carrier) (i : Fin k) (ψ : ℂ → P.D.Surface) (R : ℝ)
    (h : ℂ → ℂ) (q : ℂ × ℝ → M.carrier) (g : ℝ → ℝ) (θ₀ a b : ℝ) : Prop where
  placed : P.IsPlacedFor L comp U e
  lower_box : IsBox e (closure U) L.carrier L'.carrier ψ R h q
  upper_box : IsBox e Uᶜ L.carrier L'.carrier (fun w => ψ (-w)) R (fun w => -h (-w))
    (fun p => q (-p))
  centre : ψ 0 = P.z i
  free : Disjoint (ψ '' closedBall 0 R) (BP.obstacles P.D (range P.z) (P.z i))
  mem_Ioo : θ₀ ∈ Ioo a b
  short : b < a + 2 * Real.pi
  anti : StrictAntiOn g (Icc a b)
  cont : ContinuousOn g (Icc a b)
  zero : g θ₀ = 0
  left : 61 < g a
  right : g b < -61
  axis : ∀ θ ∈ Icc a b, L (comp i) θ = q (0, g θ)
  bent : ∀ θ ∈ Icc a b, L' (comp i) θ = q (curve (g θ))
  outside : ∀ j θ, L j θ ∉ q '' closedBall 0 50 → L' j θ = L j θ
  side : ∀ p : ℂ × ℝ, (q p ∈ U ↔ p.2 < 0) ∧ (q p ∈ closure U ↔ p.2 ≤ 0)
  snd_eq : ∀ p p' : ℂ × ℝ, q p = q p' → p.2 = p'.2

namespace IsFingered

variable (hf : P.IsFingered L L' comp U e i ψ R h q g θ₀ a b)

include hf

/-- The height takes every value in between. -/
theorem exists_param {v : ℝ} {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y)
    (hv : v ∈ Icc (g y) (g x)) : ∃ θ ∈ Icc x y, g θ = v :=
  intermediate_value_Icc' hxy (hf.cont.mono (Icc_subset_Icc hx.1 hy.2)) hv

/-- The parameters inside the interval of a height in `(-61, 61)`. -/
theorem exists_mem_Ioo {v : ℝ} (hv : v ∈ Ioo (-61 : ℝ) 61) : ∃ θ ∈ Ioo a b, g θ = v := by
  have hab : a ≤ b := (hf.mem_Ioo.1.trans hf.mem_Ioo.2).le
  obtain ⟨θ, hθ, he⟩ := hf.exists_param (v := v) (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
    ⟨by linarith [hf.right, hv.1], by linarith [hf.left, hv.2]⟩
  refine ⟨θ, ⟨hθ.1.lt_of_ne fun h' => ?_, hθ.2.lt_of_ne fun h' => ?_⟩, he⟩
  · rw [← h'] at he; linarith [hf.left, hv.2]
  · rw [h'] at he; linarith [hf.right, hv.1]

/-- The height orders the parameters. -/
theorem lt_iff {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : g x < g y ↔ y < x :=
  hf.anti.lt_iff_gt hx hy

/-- The crossing is at the further point. -/
theorem crossing : L (comp i) θ₀ = e (P.z i) := by
  rw [hf.axis θ₀ (Ioo_subset_Icc_self hf.mem_Ioo), hf.zero, hf.lower_box.box_zero 0 (by simp),
    hf.lower_box.squeeze_eq 0 (by simp), hf.centre]

/-- A mark in the box is the further point of the pair. -/
theorem eq_of_mem_disc {x : P.D.Surface} (hx : x ∈ range P.w ∪ range P.z)
    (hm : x ∈ ψ '' closedBall 0 R) : x = P.z i := by
  by_contra hne
  refine disjoint_left.1 hf.free hm ?_
  rcases hx with hx | hx
  · exact .inl (.inr (P.range_w ▸ hx))
  · exact .inr ⟨hx, hne⟩

/-- A mark other than the further point of the pair is outside the box. -/
theorem mark_notMem_box {x : P.D.Surface} (hx : x ∈ range P.w ∪ range P.z) (hne : x ≠ P.z i) :
    e x ∉ q '' ball (0 : ℂ × ℝ) 61 :=
  hf.lower_box.notMem_box fun hm => hne (hf.eq_of_mem_disc hx (image_mono ball_subset_closedBall hm))

/-- A point of the link in the box is on the bent piece of the component. -/
theorem exists_of_mem_box {j : Fin r} {x : ℝ} (hx : L j x ∈ q '' closedBall 0 50) :
    j = comp i ∧ ∃ (n : ℤ) (y : ℝ), y ∈ Ioo a b ∧ x = y + n * (2 * Real.pi) := by
  obtain ⟨p, hp, hpx⟩ := hx
  have hp' : p ∈ ball (0 : ℂ × ℝ) 61 := closedBall_subset_ball (by norm_num) hp
  have h1 : p.1 = 0 :=
    (hf.lower_box.box_fst p hp').1 (hpx ▸ mem_iUnion.2 ⟨j, x, rfl⟩)
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hp
  obtain ⟨y, hy, hgy⟩ := hf.exists_mem_Ioo (v := p.2) ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have he : L j x = L (comp i) y := by
    rw [hf.axis y (Ioo_subset_Icc_self hy), hgy, ← hpx, ← h1]
  obtain ⟨hj, n, hn⟩ := L.injective he
  exact ⟨hj, n, y, hy, by linarith⟩

/-- The side of a point of the straight piece. -/
theorem axis_mem_iff {y : ℝ} (hy : y ∈ Icc a b) (n : ℤ) :
    (L (comp i) (y + n * (2 * Real.pi)) ∈ U ↔ θ₀ < y) ∧
      (L (comp i) (y + n * (2 * Real.pi)) ∈ closure U ↔ θ₀ ≤ y) := by
  have h0 := Ioo_subset_Icc_self hf.mem_Ioo
  rw [link_add_periods, hf.axis y hy, (hf.side _).1, (hf.side _).2]
  show (g y < 0 ↔ _) ∧ (g y ≤ 0 ↔ _)
  rw [← hf.zero]
  exact ⟨hf.lt_iff hy h0, hf.anti.le_iff_ge hy h0⟩

/-- **Only one lower arc enters the box.** -/
theorem lower_arc_mem {j : Fin k} {θ θ' x : ℝ} (hz : L (comp j) θ = e (P.z j))
    (hw : L (comp j) θ' = e (P.w j)) (hin : ∀ s ∈ Ioo θ θ', L (comp j) s ∈ U)
    (hx : x ∈ Icc θ θ') (hm : L (comp j) x ∈ q '' closedBall 0 50) :
    j = i ∧ ∃ (n : ℤ) (y : ℝ), θ = θ₀ + n * (2 * Real.pi) ∧ y ∈ Icc θ₀ b ∧
      x = y + n * (2 * Real.pi) := by
  obtain ⟨hj, n, y, hy, rfl⟩ := hf.exists_of_mem_box hm
  have hU : ∀ {v : P.D.Surface}, e v ∉ U := fun {v} hv =>
    (hf.placed.range_eq.le (mem_range_self v)).2 (interior_maximal Subset.rfl
      hf.placed.isOpen hv)
  have hy' := Ioo_subset_Icc_self hy
  have h0 := Ioo_subset_Icc_self hf.mem_Ioo
  rcases hx.1.eq_or_lt with he | hlt
  · have hz' : P.z j = P.z i := hf.eq_of_mem_disc (.inr (mem_range_self j))
      (by
        by_contra hmem
        exact hf.lower_box.notMem_box (fun h' => hmem (image_mono ball_subset_closedBall h'))
          (image_mono (closedBall_subset_ball (by norm_num)) (hz ▸ he ▸ hm)))
    refine ⟨hf.placed.z_injective hz', n, y, ?_, ⟨?_, hy.2.le⟩, rfl⟩
    · have h1 : L (comp i) y = L (comp i) θ₀ := by
        rw [hf.crossing, ← hz', ← hz, he, ← hj, link_add_periods]
      obtain ⟨-, m, hm'⟩ := L.injective h1
      have h3 : (m : ℝ) = 0 := by
        have h4 : |y - θ₀| < 2 * Real.pi := abs_lt.2
          ⟨by linarith [hy.1, hf.mem_Ioo.2, hf.short], by linarith [hy.2, hf.mem_Ioo.1, hf.short]⟩
        rcases eq_or_ne m 0 with rfl | hm0
        · simp
        · have h5 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
          rw [hm', abs_mul, abs_of_pos Real.two_pi_pos] at h4
          nlinarith [Real.two_pi_pos]
      rw [h3, zero_mul] at hm'
      linarith
    · refine ((hf.axis_mem_iff hy' n).2).1 ?_
      rw [← hj, ← he, hz]
      exact frontier_subset_closure (hf.placed.range_eq.le (mem_range_self _))
  rcases hx.2.eq_or_lt with he | hlt'
  · exact absurd (he ▸ hm) fun h' => hf.mark_notMem_box (.inl (mem_range_self j))
      (hf.placed.w_ne_z j i) (image_mono (closedBall_subset_ball (by norm_num)) (hw ▸ h'))
  have hθy : θ₀ < y := ((hf.axis_mem_iff hy' n).1).1 (hj ▸ hin _ ⟨hlt, hlt'⟩)
  have hθ : θ = θ₀ + n * (2 * Real.pi) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hin (θ₀ + n * (2 * Real.pi)) ⟨h1, by linarith⟩
      rw [hj, link_add_periods, hf.crossing] at this
      exact hU this
    · have h2 : θ - n * (2 * Real.pi) ∈ Icc a b := ⟨by linarith [hf.mem_Ioo.1],
        by linarith [hy.2]⟩
      have h3 := ((hf.axis_mem_iff h2 n).1).2 (by linarith)
      rw [sub_add_cancel, ← hj, hz] at h3
      exact hU h3
  refine ⟨?_, n, y, hθ, ⟨hθy.le, hy.2.le⟩, rfl⟩
  have h1 : e (P.z j) = e (P.z i) := by
    rw [← hz, hθ, hj, link_add_periods, hf.crossing]
  exact hf.placed.z_injective (hf.placed.isEmbedding.injective h1)

/-- **Only one upper arc enters the box.** -/
theorem upper_arc_mem {j : Fin k} {θ θ' x : ℝ} {v : P.D.Surface} (hv : v ∈ range P.z)
    (hw : L (comp j) θ = e (P.w j)) (hz : L (comp j) θ' = e v)
    (hout : ∀ s ∈ Ioo θ θ', L (comp j) s ∉ closure U)
    (hx : x ∈ Icc θ θ') (hm : L (comp j) x ∈ q '' closedBall 0 50) :
    v = P.z i ∧ comp j = comp i ∧ ∃ (n : ℤ) (y : ℝ), θ' = θ₀ + n * (2 * Real.pi) ∧ y ∈ Icc a θ₀ ∧
      x = y + n * (2 * Real.pi) := by
  obtain ⟨hj, n, y, hy, rfl⟩ := hf.exists_of_mem_box hm
  have hcl : ∀ {v : P.D.Surface}, e v ∈ closure U := fun {v} =>
    frontier_subset_closure (hf.placed.range_eq.le (mem_range_self v))
  have hy' := Ioo_subset_Icc_self hy
  rcases hx.1.eq_or_lt with he | hlt
  · exact absurd (he ▸ hm) fun h' => hf.mark_notMem_box (.inl (mem_range_self j))
      (hf.placed.w_ne_z j i) (image_mono (closedBall_subset_ball (by norm_num)) (hw ▸ h'))
  rcases hx.2.eq_or_lt with he | hlt'
  · have hv' : v = P.z i := hf.eq_of_mem_disc (.inr hv) (by
        by_contra hmem
        exact hf.lower_box.notMem_box (fun h' => hmem (image_mono ball_subset_closedBall h'))
          (image_mono (closedBall_subset_ball (by norm_num)) (hz ▸ he ▸ hm)))
    have h1 : L (comp i) y = L (comp i) θ₀ := by
      rw [hf.crossing, ← hv', ← hz, ← he, ← hj, link_add_periods]
    obtain ⟨-, m, hm'⟩ := L.injective h1
    have h3 : (m : ℝ) = 0 := by
      have h4 : |y - θ₀| < 2 * Real.pi := abs_lt.2
        ⟨by linarith [hy.1, hf.mem_Ioo.2, hf.short], by linarith [hy.2, hf.mem_Ioo.1, hf.short]⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have h5 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        rw [hm', abs_mul, abs_of_pos Real.two_pi_pos] at h4
        nlinarith [Real.two_pi_pos]
    rw [h3, zero_mul] at hm'
    exact ⟨hv', hj, n, y, by linarith, ⟨hy.1.le, by linarith⟩, rfl⟩
  have hyθ : y < θ₀ := not_le.1 fun h' =>
    hout _ ⟨hlt, hlt'⟩ (hj ▸ ((hf.axis_mem_iff hy' n).2).2 h')
  have hθ : θ' = θ₀ + n * (2 * Real.pi) := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have h2 : θ' - n * (2 * Real.pi) ∈ Icc a b := ⟨by linarith [hy.1],
        by linarith [hf.mem_Ioo.2]⟩
      have h3 := ((hf.axis_mem_iff h2 n).2).not.2 (by linarith)
      rw [sub_add_cancel, ← hj, hz] at h3
      exact h3 hcl
    · refine hout (θ₀ + n * (2 * Real.pi)) ⟨by linarith, h1⟩ ?_
      rw [hj, link_add_periods, hf.crossing]
      exact hcl
  refine ⟨?_, hj, n, y, hθ, ⟨hy.1.le, hyθ.le⟩, rfl⟩
  refine hf.placed.isEmbedding.injective ?_
  rw [← hz, hθ, hj, link_add_periods, hf.crossing]

/-- The carrying map takes the lower half of the axis to the long lower arc. -/
theorem dented_axis {v : ℝ} (hv : v ≤ 0) :
    IsBox.dented q 1 (q (0, v)) = q (curve (param v)) := by
  by_cases hm : ((0 : ℂ), v) ∈ ball (0 : ℂ × ℝ) 61
  · rw [hf.lower_box.dented_apply 1 hm]
    exact congrArg q (carry_axis hv)
  · have h1 : 61 ≤ |v| := by simpa [Prod.norm_def] using hm
    rw [abs_of_nonpos hv] at h1
    have hpar : param v = v := by
      have h2 := param_height (t := v) (by linarith)
      rwa [height_of_le_abs (by rw [abs_of_nonpos hv]; linarith)] at h2
    rw [hpar, curve, offset_of_le_abs (by rw [abs_of_nonpos hv]; linarith),
      height_of_le_abs (by rw [abs_of_nonpos hv]; linarith), Complex.ofReal_zero,
      hf.lower_box.dented_of_notMem 1]
    rintro ⟨p, hp, hpv⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      hf.snd_eq p (0, v) hpv, abs_of_nonpos hv] at hp
    linarith [hp.2]

/-- The carrying map of the upper box takes the upper half of the axis to the long upper arc. -/
theorem dented_axis_neg {v : ℝ} (hv : 0 ≤ v) :
    IsBox.dented (fun p => q (-p)) 1 (q (0, v)) = q (curve (-param (-v))) := by
  have e1 : q (0, v) = (fun p => q (-p)) ((0 : ℂ), -v) := by simp
  rw [e1]
  by_cases hm : ((0 : ℂ), -v) ∈ ball (0 : ℂ × ℝ) 61
  · rw [hf.upper_box.dented_apply 1 hm, curve_neg]
    exact congrArg (fun p => q (-p)) (carry_axis (neg_nonpos.2 hv))
  · have h1 : 61 ≤ |v| := by simpa [Prod.norm_def] using hm
    rw [abs_of_nonneg hv] at h1
    have hpar : param (-v) = -v := by
      have h2 := param_height (t := -v) (by linarith)
      rwa [height_of_le_abs (by rw [abs_neg, abs_of_nonneg hv]; linarith)] at h2
    rw [hpar, neg_neg, curve, offset_of_le_abs (by rw [abs_of_nonneg hv]; linarith),
      height_of_le_abs (by rw [abs_of_nonneg hv]; linarith), Complex.ofReal_zero,
      hf.upper_box.dented_of_notMem 1]
    · simp
    rintro ⟨p, hp, hpv⟩
    have h2 := hf.snd_eq (-p) (-((0 : ℂ), -v)) hpv
    simp only [Prod.snd_neg, neg_inj] at h2
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      h2, abs_neg, abs_of_nonneg hv] at hp
    linarith [hp.2]

/-- The values of the three new crossings. -/
theorem crossing_values : q (curve (-1)) = e (ψ 1) ∧ q (curve 0) = e (ψ 0) ∧
    q (curve 1) = e (ψ (-1)) := by
  have h0 : height 0 = 0 := height_eq_zero_iff.2 (.inr (.inl rfl))
  refine ⟨?_, ?_, ?_⟩
  · rw [curve, height_neg, height_one, neg_zero, offset_of_abs_le (by norm_num), neg_neg,
      Complex.ofReal_one, hf.lower_box.box_zero _ (by simp), hf.lower_box.squeeze_eq _ (by simp)]
  · rw [curve, h0, offset_of_abs_le (by norm_num), neg_zero, Complex.ofReal_zero,
      hf.lower_box.box_zero _ (by simp), hf.lower_box.squeeze_eq _ (by simp)]
  · rw [curve, height_one, offset_of_abs_le (by norm_num), Complex.ofReal_neg, Complex.ofReal_one,
      hf.lower_box.box_zero _ (by simp), hf.lower_box.squeeze_eq _ (by simp)]

/-- An arc outside the box keeps its parameters, so its shadow is carried. -/
theorem hasShadow_kept {A : Set M.carrier} {ψ' : ℂ → P.D.Surface} {h' : ℂ → ℂ}
    {q' : ℂ × ℝ → M.carrier} (hb : IsBox e A L.carrier L'.carrier ψ' R h' q')
    (himg : q' '' closedBall 0 50 = q '' closedBall 0 50)
    (hball : ψ' '' ball 0 R = ψ '' ball 0 R) {avoid : Set P.D.Surface}
    (hdis : Disjoint (ψ' '' closedBall 0 R) avoid) {j : Fin r} {θ θ' : ℝ} {x y : P.D.Surface}
    (hlt : θ < θ') (hper : θ' < θ + 2 * Real.pi) (hx : L j θ = e x) (hy : L j θ' = e y)
    (hxm : x ∈ range P.w ∪ range P.z) (hym : y ∈ range P.w ∪ range P.z) (hxi : x ≠ P.z i)
    (hyi : y ≠ P.z i)
    (hS : BP.HasShadow (L.toCircle j) (A ∩ offOthers L j) e avoid θ θ')
    (hno : ∀ t ∈ Icc θ θ', L j t ∉ q '' closedBall 0 50) :
    BP.HasShadow (L'.toCircle j) (A ∩ offOthers L' j) e
      (avoid ∪ ψ' '' sphere (-(1 / 2) : ℂ) 1) θ θ' := by
  have hfix : ∀ t ∈ Icc θ θ', IsBox.dented q' 1 (L j t) = L' j t := fun t ht => by
    rw [hb.dented_of_notMem 1 (himg ▸ hno t ht), hf.outside j t (hno t ht)]
  have hnb : ∀ {v : P.D.Surface}, v ∈ range P.w ∪ range P.z → v ≠ P.z i → v ∉ ψ' '' ball 0 R :=
    fun hv hvi hm => hvi (hf.eq_of_mem_disc hv (image_mono ball_subset_closedBall (hball ▸ hm)))
  refine hasShadow_finger hb hdis hlt hper hlt hper hS (fun u v hu hv => ?_)
    (hfix θ (left_mem_Icc.2 hlt.le)) (hfix θ' (right_mem_Icc.2 hlt.le))
    fun t ht => ⟨t, ht, hfix t ht⟩
  obtain rfl := hf.placed.isEmbedding.injective (hu.symm.trans hx)
  obtain rfl := hf.placed.isEmbedding.injective (hv.symm.trans hy)
  exact .inl ⟨hnb hxm hxi, .inr (hnb hym hyi)⟩

/-- **The long lower arc.** -/
theorem hasShadow_longLower {avoid : Set P.D.Surface}
    (hdis : Disjoint (ψ '' closedBall 0 R) avoid) {θ' ρ : ℝ} {n : ℤ}
    (hρ : ρ ∈ Ioo θ₀ b) (hgρ : g ρ = -1)
    (hlt : θ₀ + n * (2 * Real.pi) < θ') (hw : L (comp i) θ' = e (P.w i))
    (hin : ∀ s ∈ Ioo (θ₀ + n * (2 * Real.pi)) θ', L (comp i) s ∈ U)
    (hS : BP.HasShadow (L.toCircle (comp i)) (closure U ∩ offOthers L (comp i)) e avoid
      (θ₀ + n * (2 * Real.pi)) θ') :
    ρ + n * (2 * Real.pi) < θ' ∧ L' (comp i) θ' = e (P.w i) ∧
      L' (comp i) (ρ + n * (2 * Real.pi)) = e (ψ 1) ∧
      (∀ s ∈ Ioo (ρ + n * (2 * Real.pi)) θ', L' (comp i) s ∈ U) ∧
      BP.HasShadow (L'.toCircle (comp i)) (closure U ∩ offOthers L' (comp i)) e
        (avoid ∪ ψ '' sphere (-(1 / 2) : ℂ) 1) (ρ + n * (2 * Real.pi)) θ' := by
  set N := (n : ℝ) * (2 * Real.pi) with hN
  have h0 := Ioo_subset_Icc_self hf.mem_Ioo
  have hρ' : ρ ∈ Icc a b := ⟨h0.1.trans hρ.1.le, hρ.2.le⟩
  have hstart : L (comp i) (θ₀ + N) = e (P.z i) := by rw [hN, link_add_periods, hf.crossing]
  have hbθ : b + N < θ' := by
    by_contra! hle
    have h1 : θ' - N ∈ Icc a b := ⟨by linarith [h0.1], by linarith⟩
    have h2 := ((hf.axis_mem_iff h1 n).1).2 (by linarith)
    rw [← hN, sub_add_cancel, hw] at h2
    exact (hf.placed.range_eq.le (mem_range_self (P.w i))).2
      (interior_maximal Subset.rfl hf.placed.isOpen h2)
  have hwb : e (P.w i) ∉ q '' closedBall 0 50 := fun h' => hf.mark_notMem_box
    (.inl (mem_range_self i)) (hf.placed.w_ne_z i i)
    (image_mono (closedBall_subset_ball (by norm_num)) h')
  have hfar : ∀ x ∈ Ioc (b + N) θ', L (comp i) x ∉ q '' closedBall 0 50 := fun x hx hm => by
    obtain ⟨-, m, y, hm', hy, rfl⟩ := hf.lower_arc_mem (j := i) hstart hw hin
      ⟨by linarith [hx.1, hf.mem_Ioo.2], hx.2⟩ hm
    rw [hN] at hm' hx
    linarith [hx.1, hy.2]
  have hper : θ' < θ₀ + N + 2 * Real.pi := hf.placed.lt_add_period hstart hw
    (hf.placed.w_ne_z i i).symm fun s hs ⟨v, hv⟩ =>
      (hf.placed.range_eq.le (mem_range_self v)).2
        (interior_maximal Subset.rfl hf.placed.isOpen (hv ▸ hin s hs))
  have hnear : ∀ x ∈ Icc ρ b, L' (comp i) (x + N) = q (curve (g x)) ∧ g x ≤ -1 := fun x hx => by
    have hx' : x ∈ Icc a b := ⟨hρ'.1.trans hx.1, hx.2⟩
    exact ⟨by rw [hN, link_add_periods, hf.bent x hx'], hgρ ▸ hf.anti.antitoneOn hρ' hx' hx.1⟩
  have hend : IsBox.dented q 1 (L (comp i) θ') = L' (comp i) θ' := by
    rw [hw, hf.lower_box.dented_of_notMem 1 hwb, hf.outside _ _ (hw.symm ▸ hwb), hw]
  refine ⟨by linarith [hρ.2], by rw [← hend, hw, hf.lower_box.dented_of_notMem 1 hwb], ?_,
    fun s hs => ?_, ?_⟩
  · rw [(hnear ρ (left_mem_Icc.2 hρ.2.le)).1, hgρ]
    exact hf.crossing_values.1
  · rcases le_or_gt s (b + N) with hsb | hsb
    · have hs' : s - N ∈ Icc a b := ⟨by linarith [hρ'.1, hs.1], by linarith⟩
      have h1 := hnear (s - N) ⟨by linarith [hs.1], by linarith⟩
      rw [sub_add_cancel] at h1
      rw [h1.1, (hf.side _).1]
      refine height_neg_iff.2 (.inl ?_)
      rw [← hgρ, hf.lt_iff hs' hρ']
      linarith [hs.1]
    · rw [hf.outside _ _ (hfar s ⟨hsb, hs.2.le⟩)]
      exact hin s ⟨by linarith [hf.mem_Ioo.2], hs.2⟩
  refine hasShadow_finger hf.lower_box hdis hlt hper (by linarith [hρ.2])
    (by linarith [hρ.1]) hS (fun u v hu hv => ?_) ?_ hend fun x hx => ?_
  · obtain rfl := hf.placed.isEmbedding.injective (hu.symm.trans hstart)
    obtain rfl := hf.placed.isEmbedding.injective (hv.symm.trans hw)
    exact .inr ⟨fun hm => hf.placed.w_ne_z i i (hf.eq_of_mem_disc (.inl (mem_range_self i))
      (image_mono ball_subset_closedBall hm)), .inl hf.centre.symm⟩
  · rw [hN, link_add_periods, hf.axis θ₀ h0, hf.zero, hf.dented_axis le_rfl, param_zero,
      link_add_periods, hf.bent ρ hρ', hgρ]
  · rcases le_or_gt x (b + N) with hxb | hxb
    · obtain ⟨h1, h2⟩ := hnear (x - N) ⟨by linarith [hx.1], by linarith⟩
      rw [sub_add_cancel] at h1
      have hx' : x - N ∈ Icc a b := ⟨by linarith [hρ'.1, hx.1], by linarith⟩
      have hlo : g b ≤ height (g (x - N)) := by
        have hb' : g b ≤ g (x - N) :=
          hf.anti.antitoneOn hx' (right_mem_Icc.2 (h0.1.trans h0.2)) (by linarith)
        have h3 := strictMonoOn_height.monotoneOn (a := -g (x - N)) (b := -g b)
          (show (1 : ℝ) ≤ _ by linarith) (show (1 : ℝ) ≤ _ by linarith [hf.right]) (neg_le_neg hb')
        rw [height_neg, height_neg, height_of_le_abs (t := g b) (by
          rw [abs_of_neg (by linarith [hf.right])]; linarith [hf.right])] at h3
        linarith
      have hneg : height (g (x - N)) ≤ 0 := height_nonpos_iff.2 (.inl h2)
      obtain ⟨y, hy, hgy⟩ := hf.exists_param (x := θ₀) (y := b) h0
        (right_mem_Icc.2 (h0.1.trans h0.2)) h0.2 ⟨hlo, hf.zero.symm ▸ hneg⟩
      refine ⟨y + N, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      simp only [comp_apply]
      rw [h1, hN, link_add_periods, hf.axis y ⟨h0.1.trans hy.1, hy.2⟩, hgy, hf.dented_axis hneg,
        param_height h2]
    · refine ⟨x, ⟨by linarith [hf.mem_Ioo.2], hx.2⟩, ?_⟩
      simp only [comp_apply]
      rw [hf.lower_box.dented_of_notMem 1 (hfar x ⟨hxb, hx.2⟩),
        hf.outside _ _ (hfar x ⟨hxb, hx.2⟩)]

/-- **The long upper arc.** -/
theorem hasShadow_longUpper {avoid : Set P.D.Surface}
    (hdis : Disjoint (ψ '' closedBall 0 R) avoid) {j : Fin k} (hj : comp j = comp i) {θ ρ : ℝ}
    {n : ℤ} (hρ : ρ ∈ Ioo a θ₀) (hgρ : g ρ = 1)
    (hlt : θ < θ₀ + n * (2 * Real.pi)) (hw : L (comp j) θ = e (P.w j))
    (hout : ∀ s ∈ Ioo θ (θ₀ + n * (2 * Real.pi)), L (comp j) s ∉ closure U)
    (hS : BP.HasShadow (L.toCircle (comp j)) (Uᶜ ∩ offOthers L (comp j)) e avoid θ
      (θ₀ + n * (2 * Real.pi))) :
    θ < ρ + n * (2 * Real.pi) ∧ L' (comp j) θ = e (P.w j) ∧
      L' (comp j) (ρ + n * (2 * Real.pi)) = e (ψ (-1)) ∧
      (∀ s ∈ Ioo θ (ρ + n * (2 * Real.pi)), L' (comp j) s ∉ closure U) ∧
      BP.HasShadow (L'.toCircle (comp j)) (Uᶜ ∩ offOthers L' (comp j)) e
        (avoid ∪ (fun w => ψ (-w)) '' sphere (-(1 / 2) : ℂ) 1) θ (ρ + n * (2 * Real.pi)) := by
  set N := (n : ℝ) * (2 * Real.pi) with hN
  have h0 := Ioo_subset_Icc_self hf.mem_Ioo
  have hρ' : ρ ∈ Icc a b := ⟨hρ.1.le, hρ.2.le.trans h0.2⟩
  have hfin : L (comp j) (θ₀ + N) = e (P.z i) := by rw [hN, link_add_periods, hj, hf.crossing]
  have hθa : θ < a + N := by
    by_contra! hle
    have h1 : θ - N ∈ Icc a b := ⟨by linarith, by linarith [h0.2]⟩
    have h2 := ((hf.axis_mem_iff h1 n).2).not.2 (by linarith)
    rw [← hN, sub_add_cancel, ← hj, hw] at h2
    exact h2 (frontier_subset_closure (hf.placed.range_eq.le (mem_range_self (P.w j))))
  have hwb : e (P.w j) ∉ q '' closedBall 0 50 := fun h' => hf.mark_notMem_box
    (.inl (mem_range_self j)) (hf.placed.w_ne_z j i)
    (image_mono (closedBall_subset_ball (by norm_num)) h')
  have hfar : ∀ x ∈ Ico θ (a + N), L (comp j) x ∉ q '' closedBall 0 50 := fun x hx hm => by
    obtain ⟨-, -, m, y, hm', hy, rfl⟩ := hf.upper_arc_mem (mem_range_self i) hw hfin hout
      ⟨hx.1, by linarith [hx.2, hf.mem_Ioo.1]⟩ hm
    rw [hN] at hm' hx
    linarith [hx.2, hy.1]
  have hper : θ₀ + N < θ + 2 * Real.pi := hf.placed.lt_add_period hw hfin
    (hf.placed.w_ne_z j i) fun s hs ⟨v, hv⟩ =>
      hout s hs (hv ▸ frontier_subset_closure (hf.placed.range_eq.le (mem_range_self v)))
  have hq : (fun p => q (-p)) '' closedBall 0 50 = q '' closedBall 0 50 := by
    rw [show (fun p => q (-p)) = q ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg,
      neg_closedBall, neg_zero]
  have hball : (fun w => ψ (-w)) '' ball 0 R = ψ '' ball 0 R := by
    rw [show (fun w => ψ (-w)) = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg, neg_ball,
      neg_zero]
  have hnear : ∀ x ∈ Icc a ρ, L' (comp j) (x + N) = q (curve (g x)) ∧ 1 ≤ g x := fun x hx => by
    have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.trans hρ'.2⟩
    exact ⟨by rw [hN, link_add_periods, hj, hf.bent x hx'],
      hgρ ▸ hf.anti.antitoneOn hx' hρ' hx.2⟩
  have hend : IsBox.dented (fun p => q (-p)) 1 (L (comp j) θ) = L' (comp j) θ := by
    rw [hw, hf.upper_box.dented_of_notMem 1 (hq.symm ▸ hwb), hf.outside _ _ (hw.symm ▸ hwb), hw]
  refine ⟨by linarith [hρ.1], by rw [← hend, hw, hf.upper_box.dented_of_notMem 1 (hq.symm ▸ hwb)],
    ?_, fun s hs => ?_, ?_⟩
  · rw [(hnear ρ (right_mem_Icc.2 hρ.1.le)).1, hgρ]
    exact hf.crossing_values.2.2
  · rcases le_or_gt (a + N) s with hsa | hsa
    · have h1 := hnear (s - N) ⟨by linarith, by linarith [hs.2]⟩
      have hs' : s - N ∈ Icc a b := ⟨by linarith, by linarith [hρ'.2, hs.2]⟩
      rw [sub_add_cancel] at h1
      rw [h1.1, (hf.side _).2]
      have h2 : 1 < g (s - N) := hgρ ▸ (hf.lt_iff hρ' hs').2 (by linarith [hs.2])
      exact fun h3 => (height_pos_of_one_lt h2).not_ge h3
    · rw [hf.outside _ _ (hfar s ⟨hs.1.le, hsa⟩)]
      exact hout s ⟨hs.1, by linarith [hf.mem_Ioo.1]⟩
  refine hasShadow_finger hf.upper_box ?_ hlt hper (by linarith [hρ.1]) (by linarith [hρ.2]) hS
    (fun u v hu hv => ?_) hend ?_ fun x hx => ?_
  · rw [show (fun w => ψ (-w)) '' closedBall 0 R = ψ '' closedBall 0 R by
      rw [show (fun w => ψ (-w)) = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg,
        neg_closedBall, neg_zero]]
    exact hdis
  · obtain rfl := hf.placed.isEmbedding.injective (hu.symm.trans hw)
    obtain rfl := hf.placed.isEmbedding.injective (hv.symm.trans hfin)
    exact .inl ⟨fun hm => hf.placed.w_ne_z j i (hf.eq_of_mem_disc (.inl (mem_range_self j))
      (image_mono ball_subset_closedBall (hball ▸ hm))), .inl (by simp [hf.centre])⟩
  · rw [hN, link_add_periods, hj, hf.axis θ₀ h0, hf.zero, hf.dented_axis_neg le_rfl, neg_zero,
      param_zero, neg_neg, link_add_periods, hf.bent ρ hρ', hgρ]
  · rcases le_or_gt (a + N) x with hxa | hxa
    · obtain ⟨h1, h2⟩ := hnear (x - N) ⟨by linarith, by linarith [hx.2]⟩
      rw [sub_add_cancel] at h1
      have hx' : x - N ∈ Icc a b := ⟨by linarith, by linarith [hρ'.2, hx.2]⟩
      have hhi : height (g (x - N)) ≤ g a := by
        have ha' : g (x - N) ≤ g a :=
          hf.anti.antitoneOn (left_mem_Icc.2 (h0.1.trans h0.2)) hx' (by linarith)
        have h3 := strictMonoOn_height.monotoneOn (a := g (x - N)) (b := g a)
          (show (1 : ℝ) ≤ _ from h2) (show (1 : ℝ) ≤ _ by linarith [hf.left]) ha'
        rwa [height_of_le_abs (t := g a) (by
          rw [abs_of_pos (by linarith [hf.left])]; linarith [hf.left])] at h3
      have hpos : 0 ≤ height (g (x - N)) := by
        rcases h2.eq_or_lt with h3 | h3
        · rw [← h3, height_one]
        · exact (height_pos_of_one_lt h3).le
      obtain ⟨y, hy, hgy⟩ := hf.exists_param (x := a) (y := θ₀)
        (left_mem_Icc.2 (h0.1.trans h0.2)) h0 h0.1 ⟨hf.zero.symm ▸ hpos, hhi⟩
      refine ⟨y + N, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      simp only [comp_apply]
      rw [h1, hN, link_add_periods, hj, hf.axis y ⟨hy.1, hy.2.trans h0.2⟩, hgy,
        hf.dented_axis_neg hpos, ← height_neg, param_height (neg_le_neg h2), neg_neg]
    · refine ⟨x, ⟨hx.1, by linarith [hf.mem_Ioo.1]⟩, ?_⟩
      simp only [comp_apply]
      rw [hf.upper_box.dented_of_notMem 1 (hq.symm ▸ hfar x ⟨hx.1, hxa⟩),
        hf.outside _ _ (hfar x ⟨hx.1, hxa⟩)]

/-- **The short lower arc.** -/
theorem hasShadow_shortLower {avoid : Set P.D.Surface}
    (hdis : Disjoint (ψ '' closedBall 0 R) avoid) {ρ : ℝ} (hρ : ρ ∈ Ioo a θ₀) (hgρ : g ρ = 1) :
    (∀ s ∈ Ioo ρ θ₀, L' (comp i) s ∈ U) ∧
      BP.HasShadow (L'.toCircle (comp i)) (closure U ∩ offOthers L' (comp i)) e
        (avoid ∪ ψ '' sphere (-(1 / 2) : ℂ) 1) ρ θ₀ := by
  have h0 := Ioo_subset_Icc_self hf.mem_Ioo
  have hρ' : ρ ∈ Icc a b := ⟨hρ.1.le, hρ.2.le.trans h0.2⟩
  refine ⟨fun s hs => ?_, hasShadow_shortArc hf.lower_box hdis hρ.2
    (by linarith [hρ.1, hf.mem_Ioo.2, hf.short]) (.inr ⟨by rw [hf.bent ρ hρ', hgρ],
      by rw [hf.bent θ₀ h0, hf.zero]⟩) fun x hx => ⟨g x, ?_, hf.bent x ?_⟩⟩
  · have hs' : s ∈ Icc a b := ⟨hρ.1.le.trans hs.1.le, hs.2.le.trans h0.2⟩
    rw [hf.bent s hs', (hf.side _).1]
    exact height_neg_iff.2 (.inr ⟨hf.zero ▸ (hf.lt_iff h0 hs').2 hs.2,
      hgρ ▸ (hf.lt_iff hs' hρ').2 hs.1⟩)
  · have hx' : x ∈ Icc a b := ⟨hρ.1.le.trans hx.1, hx.2.trans h0.2⟩
    exact ⟨hf.zero ▸ hf.anti.antitoneOn hx' h0 hx.2, hgρ ▸ hf.anti.antitoneOn hρ' hx' hx.1⟩
  · exact ⟨hρ.1.le.trans hx.1, hx.2.trans h0.2⟩

/-- **The short upper arc.** -/
theorem hasShadow_shortUpper {avoid : Set P.D.Surface}
    (hdis : Disjoint (ψ '' closedBall 0 R) avoid) {ρ : ℝ} (hρ : ρ ∈ Ioo θ₀ b) (hgρ : g ρ = -1) :
    (∀ s ∈ Ioo θ₀ ρ, L' (comp i) s ∉ closure U) ∧
      BP.HasShadow (L'.toCircle (comp i)) (Uᶜ ∩ offOthers L' (comp i)) e
        (avoid ∪ (fun w => ψ (-w)) '' sphere (-(1 / 2) : ℂ) 1) θ₀ ρ := by
  have h0 := Ioo_subset_Icc_self hf.mem_Ioo
  have hρ' : ρ ∈ Icc a b := ⟨h0.1.trans hρ.1.le, hρ.2.le⟩
  have hqn : ∀ t : ℝ, q (curve (g t)) = q (-curve (-g t)) := fun t => by rw [curve_neg, neg_neg]
  refine ⟨fun s hs => ?_, hasShadow_shortArc hf.upper_box ?_ hρ.1
    (by linarith [hρ.2, hf.mem_Ioo.1, hf.short]) (.inl ⟨?_, ?_⟩) fun x hx => ⟨-g x, ?_, ?_⟩⟩
  · have hs' : s ∈ Icc a b := ⟨h0.1.trans hs.1.le, hs.2.le.trans hρ.2.le⟩
    rw [hf.bent s hs', (hf.side _).2]
    have h1 : g s < 0 := hf.zero ▸ (hf.lt_iff hs' h0).2 hs.1
    have h2 : -1 < g s := hgρ ▸ (hf.lt_iff hρ' hs').2 hs.2
    intro h3
    have h4 := height_neg_of_mem (t := -g s) ⟨by linarith, by linarith⟩
    rw [height_neg] at h4
    have h5 : (curve (g s)).2 = height (g s) := rfl
    linarith
  · rw [show (fun w => ψ (-w)) '' closedBall 0 R = ψ '' closedBall 0 R by
      rw [show (fun w => ψ (-w)) = ψ ∘ Neg.neg from rfl, image_comp, Set.image_neg_eq_neg,
        neg_closedBall, neg_zero]]
    exact hdis
  · rw [hf.bent θ₀ h0, hqn, hf.zero, neg_zero]
  · rw [hf.bent ρ hρ', hqn, hgρ, neg_neg]
  · have hx' : x ∈ Icc a b := ⟨h0.1.trans hx.1, hx.2.trans hρ.2.le⟩
    have h1 : g x ≤ 0 := hf.zero ▸ hf.anti.antitoneOn h0 hx' hx.1
    have h2 : -1 ≤ g x := hgρ ▸ hf.anti.antitoneOn hx' hρ' hx.2
    exact ⟨by linarith, by linarith⟩
  · rw [hf.bent x ⟨h0.1.trans hx.1, hx.2.trans hρ.2.le⟩, hqn]

end IsFingered

end FloerAnalysis.Link.LinkPointed

end
