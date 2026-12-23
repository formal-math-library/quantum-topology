import Canon.Braid.Fork
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Forks made of three straight segments

A fork of the closed unit disc whose handle and tines are straight segments issuing from its
central vertex, and the fork of this kind below the real axis that joins two real marked points:
the model of Bigelow's standard forks.

* `BraidGroup.segmentPath`: the straight segment between two points of the plane, as a path.
* `Braid.IsForkEdges.inter_marked`: a fork meets the marked points exactly in the two ends of
  its tines, and these are different; it meets the boundary exactly in the end of its handle
  (`Braid.IsForkEdges.inter_frontier`, `Braid.Fork.inter_sphere`).
* `Braid.Fork.ofSegments`: the fork of the closed unit disc with central vertex `z`, handle the
  segment from `z` to the base point and tines the segments from `z` to two marked points; it
  meets the marked points in these two alone (`Braid.Fork.ofSegments_inter_marked`).
* `Braid.Fork.exists_below`: for real marked points `a < b` and a base point on the unit circle
  below the real axis there is a fork in the closed lower half plane that meets the marked points
  exactly in `a` and `b`.
-/

namespace BraidGroup

open unitInterval

/-- The straight segment from `z` to `w` in the complex plane. -/
def segmentPath (z w : ℂ) : Path z w where
  toFun s := (((1 - (s : ℝ)) : ℝ) : ℂ) * z + ((s : ℝ) : ℂ) * w
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- At the time `s` the segment from `z` to `w` passes through the point `(1 - s) z + s w`. -/
theorem segmentPath_apply (z w : ℂ) (s : I) :
    segmentPath z w s = (((1 - (s : ℝ)) : ℝ) : ℂ) * z + ((s : ℝ) : ℂ) * w :=
  rfl

/-- A point of the segment from `z` to `w` is `z + s (w - z)`. -/
theorem segmentPath_eq_add (z w : ℂ) (s : I) :
    segmentPath z w s = z + ((s : ℝ) : ℂ) * (w - z) := by
  rw [segmentPath_apply]
  push_cast
  ring

/-- The segment from `z` to `w` is injective when `z` and `w` are different. -/
theorem segmentPath_injective {z w : ℂ} (h : z ≠ w) : Function.Injective (segmentPath z w) := by
  intro s s' hs
  rw [segmentPath_eq_add, segmentPath_eq_add] at hs
  have h1 : ((s : ℝ) : ℂ) * (w - z) = ((s' : ℝ) : ℂ) * (w - z) := add_left_cancel hs
  have h2 := mul_right_cancel₀ (sub_ne_zero.2 (Ne.symm h)) h1
  exact Subtype.ext (Complex.ofReal_injective h2)

/-- The real part of the point at the time `s` of the segment from `z` to `w` is
`(1 - s) re z + s re w`. -/
theorem segmentPath_re (z w : ℂ) (s : I) :
    (segmentPath z w s).re = (1 - (s : ℝ)) * z.re + (s : ℝ) * w.re := by
  rw [segmentPath_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- The imaginary part of the point at the time `s` of the segment from `z` to `w` is
`(1 - s) im z + s im w`. -/
theorem segmentPath_im (z w : ℂ) (s : I) :
    (segmentPath z w s).im = (1 - (s : ℝ)) * z.im + (s : ℝ) * w.im := by
  rw [segmentPath_apply, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]

/-- The norm of the point at the time `s` of the segment from `z` to `w` is at most
`(1 - s) ‖z‖ + s ‖w‖`. -/
theorem norm_segmentPath_le (z w : ℂ) (s : I) :
    ‖segmentPath z w s‖ ≤ (1 - (s : ℝ)) * ‖z‖ + (s : ℝ) * ‖w‖ := by
  rw [segmentPath_apply]
  calc _ ≤ ‖(((1 - (s : ℝ)) : ℝ) : ℂ) * z‖ + ‖((s : ℝ) : ℂ) * w‖ := norm_add_le _ _
    _ = (1 - (s : ℝ)) * ‖z‖ + (s : ℝ) * ‖w‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 s.2.2), Real.norm_of_nonneg s.2.1]

/-- A segment from a point of the open unit disc to a point of the closed unit disc stays in the
open unit disc before its end. -/
theorem norm_segmentPath_lt {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) (s : I) (hs : s ≠ 1) :
    ‖segmentPath z w s‖ < 1 := by
  have h1 : (s : ℝ) < 1 := lt_of_le_of_ne s.2.2 fun h => hs (Subtype.ext h)
  have h0 := s.2.1
  have := norm_segmentPath_le z w s
  nlinarith [norm_nonneg z, norm_nonneg w]

end BraidGroup

namespace Braid

open unitInterval BraidGroup

/-- A point of the plane lies on the boundary of the closed unit disc exactly when its norm is
one. -/
theorem mem_frontier_closedBall_iff (x : ℂ) :
    x ∈ frontier (Metric.closedBall (0 : ℂ) 1) ↔ ‖x‖ = 1 := by
  rw [frontier_closedBall (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm]

/-- The three edges of a fork meet the marked points exactly in the ends of the two tines. -/
theorem IsForkEdges.inter_marked {D : Set ℂ} {P : Finset ℂ} {z d pᵢ pⱼ : ℂ} {handle : Path z d}
    {tine₁ : Path z pᵢ} {tine₂ : Path z pⱼ} (h : IsForkEdges D P handle tine₁ tine₂) :
    (Set.range handle ∪ Set.range tine₁ ∪ Set.range tine₂) ∩ (P : Set ℂ) = {pᵢ, pⱼ} := by
  obtain ⟨-, -, -, ⟨hh, h₁, h₂⟩, -⟩ := h
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_range, Finset.mem_coe,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩), hx⟩
    · exact absurd hx (hh s)
    · exact Or.inl (by rw [(h₁ s).1 hx, tine₁.target])
    · exact Or.inr (by rw [(h₂ s).1 hx, tine₂.target])
  · rintro (rfl | rfl)
    · exact ⟨Or.inl (Or.inr ⟨1, tine₁.target⟩), by simpa using (h₁ 1).2 rfl⟩
    · exact ⟨Or.inr ⟨1, tine₂.target⟩, by simpa using (h₂ 1).2 rfl⟩

/-- The three edges of a fork meet the boundary of `D` exactly in the end of the handle. -/
theorem IsForkEdges.inter_frontier {D : Set ℂ} {P : Finset ℂ} {z d pᵢ pⱼ : ℂ}
    {handle : Path z d} {tine₁ : Path z pᵢ} {tine₂ : Path z pⱼ}
    (h : IsForkEdges D P handle tine₁ tine₂) :
    (Set.range handle ∪ Set.range tine₁ ∪ Set.range tine₂) ∩ frontier D = {d} := by
  obtain ⟨-, -, ⟨hh, h₁, h₂⟩, -⟩ := h
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩), hx⟩
    · rw [(hh s).1 hx, handle.target]
    · exact absurd hx (h₁ s)
    · exact absurd hx (h₂ s)
  · rintro rfl
    exact ⟨Or.inl (Or.inl ⟨1, handle.target⟩), by simpa using (hh 1).2 rfl⟩

/-- The two tines of a fork end at different marked points. -/
theorem IsForkEdges.ends_ne {D : Set ℂ} {P : Finset ℂ} {z d pᵢ pⱼ : ℂ} {handle : Path z d}
    {tine₁ : Path z pᵢ} {tine₂ : Path z pⱼ} (h : IsForkEdges D P handle tine₁ tine₂) :
    pᵢ ≠ pⱼ := by
  intro hij
  have h0 := h.2.2.2.2.2.2 1 1 (by rw [tine₁.target, tine₂.target, hij])
  exact one_ne_zero h0

namespace Fork

/-- A fork of the closed unit disc meets the unit circle exactly in its base point. -/
theorem inter_sphere {P : Finset ℂ} {d : ℂ} (F : Fork (Metric.closedBall (0 : ℂ) 1) P d) :
    F.carrier ∩ Metric.sphere (0 : ℂ) 1 = {d} := by
  obtain ⟨z, pᵢ, pⱼ, handle, tine₁, tine₂, hE, hF⟩ := F.exists_edges
  rw [hF, ← frontier_closedBall (0 : ℂ) one_ne_zero]
  exact hE.inter_frontier

/-- Three straight segments from the point `z` of the open unit disc, to the point `d` of the
unit circle and to the marked points `pᵢ` and `pⱼ` of the open unit disc, are the edges of a fork
of the closed unit disc, when the first meets no marked point, the others meet the marked points
only at their ends, and two of the three meet only at `z`. -/
theorem isForkEdges_segmentPath (P : Finset ℂ) (d z pᵢ pⱼ : ℂ) (hd : ‖d‖ = 1) (hz : ‖z‖ < 1)
    (hi : ‖pᵢ‖ < 1) (hj : ‖pⱼ‖ < 1) (hiP : pᵢ ∈ P) (hjP : pⱼ ∈ P)
    (hh : ∀ s, segmentPath z d s ∉ P)
    (h₁ : ∀ s, segmentPath z pᵢ s ∈ P → s = 1) (h₂ : ∀ s, segmentPath z pⱼ s ∈ P → s = 1)
    (hh₁ : ∀ s s', segmentPath z d s = segmentPath z pᵢ s' → s = 0)
    (hh₂ : ∀ s s', segmentPath z d s = segmentPath z pⱼ s' → s = 0)
    (h₁₂ : ∀ s s', segmentPath z pᵢ s = segmentPath z pⱼ s' → s = 0) :
    IsForkEdges (Metric.closedBall (0 : ℂ) 1) P (segmentPath z d) (segmentPath z pᵢ)
      (segmentPath z pⱼ) := by
  have hlt : ∀ {p : ℂ}, ‖p‖ < 1 → ∀ s : I, ‖segmentPath z p s‖ < 1 := by
    intro p hp s
    have := norm_segmentPath_le z p s
    have e1 := mul_le_mul_of_nonneg_left (le_max_left ‖z‖ ‖p‖) (sub_nonneg.2 s.2.2)
    have e2 := mul_le_mul_of_nonneg_left (le_max_right ‖z‖ ‖p‖) s.2.1
    have e3 := max_lt hz hp
    linarith
  refine ⟨⟨segmentPath_injective fun h => ?_, segmentPath_injective fun h => ?_,
    segmentPath_injective fun h => ?_⟩, ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩,
    ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩,
    ⟨hh, fun s => ⟨h₁ s, fun h => ?_⟩, fun s => ⟨h₂ s, fun h => ?_⟩⟩, hh₁, hh₂, h₁₂⟩
  · rw [h, hd] at hz
    exact lt_irrefl _ hz
  · have h0 := h₁ 0 (by rw [(segmentPath z pᵢ).source, h]; exact hiP)
    exact zero_ne_one h0
  · have h0 := h₂ 0 (by rw [(segmentPath z pⱼ).source, h]; exact hjP)
    exact zero_ne_one h0
  · rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_segmentPath_le z d s
    have h0 := s.2.1
    have h1 := s.2.2
    rw [hd] at this
    nlinarith [norm_nonneg z]
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hlt hi s).le
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (hlt hj s).le
  · rw [mem_frontier_closedBall_iff]
    constructor
    · intro hs
      by_contra hs1
      exact absurd hs (norm_segmentPath_lt hz hd.le s hs1).ne
    · rintro rfl
      rw [(segmentPath z d).target, hd]
  · rw [mem_frontier_closedBall_iff] at hs
    exact absurd hs (hlt hi s).ne
  · rw [mem_frontier_closedBall_iff] at hs
    exact absurd hs (hlt hj s).ne
  · rw [h, (segmentPath z pᵢ).target]
    exact hiP
  · rw [h, (segmentPath z pⱼ).target]
    exact hjP

/-- The fork of the closed unit disc made of three straight segments from the central vertex
`z`: the handle to the base point `d` and the tines to the marked points `pᵢ` and `pⱼ`.  The
hypotheses say that `z`, `pᵢ`, `pⱼ` lie in the open unit disc and `d` on the unit circle, that
the handle meets no marked point, that the tines meet the marked points only at their ends, and
that two of the segments meet only at `z`. -/
def ofSegments (P : Finset ℂ) (d z pᵢ pⱼ : ℂ) (hd : ‖d‖ = 1) (hz : ‖z‖ < 1) (hi : ‖pᵢ‖ < 1)
    (hj : ‖pⱼ‖ < 1) (hiP : pᵢ ∈ P) (hjP : pⱼ ∈ P)
    (hh : ∀ s, segmentPath z d s ∉ P)
    (h₁ : ∀ s, segmentPath z pᵢ s ∈ P → s = 1) (h₂ : ∀ s, segmentPath z pⱼ s ∈ P → s = 1)
    (hh₁ : ∀ s s', segmentPath z d s = segmentPath z pᵢ s' → s = 0)
    (hh₂ : ∀ s s', segmentPath z d s = segmentPath z pⱼ s' → s = 0)
    (h₁₂ : ∀ s s', segmentPath z pᵢ s = segmentPath z pⱼ s' → s = 0) :
    Fork (Metric.closedBall (0 : ℂ) 1) P d where
  carrier := Set.range (segmentPath z d) ∪ Set.range (segmentPath z pᵢ) ∪
    Set.range (segmentPath z pⱼ)
  exists_edges := ⟨z, pᵢ, pⱼ, segmentPath z d, segmentPath z pᵢ, segmentPath z pⱼ,
    isForkEdges_segmentPath P d z pᵢ pⱼ hd hz hi hj hiP hjP hh h₁ h₂ hh₁ hh₂ h₁₂, rfl⟩

/-- The fork made of three straight segments meets the marked points exactly in the ends of
its two tines. -/
theorem ofSegments_inter_marked (P : Finset ℂ) (d z pᵢ pⱼ : ℂ) (hd : ‖d‖ = 1) (hz : ‖z‖ < 1)
    (hi : ‖pᵢ‖ < 1) (hj : ‖pⱼ‖ < 1) (hiP : pᵢ ∈ P) (hjP : pⱼ ∈ P)
    (hh : ∀ s, segmentPath z d s ∉ P)
    (h₁ : ∀ s, segmentPath z pᵢ s ∈ P → s = 1) (h₂ : ∀ s, segmentPath z pⱼ s ∈ P → s = 1)
    (hh₁ : ∀ s s', segmentPath z d s = segmentPath z pᵢ s' → s = 0)
    (hh₂ : ∀ s s', segmentPath z d s = segmentPath z pⱼ s' → s = 0)
    (h₁₂ : ∀ s s', segmentPath z pᵢ s = segmentPath z pⱼ s' → s = 0) :
    (ofSegments P d z pᵢ pⱼ hd hz hi hj hiP hjP hh h₁ h₂ hh₁ hh₂ h₁₂).carrier ∩ (P : Set ℂ) =
      {pᵢ, pⱼ} :=
  (isForkEdges_segmentPath P d z pᵢ pⱼ hd hz hi hj hiP hjP hh h₁ h₂ hh₁ hh₂ h₁₂).inter_marked

/-- The fork below the real axis that joins two real marked points `a < b`: its central vertex
lies below the midpoint of `a` and `b`, its tines are the segments to `a` and `b`, and its handle
is the segment to the base point `d`, a point of the unit circle below the real axis.  The whole
fork lies in the closed lower half plane, and it meets the marked points in `a` and `b` alone. -/
theorem exists_below (P : Finset ℂ) (hP : ∀ p ∈ P, p.im = 0) (a b : ℝ) (haP : (a : ℂ) ∈ P)
    (hbP : (b : ℂ) ∈ P) (hab : a < b) (ha : |a| < 1) (hb : |b| < 1) (d : ℂ) (hd : ‖d‖ = 1)
    (hdim : d.im < 0) :
    ∃ F : Fork (Metric.closedBall (0 : ℂ) 1) P d,
      F.carrier ∩ (P : Set ℂ) = {(a : ℂ), (b : ℂ)} ∧ ∀ x ∈ F.carrier, x.im ≤ 0 := by
  have hm : |(a + b) / 2| < 1 := by
    rw [abs_lt] at ha hb ⊢
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  obtain ⟨ε, hε0, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 - |(a + b) / 2| ∧ ε < -d.im := by
    refine ⟨min (1 - |(a + b) / 2|) (-d.im) / 2,
      half_pos (lt_min (sub_pos.2 hm) (neg_pos.2 hdim)), ?_, ?_⟩
    · have := min_le_left (1 - |(a + b) / 2|) (-d.im)
      linarith [sub_pos.2 hm]
    · have := min_le_right (1 - |(a + b) / 2|) (-d.im)
      linarith [neg_pos.2 hdim]
  set z : ℂ := (((a + b) / 2 : ℝ) : ℂ) + ((-ε : ℝ) : ℂ) * Complex.I with hz
  have hzre : z.re = (a + b) / 2 := by simp [hz]
  have hzim : z.im = -ε := by simp [hz]
  have hzn : ‖z‖ < 1 := by
    calc ‖z‖ ≤ ‖(((a + b) / 2 : ℝ) : ℂ)‖ + ‖((-ε : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |(a + b) / 2| + ε := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_pos hε0]
      _ < 1 := by linarith
  have han : ‖(a : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hbn : ‖(b : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have him_h : ∀ s : I, (segmentPath z d s).im < 0 := by
    intro s
    rw [segmentPath_im, hzim]
    have h0 := s.2.1
    have h1 := s.2.2
    nlinarith [mul_nonneg h0 (neg_nonneg.2 hdim.le), mul_nonneg (sub_nonneg.2 h1) hε0.le]
  have him_t : ∀ (c : ℝ) (s : I), (segmentPath z (c : ℂ) s).im = -((1 - (s : ℝ)) * ε) := by
    intro c s
    rw [segmentPath_im, hzim, Complex.ofReal_im]
    ring
  have htP : ∀ (c : ℝ) (s : I), segmentPath z (c : ℂ) s ∈ P → s = 1 := by
    intro c s hs
    have h0 := hP _ hs
    rw [him_t] at h0
    have h1 : (1 - (s : ℝ)) = 0 := by
      rcases mul_eq_zero.1 (neg_eq_zero.1 h0) with h | h
      · exact h
      · exact absurd h hε0.ne'
    exact Subtype.ext (by show (s : ℝ) = 1; linarith)
  have hht : ∀ (c : ℝ) (s s' : I), segmentPath z d s = segmentPath z (c : ℂ) s' → s = 0 := by
    intro c s s' hs
    have h0 := congrArg Complex.im hs
    rw [segmentPath_im, hzim, him_t] at h0
    have hs0 := s.2.1
    have hs0' := s'.2.1
    have h1 : (s : ℝ) * (ε + d.im) = (s' : ℝ) * ε := by linarith
    have h2 : (s : ℝ) * (ε + d.im) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0 (by linarith)
    have h3 : 0 ≤ (s' : ℝ) * ε := mul_nonneg hs0' hε0.le
    have h4 : (s : ℝ) * (ε + d.im) = 0 := le_antisymm h2 (by linarith)
    rcases mul_eq_zero.1 h4 with h | h
    · exact Subtype.ext h
    · linarith
  have h₁₂ : ∀ s s' : I, segmentPath z (a : ℂ) s = segmentPath z (b : ℂ) s' → s = 0 := by
    intro s s' hs
    have h0 := congrArg Complex.im hs
    have h1 := congrArg Complex.re hs
    rw [him_t, him_t] at h0
    rw [segmentPath_re, segmentPath_re, hzre, Complex.ofReal_re, Complex.ofReal_re] at h1
    have h2 : (s : ℝ) = (s' : ℝ) := by
      have : (1 - (s : ℝ)) * ε = (1 - (s' : ℝ)) * ε := by linarith
      have := mul_right_cancel₀ hε0.ne' this
      linarith
    rw [← h2] at h1
    have h3 : (s : ℝ) * (a - b) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact Subtype.ext h
    · linarith
  have hh : ∀ s : I, segmentPath z d s ∉ P := fun s hs => by
    have h0 := hP _ hs
    have h1 := him_h s
    rw [h0] at h1
    exact lt_irrefl _ h1
  refine ⟨ofSegments P d z a b hd hzn han hbn haP hbP hh (htP a) (htP b) (hht a) (hht b) h₁₂,
    ofSegments_inter_marked P d z a b hd hzn han hbn haP hbP hh (htP a) (htP b) (hht a) (hht b)
      h₁₂, ?_⟩
  rintro x ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
  · exact (him_h s).le
  · show (segmentPath z (a : ℂ) s).im ≤ 0
    rw [him_t]
    have := mul_nonneg (sub_nonneg.2 s.2.2) hε0.le
    linarith
  · show (segmentPath z (b : ℂ) s).im ≤ 0
    rw [him_t]
    have := mul_nonneg (sub_nonneg.2 s.2.2) hε0.le
    linarith

end Fork

end Braid
