import Canon.FurtherNotions.AnnularIsotopy.GeometricTangle.Witnesses.Radial
import Canon.FurtherNotions.AnnularIsotopy.Realization
import Canon.Lemmas.AnnularIsotopy.Examples.Upright
import Canon.Lemmas.AnnularIsotopy.Existence

/-!
# Tests of realizations of words

* `GeometricTangle.Realizes.unique`: a tangle realizes at most one word.
* `GeometricTangle.Realizes.exists_iff_eq`: every word is realized.
* `realizes_radial_iff`: straight radial strings realize the empty word.
* `realizes_iff_vertical`: a vertical string on the right of the hole.
* `realizes_iff_ellipse_circle`: an ellipse beside the hole and a circle above the hole.
* `realizes_iff_circle_around`: a circle around the hole.
* `realizes_iff_circle_below`: a circle below the hole.
* `not_realizes_circle_beside`: a circle at the height of the hole realizes no word.
-/

namespace ComparisonTheorems.AnnularIsotopy

open Set AnnularTL Examples HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-! ### The word is read from the curve -/

namespace TurnsAs

variable {T : Set ℂ} {q : ℂ} {g g' : ℕ × Bool}

/-- A point of a curve turns in one way only. -/
theorem eq (h : TurnsAs T q g) (h' : TurnsAs T q g') : g = g' := by
  obtain ⟨hq, hc, f, hf, hT, h0, h2⟩ := h
  obtain ⟨-, hc', f', hf', hT', h0', h2'⟩ := h'
  have hff := eventuallyEq_of_graph hf.continuous.continuousAt hq hT hT'
  have hd : deriv (deriv f) q.re = deriv (deriv f') q.re := hff.deriv.deriv_eq
  refine Prod.ext (by exact_mod_cast hc.symm.trans hc') ?_
  rw [hd] at h2
  rcases hg : g.2 <;> rcases hg' : g'.2 <;> simp only [hg, hg', if_true, Bool.false_eq_true,
    if_false] at h2 h2' ⊢
  · exact absurd h2 h2'.not_gt
  · exact absurd h2 h2'.not_gt

/-- The height is not regular at a turning point, on any set that contains the curve. -/
theorem not_isSubmersiveOnAt {M : Set ℂ} (h : TurnsAs T q g) (hM : T ⊆ M) :
    ¬ IsSubmersiveOnAt 1 M Complex.imLm ⊤ q := by
  obtain ⟨hq, -, f, hf, hT, h0, -⟩ := h
  exact not_isSubmersiveOnAt_of_eventually hf h0 hq hT hM

end TurnsAs

namespace GeometricTangle.Realizes

variable {a b : ShadedObj} {T : GeometricTangle a b} {w w' : AnnularTLTangle a b}

/-- **The word is read from the curve**: an annular tangle realizes at most one word. -/
theorem unique (h : T.Realizes w) (h' : T.Realizes w') : w = w' := by
  obtain ⟨u, v, hp, hu, hu2, hv, hv2, hreg, hlr⟩ := h
  obtain ⟨u', v', hp', hu', hu2', hv', hv2', hreg', hlr'⟩ := h'
  have hmem : ∀ {u v : List ℂ}, (∀ q ∈ u ++ v, ∃ g, TurnsAs T.curve q g) →
      (∀ p ∈ T.curve \ annulusMarks a.weight b.weight, p ∉ u ++ v →
        IsSubmersiveOnAt 1 T.curve Complex.imLm ⊤ p) → ∀ q, q ∈ u ++ v ↔
      q ∈ T.curve \ annulusMarks a.weight b.weight ∧
        ¬ IsSubmersiveOnAt 1 T.curve Complex.imLm ⊤ q := by
    intro u v ht hr q
    refine ⟨fun hq => ?_, fun hq => by_contra fun h => hq.2 (hr q hq.1 h)⟩
    obtain ⟨g, hg⟩ := ht q hq
    refine ⟨⟨hg.1, fun hqm => ?_⟩, hg.not_isSubmersiveOnAt Subset.rfl⟩
    obtain ⟨M, -, hMT, -, hM⟩ := T.smooth
    exact hg.not_isSubmersiveOnAt (hMT ▸ inter_subset_left) (hM q hqm)
  have hturn : ∀ {u v : List ℂ} {l l' : List (ℕ × Bool)}, List.Forall₂ (TurnsAs T.curve) u l →
      List.Forall₂ (TurnsAs T.curve) v l' → ∀ q ∈ u ++ v, ∃ g, TurnsAs T.curve q g := by
    intro u v l l' h1 h2 q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact exists_of_forall₂ h1 hq
    · exact exists_of_forall₂ h2 hq
  have hperm : (u ++ v).Perm (u' ++ v') := by
    refine (List.perm_ext_iff_of_nodup (hp.imp fun h e => ?_) (hp'.imp fun h e => ?_)).2 fun q => ?_
    · exact h.ne (by rw [e])
    · exact h.ne (by rw [e])
    · rw [hmem (hturn hu2 hv2) hreg, hmem (hturn hu2' hv2') hreg']
  have heq : u ++ v = u' ++ v' :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => absurd h1 h2.not_gt) hp hp' hperm
  have hfil : ∀ {u v : List ℂ}, (∀ q ∈ u, 1 < q.im) → (∀ q ∈ v, q.im < 0) →
      (u ++ v).filter (fun q => decide (1 < q.im)) = u ∧
        (u ++ v).filter (fun q => decide (q.im < 0)) = v := by
    intro u v h1 h2
    rw [List.filter_append, List.filter_append]
    constructor
    · rw [List.filter_eq_self.2 fun q hq => decide_eq_true (h1 q hq),
        List.filter_eq_nil_iff.2 fun q hq => by
          simpa using (h2 q hq).le.trans zero_le_one, List.append_nil]
    · rw [List.filter_eq_nil_iff.2 fun q hq => by
          simpa using zero_le_one.trans (h1 q hq).le,
        List.filter_eq_self.2 fun q hq => decide_eq_true (h2 q hq), List.nil_append]
  obtain rfl : u = u' := by rw [← (hfil hu hv).1, heq, (hfil hu' hv').1]
  obtain rfl : v = v' := List.append_cancel_left heq
  have hru : Relator.RightUnique (TurnsAs T.curve) := fun _ _ _ h1 h2 => h1.eq h2
  have h0 := hlr 0 ⟨le_rfl, zero_le_one⟩
  have h0' := hlr' 0 ⟨le_rfl, zero_le_one⟩
  have e1 := List.right_unique_forall₂' hru hu2 hu2'
  have e2 := List.right_unique_forall₂' hru hv2 hv2'
  have e3 : w.left = w'.left := by exact_mod_cast h0.1.symm.trans h0'.1
  have e4 : w.right = w'.right := by exact_mod_cast h0.2.symm.trans h0'.2
  cases w
  cases w'
  simp only at e1 e2 e3 e4
  subst e1 e2 e3 e4
  rfl

/-- A tangle that realizes one word realizes the words with the same entries only. -/
theorem iff_entries (h : T.Realizes w') : T.Realizes w ↔
    w.left = w'.left ∧ w.right = w'.right ∧ w.above = w'.above ∧ w.below = w'.below := by
  rw [← eq_iff_entries]
  exact ⟨fun h' => h'.unique h, fun h' => h' ▸ h⟩

/-- **Every word is realized**, and by a tangle that realizes no other word. -/
theorem exists_iff_eq (w : AnnularTLTangle a b) :
    ∃ T : GeometricTangle a b, ∀ w', T.Realizes w' ↔ w' = w := by
  obtain ⟨T, hT⟩ := exists_realizes w
  exact ⟨T, fun w' => ⟨fun h => h.unique hT, fun h => h ▸ hT⟩⟩

end GeometricTangle.Realizes

/-! ### Strings without turning points -/

/-- **Straight radial strings realize the empty word**, whatever their number: no string turns, and
none passes the hole. -/
theorem realizes_radial_iff (k : ℕ+) (w : AnnularTLTangle (.marked k) (.marked k)) :
    (radial k).Realizes w ↔ w.left = 0 ∧ w.right = 0 ∧ w.above = [] ∧ w.below = [] := by
  refine GeometricTangle.Realizes.iff_entries (w' := AnnularTLTangle.id _)
    ⟨[], [], by simp, by simp, .nil, by simp, .nil, fun p hp _ => ?_, fun y hy => ?_⟩
  · obtain ⟨g, hg, hd, hG⟩ := radialEq_regular hp.1.1 hp.1.2
    have hU : annulus k k ∈ 𝓝 p := mem_interior_iff_mem_nhds.1 (by
      by_contra h
      exact hp.2 ((radialEq_frontier ⟨subset_closure hp.1.1, h⟩).1 hp.1.2))
    refine isSubmersiveOnAt_im_of_scalar hp.1 hg hd ?_
    filter_upwards [hU, hG] with z hz h
    rw [← h hz]
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  · have hpos : ∀ z ∈ (radial k).curve, z.im = y → 0 < z.re ∧ z.re < k + 1 := by
      intro z hz h
      obtain ⟨-, i, h1, h2, h3⟩ := mem_radial_curve.1 hz
      rw [h3, h, radialPos_of_mem_Icc hy]
      exact ⟨by exact_mod_cast h1, by exact_mod_cast Nat.lt_succ_of_le h2⟩
    constructor <;> refine encard_eq_zero.2 (eq_empty_of_forall_notMem fun z hz => ?_)
    · exact hz.2.2.not_gt (hpos z hz.1 hz.2.1).1
    · exact hz.2.2.not_gt (hpos z hz.1 hz.2.1).2

/-- **A vertical string on the right of the hole**, between the two marked points of the annulus
`A_{0,1}`. -/
theorem realizes_iff_vertical : ∃ T : GeometricTangle (.empty false) (.marked 1),
    T.curve = {z | z.re = 3 / 2 ∧ z.im ∈ Icc (-(1 / 2) : ℝ) (3 / 2)} ∧
      ∀ w, T.Realizes w ↔ w.left = 0 ∧ w.right = 1 ∧ w.above = [] ∧ w.below = [] := by
  refine ⟨upright, curve_upright, fun w => GeometricTangle.Realizes.iff_entries
    (w' := ⟨0, 1, [], [], by decide, by decide, by decide⟩)
    ⟨[], [], by simp, by simp, .nil, by simp, .nil, fun p hp _ => ?_, fun y hy => ⟨?_, ?_⟩⟩⟩
  · have hp1 := curve_upright ▸ hp.1
    have hp2 : ¬(p.re = 3 / 2 ∧ (p.im = -(1 / 2) ∨ p.im = 3 / 2)) :=
      fun h => hp.2 (mem_annulusMarks_zero_one.2 h)
    have hI : p.im ∈ Ioo (-(1 / 2) : ℝ) (3 / 2) :=
      ⟨hp1.2.1.lt_of_ne fun h => hp2 ⟨hp1.1, Or.inl h.symm⟩,
        hp1.2.2.lt_of_ne fun h => hp2 ⟨hp1.1, Or.inr h⟩⟩
    refine isSubmersiveOnAt_im_of_scalar hp.1 (contDiff_lineEq (3 / 2))
      (by rw [fderiv_lineEq_one]; exact one_ne_zero) ?_
    filter_upwards [Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds hI.1 hI.2)]
      with z hz
    rw [curve_upright, lineEq, sub_eq_zero]
    exact and_iff_left ⟨hz.1.le, hz.2.le⟩
  · refine encard_eq_zero.2 (eq_empty_of_forall_notMem fun z hz => ?_)
    have h1 := (curve_upright ▸ hz.1).1
    linarith [hz.2.2]
  · refine encard_eq_one.2 ⟨⟨3 / 2, y⟩, Set.ext fun z => ?_⟩
    rw [curve_upright]
    refine ⟨fun h => Complex.ext h.1.1 h.2.1, ?_⟩
    rintro rfl
    exact ⟨⟨rfl, by linarith [hy.1], by linarith [hy.2]⟩, rfl, by norm_num [ShadedObj.weight]⟩

/-! ### Strings with turning points -/

/-- **An ellipse that passes the hole on its left, and a circle above the hole**: a cap with no
string on its left, a cap and a cup with two strings on their left, the hole with two strings on its
left, and a cup. -/
theorem realizes_iff_ellipse_circle : ∃ T : GeometricTangle (.empty true) (.empty true),
    T.curve = {z | 64 * (z.re + 1 / 4) ^ 2 + 64 / 49 * (z.im - 1 / 2) ^ 2 = 1} ∪
        Metric.sphere ⟨1 / 2, 9 / 8⟩ (1 / 16) ∧
      ∀ w, T.Realizes w ↔ w.left = 2 ∧ w.right = 0 ∧
        w.above = [(0, true), (2, true), (2, false)] ∧ w.below = [(0, false)] := by
  refine ⟨pair, curve_pair, fun w => GeometricTangle.Realizes.iff_entries (w' := pairWord)
    ⟨[⟨-1 / 4, 11 / 8⟩, ⟨1 / 2, 19 / 16⟩, ⟨1 / 2, 17 / 16⟩], [⟨-1 / 4, -3 / 8⟩], by norm_num,
      by norm_num, .cons (extremum_pair (by simp)) (.cons (extremum_pair (by simp))
        (.cons (extremum_pair (by simp)) .nil)), by norm_num,
      .cons (extremum_pair (by simp)) .nil, fun p hp hpu => ?_, fun y hy => ?_⟩⟩
  · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      not_or] at hpu
    exact isSubmersiveOnAt_pair hp.1 hpu.1 hpu.2.1 hpu.2.2.1 hpu.2.2.2
  · exact ⟨(encard_hole_pair hy).1, (encard_hole_pair hy).2 _ (by simp)⟩

/-- **A circle around the hole**: a cap, the hole with one string on each side, and a cup. -/
theorem realizes_iff_circle_around : ∃ T : GeometricTangle (.empty false) (.empty true),
    T.curve = Metric.sphere ⟨1 / 2, 1 / 2⟩ (7 / 8) ∧
      ∀ w, T.Realizes w ↔ w.left = 1 ∧ w.right = 1 ∧ w.above = [(0, true)] ∧
        w.below = [(0, false)] := by
  have hr : (0 : ℝ) < 7 / 8 := by norm_num
  have hin : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      (⟨x, y⟩ : ℂ) ∈ Metric.ball ⟨1 / 2, 1 / 2⟩ (7 / 8) := fun x hx y hy => by
    rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    nlinarith [mul_nonneg hx.1 (sub_nonneg.2 hx.2), mul_nonneg hy.1 (sub_nonneg.2 hy.2)]
  obtain ⟨T, hT⟩ := exists_curve_eq_circle (c := ⟨1 / 2, 1 / 2⟩) (s := false) (t := true) hr
    (fun z hz => by
      obtain ⟨h1, h2⟩ := abs_le_of_mem_circle hr hz
      norm_num at h1 h2
      exact mem_interior_annulus_zero ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        fun h => (Metric.mem_ball.1 (hin _ h.1 _ h.2)).ne hz)
    (decide_eq_false (by norm_num [ellipse])) (decide_eq_true (by norm_num [ellipse]))
  refine ⟨T, hT, fun w => GeometricTangle.Realizes.iff_entries
    (w' := ⟨1, 1, [(0, true)], [(0, false)], by decide, by decide, by decide⟩)
    ⟨[⟨1 / 2, 1 / 2 + 7 / 8⟩], [⟨1 / 2, 1 / 2 + -(7 / 8)⟩], by norm_num, by norm_num,
      .cons (hT ▸ extremum_circle hr (Or.inl ⟨rfl, rfl⟩)) .nil, by norm_num,
      .cons (hT ▸ extremum_circle hr (Or.inr ⟨rfl, rfl⟩)) .nil, fun p hp hpu => ?_,
      fun y hy => ?_⟩⟩
  · rw [hT] at hp ⊢
    exact isSubmersiveOnAt_circle hr hp.1 (fun h => hpu (by simp [h]))
      fun h => hpu (by simp [h, sub_eq_add_neg])
  · rw [hT]
    have h := (encard_circle_eq_one hr (hin 1 ⟨zero_le_one, le_rfl⟩ y hy)).2
    exact ⟨(encard_circle_eq_one hr (hin 0 ⟨le_rfl, zero_le_one⟩ y hy)).1,
      by simpa [ShadedObj.weight] using h⟩

/-- **A circle below the hole**: first a cap and then a cup. -/
theorem realizes_iff_circle_below : ∃ T : GeometricTangle (.empty true) (.empty true),
    T.curve = Metric.sphere ⟨1 / 2, -1 / 4⟩ (1 / 8) ∧
      ∀ w, T.Realizes w ↔ w.left = 0 ∧ w.right = 0 ∧ w.above = [] ∧
        w.below = [(0, true), (0, false)] := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have him : ∀ z ∈ Metric.sphere (⟨1 / 2, -1 / 4⟩ : ℂ) (1 / 8), z.im < 0 := fun z hz => by
    have h := (abs_le_of_mem_circle hr hz).2.2
    norm_num at h
    linarith
  obtain ⟨T, hT⟩ := exists_curve_eq_circle (c := ⟨1 / 2, -1 / 4⟩) (s := true) (t := true) hr
    (fun z hz => by
      obtain ⟨h1, h2⟩ := abs_le_of_mem_circle hr hz
      norm_num at h1 h2
      exact mem_interior_annulus_zero ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        fun h => h.2.1.not_gt (him z hz))
    (decide_eq_true (by norm_num [ellipse])) (decide_eq_true (by norm_num [ellipse]))
  refine ⟨T, hT, fun w => GeometricTangle.Realizes.iff_entries
    (w' := ⟨0, 0, [], [(0, true), (0, false)], by decide, by decide, by decide⟩)
    ⟨[], [⟨1 / 2, -1 / 4 + 1 / 8⟩, ⟨1 / 2, -1 / 4 + -(1 / 8)⟩], by norm_num, by norm_num, .nil,
      by norm_num, .cons (hT ▸ extremum_circle hr (Or.inl ⟨rfl, rfl⟩))
        (.cons (hT ▸ extremum_circle hr (Or.inr ⟨rfl, rfl⟩)) .nil), fun p hp hpu => ?_,
      fun y hy => ⟨?_, ?_⟩⟩⟩
  · rw [hT] at hp ⊢
    exact isSubmersiveOnAt_circle hr hp.1 (fun h => hpu (by simp [h]))
      fun h => hpu (by simp [h, sub_eq_add_neg])
  all_goals exact encard_eq_zero.2 (eq_empty_of_forall_notMem fun z hz =>
    (hy.1.trans_eq hz.2.1.symm).not_gt (him z (hT ▸ hz.1)))

/-- **A circle at the height of the hole realizes no word**: it turns there, so it has first to be
moved above or below the hole. -/
theorem not_realizes_circle_beside : ∃ T : GeometricTangle (.empty true) (.empty true),
    T.curve = Metric.sphere ⟨-1 / 4, 1 / 2⟩ (1 / 8) ∧ ∀ w, ¬ T.Realizes w := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  obtain ⟨T, hT⟩ := exists_curve_eq_circle (c := ⟨-1 / 4, 1 / 2⟩) (s := true) (t := true) hr
    (fun z hz => by
      obtain ⟨h1, h2⟩ := abs_le_of_mem_circle hr hz
      norm_num at h1 h2
      exact mem_interior_annulus_zero ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        fun h => by linarith [h.1.1])
    (decide_eq_true (by norm_num [ellipse])) (decide_eq_true (by norm_num [ellipse]))
  refine ⟨T, hT, ?_⟩
  rintro w ⟨u, v, -, hu, -, hv, -, hreg, -⟩
  obtain ⟨h1, -, f, hf, h2, h3, -⟩ := extremum_circle (c := ⟨-1 / 4, 1 / 2⟩) hr (Or.inl ⟨rfl, rfl⟩)
  rw [← hT] at h1 h2
  refine not_isSubmersiveOnAt_of_eventually hf h3 h1 h2 Subset.rfl (hreg _
    ⟨h1, notMem_annulusMarks_zero _⟩ fun h => ?_)
  rcases List.mem_append.1 h with h | h
  · have := hu _ h
    norm_num at this
  · have := hv _ h
    norm_num at this

end ComparisonTheorems.AnnularIsotopy
