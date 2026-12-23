import Canon.Lemmas.BordismPresentation.StringNet.Value.Ends

/-!
# Two lines in one piece

When two lines cross inside a piece their four ends cut the frontier into four stretches; when a
line lies on one side of another the frontier points on that side follow each other through its
two ends.  The lists of frontier points are arranged accordingly.

## Main results

* `BordismPresentation.StringNets.isCcwList_cross`: the order round two crossing lines.
* `BordismPresentation.StringNets.isCcwList_row`: the order round a line and one on its lower side.
-/

namespace BordismPresentation.StringNets

open Set
open scoped ComplexConjugate

variable {Q : Set ℂ} {n n' : ℂ} {b b' : ℝ} {o s t s' t' : ℂ}

/-- The coordinates of one line in those of another. -/
theorem re_conj_mul (n n' : ℂ) (w : ℂ) :
    Complex.normSq n' * (conj n * w).re =
      (conj n * n').re * (conj n' * w).re - cross n n' * (conj n' * w).im := by
  simp only [cross, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Along a line that crosses another to its upper side the points climb to that side. -/
theorem re_sub_mul_pos {z : ℂ} (hD : cross n n' < 0) (hz : (conj n' * z).re = (conj n' * o).re)
    (hne : (conj n' * z).im ≠ (conj n' * o).im) :
    0 < ((conj n * z).re - (conj n * o).re) * ((conj n' * z).im - (conj n' * o).im) := by
  have hn' : n' ≠ 0 := fun e => by simp [e, cross] at hD
  have h := re_conj_mul n n' (z - o)
  simp only [mul_sub, Complex.sub_re, Complex.sub_im, hz, sub_self, mul_zero, zero_sub] at h
  have hp := Complex.normSq_pos.2 hn'
  set d := (conj n' * z).im - (conj n' * o).im
  have hd : 0 < d * d := mul_self_pos.2 (sub_ne_zero.2 hne)
  have : Complex.normSq n' * (((conj n * z).re - (conj n * o).re) * d) = -cross n n' * (d * d) := by
    rw [← mul_assoc, mul_sub (Complex.normSq n'), h]
    ring
  nlinarith

theorem cross_swap_pos (hD : cross n n' < 0) : cross (-n') n < 0 := by
  simp only [cross, Complex.neg_re, Complex.neg_im] at hD ⊢
  linarith

theorem cross_neg_neg (n n' : ℂ) : cross (-n) (-n') = cross n n' := by
  simp only [cross, Complex.neg_re, Complex.neg_im]
  ring

theorem conj_neg_mul (n z : ℂ) : conj (-n) * z = -(conj n * z) := by simp

theorem lowerSide_neg (n : ℂ) (b : ℝ) : lowerSide (-n) (-b) = upperSide n b :=
  (upperSide_eq_lowerSide n b).symm

theorem upperSide_neg (n : ℂ) (b : ℝ) : upperSide (-n) (-b) = lowerSide n b := by
  ext z
  simp [upperSide, lowerSide, -Complex.mul_re]

/-- An interior point of the line lies strictly between its ends. -/
theorem IsMarkedLine.between (hQ : IsPiece Q) {m : ℂ} (H : IsMarkedLine Q n b m s t) {x : ℂ}
    (hx : x ∈ interior Q) (hxb : (conj n * x).re = b) :
    (conj n * t).im < (conj n * x).im ∧ (conj n * x).im < (conj n * s).im := by
  have H' : IsMarkedLine Q n b m s t := H
  obtain ⟨hn, hm, hmb, hs, ht, hsb, htb, h1, h2⟩ := H
  have key : ∀ e ∈ frontier Q, (conj n * e).re = b →
      0 < ((conj n * e).im - (conj n * m).im) * ((conj n * x).im - (conj n * e).im) → False := by
    intro e he heb hpos
    set p := (conj n * e).im - (conj n * m).im
    set q := (conj n * x).im - (conj n * e).im
    have hpq : p + q ≠ 0 := fun h0 => by
      rw [show q = -p by linarith] at hpos
      nlinarith [mul_self_nonneg p]
    refine he.2 ?_
    have heq : e = (q / (p + q)) • m + (p / (p + q)) • x := by
      refine mul_left_cancel₀ (show conj n ≠ 0 by simpa using hn) ?_
      rw [mul_add, Complex.real_smul, Complex.real_smul, mul_left_comm, mul_left_comm (conj n)]
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.re_ofReal_mul,
        Complex.im_ofReal_mul, heb, hmb, hxb]
      · field_simp
        ring
      · field_simp
        simp only [p, q]
        ring
    rw [heq]
    have hsign : 0 < q / (p + q) ∧ 0 < p / (p + q) := by
      rcases mul_pos_iff.1 hpos with ⟨hp, hq⟩ | ⟨hp, hq⟩
      · exact ⟨div_pos hq (by linarith), div_pos hp (by linarith)⟩
      · exact ⟨div_pos_of_neg_of_neg hq (by linarith), div_pos_of_neg_of_neg hp (by linarith)⟩
    exact hQ.convex.interior hm hx hsign.1.le hsign.2.le (by field_simp; ring)
  have hne : ∀ e ∈ frontier Q, (conj n * e).re = b → (conj n * x).im ≠ (conj n * e).im :=
    fun e he heb h => he.2 ((mul_left_cancel₀ (show conj n ≠ 0 by simpa using hn)
      (Complex.ext (hxb.trans heb.symm) h)) ▸ hx)
  refine ⟨lt_of_le_of_ne (not_lt.1 fun h => key t ht htb ?_) (hne t ht htb).symm,
    lt_of_le_of_ne (not_lt.1 fun h => key s hs hsb ?_) (hne s hs hsb)⟩
  · nlinarith
  · nlinarith

/-- A point of the upper side comes after the lower end. -/
theorem IsMarkedLine.ccw_upper (H : IsMarkedLine Q n b o s t) {x : ℂ}
    (hx : b < (conj n * x).re) : Ccw o s t x :=
  ((H.neg.ccw_lower (by rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg hx) :
    Ccw o t x s)).rotate.rotate

/-- The same seen from any interior point. -/
theorem IsMarkedLine.ccw_upper_of_interior (hQ : IsPiece Q) {m z x : ℂ}
    (H : IsMarkedLine Q n b m s t) (hz : z ∈ interior Q) (hxf : x ∈ frontier Q)
    (hx : b < (conj n * x).re) : Ccw z s t x :=
  (ccw_iff_of_interior hQ.convex H.mem_interior hz H.upper_mem H.lower_mem hxf H.ne
    (fun e => hx.ne' (e ▸ H.lower_line)) fun e => hx.ne' (e ▸ H.upper_line)).1 (H.ccw_upper hx)

/-- Where the ends of crossing lines lie. -/
theorem ends_of_cross (hD : cross n n' < 0) (H : IsMarkedLine Q n b o s t)
    (H' : IsMarkedLine Q n' b' o s' t') :
    ((conj n * t').re < b ∧ b < (conj n * s').re) ∧
      ((conj n' * s).re < b' ∧ b' < (conj n' * t).re) := by
  constructor
  · have h1 := re_sub_mul_pos (o := o) hD (H'.lower_line.trans H'.mem_line.symm) H'.lower_lt.ne
    have h2 := re_sub_mul_pos (o := o) hD (H'.upper_line.trans H'.mem_line.symm) H'.lt_upper.ne'
    rw [H.mem_line] at h1 h2
    have := H'.lower_lt
    have := H'.lt_upper
    constructor <;> nlinarith
  · have hD' := cross_swap_pos hD
    have h1 := re_sub_mul_pos (o := o) hD' (H.lower_line.trans H.mem_line.symm) H.lower_lt.ne
    have h2 := re_sub_mul_pos (o := o) hD' (H.upper_line.trans H.mem_line.symm) H.lt_upper.ne'
    simp only [conj_neg_mul, Complex.neg_re, H'.mem_line] at h1 h2
    have := H.lower_lt
    have := H.lt_upper
    constructor <;> nlinarith

/-- A list sorted so that a property cannot begin again is the part with it and then the part
without. -/
theorem eq_filter_append {α : Type*} {r : α → α → Prop} (p : α → Bool) :
    ∀ {l : List α}, l.Pairwise r → (∀ a ∈ l, ∀ c ∈ l, r a c → p c = true → p a = true) →
      l = l.filter p ++ l.filter (fun a => !p a)
  | [], _, _ => rfl
  | a :: l, hl, hp => by
    obtain ⟨hal, hl⟩ := List.pairwise_cons.1 hl
    have ih := eq_filter_append p hl fun a ha c hc => hp a (.tail _ ha) c (.tail _ hc)
    cases hpa : p a
    · have hnone : l.filter p = [] := List.filter_eq_nil_iff.2 fun c hc hpc => by
        simpa [hpa] using hp a List.mem_cons_self c (.tail _ hc) (hal c hc) hpc
      rw [hnone, List.nil_append] at ih
      rw [List.filter_cons_of_neg (by simp [hpa]), List.filter_cons_of_pos (by simp [hpa]), hnone,
        List.nil_append, ← ih]
    · rw [List.filter_cons_of_pos (by simp [hpa]), List.filter_cons_of_neg (by simp [hpa]),
        List.cons_append, ← ih]

section Cross

variable (hD : cross n n' < 0) (H : IsMarkedLine Q n b o s t)
  (H' : IsMarkedLine Q n' b' o s' t')

include hD H H'

/-- The lower side of a line, arranged from its upper end, passes the lower end of a crossing
line. -/
theorem exists_halves_cross {α : Type*} (pos : α → ℂ) {V : List α}
    (hV : ∀ a ∈ V, (conj n * pos a).re < b ∧ (conj n' * pos a).re ≠ b')
    (hVs : V.Pairwise fun a c => Ccw o s (pos a) (pos c)) :
    ∃ A B : List α, V = A ++ B ∧ (∀ a ∈ A, (conj n' * pos a).re < b') ∧
      (∀ a ∈ B, b' < (conj n' * pos a).re) ∧
      (A.map pos ++ t' :: B.map pos).Pairwise (Ccw o s) := by
  obtain ⟨⟨ht'n, -⟩, hs', -⟩ := ends_of_cross hD H H'
  have hst' := H.ccw_lower ht'n
  have below : ∀ x : ℂ, (conj n * x).re < b → (conj n' * x).re < b' → Ccw o s x t' := by
    intro x hx hx'
    refine ccw_of_cross ((cross_pos_iff H.ne_zero).2 ?_) ((cross_pos_iff H'.ne_zero).2 ?_)
    · rw [H.upper_line, H.mem_line, sub_self, zero_mul, zero_sub]
      nlinarith [H.lt_upper]
    · rw [H'.lower_line, H'.mem_line, sub_self, mul_zero, sub_zero]
      nlinarith [H'.lower_lt]
  have above : ∀ x : ℂ, (conj n * x).re < b → b' < (conj n' * x).re → Ccw o s t' x := by
    intro x hx hx'
    refine ccw_of_cross ((cross_pos_iff H.ne_zero).2 ?_) ((cross_pos_iff H'.ne_zero).2 ?_)
    · rw [H.upper_line, H.mem_line, sub_self, zero_mul, zero_sub]
      nlinarith [H.lt_upper]
    · rw [H'.lower_line, H'.mem_line, sub_self, zero_mul, zero_sub]
      nlinarith [H'.lower_lt]
  have := eq_filter_append (fun a => decide ((conj n' * pos a).re < b')) hVs
    fun a ha c hc hac hc' => by
      simp only [decide_eq_true_eq] at hc' ⊢
      refine (hV a ha).2.lt_or_gt.resolve_right fun hgt => ?_
      exact ((below _ (hV c hc).1 hc').trans (above _ (hV a ha).1 hgt)).asymm hac
  refine ⟨_, _, this, fun a ha => of_decide_eq_true (List.mem_filter.1 ha).2, fun a ha => ?_,
    List.pairwise_append.2 ⟨List.pairwise_map.2 (hVs.filter _), List.pairwise_cons.2
      ⟨?_, List.pairwise_map.2 (hVs.filter _)⟩, ?_⟩⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
    exact h2.lt_of_ne (hV a h1).2.symm
  · rintro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
    exact above _ (hV a h1).1 (h2.lt_of_ne (hV a h1).2.symm)
  · intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    have hxt := below _ (hV a h1).1 (of_decide_eq_true h2)
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hxt
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
      obtain ⟨h3, h4⟩ := List.mem_filter.1 hc
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h4
      exact hxt.trans (above _ (hV c h3).1 (h4.lt_of_ne (hV c h3).2.symm))

/-- **The order round two crossing lines.** -/
theorem isCcwList_cross {α : Type*} (pos : α → ℂ) {V W : List α}
    (hV : ∀ a ∈ V, (conj n * pos a).re < b ∧ (conj n' * pos a).re ≠ b')
    (hW : ∀ a ∈ W, b < (conj n * pos a).re ∧ (conj n' * pos a).re ≠ b')
    (hord : IsCcwList o id (s :: (V.map pos ++ t :: W.map pos))) :
    ∃ P₁ P₂ P₃ P₄ : List α, V = P₁ ++ P₂ ∧ W = P₃ ++ P₄ ∧
      (∀ a ∈ P₁, (conj n' * pos a).re < b') ∧ (∀ a ∈ P₂, b' < (conj n' * pos a).re) ∧
      (∀ a ∈ P₃, b' < (conj n' * pos a).re) ∧ (∀ a ∈ P₄, (conj n' * pos a).re < b') ∧
      IsCcwList o id (s :: ((P₁.map pos ++ t' :: P₂.map pos) ++
        t :: (P₃.map pos ++ s' :: P₄.map pos))) := by
  have hs := List.pairwise_append.1 (List.triplewise_cons.1 hord).1
  have ht := List.triplewise_cons.1
    (IsCcwList.append_comm (U := s :: V.map pos) (V := t :: W.map pos) hord :
      IsCcwList o id (t :: (W.map pos ++ s :: V.map pos)))
  obtain ⟨P₁, P₂, hV', h1, h2, hA⟩ :=
    exists_halves_cross hD H H' pos hV (List.pairwise_map.1 hs.1)
  obtain ⟨P₃, P₄, hW', h3, h4, hB⟩ := exists_halves_cross
    (by rwa [cross_neg_neg]) H.neg H'.neg pos
    (fun a ha => ⟨by rw [conj_neg_mul, Complex.neg_re]; exact neg_lt_neg (hW a ha).1,
      by rw [conj_neg_mul, Complex.neg_re, neg_inj.ne]; exact (hW a ha).2⟩)
    (List.pairwise_map.1 (List.pairwise_append.1 ht.1).1)
  obtain ⟨⟨ht'n, hs'n⟩, -⟩ := ends_of_cross hD H H'
  have hup : ∀ y ∈ P₃.map pos ++ s' :: P₄.map pos, b < (conj n * y).re := by
    intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact (hW a (hW' ▸ List.mem_append_left _ ha)).1
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact hs'n
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        exact (hW a (hW' ▸ List.mem_append_right _ ha)).1
  have hlow : ∀ x ∈ P₁.map pos ++ t' :: P₂.map pos, (conj n * x).re < b := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact (hV a (hV' ▸ List.mem_append_left _ ha)).1
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ht'n
      · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        exact (hV a (hV' ▸ List.mem_append_right _ ha)).1
  have hupper := (List.triplewise_cons.1 (IsCcwList.append_comm
    (U := t :: (P₃.map pos ++ s' :: P₄.map pos)) (V := [s]) (IsCcwList.of_pairwise (pos := id)
      (List.pairwise_append.2 ⟨hB, List.pairwise_singleton _ _, fun y hy z hz => by
        obtain rfl := List.mem_singleton.1 hz
        exact (H.ccw_upper (hup y hy)).rotate⟩)))).1
  have flip : ∀ a, (conj (-n') * pos a).re < -b' ↔ b' < (conj n' * pos a).re := fun a => by
    rw [conj_neg_mul, Complex.neg_re, neg_lt_neg_iff]
  have flip' : ∀ a, -b' < (conj (-n') * pos a).re ↔ (conj n' * pos a).re < b' := fun a => by
    rw [conj_neg_mul, Complex.neg_re, neg_lt_neg_iff]
  refine ⟨P₁, P₂, P₃, P₄, hV', hW', h1, h2, fun a ha => (flip a).1 (h3 a ha),
    fun a ha => (flip' a).1 (h4 a ha),
    IsCcwList.of_pairwise (pos := id) (List.pairwise_append.2 ⟨hA, hupper, fun x hx y hy => ?_⟩)⟩
  rcases List.mem_cons.1 hy with rfl | hy
  · exact H.ccw_lower (hlow x hx)
  · exact (H.ccw_lower (hlow x hx)).trans (H.ccw_upper (hup y hy))

end Cross

/-- **The order round a line and a second one on its lower side.** -/
theorem isCcwList_row (hQ : IsPiece Q) {m : ℂ} (H : IsMarkedLine Q n b m s t)
    (H' : IsMarkedLine Q n' b' o s' t') (hs' : (conj n * s').re < b)
    (ho : (conj n * o).re < b) (hup : ∀ z ∈ Q, b ≤ (conj n * z).re → b' < (conj n' * z).re)
    {α : Type*} (pos : α → ℂ) {V W : List α}
    (hV : ∀ a ∈ V, pos a ∈ frontier Q ∧ (conj n * pos a).re < b ∧ (conj n' * pos a).re ≠ b')
    (hW : ∀ a ∈ W, pos a ∈ frontier Q ∧ b < (conj n * pos a).re)
    (hord : IsCcwList o id (s :: (V.map pos ++ t :: W.map pos))) :
    ∃ P₁ P₂ P₃ : List α, V = P₃ ++ P₁ ++ P₂ ∧
      (∀ a ∈ P₁, (conj n' * pos a).re < b') ∧ (∀ a ∈ P₂, b' < (conj n' * pos a).re) ∧
      (∀ a ∈ P₃, b' < (conj n' * pos a).re) ∧
      IsCcwList o id (s :: ((P₃.map pos ++ s' :: (P₁.map pos ++ t' :: P₂.map pos)) ++
        t :: W.map pos)) := by
  classical
  have hsu := hup s (hQ.frontier_subset H.upper_mem) H.upper_line.ge
  have htu := hup t (hQ.frontier_subset H.lower_mem) H.lower_line.ge
  -- the four ends
  have c1 : Ccw o s' t' t := H'.ccw_upper htu
  have c2 : Ccw o s' t' s := H'.ccw_upper hsu
  have c3 : Ccw o s' t s := by
    refine Or.inr (.inl ⟨(cross_pos_iff H.ne_zero).2 ?_, (cross_pos_iff H'.ne_zero).2 ?_⟩)
    · rw [H.lower_line, H.upper_line]
      nlinarith [H.lower_lt.trans H.lt_upper]
    · rw [H'.upper_line, H'.mem_line, sub_self, mul_zero, sub_zero]
      nlinarith [H'.lt_upper]
  have hends : IsCcwList o id [s, s', t', t] :=
    IsCcwList.append_comm (U := [s', t', t]) (V := [s]) (IsCcwList.of_pairwise (pos := id)
      (b := s') (t := [t', t, s]) (by simp [c1, c2, c3]))
  have he := (List.triplewise_cons.1 hends).1
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, id, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true] at he
  obtain ⟨⟨hst', hs't⟩, ht't⟩ := he
  have hsp := List.pairwise_append.1 (List.triplewise_cons.1 hord).1
  have below : ∀ x : ℂ, (conj n' * x).re < b' → Ccw o s s' x ∧ Ccw o s x t' := fun x hx =>
    ⟨((H'.ccw_lower hx).trans c2).rotate.rotate, ((H'.ccw_lower hx).trans' c2).rotate.rotate⟩
  have tot : ∀ a ∈ V, Ccw o s (pos a) s' ∨ Ccw o s s' (pos a) := fun a ha =>
    CcwVec.total (not_sameRay hQ.convex H'.mem_interior H.upper_mem (hV a ha).1
        fun e => (hV a ha).2.1.ne (e ▸ H.upper_line))
      (not_sameRay hQ.convex H'.mem_interior (hV a ha).1 H'.upper_mem
        fun e => (hV a ha).2.2 (e ▸ H'.upper_line))
      (not_sameRay hQ.convex H'.mem_interior H.upper_mem H'.upper_mem
        fun e => hs'.ne (e ▸ H.upper_line))
  have after : ∀ a ∈ V, Ccw o s s' (pos a) → b' < (conj n' * pos a).re →
      Ccw o s t' (pos a) := by
    intro a ha h1 h2
    rcases CcwVec.total (u := s - o) (v := t' - o) (w := pos a - o)
      (not_sameRay hQ.convex H'.mem_interior H.upper_mem H'.lower_mem
        fun e => hsu.ne' (e ▸ H'.lower_line))
      (not_sameRay hQ.convex H'.mem_interior H'.lower_mem (hV a ha).1
        fun e => (hV a ha).2.2 (e ▸ H'.lower_line))
      (not_sameRay hQ.convex H'.mem_interior H.upper_mem (hV a ha).1
        fun e => (hV a ha).2.1.ne (e ▸ H.upper_line)) with h | h
    · exact h
    · exact absurd (h1.trans' h) (H'.ccw_upper h2).asymm
  have first := eq_filter_append (fun a => decide (Ccw o s (pos a) s'))
    (List.pairwise_map.1 hsp.1) fun a ha c hc hac hc' => by
      simp only [decide_eq_true_eq] at hc' ⊢
      exact Ccw.trans hac hc'
  set P₃ := V.filter fun a => decide (Ccw o s (pos a) s')
  set R := V.filter fun a => !decide (Ccw o s (pos a) s')
  have hR : ∀ a ∈ R, a ∈ V ∧ Ccw o s s' (pos a) := fun a ha => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    exact ⟨h1, (tot a h1).resolve_left (by simpa using h2)⟩
  have second := eq_filter_append (fun a => decide ((conj n' * pos a).re < b'))
    ((List.pairwise_map.1 hsp.1).filter fun a => !decide (Ccw o s (pos a) s'))
    fun a ha c hc hac hc' => by
      simp only [decide_eq_true_eq] at hc' ⊢
      obtain ⟨haV, ha'⟩ := hR a ha
      refine (hV a haV).2.2.lt_or_gt.resolve_right fun hgt => ?_
      exact ((below _ hc').2.trans (after a haV ha' hgt)).asymm hac
  set P₁ := R.filter fun a => decide ((conj n' * pos a).re < b')
  set P₂ := R.filter fun a => !decide ((conj n' * pos a).re < b')
  have hP1 : ∀ a ∈ P₁, a ∈ R ∧ (conj n' * pos a).re < b' := fun a ha =>
    ⟨(List.mem_filter.1 ha).1, of_decide_eq_true (List.mem_filter.1 ha).2⟩
  have hP2 : ∀ a ∈ P₂, a ∈ R ∧ b' < (conj n' * pos a).re := fun a ha => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 ha
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at h2
    exact ⟨h1, h2.lt_of_ne (hV a (hR a h1).1).2.2.symm⟩
  have hP3 : ∀ a ∈ P₃, a ∈ V ∧ Ccw o s (pos a) s' := fun a ha =>
    ⟨(List.mem_filter.1 ha).1, of_decide_eq_true (List.mem_filter.1 ha).2⟩
  have hV3 : ∀ a ∈ P₃, b' < (conj n' * pos a).re := fun a ha =>
    (hV a (hP3 a ha).1).2.2.lt_or_gt.resolve_left fun hlt =>
      (below _ hlt).1.asymm (hP3 a ha).2
  refine ⟨P₁, P₂, P₃, by rw [List.append_assoc, ← second, ← first], fun a ha => (hP1 a ha).2,
    fun a ha => (hP2 a ha).2, hV3, IsCcwList.of_pairwise (pos := id) ?_⟩
  have hin : ∀ x ∈ P₃.map pos ++ s' :: (P₁.map pos ++ t' :: P₂.map pos), Ccw o s x t := by
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
    · exact (hP3 a ha).2.trans hs't
    · exact hs't
    · exact (below _ (hP1 a ha).2).2.trans ht't
    · exact ht't
    · exact hsp.2.2 _ (List.mem_map_of_mem (hR a (hP2 a ha).1).1) _ List.mem_cons_self
  refine List.pairwise_append.2 ⟨?_, hsp.2.1, fun x hx y hy => ?_⟩
  · have hVp := List.pairwise_map.1 hsp.1
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 (hVp.filter _), List.pairwise_cons.2 ⟨?_,
      List.pairwise_append.2 ⟨List.pairwise_map.2 ((hVp.filter _).filter _), List.pairwise_cons.2
        ⟨?_, List.pairwise_map.2 ((hVp.filter _).filter _)⟩, ?_⟩⟩, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_cons, List.mem_map] at hx
      rcases hx with ⟨a, ha, rfl⟩ | rfl | ⟨a, ha, rfl⟩
      · exact (below _ (hP1 a ha).2).1
      · exact hst'
      · exact (hR a (hP2 a ha).1).2
    · rintro x hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      exact after a (hR a (hP2 a ha).1).1 (hR a (hP2 a ha).1).2 (hP2 a ha).2
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (below _ (hP1 a ha).2).2
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hy
        exact (below _ (hP1 a ha).2).2.trans
          (after c (hR c (hP2 c hc).1).1 (hR c (hP2 c hc).1).2 (hP2 c hc).2)
    · intro x hx y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      simp only [List.mem_append, List.mem_cons, List.mem_map] at hy
      rcases hy with rfl | ⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩
      · exact (hP3 a ha).2
      · exact (hP3 a ha).2.trans (below _ (hP1 c hc).2).1
      · exact (hP3 a ha).2.trans hst'
      · exact (hP3 a ha).2.trans (hR c (hP2 c hc).1).2
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact hin x hx
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
      exact (hin x hx).trans (H.ccw_upper_of_interior hQ H'.mem_interior (hW a ha).1 (hW a ha).2)

end BordismPresentation.StringNets
