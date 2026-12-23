/-
Isolated chords of a chord diagram, drawn as straight segments in the disc.
-/
import Canon.Lemmas.Checks.ChordDiagram.GaussCode
import Canon.Lemmas.ChordDiagram.Deframe

/-!
# Isolated chords in a drawing

An isolated chord of a chord diagram on one circle is a chord that does not intersect any other
chord. Here the chords are drawn as straight segments that join their ends in the unit disc, and
`ChordDiagram.OnCircles.HasIsolatedChord` is shown to say that one of these segments is disjoint
from all the others.

## Main results

* `Checks.Chords.disjoint_segment_circleExp_iff`: when two chords of the unit circle are disjoint.
* `Checks.Chords.hasIsolatedChord_diagram_iff`: isolated chords in a drawing.
-/

open ChordDiagram
open scoped ComplexConjugate

namespace Checks.Chords

/-! ### Straight chords of the unit circle -/

/-- The side of the line through `a` and `b` on which `z` lies, as a real number. -/
noncomputable def side (a b z : ℂ) : ℝ :=
  (conj (b - a) * (z - a)).im

/-- The side of a point of the unit circle in terms of angles. -/
theorem side_circleExp (α β θ : ℝ) :
    side (Circle.exp α) (Circle.exp β) (Circle.exp θ) =
      4 * Real.sin ((β - α) / 2) * Real.sin ((θ - α) / 2) * Real.sin ((θ - β) / 2) := by
  have h1 : side (Circle.exp α) (Circle.exp β) (Circle.exp θ) =
      Real.sin (θ - β) + Real.sin (β - α) - Real.sin (θ - α) := by
    simp only [side, Circle.coe_exp, Complex.exp_mul_I, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im,
      Complex.mul_re, Complex.I_re, Complex.I_im, Real.sin_sub]
    nlinarith [Real.sin_sq_add_cos_sq α]
  obtain ⟨x, hx⟩ : ∃ x, x = (θ - β) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = (β - α) / 2 := ⟨_, rfl⟩
  rw [h1, ← hx, ← hy, show θ - β = 2 * x by rw [hx]; ring, show β - α = 2 * y by rw [hy]; ring,
    show θ - α = 2 * (x + y) by rw [hx, hy]; ring, mul_div_cancel_left₀ _ two_ne_zero,
    Real.sin_two_mul, Real.sin_two_mul, Real.sin_two_mul, Real.sin_add, Real.cos_add]
  linear_combination -2 * Real.sin x * Real.cos x * Real.sin_sq_add_cos_sq y -
    2 * Real.sin y * Real.cos y * Real.sin_sq_add_cos_sq x

/-- The side is an affine function of the point. -/
theorem side_combo (a b z w : ℂ) {s t : ℝ} (h : s + t = 1) :
    side a b (s • z + t • w) = s * side a b z + t * side a b w := by
  obtain rfl : s = 1 - t := by linarith
  simp only [side, Complex.real_smul, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- A point of the disc on the line through two points of the unit circle lies between them. -/
theorem mem_segment_of_side_eq_zero {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b)
    (hz : ‖z‖ ≤ 1) (h : side a b z = 0) : z ∈ segment ℝ a b := by
  have hn : Complex.normSq (b - a) ≠ 0 := by
    rw [Ne, Complex.normSq_eq_zero, sub_eq_zero]
    exact fun h => hab h.symm
  have hpos : 0 < Complex.normSq (b - a) := lt_of_le_of_ne (Complex.normSq_nonneg _) hn.symm
  obtain ⟨s, hs⟩ : ∃ s : ℝ, z = a + s • (b - a) := by
    refine ⟨(conj (b - a) * (z - a)).re / Complex.normSq (b - a), ?_⟩
    have h1 : conj (b - a) * (z - a) = ((conj (b - a) * (z - a)).re : ℂ) :=
      Complex.ext rfl (by rw [Complex.ofReal_im]; exact h)
    have hn' : (Complex.normSq (b - a) : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [Complex.real_smul, Complex.ofReal_div, ← h1]
    field_simp
    rw [← Complex.mul_conj (b - a)]
    ring
  have h1 : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have h2 : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, ha, one_pow]
  have h3 : Complex.normSq b = 1 := by rw [Complex.normSq_eq_norm_sq, hb, one_pow]
  have h4 : Complex.normSq z = 1 + (s ^ 2 - s) * Complex.normSq (b - a) := by
    rw [hs]
    rw [Complex.normSq_apply] at h2 h3
    simp only [Complex.normSq_apply, Complex.real_smul, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
      Complex.sub_im]
    linear_combination (1 - s) * h2 + s * h3
  have h5 : s ^ 2 - s ≤ 0 := by
    by_contra h6
    push Not at h6
    nlinarith
  have h6 : 0 ≤ s ∧ s ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  exact ⟨1 - s, s, by linarith, h6.1, by ring, by rw [hs, sub_smul, one_smul, smul_sub]; ring⟩

/-- **When two chords of the unit circle are disjoint.** Going round the circle from one end of a
chord, both ends of the other chord come before its second end, or both come after it. -/
theorem disjoint_segment_circleExp_iff {α β γ δ : ℝ} (hβ : β ∈ Set.Ioo α (α + 2 * Real.pi))
    (hγ : γ ∈ Set.Ioo α (α + 2 * Real.pi)) (hδ : δ ∈ Set.Ioo α (α + 2 * Real.pi)) (hγβ : γ ≠ β)
    (hδβ : δ ≠ β) :
    Disjoint (segment ℝ (Circle.exp α : ℂ) (Circle.exp β))
      (segment ℝ (Circle.exp γ : ℂ) (Circle.exp δ)) ↔ (γ < β ↔ δ < β) := by
  have hpos : ∀ {θ : ℝ}, θ ∈ Set.Ioo α (α + 2 * Real.pi) → 0 < Real.sin ((θ - α) / 2) :=
    fun h => Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])
  have hneg : ∀ {θ : ℝ}, θ ∈ Set.Ioo α (α + 2 * Real.pi) → θ < β →
      side (Circle.exp α) (Circle.exp β) (Circle.exp θ) < 0 := fun {θ} h hθ => by
    rw [side_circleExp]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos four_pos (hpos hβ)) (hpos h))
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [h.1, hβ.2]))
  have hpos' : ∀ {θ : ℝ}, θ ∈ Set.Ioo α (α + 2 * Real.pi) → β < θ →
      0 < side (Circle.exp α) (Circle.exp β) (Circle.exp θ) := fun {θ} h hθ => by
    rw [side_circleExp]
    exact mul_pos (mul_pos (mul_pos four_pos (hpos hβ)) (hpos h))
      (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [h.2, hβ.1]))
  have hzero : ∀ z ∈ segment ℝ (Circle.exp α : ℂ) (Circle.exp β),
      side (Circle.exp α) (Circle.exp β) z = 0 := by
    rintro _ ⟨s, t, -, -, hst, rfl⟩
    rw [side_combo _ _ _ _ hst, side_circleExp, side_circleExp]
    simp
  constructor
  · -- on different sides of a chord: the line between them meets it
    have key : ∀ {γ δ : ℝ}, γ ∈ Set.Ioo α (α + 2 * Real.pi) → δ ∈ Set.Ioo α (α + 2 * Real.pi) →
        γ < β → β < δ → ¬ Disjoint (segment ℝ (Circle.exp α : ℂ) (Circle.exp β))
          (segment ℝ (Circle.exp γ : ℂ) (Circle.exp δ)) := by
      intro γ δ hγ hδ h1 h2 h3
      have h4 := hneg hγ h1
      have h5 := hpos' hδ h2
      set g := side (Circle.exp α) (Circle.exp β) (Circle.exp γ)
      set d := side (Circle.exp α) (Circle.exp β) (Circle.exp δ)
      have h6 : 0 < d - g := by linarith
      have h7 : d / (d - g) + -g / (d - g) = 1 := by field_simp; ring
      have hz : (d / (d - g)) • (Circle.exp γ : ℂ) + (-g / (d - g)) • (Circle.exp δ : ℂ) ∈
          segment ℝ (Circle.exp γ : ℂ) (Circle.exp δ) :=
        ⟨_, _, (div_pos h5 h6).le, (div_pos (neg_pos.2 h4) h6).le, h7, rfl⟩
      refine Set.disjoint_left.1 h3 (mem_segment_of_side_eq_zero (Circle.norm_coe _)
        (Circle.norm_coe _) ?_ ?_ ?_) hz
      · intro h8
        obtain ⟨z, hz⟩ := Circle.exp_eq_exp.1 (Circle.ext h8)
        have h9 : (-1 : ℝ) < z := by
          by_contra! h
          nlinarith [hβ.1, hβ.2, Real.pi_pos]
        have h10 : (z : ℝ) < 0 := by
          by_contra! h
          nlinarith [hβ.1, hβ.2, Real.pi_pos]
        have h11 : -1 < z := by exact_mod_cast h9
        have h12 : z < 0 := by exact_mod_cast h10
        omega
      · have h8 : segment ℝ (Circle.exp γ : ℂ) (Circle.exp δ) ⊆ Metric.closedBall 0 1 :=
          (convex_closedBall (0 : ℂ) 1).segment_subset (by simp) (by simp)
        simpa using h8 hz
      · rw [side_combo _ _ _ _ h7]
        show d / (d - g) * g + -g / (d - g) * d = 0
        ring
    intro h
    by_contra h1
    rcases lt_or_gt_of_ne hγβ with h2 | h2 <;> rcases lt_or_gt_of_ne hδβ with h3 | h3
    · exact h1 (iff_of_true h2 h3)
    · exact key hγ hδ h2 h3 h
    · rw [segment_symm ℝ (Circle.exp γ : ℂ)] at h
      exact key hδ hγ h3 h2 h
    · exact h1 (iff_of_false h2.not_gt h3.not_gt)
  · intro h
    rw [Set.disjoint_left]
    rintro z hz ⟨s, t, hs, ht, hst, rfl⟩
    have h1 := hzero _ hz
    rw [side_combo _ _ _ _ hst] at h1
    rcases lt_or_gt_of_ne hγβ with h2 | h2
    · have h3 := hneg hγ h2
      have h4 := hneg hδ (h.1 h2)
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        linarith
      · nlinarith
    · have h3 := hpos' hγ h2
      have h4 := hpos' hδ (lt_of_le_of_ne (not_lt.1 fun h5 => h2.not_gt (h.2 h5)) hδβ.symm)
      rcases hs.eq_or_lt with rfl | hs
      · obtain rfl : t = 1 := by linarith
        linarith
      · nlinarith

/-! ### Isolated chords -/

/-- The straight segment in the plane that joins the two ends of a chord of the unit circle. -/
def straight (x : Sym2 (Fin 1 × Circle)) : Set ℂ :=
  convexHull ℝ {z | ∃ p ∈ x, z = p.2}

/-- The segment of a chord with given ends. -/
theorem straight_mk (p q : Fin 1 × Circle) : straight s(p, q) = segment ℝ (p.2 : ℂ) q.2 := by
  rw [← convexHull_pair, straight]
  congr 1
  ext z
  simp [Sym2.mem_iff]

/-- The position of the first end of a chord may be taken as the start of the trip round the
circle. -/
theorem IsTurn.mem_Ioo {l : List (ℝ × ℕ)} (h : IsTurn (l.map Prod.fst)) {A B C : List (ℝ × ℕ)}
    {p q : ℝ × ℕ} (hl : l = A ++ p :: (B ++ q :: C)) :
    q.1 ∈ Set.Ioo p.1 (p.1 + 2 * Real.pi) ∧ (∀ r ∈ B, r.1 ∈ Set.Ioo p.1 q.1) ∧
      (∀ r ∈ C, r.1 ∈ Set.Ioo q.1 (p.1 + 2 * Real.pi)) ∧
      ∀ r ∈ A, r.1 + 2 * Real.pi ∈ Set.Ioo q.1 (p.1 + 2 * Real.pi) := by
  subst hl
  have h1 := List.pairwise_append.1 (List.pairwise_map.1 h.1)
  have h2 := List.pairwise_cons.1 h1.2.1
  have h3 := List.pairwise_append.1 h2.2
  have h4 := List.pairwise_cons.1 h3.2.1
  have h5 : ∀ x ∈ A ++ p :: (B ++ q :: C), ∀ y ∈ A ++ p :: (B ++ q :: C),
      x.1 < y.1 + 2 * Real.pi := fun x hx y hy =>
    h.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
  refine ⟨⟨h2.1 q (by simp), h5 _ (by simp) _ (by simp)⟩, fun r hr =>
    ⟨h2.1 r (by simp [hr]), h3.2.2 r hr q (by simp)⟩, fun r hr =>
    ⟨h4.1 r hr, h5 _ (by simp [hr]) _ (by simp)⟩, fun r hr =>
    ⟨h5 _ (by simp) _ (by simp [hr]), by linarith [h1.2.2 r hr p (by simp)]⟩⟩

/-- What is read between `p` and `q` is not read elsewhere. -/
theorem IsTurn.notMem {l : List (ℝ × ℕ)} (h : IsTurn (l.map Prod.fst)) {A B C : List (ℝ × ℕ)}
    {p q r : ℝ × ℕ} (hl : l = A ++ p :: (B ++ q :: C)) (hr : r ∈ A ∨ r ∈ C) : r ∉ B := fun h1 => by
  obtain ⟨-, hB, hC, hA⟩ := h.mem_Ioo hl
  rcases hr with h2 | h2
  · linarith [(hA r h2).2, (hB r h1).1]
  · linarith [(hC r h2).1, (hB r h1).2]

/-- In a drawing read as `A p B q C`, where `p` and `q` are the ends of one chord, another chord is
disjoint from this one exactly when both its ends or none of them are read in `B`. -/
theorem IsReadAlong.disjoint_straight_iff {S : Chords (Fin 1 × Circle)} {l : Fin 1 → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) {A B C : List (ℝ × ℕ)} {p q r r' : ℝ × ℕ}
    (hl : l 0 = A ++ p :: (B ++ q :: C)) (hr : r ∈ A ++ (B ++ C)) (hr' : r' ∈ A ++ (B ++ C)) :
    Disjoint (straight s(place ((0 : Fin 1), p.1), place (0, q.1)))
      (straight s(place ((0 : Fin 1), r.1), place (0, r'.1))) ↔ (r ∈ B ↔ r' ∈ B) := by
  obtain ⟨hq, hB, hC, hA⟩ := (h.isTurn 0).mem_Ioo hl
  -- the angle of an end, counted from the first end `p`
  have key : ∀ r ∈ A ++ (B ++ C), ∃ t ∈ Set.Ioo p.1 (p.1 + 2 * Real.pi),
      Circle.exp t = Circle.exp r.1 ∧ t ≠ q.1 ∧ (t < q.1 ↔ r ∈ B) := fun r hr => by
    rcases List.mem_append.1 hr with h1 | h1
    · exact ⟨r.1 + 2 * Real.pi, ⟨hq.1.trans (hA r h1).1, (hA r h1).2⟩, by simp [Circle.exp_add],
        (hA r h1).1.ne', iff_of_false (hA r h1).1.not_gt ((h.isTurn 0).notMem hl (.inl h1))⟩
    rcases List.mem_append.1 h1 with h1 | h1
    · exact ⟨r.1, ⟨(hB r h1).1, (hB r h1).2.trans hq.2⟩, rfl, (hB r h1).2.ne,
        iff_of_true (hB r h1).2 h1⟩
    · exact ⟨r.1, ⟨hq.1.trans (hC r h1).1, (hC r h1).2⟩, rfl, (hC r h1).1.ne',
        iff_of_false (hC r h1).1.not_gt ((h.isTurn 0).notMem hl (.inr h1))⟩
  obtain ⟨t, ht, hte, htq, htB⟩ := key r hr
  obtain ⟨t', ht', hte', htq', htB'⟩ := key r' hr'
  rw [straight_mk, straight_mk, ← htB, ← htB', ← disjoint_segment_circleExp_iff hq ht ht' htq htq',
    hte, hte']
  rfl

/-- The other chords have other names, and are read in `A`, `B` and `C`. -/
theorem IsReadAlong.exists_of_ne {S : Chords (Fin 1 × Circle)} {l : Fin 1 → List (ℝ × ℕ)}
    (h : S.IsReadAlong l) {A B C : List (ℝ × ℕ)} {p q : ℝ × ℕ}
    (hl : l 0 = A ++ p :: (B ++ q :: C)) (hpq : p.2 = q.2) :
    s(place ((0 : Fin 1), p.1), place (0, q.1)) ∈ S.pairs ∧
      ∀ y ∈ S.pairs, y ≠ s(place ((0 : Fin 1), p.1), place (0, q.1)) →
        ∃ r ∈ A ++ (B ++ C), ∃ r' ∈ A ++ (B ++ C), r.2 = r'.2 ∧
          y = s(place (0, r.1), place (0, r'.1)) := by
  have hp : p ∈ l 0 := by simp [hl]
  have hq : q ∈ l 0 := by simp [hl]
  have hne : ((0 : Fin 1), p) ≠ (0, q) := fun h1 =>
    ((h.isTurn 0).mem_Ioo hl).1.1.ne (congrArg (fun z => z.2.1) h1)
  refine ⟨h.mem_pairs_iff.2 ⟨0, p, hp, 0, q, hq, hne, hpq, rfl⟩, fun y hy hyx => ?_⟩
  obtain ⟨c, r, hr, c', r', hr', hrr, hn, rfl⟩ := h.mem_pairs_iff.1 hy
  obtain rfl : c = 0 := Subsingleton.elim _ _
  obtain rfl : c' = 0 := Subsingleton.elim _ _
  have hpr : p.2 ≠ r.2 := fun h1 => hyx <| by
    rcases h.eq_or_eq hp hq hr hne hpq h1 with h2 | h2 <;>
      rcases h.eq_or_eq hp hq hr' hne hpq (h1.trans hn) with h3 | h3
    · exact absurd (h2.trans h3.symm) hrr
    · obtain rfl : r = p := congrArg Prod.snd h2
      obtain rfl : r' = q := congrArg Prod.snd h3
      rfl
    · obtain rfl : r = q := congrArg Prod.snd h2
      obtain rfl : r' = p := congrArg Prod.snd h3
      exact Sym2.eq_swap
    · exact absurd (h2.trans h3.symm) hrr
  have hmem : ∀ {r}, r ∈ l 0 → p.2 ≠ r.2 → r ∈ A ++ (B ++ C) := fun {r} hr h1 => by
    have h2 : r ≠ p := fun h => h1 (h ▸ rfl)
    have h3 : r ≠ q := fun h => h1 (h ▸ hpq)
    simpa [hl, h2, h3] using hr
  exact ⟨r, hmem hr hpr, r', hmem hr' (hn ▸ hpr), hn, rfl⟩

/-- **Isolated chords.** A chord diagram on one circle has an isolated chord exactly when, in a
drawing with straight chords, some chord does not intersect any other chord. -/
theorem hasIsolatedChord_diagram_iff {S : Chords (Fin 1 × Circle)} :
    S.diagram.HasIsolatedChord ↔
      ∃ x ∈ S.pairs, ∀ y ∈ S.pairs, y ≠ x → Disjoint (straight x) (straight y) := by
  have hcount : ∀ {w : Fin 1 → List ℕ}, IsCode w → ∀ b ∈ w 0, (w 0).count b = 2 :=
    fun hw b hb => by simpa using hw 0 b hb
  constructor
  · intro h
    obtain ⟨w, hwD, c, a, s, v, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.1 h
    obtain ⟨hw, hD⟩ := OnCircles.exists_mk_of_mem hwD
    obtain ⟨l, hlw, hl⟩ := (diagram_eq_mk_iff hw).1 hD.symm
    obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain ⟨p, t, hlp, rfl, ht⟩ := List.map_eq_cons_iff.1 ((hlw 0).trans hc)
    obtain ⟨B, t', rfl, rfl, ht'⟩ := List.map_eq_append_iff.1 ht
    obtain ⟨q, C, rfl, hq, rfl⟩ := List.map_eq_cons_iff.1 ht'
    obtain ⟨hx, hy⟩ := hl.exists_of_ne (A := []) hlp hq.symm
    refine ⟨_, hx, fun y hyS hne => ?_⟩
    obtain ⟨r, hr, r', hr', hn, rfl⟩ := hy y hyS hne
    rw [hl.disjoint_straight_iff (A := []) hlp hr hr']
    -- the names read in `B` are read there twice
    have key : ∀ {r r' : ℝ × ℕ}, r' ∈ [] ++ (B ++ C) → r.2 = r'.2 → r ∈ B → r' ∈ B :=
      fun {r r'} hr' hn hrB => by
        by_contra h1
        have h2 : r' ∈ C := by simpa [h1] using hr'
        have h3 := hcount hw r.2 (by rw [hc]; simp [hrB, List.mem_map_of_mem])
        have h4 := hs _ (List.mem_map_of_mem hrB)
        have h5 : 0 < (C.map Prod.snd).count r.2 :=
          List.count_pos_iff.2 (hn ▸ List.mem_map_of_mem h2)
        rw [hc] at h3
        simp only [List.count_cons, List.count_append] at h3
        omega
    exact ⟨key hr' hn, key hr hn.symm⟩
  · rintro ⟨x, hx, hS⟩
    obtain ⟨w, hw, hD⟩ := S.diagram.exists_mk
    obtain ⟨l, hlw, hl⟩ := (diagram_eq_mk_iff hw).1 hD
    -- the two ends of the chord, in the order in which they are read
    obtain ⟨A, p, B, q, C, hlp, hpq, rfl⟩ : ∃ (A : List (ℝ × ℕ)) (p : ℝ × ℕ) (B : List (ℝ × ℕ))
        (q : ℝ × ℕ) (C : List (ℝ × ℕ)), l 0 = A ++ p :: (B ++ q :: C) ∧ p.2 = q.2 ∧
        x = s(place (0, p.1), place (0, q.1)) := by
      obtain ⟨c, r, hr, c', r', hr', hrr, hn, rfl⟩ := hl.mem_pairs_iff.1 hx
      obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain rfl : c' = 0 := Subsingleton.elim _ _
      obtain ⟨A, D, hAD⟩ := List.append_of_mem hr
      rw [hAD] at hr'
      rcases List.mem_append.1 hr' with h1 | h1
      · obtain ⟨A', B, rfl⟩ := List.append_of_mem h1
        exact ⟨A', r', B, r, D, by simp [hAD], hn.symm, Sym2.eq_swap⟩
      · rcases List.mem_cons.1 h1 with h1 | h1
        · exact absurd (by rw [h1]) hrr
        · obtain ⟨B, C, rfl⟩ := List.append_of_mem h1
          exact ⟨A, r, B, r', C, hAD, hn, rfl⟩
    have hp : p ∈ l 0 := by simp [hlp]
    have hq : q ∈ l 0 := by simp [hlp]
    have hne : ((0 : Fin 1), p) ≠ (0, q) := fun h1 =>
      ((hl.isTurn 0).mem_Ioo hlp).1.1.ne (congrArg (fun z => z.2.1) h1)
    have hw0 : w 0 = A.map Prod.snd ++ p.2 :: (B.map Prod.snd ++ p.2 :: C.map Prod.snd) := by
      rw [← hlw, hlp]
      simp [hpq]
    rw [hD]
    refine OnCircles.hasIsolatedChord_mk_of_isRotated hw (c := 0) (a := p.2) (s := B.map Prod.snd)
      (v := C.map Prod.snd ++ A.map Prod.snd) ?_ fun b hb => ?_
    · rw [hw0]
      simpa using List.isRotated_append (l := A.map Prod.snd)
        (l' := p.2 :: (B.map Prod.snd ++ p.2 :: C.map Prod.snd))
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
      have hrl : r ∈ l 0 := by simp [hlp, hr]
      obtain ⟨-, hB, -, -⟩ := (hl.isTurn 0).mem_Ioo hlp
      have hpr : p.2 ≠ r.2 := fun h1 => by
        rcases hl.eq_or_eq hp hq hrl hne hpq h1 with h2 | h2
        · exact (hB r hr).1.ne (congrArg (fun z => z.2.1) h2).symm
        · exact (hB r hr).2.ne (congrArg (fun z => z.2.1) h2)
      -- the other end of this chord is read in `B` too
      have key : ∀ r', r' ∈ A ∨ r' ∈ C → r'.2 ≠ r.2 := fun r' hr' h1 => by
        have h2 := (hl.isTurn 0).notMem hlp hr'
        have hrl' : r' ∈ l 0 := by
          rcases hr' with h | h <;> simp [hlp, h]
        have hrr : ((0 : Fin 1), r) ≠ (0, r') := fun h => by
          obtain rfl : r = r' := congrArg Prod.snd h
          exact h2 hr
        have hy : s(place ((0 : Fin 1), r.1), place (0, r'.1)) ∈ S.pairs :=
          hl.mem_pairs_iff.2 ⟨0, r, hrl, 0, r', hrl', hrr, h1.symm, rfl⟩
        refine h2 (((hl.disjoint_straight_iff hlp (r := r) (r' := r') (by simp [hr])
          (by rcases hr' with h | h <;> simp [h])).1 (hS _ hy fun h3 => ?_)).1 hr)
        have h4 : place ((0 : Fin 1), r.1) ∈ s(place ((0 : Fin 1), p.1), place (0, q.1)) :=
          h3 ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.1 h4 with h5 | h5
        · exact (hB r hr).1.ne ((hl.isTurn 0).eq_of_exp_eq (List.mem_map_of_mem hrl)
            (List.mem_map_of_mem hp) (congrArg Prod.snd h5)).symm
        · exact (hB r hr).2.ne ((hl.isTurn 0).eq_of_exp_eq (List.mem_map_of_mem hrl)
            (List.mem_map_of_mem hq) (congrArg Prod.snd h5))
      have h1 := hcount hw r.2 (by rw [hw0]; simp [List.mem_map_of_mem hr])
      have h2 : (A.map Prod.snd).count r.2 = 0 := List.count_eq_zero.2 fun h => by
        obtain ⟨r', hr', h3⟩ := List.mem_map.1 h
        exact key r' (.inl hr') h3
      have h3 : (C.map Prod.snd).count r.2 = 0 := List.count_eq_zero.2 fun h => by
        obtain ⟨r', hr', h3⟩ := List.mem_map.1 h
        exact key r' (.inr hr') h3
      rw [hw0] at h1
      simpa [List.count_append, List.count_cons, h2, h3, hpr] using h1

end Checks.Chords
