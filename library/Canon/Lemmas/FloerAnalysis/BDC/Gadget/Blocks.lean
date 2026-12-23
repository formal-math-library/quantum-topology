/-
The diagonal block of a strip on its second arc.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.FlatCorners
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Index
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Triangular

/-!
# The block of the second arc

Between two generators with their points outside the first arc of a strip, the functions of index
one of the code without that arc are the domains of index one of the code and, when the point of
the second generator is a crossing of the strip, those to the generator moved back across the
strip, corrected on squares of the strip.  So the block of the changed differential on the second
arc is the differential of the code without the first arc.

## Main results

* `FloerAnalysis.Gadget.IsStrip.ncard_flatOne`: the count of the functions of index one.
* `FloerAnalysis.Gadget.conj_apply_outside`: the block in the changed basis.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode alternation codeMap cornerSum endColour)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  (h : IsStrip hc o P L k N) {D E c : Fin m × ZMod 4 → ℤ} {x y : Finset (Fin m)} {a b b' : ℕ}

include h

/-- Adding a function on the circle with the boundary of a move of the second point. -/
theorem IsStrip.alternation_shift
    (hE : ∀ p, alternation E p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0))
    (hb : IsAt hc o L y b) (hb' : b' < L)
    (hc0 : ∀ p, (∀ i < L, pt hc o i ≠ p) → ∀ j, c (p, j) = 0)
    (he : ∀ n < L, alternation c (pt hc o n) = unit b' n - unit b n) (p : Fin m) :
    alternation (E + c) p =
      (if p ∈ move hc o y b b' then 1 else 0) - (if p ∈ x then 1 else 0) := by
  rw [alternation_add, hE]
  by_cases hp : ∃ n < L, pt hc o n = p
  · obtain ⟨n, hn, rfl⟩ := hp
    rw [he n hn]
    simp only [(h.isAt_move hb hb').2 n hn, hb.2 n hn, unit]
    split_ifs <;> omega
  · push Not at hp
    have h0 : alternation c p = 0 := by simp [alternation, hc0 p hp]
    simp [h0, move, Ne.symm (hp b hb.1), Ne.symm (hp b' hb')]

omit h in
/-- The index sum after such an addition. -/
theorem indexSum_shift (ha : IsAt hc o L x a) (hb : IsAt hc o L y b) (hb' : b' < L)
    (hc0 : ∀ p, (∀ i < L, pt hc o i ≠ p) → ∀ j, c (p, j) = 0)
    (hbig : ∀ d, faceNext edge (faceNext edge d) = d → c d = 0) :
    DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ move hc o y b b') (E + c) =
      DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) E +
        cornerSum c (pt hc o a) + cornerSum c (pt hc o b') + cornerSum E (pt hc o b') -
        cornerSum E (pt hc o b) := by
  classical
  have hrest : ∀ {z : Finset (Fin m)} {t : ℕ}, IsAt hc o L z t →
      ∑ p ∈ z.erase (pt hc o t), cornerSum (E + c) p =
        ∑ p ∈ z, cornerSum E p - cornerSum E (pt hc o t) := fun {z t} ht => by
    rw [← sum_erase_eq_sub ((ht.2 t ht.1).2 rfl)]
    refine sum_congr rfl fun p hp => ?_
    have hpt : ∀ i < L, pt hc o i ≠ p := fun i hi e => by
      subst e
      obtain rfl := (ht.2 i hi).1 (mem_of_mem_erase hp)
      exact notMem_erase _ _ hp
    simp [cornerSum, hc0 p hpt]
  have hnot : pt hc o b' ∉ y.erase (pt hc o b) := fun hm => by
    obtain rfl := (hb.2 b' hb').1 (mem_of_mem_erase hm)
    exact notMem_erase _ _ hm
  rw [indexSum_eq, indexSum_eq, sum_congr rfl fun d hd =>
      show (E + c) d = E d by simp [hbig d (mem_filter.1 hd).2],
    move, sum_insert hnot, hrest hb, ← add_sum_erase x _ ((ha.2 a ha.1).2 rfl), hrest ha,
    cornerSum_add, cornerSum_add]
  ring

/-- Corrections of a domain on the first square and the strip make it flat. -/
theorem IsStrip.isFlat_add (hD : ∀ d, D (faceNext edge d) = D d) (hP : ∀ d ∈ P, D d = 0)
    (hcP : ∀ d ∈ P, c d = 0)
    (hcu : ∀ d, d ≠ corner hc o 1 2 → d ≠ corner hc o k 0 → c (faceNext edge d) = c d)
    (hjump : ∀ i, 1 ≤ i → i ≤ k → jump hc o D i + c (corner hc o i 1) = c (corner hc o i 2) ∧
      jump hc o D (i + 1) + c (corner hc o i 0) = c (corner hc o i 3)) :
    IsFlat edge (outsideArc hc o k) P (D + c) := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  have hcol := endColour_corner hc o h.colour
  refine ⟨fun d hd => ?_, fun d _ hk => ?_, fun x hx hp => ?_, fun x hx _ => by
    simp [hP x hx, hcP x hx]⟩
  · simp only [Pi.add_apply, hD d]
    rw [hcu d] <;> rintro rfl <;> rw [hcol] at hd <;> exact absurd hd (by decide)
  · simp only [Pi.add_apply, hD d]
    rw [hcu d] <;> rintro rfl
    · exact hk 1 le_rfl (by omega) rfl
    · exact hk k (by omega) le_rfl rfl
  · obtain ⟨i, h1, h2, hi⟩ := not_mem_outsideArc hp
    obtain ⟨j, rfl⟩ : ∃ j, x = corner hc o i j :=
      ⟨x.2 - (pos hc o i).2, Prod.ext hi.symm (add_sub_cancel _ _).symm⟩
    rw [hcol] at hx
    obtain ⟨e1, e0⟩ := hjump i h1 h2
    rw [jump] at e1 e0
    rw [← apply_corner_zero hD, ← apply_corner_three hD] at e0
    have hj : ∀ j : ZMod 4, decide (j = 1 ∨ j = 3) = true → j = 1 ∨ j = 3 := by decide
    rcases hj j hx with rfl | rfl
    · rw [rotate_corner, show (1 : ZMod 4) + 1 = 2 from rfl]
      simp only [Pi.add_apply]
      linarith
    · rw [rotate_corner, show (3 : ZMod 4) + 1 = 0 from rfl]
      simp only [Pi.add_apply]
      linarith

variable (hd : IsDeletable hc (outsideArc hc o k) P)
include hd

/-- A correction of a flat function that removes the difference in the first square gives a
function constant on regions. -/
theorem IsStrip.faceNext_flat_add (hE : IsFlat edge (outsideArc hc o k) P E)
    (hcu : ∀ d, d ≠ corner hc o 1 2 → d ≠ corner hc o k 0 → c (faceNext edge d) = c d)
    (h1 : c (corner hc o 0 3) - c (corner hc o 1 2) =
      E (corner hc o (k + 1) 1) - E (corner hc o 0 3))
    (h2 : c (corner hc o k 0) - c (corner hc o (k + 1) 1) =
      E (corner hc o (k + 1) 1) - E (corner hc o 0 3)) (d : Fin m × ZMod 4) :
    (E + c) (faceNext edge d) = (E + c) d := by
  obtain ⟨⟨e0, -, -⟩, f0, -, -⟩ := h.flat_corners hE
  simp only [Pi.add_apply]
  by_cases hd1 : d = corner hc o 1 2
  · subst hd1
    rw [faceNext_corner_two, f0]
    linarith
  by_cases hd2 : d = corner hc o k 0
  · subst hd2
    rw [faceNext_corner_zero, e0]
    linarith
  rw [h.flat_faceNext hd hE hd1 hd2, hcu d hd1 hd2]

/-- A flat function is at least one on a square when it is so at one of its corners. -/
theorem IsStrip.one_le_square (hE : IsFlat edge (outsideArc hc o k) P E) {i : ℕ} (h1 : 1 ≤ i)
    (hi : i ≤ N) (hw : 1 ≤ E (corner hc o (k + i) 1)) {d : Fin m × ZMod 4}
    (hmem : d ∈ square hc o k i) : 1 ≤ E d ∨ d = corner hc o 0 3 ∨ d = corner hc o k 0 := by
  have := h.lt_right
  have := h.lt_left
  have hcol := endColour_corner hc o h.colour
  have e2 : E (corner hc o i 2) = E (corner hc o (k + i) 1) := by
    rw [← hE.upper (corner hc o (k + i) 1) (by rw [hcol]; rfl), (h.faceNext_rung hi).2]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  rcases mem_square_iff.1 hmem with rfl | rfl | rfl | rfl
  · exact Or.inl (by omega)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Or.inr (Or.inl rfl)
    refine Or.inl ?_
    rw [Nat.add_sub_cancel, ← faceNext_corner_two hc o j, h.flat_faceNext hd hE]
    · omega
    · rw [Ne, h.corner_inj (by omega) (by omega)]
      rintro ⟨e, -⟩
      omega
    · rw [Ne, h.corner_inj (by omega) (by omega)]
      exact fun e => absurd e.2 (by decide)
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact Or.inr (Or.inr (by simp))
    refine Or.inl ?_
    rw [Nat.add_sub_cancel, ← (h.faceNext_rung (show j ≤ N by omega)).1,
      hE.upper (corner hc o j 3) (by rw [hcol]; rfl), ← faceNext_corner_two hc o j,
      h.flat_faceNext hd hE]
    · omega
    · rw [Ne, h.corner_inj (by omega) (by omega)]
      rintro ⟨e, -⟩
      omega
    · rw [Ne, h.corner_inj (by omega) (by omega)]
      exact fun e => absurd e.2 (by decide)
  · exact Or.inl hw

/-- When the corner at `0` exceeds the one at `k + 1`, the point of the second generator is the
crossing `0` and can be moved back to `k`. -/
theorem IsStrip.flat_to_end (hE : IsFlat edge (outsideArc hc o k) P E)
    (heq : ∀ p, alternation E p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0))
    (hnn : ∀ d, 0 ≤ E d) (ha : IsAt hc o L x a) (hao : a = 0 ∨ k < a) (hb : IsAt hc o L y b)
    (hAB : E (corner hc o (k + 1) 1) < E (corner hc o 0 3)) :
    b = 0 ∧ E - bump hc o k ∈ {F | IsDomain edge P F x (move hc o y b k) ∧ (∀ d, 0 ≤ F d) ∧
      DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ move hc o y b k) F =
        DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) E} := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  have hP : ∀ d ∈ P, E d = 0 := fun d hmem => hE.apply_of_mem hd hmem
  have hJ := h.flat_jump_start hE heq ha hb
  have h02 := hP _ h.top
  have h01 := hnn (corner hc o 0 1)
  simp only [jump] at hJ
  obtain ⟨hb0, ha0, hdiff, hJ0⟩ : b = 0 ∧ a ≠ 0 ∧
      E (corner hc o 0 3) = E (corner hc o (k + 1) 1) + 1 ∧ E (corner hc o 0 1) = 0 := by
    split_ifs at hJ <;> omega
  subst hb0
  refine ⟨rfl, ?_⟩
  obtain ⟨⟨e0, e3, -⟩, -, -, f00⟩ := h.flat_corners hE
  have hcol := endColour_corner hc o h.colour
  have hk1 : E (corner hc o k 1) = 0 := by
    have e := (h.faceNext_rung (Nat.zero_le N)).2
    rw [Nat.add_zero] at e
    exact hP _ ((hd.sat _).1 (e ▸ h.top))
  have hk2 : E (corner hc o k 2) = 0 := by
    have hk : pt hc o k ∉ outsideArc hc o k := fun hm => hm k (by omega) le_rfl rfl
    have e := hE.flat (corner hc o k 1) (by rw [hcol]; rfl) hk
    rw [rotate_corner, show (1 : ZMod 4) + 1 = 2 from rfl] at e
    rw [e, hk1]
  have hneg : ∀ d, (-bump hc o k) d = - bump hc o k d := fun _ => rfl
  rw [sub_eq_add_neg]
  refine ⟨⟨h.faceNext_flat_add hd hE (fun d h1 h2 => by simp [h.bump_faceNext h1 h2]) ?_ ?_,
    fun d hmem => by simp [hP d hmem, h.bump_of_mem hmem],
    h.alternation_shift heq hb (show k < L by omega)
      (fun p hp j => by simp [bump_of_ne h hp j]) fun n hn => ?_⟩, fun d => ?_, ?_⟩
  · simp only [hneg, (h.bump_values h.pos_pos).2.2.2,
      (h.bump_values (show 1 < L by omega)).2.2.1, unit]
    split_ifs <;> omega
  · simp only [hneg, (h.bump_values (show k < L by omega)).1,
      (h.bump_values (show k + 1 < L by omega)).2.1, unit]
    split_ifs <;> omega
  · rw [show alternation (-bump hc o k) (pt hc o n) = -alternation (bump hc o k) (pt hc o n) by
      simp [alternation]; ring, h.alternation_bump hn]
    ring
  · simp only [Pi.add_apply, hneg, bump]
    split_ifs with hd'
    · have := hnn (corner hc o (k + 1) 1)
      rcases hd' with rfl | rfl <;> omega
    · linarith [hnn d]
  · rw [indexSum_shift ha hb (show k < L by omega) (fun p hp j => by simp [bump_of_ne h hp j])
      fun d hd' => by simp [h.bump_bigon hd']]
    have hn : ∀ q, cornerSum (-bump hc o k) q = -cornerSum (bump hc o k) q := fun q => by
      simp [cornerSum]; ring
    rw [hn, hn, h.cornerSum_bump ha.1, h.cornerSum_bump (show k < L by omega),
      h.cornerSum_pt_corners E k, h.cornerSum_pt_corners E 0, e0, hk1, hk2, e3, f00, hJ0, h02]
    simp only [unit]
    split_ifs <;> omega

/-- When the corner at `k + 1` exceeds the one at `0`, the point of the second generator is on the
left strand and can be moved back to the right one. -/
theorem IsStrip.flat_to_right (hE : IsFlat edge (outsideArc hc o k) P E)
    (heq : ∀ p, alternation E p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0))
    (hnn : ∀ d, 0 ≤ E d) (ha : IsAt hc o L x a) (hao : a = 0 ∨ k < a) (hb : IsAt hc o L y b)
    (hAB : E (corner hc o 0 3) < E (corner hc o (k + 1) 1)) :
    (k < b ∧ b ≤ k + N) ∧ E + (bump hc o k - interval hc o k 0 (b - k)) ∈
      {F | IsDomain edge P F x (move hc o y b (b - k)) ∧ (∀ d, 0 ≤ F d) ∧
        DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ move hc o y b (b - k)) F =
          DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) E} := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  have hcol := endColour_corner hc o h.colour
  have hP : ∀ d ∈ P, E d = 0 := fun d hmem => hE.apply_of_mem hd hmem
  have hlastP : E (corner hc o (k + N + 1) 1) = 0 := by
    rw [← (h.flat_next hE (show k < k + N by omega) (by omega)).1]
    exact hP _ ((h.faceNext_rung le_rfl).1 ▸ (hd.sat _).2 h.bottom)
  have hJN := h.flat_jump hE heq ha hb (show k + 1 ≤ k + N + 1 by omega) (by omega)
  have hnn2 := hnn (corner hc o (k + N + 1) 2)
  rw [jump, hlastP] at hJN
  obtain ⟨hbk, hbN, haN, hdiff⟩ : k < b ∧ b ≤ k + N ∧ (a = 0 ∨ k + N < a) ∧
      E (corner hc o (k + 1) 1) = E (corner hc o 0 3) + 1 := by
    split_ifs at hJN <;> omega
  refine ⟨⟨hbk, hbN⟩, ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hbk.le
  rw [Nat.add_sub_cancel_left]
  have hJ : ∀ i, 1 ≤ i → i ≤ n + 1 →
      E (corner hc o (k + i) 1) - E (corner hc o (k + i) 2) = if i ≤ n then 1 else 0 := by
    intro i h1 h2
    have e := h.flat_jump hE heq ha hb (show k + 1 ≤ k + i by omega) (by omega)
    rw [jump] at e
    split_ifs at e ⊢ <;> omega
  obtain ⟨⟨e0, -, -⟩, f0, -, -⟩ := h.flat_corners hE
  have hc0 : ∀ p, (∀ i < L, pt hc o i ≠ p) →
      ∀ j, (bump hc o k - interval hc o k 0 n) (p, j) = 0 := fun p hp j => by
    simp [bump_of_ne h hp j, h.interval_of_ne (show n ≤ N by omega) hp j]
  have hI := fun (i : ℕ) (hi : i < L) => h.interval_corner (lo := 0) (show n ≤ N by omega) hi
  refine ⟨⟨h.faceNext_flat_add hd hE (fun d h1 h2 => by
      simp [h.bump_faceNext h1 h2, h.interval_faceNext (show n ≤ N by omega)]) ?_ ?_,
    fun d hmem => ?_, h.alternation_shift heq hb (show n < L by omega) hc0 fun i hi => ?_⟩,
    fun d => ?_, ?_⟩
  · simp only [Pi.sub_apply, (h.bump_values h.pos_pos).2.2.2,
      (h.bump_values (show 1 < L by omega)).2.2.1, (hI 0 h.pos_pos).2.1, (hI 1 (by omega)).1,
      between, unit]
    split_ifs <;> omega
  · simp only [Pi.sub_apply, (h.bump_values (show k < L by omega)).1,
      (h.bump_values (show k + 1 < L by omega)).2.1, (hI k (by omega)).2.2.2,
      (hI (k + 1) (by omega)).2.2.1, between, unit]
    split_ifs <;> omega
  · have e : interval hc o k 0 n d = 0 := if_neg fun ⟨i, h1, h2, hmem'⟩ =>
      h.off i (by omega) (by omega) d hmem' hmem
    simp [hP d hmem, h.bump_of_mem hmem, e]
  · rw [show alternation (bump hc o k - interval hc o k 0 n) (pt hc o i) =
        alternation (bump hc o k) (pt hc o i) - alternation (interval hc o k 0 n) (pt hc o i) by
      simp [alternation]; ring, h.alternation_bump hi,
      h.alternation_interval (Nat.zero_le n) (by omega) hi]
    simp only [endsDefect, unit]
    split_ifs <;> omega
  · have hb0 := bump_nonneg (hc := hc) (o := o) (k := k) d
    have hEd := hnn d
    by_cases hex : ∃ i, 0 < i ∧ i ≤ n ∧ d ∈ square hc o k i
    · have e : interval hc o k 0 n d = 1 := if_pos hex
      obtain ⟨i, h1, h2, hmem⟩ := hex
      have hw : 1 ≤ E (corner hc o (k + i) 1) := by
        have := hJ i h1 (by omega)
        have := hnn (corner hc o (k + i) 2)
        rw [if_pos h2] at *
        omega
      simp only [Pi.add_apply, Pi.sub_apply, e]
      rcases h.one_le_square hd hE h1 (by omega) hw hmem with h' | h'
      · omega
      · rw [show bump hc o k d = 1 from if_pos h']
        omega
    · simp only [Pi.add_apply, Pi.sub_apply, show interval hc o k 0 n d = 0 from if_neg hex]
      omega
  · rw [indexSum_shift ha hb (show n < L by omega) hc0 fun d hd' => by
      simp [h.bump_bigon hd', h.interval_bigon (show n ≤ N by omega) hd']]
    have hn : ∀ q, cornerSum (bump hc o k - interval hc o k 0 n) q =
        cornerSum (bump hc o k) q - cornerSum (interval hc o k 0 n) q := fun q => by
      simp [cornerSum]; ring
    have hpn : pt hc o n ∉ outsideArc hc o k := fun hm => hm n (by omega) (by omega) rfl
    have g1 : E (corner hc o n 2) = E (corner hc o n 1) := by
      have e := hE.flat (corner hc o n 1) (by rw [hcol]; rfl) hpn
      rwa [rotate_corner, show (1 : ZMod 4) + 1 = 2 from rfl] at e
    have g0 : E (corner hc o n 0) = E (corner hc o n 3) := by
      have e := hE.flat (corner hc o n 3) (by rw [hcol]; rfl) hpn
      rwa [rotate_corner, show (3 : ZMod 4) + 1 = 0 from rfl] at e
    have g3 : E (corner hc o n 3) = E (corner hc o (k + n) 0) := by
      rw [← hE.upper (corner hc o n 3) (by rw [hcol]; rfl),
        (h.faceNext_rung (show n ≤ N by omega)).1]
    have g2 : E (corner hc o n 2) = E (corner hc o (k + n) 1) := by
      rw [← hE.upper (corner hc o (k + n) 1) (by rw [hcol]; rfl),
        (h.faceNext_rung (show n ≤ N by omega)).2]
    obtain ⟨s0, s3⟩ := h.flat_next hE (show k < k + n by omega) (show k + n < L by omega)
    have j1 := hJ n (by omega) (by omega)
    have j2 := hJ (n + 1) (by omega) le_rfl
    rw [if_pos le_rfl] at j1
    rw [if_neg (by omega), ← Nat.add_assoc] at j2
    have ea : cornerSum (bump hc o k) (pt hc o a) -
        cornerSum (interval hc o k 0 n) (pt hc o a) = 0 := by
      rw [h.cornerSum_bump ha.1, h.cornerSum_interval (show n ≤ N by omega) ha.1]
      rcases haN with rfl | hlt
      · simp [unit, endsSum, between, show k ≠ 0 by omega, show 0 ≠ k by omega,
          show 1 ≤ n by omega]
      · simp [unit, endsSum, between, show a ≠ 0 by omega, show a ≠ k by omega,
          show ¬ a ≤ n by omega, show ¬ a + 1 ≤ n by omega, show k ≤ a by omega,
          show ¬ a ≤ n + k by omega, show ¬ a + 1 ≤ n + k by omega]
    have en : cornerSum (bump hc o k) (pt hc o n) -
        cornerSum (interval hc o k 0 n) (pt hc o n) = -1 := by
      rw [h.cornerSum_bump (show n < L by omega),
        h.cornerSum_interval (show n ≤ N by omega) (show n < L by omega)]
      simp [unit, endsSum, between, show n ≠ 0 by omega, show n ≠ k by omega,
        show ¬ k ≤ n by omega, show 0 < n by omega]
    rw [hn, hn, ea, en, h.cornerSum_pt_corners E n, h.cornerSum_pt_corners E (k + n)]
    omega

variable (hB : IsBinary hc P) (hx : IsGenerator circ x) (hy : IsGenerator circ y)
  (ha : IsAt hc o L x a) (hao : a = 0 ∨ k < a) (hb : IsAt hc o L y b) (hbo : b = 0 ∨ k < b)
include hB hx hy ha hao hb hbo

/-- The domains of index one are the flat functions with one value in the first square. -/
theorem IsStrip.indexOne_eq_flatOne :
    indexOne hc P x y = {E | E ∈ flatOne hc (outsideArc hc o k) P x y ∧
      E (corner hc o 0 3) = E (corner hc o (k + 1) 1)} := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  ext E
  constructor
  · intro hE
    have hf := hE.1.1
    refine ⟨⟨?_, hE.1.2.2, hE.2.1, hE.2.2⟩, ?_⟩
    · have e := h.isFlat_add hf hE.1.2.1 (c := 0) (fun _ _ => rfl) (fun _ _ _ => rfl)
        fun i h1 h2 => by
        have hp := h.isProfile hB hx hy hE ha hb
        simp [hp.within_outer hao hbo h1 (by omega), hp.within_outer hao hbo
          (show 1 ≤ i + 1 by omega) (by omega)]
      rwa [add_zero] at e
    · rw [← faceNext_corner_two hc o 0, hf, ← (h.faceNext_rung h.one_le).2, hf]
  · rintro ⟨⟨hE, heq, hnn, h4⟩, hAB⟩
    refine ⟨⟨fun d => ?_, fun d hmem => hE.apply_of_mem hd hmem, heq⟩, hnn, h4⟩
    have e := h.faceNext_flat_add hd hE (c := 0) (fun _ _ _ => rfl) (by simp [hAB])
      (by simp [hAB]) d
    rwa [add_zero] at e

/-- The functions with the greater value at `0` come from the domains to the moved generator. -/
theorem IsStrip.image_to_end (hb0 : b = 0) :
    {E | E ∈ flatOne hc (outsideArc hc o k) P x y ∧
        E (corner hc o (k + 1) 1) < E (corner hc o 0 3)} =
      (fun D => D + bump hc o k) '' indexOne hc P x (move hc o y b k) := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  subst hb0
  ext E
  constructor
  · rintro ⟨⟨hE, heq, hnn, h4⟩, hAB⟩
    obtain ⟨-, hdom, hnn', h4'⟩ := h.flat_to_end hd hE heq hnn ha hao hb hAB
    exact ⟨_, ⟨hdom, hnn', h4'.trans h4⟩, sub_add_cancel _ _⟩
  · rintro ⟨D, hD, rfl⟩
    have hby := h.isAt_move hb (show k < L by omega)
    have hy' := h.isGenerator_move hy hb (show k < L by omega) (by
      have e := h.circ_rung (Nat.zero_le N)
      rwa [Nat.add_zero] at e)
    obtain ⟨hJ, hJk⟩ := (h.isProfile hB hx hy' hD ha hby).to_end hao rfl
    have hf := hD.1.1
    have hflat : IsFlat edge (outsideArc hc o k) P (D + bump hc o k) :=
      h.isFlat_add hf hD.1.2.1 (fun d hd' => h.bump_of_mem hd')
        (fun d h1 h2 => h.bump_faceNext h1 h2) fun i h1 h2 => by
        obtain ⟨b0, b1, b2, b3⟩ := h.bump_values (show i < L by omega)
        rw [b0, b1, b2, b3, hJ i h1 h2]
        simp only [unit]
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · simp [hJk, show i ≠ 0 by omega]
        · simp [hJ (i + 1) (by omega) (by omega), show i ≠ 0 by omega, show i ≠ k by omega]
    have heq : ∀ p, alternation (D + bump hc o k) p =
        (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0) := fun p => by
      have e := h.alternation_shift (c := bump hc o k) (b' := 0) hD.1.2.2 hby h.pos_pos
        (fun p hp j => bump_of_ne h hp j) (fun n hn => h.alternation_bump hn) p
      rwa [move_move hb (by omega)] at e
    have hnn : ∀ d, 0 ≤ (D + bump hc o k) d := fun d =>
      add_nonneg (hD.2.1 d) (bump_nonneg d)
    have hAB : (D + bump hc o k) (corner hc o (k + 1) 1) <
        (D + bump hc o k) (corner hc o 0 3) := by
      have eB : D (corner hc o (k + 1) 1) = D (corner hc o 1 2) := by
        rw [← hf (corner hc o (k + 1) 1), (h.faceNext_rung h.one_le).2]
      simp only [Pi.add_apply, (h.bump_values (show k + 1 < L by omega)).2.1,
        (h.bump_values h.pos_pos).2.2.2, apply_corner_three hf, eB, unit]
      simp
    refine ⟨⟨hflat, heq, hnn, ?_⟩, hAB⟩
    obtain ⟨-, -, -, h4⟩ := h.flat_to_end hd hflat heq hnn ha hao hb hAB
    rw [add_sub_cancel_right] at h4
    exact h4.symm.trans hD.2.2

/-- The functions with the greater value at `k + 1` come from the domains to the moved
generator. -/
theorem IsStrip.image_to_right (hbr : k < b ∧ b ≤ k + N) :
    {E | E ∈ flatOne hc (outsideArc hc o k) P x y ∧
        E (corner hc o 0 3) < E (corner hc o (k + 1) 1)} =
      (fun D => D + (interval hc o k 0 (b - k) - bump hc o k)) ''
        indexOne hc P x (move hc o y b (b - k)) := by
  have := h.lt_right
  have := h.one_le
  have := h.lt_left
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hbr.1.le
  rw [Nat.add_sub_cancel_left]
  ext E
  constructor
  · rintro ⟨⟨hE, heq, hnn, h4⟩, hAB⟩
    obtain ⟨-, hdom, hnn', h4'⟩ := h.flat_to_right hd hE heq hnn ha hao hb hAB
    rw [Nat.add_sub_cancel_left] at hdom hnn' h4'
    exact ⟨_, ⟨hdom, hnn', h4'.trans h4⟩, by simp only; abel⟩
  · rintro ⟨D, hD, rfl⟩
    have hby := h.isAt_move hb (show n < L by omega)
    have hy' := (h.isGenerator_rung hy (show n ≤ N by omega)).2 hb
    have hJ : ∀ i, 1 ≤ i → i ≤ k + 1 → jump hc o D i = if i ≤ n then 1 else 0 := fun i h1 hi =>
      (h.isProfile hB hx hy' hD ha hby).to_right hao (show 1 ≤ n ∧ n ≤ N by omega) rfl h1 hi
    have hf := hD.1.1
    have hnN : n ≤ N := by omega
    set c := interval hc o k 0 n - bump hc o k with hcdef
    have hc0 : ∀ p, (∀ i < L, pt hc o i ≠ p) → ∀ j, c (p, j) = 0 := fun p hp j => by
      simp [hcdef, bump_of_ne h hp j, h.interval_of_ne hnN hp j]
    have hflat : IsFlat edge (outsideArc hc o k) P (D + c) :=
      h.isFlat_add hf hD.1.2.1 (fun d hd' => by
          have e : interval hc o k 0 n d = 0 := if_neg fun ⟨i, h1, h2, hmem⟩ =>
            h.off i (by omega) (by omega) d hmem hd'
          simp [hcdef, h.bump_of_mem hd', e])
        (fun d h1 h2 => by simp [hcdef, h.bump_faceNext h1 h2, h.interval_faceNext hnN])
        fun i h1 h2 => by
        obtain ⟨i2, i3, i1, i0⟩ := h.interval_corner (lo := 0) hnN (show i < L by omega)
        obtain ⟨b0, b1, b2, b3⟩ := h.bump_values (show i < L by omega)
        simp only [hcdef, Pi.sub_apply, b0, b1, b2, b3, i0, i1, i2, i3,
          hJ i h1 (by omega), hJ (i + 1) (by omega) (by omega), between, unit]
        constructor <;> split_ifs <;> omega
    have heq : ∀ p, alternation (D + c) p =
        (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0) := fun p => by
      have e := h.alternation_shift (c := c) (b' := k + n) hD.1.2.2 hby (by omega) hc0
        (fun i hi => by
          rw [show alternation c (pt hc o i) = alternation (interval hc o k 0 n) (pt hc o i) -
              alternation (bump hc o k) (pt hc o i) by simp [hcdef, alternation]; ring,
            h.alternation_bump hi, h.alternation_interval (Nat.zero_le n) hnN hi]
          simp only [endsDefect, unit]
          split_ifs <;> omega) p
      rwa [move_move hb (by omega)] at e
    have hnn : ∀ d, 0 ≤ (D + c) d := fun d => by
      have := hD.2.1 d
      have := bump_le_interval (hc := hc) (o := o) (k := k) (show 1 ≤ n by omega) d
      simp only [hcdef, Pi.add_apply, Pi.sub_apply]
      omega
    have hAB : (D + c) (corner hc o 0 3) < (D + c) (corner hc o (k + 1) 1) := by
      obtain ⟨-, i3, -, -⟩ := h.interval_corner (lo := 0) hnN h.pos_pos
      obtain ⟨-, -, i1, -⟩ := h.interval_corner (lo := 0) hnN (show k + 1 < L by omega)
      have eB : D (corner hc o (k + 1) 1) = D (corner hc o 1 2) := by
        rw [← hf (corner hc o (k + 1) 1), (h.faceNext_rung h.one_le).2]
      simp only [hcdef, Pi.add_apply, Pi.sub_apply, (h.bump_values (show k + 1 < L by omega)).2.1,
        (h.bump_values h.pos_pos).2.2.2, i1, i3, apply_corner_three hf, eB, between, unit]
      simp [show 1 ≤ n by omega]
    refine ⟨⟨hflat, heq, hnn, ?_⟩, hAB⟩
    obtain ⟨-, -, -, h4⟩ := h.flat_to_right hd hflat heq hnn ha hao hb hAB
    rw [Nat.add_sub_cancel_left, show D + c + (bump hc o k - interval hc o k 0 n) = D by
      rw [hcdef]; abel] at h4
    exact h4.symm.trans hD.2.2

/-- **The functions of index one of the code without the first arc.** -/
theorem IsStrip.ncard_flatOne :
    (flatOne hc (outsideArc hc o k) P x y).ncard = (indexOne hc P x y).ncard +
      if b = 0 ∨ k < b ∧ b ≤ k + N then (indexOne hc P x (move hc o y b (back k b))).ncard else 0 := by
  have := h.lt_left
  have := h.lt_right
  have hfin : ∀ {z}, IsGenerator circ z → (indexOne hc P x z).Finite := fun {z} hz =>
    (Set.Finite.pi fun _ => Set.finite_Icc (0 : ℤ) 1).subset fun D hD d _ =>
      ⟨hD.2.1 d, hB x z hx hz D hD d⟩
  set S := flatOne hc (outsideArc hc o k) P x y
  have h0 := h.indexOne_eq_flatOne hd hB hx hy ha hao hb hbo
  have hdecomp : S = indexOne hc P x y ∪
      {E | E ∈ S ∧ E (corner hc o 0 3) ≠ E (corner hc o (k + 1) 1)} := by
    rw [h0]
    ext E
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hdisj : Disjoint (indexOne hc P x y)
      {E | E ∈ S ∧ E (corner hc o 0 3) ≠ E (corner hc o (k + 1) 1)} := by
    rw [h0]
    exact Set.disjoint_left.2 fun E hE hE' => hE'.2 hE.2
  have key : {E | E ∈ S ∧ E (corner hc o 0 3) ≠ E (corner hc o (k + 1) 1)}.Finite ∧
      {E | E ∈ S ∧ E (corner hc o 0 3) ≠ E (corner hc o (k + 1) 1)}.ncard =
        if b = 0 ∨ k < b ∧ b ≤ k + N then (indexOne hc P x (move hc o y b (back k b))).ncard else 0 := by
    by_cases hb0 : b = 0
    · have hy' := h.isGenerator_move hy hb (show k < L by omega) (by
        subst hb0
        have e := h.circ_rung (Nat.zero_le N)
        rwa [Nat.add_zero] at e)
      have e : {E | E ∈ S ∧ E (corner hc o 0 3) ≠ E (corner hc o (k + 1) 1)} =
          (fun D => D + bump hc o k) '' indexOne hc P x (move hc o y b k) := by
        rw [← h.image_to_end hd hB hx hy ha hao hb hbo hb0]
        ext E
        refine ⟨fun ⟨hE, hne⟩ => ⟨hE, hne.lt_or_gt.resolve_left fun hlt => ?_⟩,
          fun ⟨hE, hlt⟩ => ⟨hE, hlt.ne'⟩⟩
        have := (h.flat_to_right hd hE.1 hE.2.1 hE.2.2.1 ha hao hb hlt).1
        omega
      rw [e, if_pos (Or.inl hb0), back, if_pos hb0,
        Set.ncard_image_of_injective _ fun _ _ => add_right_cancel]
      exact ⟨(hfin hy').image _, rfl⟩
    · by_cases hbr : k < b ∧ b ≤ k + N
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hbr.1.le
        have e : {E | E ∈ S ∧ E (corner hc o 0 3) ≠ E (corner hc o (k + 1) 1)} =
            (fun D => D + (interval hc o k 0 (k + n - k) - bump hc o k)) ''
              indexOne hc P x (move hc o y (k + n) (k + n - k)) := by
          rw [← h.image_to_right hd hB hx hy ha hao hb hbo hbr]
          ext E
          refine ⟨fun ⟨hE, hne⟩ => ⟨hE, hne.lt_or_gt.resolve_right fun hlt => ?_⟩,
            fun ⟨hE, hlt⟩ => ⟨hE, hlt.ne⟩⟩
          have := (h.flat_to_end hd hE.1 hE.2.1 hE.2.2.1 ha hao hb hlt).1
          omega
        rw [e, if_pos (Or.inr hbr), back, if_neg hb0,
          Set.ncard_image_of_injective _ fun _ _ => add_right_cancel]
        refine ⟨(hfin ?_).image _, rfl⟩
        rw [Nat.add_sub_cancel_left]
        exact (h.isGenerator_rung hy (show n ≤ N by omega)).2 hb
      · have e : {E | E ∈ S ∧ E (corner hc o 0 3) ≠ E (corner hc o (k + 1) 1)} = ∅ := by
          refine Set.eq_empty_iff_forall_notMem.2 fun E ⟨hE, hne⟩ => ?_
          rcases hne.lt_or_gt with hlt | hlt
          · exact hbr (h.flat_to_right hd hE.1 hE.2.1 hE.2.2.1 ha hao hb hlt).1
          · exact hb0 (h.flat_to_end hd hE.1 hE.2.1 hE.2.2.1 ha hao hb hlt).1
        rw [e, if_neg (by tauto)]
        exact ⟨Set.finite_empty, Set.ncard_empty _⟩
  rw [hdecomp, Set.ncard_union_eq hdisj (hfin hy) key.1, key.2]

omit hx hy ha hao hb hbo

/-- **The block of the second arc in the changed basis** counts the functions of index one of the
code without the first arc. -/
theorem conj_apply_outside {u v : Gen circ} (hu : ¬ InFirstArc h u) (hv : ¬ InFirstArc h v) :
    (changeBasis h * countMatrix hc P * changeBasis h) u v =
      ((flatOne hc (outsideArc hc o k) P u.1 v.1).ncard : ZMod 2) := by
  have := h.lt_left
  have hout : ∀ {w : Gen circ}, ¬ InFirstArc h w → point h w = 0 ∨ k < point h w := fun hw => by
    simp only [InFirstArc] at hw
    omega
  have hsrc : ¬ IsSource k N (point h u) := fun hs => by
    have := hout hu
    simp only [IsSource] at hs
    omega
  rw [h.ncard_flatOne hd hB u.2 v.2 (isAt_point h u) (hout hu) (isAt_point h v) (hout hv)]
  simp only [changeBasis, add_mul, one_mul, mul_add, mul_one, Matrix.add_apply, Matrix.mul_assoc,
    crossMatrix_mul_apply, dif_neg hsrc, mul_crossMatrix_apply, add_zero, countMatrix]
  by_cases hv' : IsTarget k N (point h v)
  · rw [dif_pos hv', if_pos (show point h v = 0 ∨ k < point h v ∧ point h v ≤ k + N from hv')]
    simp [uncrossed]
  · rw [dif_neg hv', if_neg (show ¬(point h v = 0 ∨ k < point h v ∧ point h v ≤ k + N) from hv')]
    simp

end FloerAnalysis.Gadget
