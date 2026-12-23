import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Straighten.Crossing

/-!
# The corners of the leaves that join two holes

The crossings on an oriented edge `e` enter it either from the end after it at its vertex or
from the end before it. Those of the first kind come from crossings or start there after a first
diagonal piece; those of the second kind all come from crossings. A start at a corner excludes
starts and passages at the two neighbouring places of the triangle. If at every most crossed
edge there is no start and a second edge of the triangle is most crossed too, the crossing in
the middle stays on most crossed edges for ever, which is absurd.

## Main statements

* `card_crossesOn_eq`, `starts_passes_eq_zero`, `false_of_forall_isNeutral`.
-/

namespace ConjectureProofs.FGDuality.Straighten

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function IXFlip

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {l : XTropicalPoint Γ}

/-- Where a piece turns to, read backwards: after a piece that was entered by a left turn. -/
theorem next_rev_of_lt {e : E × Bool} {j : ℤ} (h : j < l.coord e.1) :
    l.next (l.rev (e, j)) = (Γ.rot e, l.coord e.1 - 1 - j + l.coord (Γ.rot e).1) := by
  have hr : Γ.right (otherEnd e) = Γ.rot e := by rw [right_apply, otherEnd_otherEnd_eq]
  have hn : ¬ l.coord e.1 - 1 - j < 0 := by omega
  simp only [XTropicalPoint.next, XTropicalPoint.rev, if_neg hn, hr]

/-- Where a piece turns to, read backwards: after a piece that was entered by a right turn. -/
theorem next_rev_of_le {e : E × Bool} {j : ℤ} (h : l.coord e.1 ≤ j) :
    l.next (l.rev (e, j)) =
      (Γ.rot (Γ.rot e), l.coord e.1 - 1 - j + l.coord (Γ.rot (Γ.rot e)).1) := by
  have hr : Γ.left (otherEnd e) = Γ.rot (Γ.rot e) := by
    refine Γ.rot.injective ?_
    rw [rot_left, otherEnd_otherEnd_eq, Γ.rot_rot_rot]
  have hn : l.coord e.1 - 1 - j < 0 := by omega
  simp only [XTropicalPoint.next, XTropicalPoint.rev, if_pos hn, hr]

variable [Fintype E]

open Classical in
variable (l) in
/-- The crossings that enter an oriented edge by a right turn from a first diagonal piece. -/
noncomputable def starts (e : E × Bool) : ℕ :=
  ((crossesOn l e).filter fun j =>
    l.coord e.1 ≤ j ∧ AllRight l (l.next (l.rev (e, j)))).card

open Classical in
variable (l) in
/-- The crossings that enter an oriented edge by a right turn from a crossing. -/
noncomputable def passes (e : E × Bool) : ℕ :=
  ((crossesOn l e).filter fun j =>
    l.coord e.1 ≤ j ∧ ¬ AllRight l (l.next (l.rev (e, j)))).card

/-- The crossings entered by a right turn are starts or passages. -/
theorem card_filter_le (e : E × Bool) :
    ((crossesOn l e).filter fun j => l.coord e.1 ≤ j).card = starts l e + passes l e := by
  classical
  unfold starts passes
  rw [← Finset.card_filter_add_card_filter_not (fun j => AllRight l (l.next (l.rev (e, j)))),
    Finset.filter_filter, Finset.filter_filter]

variable (hD : ∀ p, 0 ≤ l.holeSum p)
include hD

/-- The crossings entered by a left turn are, backwards, the passages at the next end. -/
theorem card_filter_lt (e : E × Bool) :
    ((crossesOn l e).filter fun j => j < l.coord e.1).card = passes l (Γ.rot e) := by
  classical
  unfold passes
  refine Finset.card_nbij' (fun j => l.coord e.1 - 1 - j + l.coord (Γ.rot e).1)
    (fun i => l.coord (Γ.rot e).1 - 1 - i + l.coord e.1) ?_ ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hj ⊢
    obtain ⟨⟨h1, h2, h3⟩, hlt⟩ := hj
    have hn := next_rev_of_lt (l := l) hlt
    have hs : 0 ≤ (l.rev (e, j)).2 := by show 0 ≤ l.coord e.1 - 1 - j; omega
    have hr : ¬ AllRight l (l.rev (l.next (l.rev (e, j)))) := fun h =>
      absurd ((allRight_rev_next _).1 h).1 (not_lt.2 hs)
    have hf : ¬ AllRight l (l.next (l.rev (e, j))) := fun h => h3 ((allRight_iff _).2 ⟨hs, h⟩)
    have hp : l.next (l.rev (e, j)) ∉ periodicPts l.next := fun h =>
      h1 (rev_mem_periodicPts.1 (next_mem_periodicPts.1 h))
    have hback : l.next (l.rev (l.next (l.rev (e, j)))) = (e, j) := by
      rw [next_rev_next, rev_rev]
    rw [hn] at hp hf hr hback
    dsimp only
    refine ⟨⟨hp, hf, hr⟩, by omega, ?_⟩
    rw [hback]
    exact h2
  · intro i hi
    rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi ⊢
    obtain ⟨⟨h1, h2, -⟩, hle, hpass⟩ := hi
    have hn : l.next (l.rev (Γ.rot e, i)) =
        (e, l.coord (Γ.rot e).1 - 1 - i + l.coord e.1) := by
      rw [next_rev_of_le hle, Γ.rot_rot_rot]
    have hp : l.next (l.rev (Γ.rot e, i)) ∉ periodicPts l.next := fun h =>
      h1 (rev_mem_periodicPts.1 (next_mem_periodicPts.1 h))
    have hr : ¬ AllRight l (l.rev (l.next (l.rev (Γ.rot e, i)))) := fun h => by
      have h' := ((allRight_rev_next _).1 h).2
      rw [rev_rev] at h'
      exact h2 h'
    rw [hn] at hp hr hpass
    dsimp only
    exact ⟨⟨hp, hpass, hr⟩, by omega⟩
  all_goals intro j _; simp only; omega

/-- **The crossings on an edge, corner by corner.** -/
theorem card_crossesOn_eq (e : E × Bool) :
    (crossesOn l e).card = starts l e + passes l e + passes l (Γ.rot e) := by
  rw [← card_filter_le, ← card_filter_lt hD e,
    ← Finset.card_filter_add_card_filter_not (fun j : ℤ => l.coord e.1 ≤ j)]
  simp only [not_le]

/-- A start at the end after an oriented edge leaves no start and no passage at the edge. -/
theorem starts_passes_eq_zero {e : E × Bool} (h : starts l (Γ.rot e) ≠ 0) :
    starts l e = 0 ∧ passes l e = 0 := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  rw [Finset.mem_filter] at hi
  obtain ⟨-, hle, hA⟩ := hi
  rw [next_rev_of_le hle, Γ.rot_rot_rot] at hA
  have key : ((crossesOn l e).filter fun j => l.coord e.1 ≤ j) = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
    rw [Finset.mem_filter, mem_crossesOn hD] at hj
    exact hj.1.2.1 (hA.mono (by omega))
  have h0 := card_filter_le (l := l) e
  rw [key, Finset.card_empty] at h0
  omega

omit hD

variable (l) in
/-- At the vertex of a most crossed edge there is no start, and one of the two other edges is
most crossed too. -/
def IsNeutral (M : ℕ) (e : E × Bool) : Prop :=
  starts l e = 0 ∧ starts l (Γ.rot e) = 0 ∧ starts l (Γ.rot (Γ.rot e)) = 0 ∧
    ((crossesOn l (Γ.rot e)).card = M ∨ (crossesOn l (Γ.rot (Γ.rot e))).card = M)

include hD

/-- The counts at the three corners of a triangle. -/
theorem triangle (e : E × Bool) :
    (crossesOn l e).card = starts l e + passes l e + passes l (Γ.rot e) ∧
    (crossesOn l (Γ.rot e)).card =
      starts l (Γ.rot e) + passes l (Γ.rot e) + passes l (Γ.rot (Γ.rot e)) ∧
    (crossesOn l (Γ.rot (Γ.rot e))).card =
      starts l (Γ.rot (Γ.rot e)) + passes l (Γ.rot (Γ.rot e)) + passes l e ∧
    (starts l (Γ.rot e) ≠ 0 → starts l e = 0 ∧ passes l e = 0) ∧
    (starts l (Γ.rot (Γ.rot e)) ≠ 0 → starts l (Γ.rot e) = 0 ∧ passes l (Γ.rot e) = 0) ∧
    (starts l e ≠ 0 → starts l (Γ.rot (Γ.rot e)) = 0 ∧ passes l (Γ.rot (Γ.rot e)) = 0) := by
  have h3 := card_crossesOn_eq hD (Γ.rot (Γ.rot e))
  have n3 := starts_passes_eq_zero hD (e := Γ.rot (Γ.rot e))
  rw [Γ.rot_rot_rot] at h3 n3
  exact ⟨card_crossesOn_eq hD e, card_crossesOn_eq hD _, h3, starts_passes_eq_zero hD,
    starts_passes_eq_zero hD, n3⟩

/-- A triangle with two most crossed edges has no start. -/
theorem isNeutral_of_adjacent {M : ℕ} (hM : 0 < M) (hle : ∀ d, (crossesOn l d).card ≤ M)
    {e : E × Bool} (h1 : (crossesOn l e).card = M)
    (h2 : (crossesOn l (Γ.rot e)).card = M ∨ (crossesOn l (Γ.rot (Γ.rot e))).card = M) :
    IsNeutral l M e := by
  obtain ⟨c1, c2, c3, n1, n2, n3⟩ := triangle hD e
  have := hle e
  have := hle (Γ.rot e)
  have := hle (Γ.rot (Γ.rot e))
  refine ⟨?_, ?_, ?_, h2⟩ <;> rcases h2 with h2 | h2 <;> omega

omit hD [Fintype E] [DecidableEq E] in
/-- A finite set of integers has an element with any smaller number of elements below it. -/
theorem exists_card_filter_eq (S : Finset ℤ) {r : ℕ} (hr : r < S.card) :
    ∃ j ∈ S, (S.filter fun i => i < j).card = r := by
  refine ⟨S.orderEmbOfFin rfl ⟨r, hr⟩, S.orderEmbOfFin_mem rfl _, ?_⟩
  have h : (S.filter fun i => i < S.orderEmbOfFin rfl ⟨r, hr⟩) =
      (Finset.Iio (⟨r, hr⟩ : Fin S.card)).map (S.orderEmbOfFin rfl).toEmbedding := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hi, hlt⟩
      obtain ⟨a, rfl⟩ := (Set.ext_iff.1 (S.range_orderEmbOfFin rfl) i).2 hi
      exact ⟨a, (S.orderEmbOfFin rfl).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨S.orderEmbOfFin_mem rfl a, (S.orderEmbOfFin rfl).lt_iff_lt.2 ha⟩
  rw [h, Finset.card_map, Fin.card_Iio]

omit hD [Fintype E] [DecidableEq E] in
/-- An element splits a finite set of integers. -/
theorem card_filter_lt_add {S : Finset ℤ} {j : ℤ} (hj : j ∈ S) :
    (S.filter fun i => i < j).card + (S.filter fun i => j < i).card + 1 = S.card := by
  have h : (S.filter fun i => ¬ i < j) = insert j (S.filter fun i => j < i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hi, hn⟩
      rcases eq_or_ne i j with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hi, by omega⟩
    · rintro (rfl | ⟨hi, hlt⟩)
      · exact ⟨hj, lt_irrefl _⟩
      · exact ⟨hi, by omega⟩
  rw [← Finset.card_filter_add_card_filter_not (s := S) (fun i => i < j), h,
    Finset.card_insert_of_notMem (by simp)]
  omega

/-- **A middle crossing on a most crossed edge is followed by another one.** -/
theorem middle_step {M : ℕ} (hM : 0 < M) (hle : ∀ d, (crossesOn l d).card ≤ M)
    {d : E × Bool} {j : ℤ} (hN : IsNeutral l M (otherEnd d)) (hc : IsCross l (d, j))
    (hcard : (crossesOn l d).card = M)
    (hrank : ((crossesOn l d).filter fun i => i < j).card = (M - 1) / 2) :
    ∃ d' j', l.next (d, j) = (d', j') ∧ IsCross l (d', j') ∧ (crossesOn l d').card = M ∧
      ((crossesOn l d').filter fun i => i < j').card = (M - 1) / 2 := by
  classical
  obtain ⟨a0, a1, a2, hor⟩ := hN
  obtain ⟨c1, c2, c3, -⟩ := triangle hD (otherEnd d)
  have hl2 := hle (Γ.rot (otherEnd d))
  have hl3 := hle (Γ.rot (Γ.rot (otherEnd d)))
  have ho : (otherEnd d).1 = d.1 := rfl
  have hM' := (card_crossesOn_otherEnd hD d).trans hcard
  have hneg : ((crossesOn l d).filter fun i => i < 0).card = passes l (otherEnd d) := by
    have h := card_filter_le (l := l) (otherEnd d)
    rw [a0, zero_add] at h
    rw [← h]
    refine Finset.card_nbij' (fun i => l.coord d.1 - 1 - i) (fun i => l.coord d.1 - 1 - i)
      ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi ⊢
      exact ⟨isCross_rev.2 hi.1, by rw [ho]; dsimp only; omega⟩
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi ⊢
      have h' := isCross_rev.2 hi.1
      unfold XTropicalPoint.rev at h'
      rw [otherEnd_otherEnd_eq, ho] at h'
      rw [ho] at hi
      exact ⟨h', by dsimp only; omega⟩
    all_goals intro i _; simp only; omega
  have hp : ∀ i, (d, i) ∉ periodicPts l.next → l.next (d, i) ∉ periodicPts l.next :=
    fun i hi h => hi (next_mem_periodicPts.1 h)
  have hlft : Γ.left d = Γ.rot (Γ.rot (otherEnd d)) := by
    refine Γ.rot.injective ?_
    rw [rot_left, Γ.rot_rot_rot]
  have hnL : ∀ i : ℤ, i < 0 → l.next (d, i) =
      (Γ.rot (Γ.rot (otherEnd d)), i + l.coord (Γ.rot (Γ.rot (otherEnd d))).1) := fun i hi => by
    simp only [XTropicalPoint.next, if_pos hi, hlft]
  have hnR : ∀ i : ℤ, 0 ≤ i → l.next (d, i) =
      (Γ.rot (otherEnd d), i + l.coord (Γ.rot (otherEnd d)).1) := fun i hi => by
    simp only [XTropicalPoint.next, if_neg (not_lt.2 hi), right_apply]
  by_cases hj : j < 0
  · have hsub : insert j ((crossesOn l d).filter fun i => i < j) ⊆
        (crossesOn l d).filter fun i => i < 0 := by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_filter] at hi
      rw [Finset.mem_filter]
      rcases hi with rfl | hi
      · exact ⟨(mem_crossesOn hD).2 hc, hj⟩
      · exact ⟨hi.1, by omega⟩
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), hrank, hneg] at h4
    have key : (crossesOn l (Γ.rot (Γ.rot (otherEnd d)))).card = M := by omega
    have step : ∀ i : ℤ, i < 0 →
        (IsCross l (l.next (d, i)) ↔ IsCross l (d, i)) := by
      intro i hi
      constructor
      · rintro ⟨h1, -, h3⟩
        exact ⟨fun h => h1 (next_mem_periodicPts.2 h), not_allRight_of_neg hi,
          fun h => h3 ((allRight_rev_next _).2 ⟨hi, h⟩)⟩
      · intro h
        refine ⟨hp i h.1, fun hA => ?_, fun hA => h.2.2 ((allRight_rev_next _).1 hA).2⟩
        refine absurd a0 (Finset.card_ne_zero.2 ⟨l.coord d.1 - 1 - i, ?_⟩)
        rw [Finset.mem_filter, mem_crossesOn hD]
        refine ⟨isCross_rev.2 h, by rw [ho]; omega, ?_⟩
        show AllRight l (l.next (l.rev (l.rev (d, i))))
        rw [rev_rev]
        exact hA
    refine ⟨_, _, hnL j hj, hnL j hj ▸ (step j hj).2 hc, key, ?_⟩
    rw [← hrank]
    refine Finset.card_nbij' (fun i => i - l.coord (Γ.rot (Γ.rot (otherEnd d))).1)
      (fun i => i + l.coord (Γ.rot (Γ.rot (otherEnd d))).1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi ⊢
      dsimp only
      refine ⟨(step _ (by omega)).1 ?_, by omega⟩
      rw [hnL _ (by omega)]
      simpa using hi.1
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi ⊢
      dsimp only
      refine ⟨?_, by omega⟩
      rw [← hnL _ (by omega)]
      exact (step _ (by omega)).2 hi.1
    all_goals intro i _; simp only; omega
  · have hj0 : 0 ≤ j := not_lt.1 hj
    have hsub : ((crossesOn l d).filter fun i => i < 0) ⊆
        (crossesOn l d).filter fun i => i < j := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hi.1, by omega⟩
    have h4 := Finset.card_le_card hsub
    rw [hrank, hneg] at h4
    have key : (crossesOn l (Γ.rot (otherEnd d))).card = M := by omega
    have step : ∀ i : ℤ, 0 ≤ i →
        (IsCross l (l.next (d, i)) ↔ IsCross l (d, i)) := by
      intro i hi
      constructor
      · intro h
        refine ⟨fun h' => h.1 (next_mem_periodicPts.2 h'),
          fun hA => h.2.1 ((allRight_iff _).1 hA).2, fun hA => ?_⟩
        refine absurd a1 (Finset.card_ne_zero.2 ⟨i + l.coord (Γ.rot (otherEnd d)).1, ?_⟩)
        rw [Finset.mem_filter, mem_crossesOn hD, ← hnR i hi, next_rev_next]
        exact ⟨h, by omega, hA⟩
      · intro h
        exact ⟨hp i h.1, fun hA => h.2.1 ((allRight_iff _).2 ⟨hi, hA⟩),
          fun hA => absurd ((allRight_rev_next _).1 hA).1 (not_lt.2 hi)⟩
    have hmem := hnR j hj0 ▸ (step j hj0).2 hc
    refine ⟨_, _, hnR j hj0, hmem, key, ?_⟩
    have habove : ((crossesOn l (Γ.rot (otherEnd d))).filter fun i =>
          j + l.coord (Γ.rot (otherEnd d)).1 < i).card =
        ((crossesOn l d).filter fun i => j < i).card := by
      refine Finset.card_nbij' (fun i => i - l.coord (Γ.rot (otherEnd d)).1)
        (fun i => i + l.coord (Γ.rot (otherEnd d)).1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi ⊢
        dsimp only
        refine ⟨(step _ (by omega)).1 ?_, by omega⟩
        rw [hnR _ (by omega)]
        simpa using hi.1
      · intro i hi
        rw [Finset.mem_coe, Finset.mem_filter, mem_crossesOn hD] at hi ⊢
        dsimp only
        refine ⟨?_, by omega⟩
        rw [← hnR _ (by omega)]
        exact (step _ (by omega)).2 hi.1
      all_goals intro i _; simp only; omega
    have e1 := card_filter_lt_add ((mem_crossesOn hD).2 hmem)
    have e2 := card_filter_lt_add ((mem_crossesOn hD).2 hc)
    omega

/-- **Not every most crossed edge is neutral.** -/
theorem false_of_forall_isNeutral {M : ℕ} (hM : 0 < M) (hle : ∀ d, (crossesOn l d).card ≤ M)
    {d₀ : E × Bool} (h₀ : (crossesOn l d₀).card = M)
    (hN : ∀ e, (crossesOn l e).card = M → IsNeutral l M e) : False := by
  obtain ⟨j₀, hj₀, hr₀⟩ :=
    exists_card_filter_eq (crossesOn l d₀) (r := (M - 1) / 2) (by omega)
  have inv : ∀ n, IsCross l (l.next^[n] (d₀, j₀)) ∧
      (crossesOn l (l.next^[n] (d₀, j₀)).1).card = M ∧
      ((crossesOn l (l.next^[n] (d₀, j₀)).1).filter
        fun i => i < (l.next^[n] (d₀, j₀)).2).card = (M - 1) / 2 := by
    intro n
    induction n with
    | zero => exact ⟨(mem_crossesOn hD).1 hj₀, h₀, hr₀⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨d', j', he, g1, g2, g3⟩ := middle_step hD hM hle
        (hN _ ((card_crossesOn_otherEnd hD _).trans h2)) h1 h2 h3
      rw [iterate_succ_apply', he]
      exact ⟨g1, g2, g3⟩
  obtain ⟨a, -, b, -, hne, hab⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo
    (f := fun n : ℕ => l.next^[n] (d₀, j₀)) (t := (crosses l : Set ((E × Bool) × ℤ)))
    (fun n _ => Finset.mem_coe.2 ((mem_crosses hD).2 (inv n).1)) (crosses l).finite_toSet
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  rw [show b = a + (b - a) by omega, iterate_add_apply] at hab
  exact (inv 0).1.1 (mk_mem_periodicPts (by omega : 0 < b - a)
    (((next_injective l).iterate a hab).symm))

end ConjectureProofs.FGDuality.Straighten
