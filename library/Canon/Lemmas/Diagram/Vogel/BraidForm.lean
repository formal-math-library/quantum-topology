/-
An oriented code without defects is the code of a closed braid.
-/
import Canon.Lemmas.Diagram.Vogel.BraidFormOrders
import Canon.Lemmas.Braid.ClosureDiagram.SeifertCircles
import Canon.Braid.ClosureDiagram
import Canon.Diagram.Reidemeister
import Mathlib.Data.Fin.Tuple.Sort

/-!
# A code without defects is a closed braid

In an oriented code without defects every Seifert circle has at most one neighbour on each side,
so the circles line up as strand positions, and the cyclic orders of the crossings between two
neighbours agree, so the crossings can be listed, circle by circle, in one order that induces the
cyclic order along each circle.  The code is then the code of the closure of a braid word.

## Main result

* `Diagram.PD.exists_isoCarrying_closureDiagram_of_not_hasDefect`: an oriented code without
  defects is a relabelling of the closure diagram of a braid word on as many strands as it has
  Seifert circles.
-/

namespace Diagram

/-- Elements joined left to right by a relation that is functional both ways and raises a grading
by one can be numbered so that it goes from a number to the next. -/
theorem exists_adjacent_positions {ι Q : Type*} [DecidableEq Q] (l r : ι → Q) (h : Q → ℚ)
    (hh : ∀ c, h (r c) = h (l c) + 1) (hlr : ∀ c c', l c = l c' → r c = r c')
    (hrl : ∀ c c', r c = r c' → l c = l c') (S : Finset Q) (hS : ∀ c, r c ∈ S → l c ∈ S) :
    ∃ pos : Q → ℕ, Set.InjOn pos (SetLike.coe S) ∧ (∀ q ∈ S, pos q < S.card) ∧
      ∀ c, r c ∈ S → pos (r c) = pos (l c) + 1 := by
  induction S using Finset.strongInduction with
  | H S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => 0, by simp, by simp, by simp⟩
    obtain ⟨m, hm, hmax⟩ := S.exists_max_image h hne
    have hlm : ∀ c, r c ∈ S → l c ≠ m := fun c hc he => by
      have h1 := hmax _ hc
      rw [hh, he] at h1
      linarith
    obtain ⟨pos, hinj, hlt, heq⟩ := ih (S.erase m) (Finset.erase_ssubset hm) fun c hc =>
      Finset.mem_erase.2 ⟨hlm c (Finset.mem_of_mem_erase hc), hS c (Finset.mem_of_mem_erase hc)⟩
    have hcard : (S.erase m).card + 1 = S.card := Finset.card_erase_add_one hm
    by_cases hpre : ∃ c, r c = m
    · obtain ⟨c₀, hc₀⟩ := hpre
      have ha : l c₀ ∈ S.erase m :=
        Finset.mem_erase.2 ⟨hlm c₀ (hc₀ ▸ hm), hS c₀ (hc₀ ▸ hm)⟩
      refine ⟨fun q => if q = m then pos (l c₀) + 1
        else if pos (l c₀) < pos q then pos q + 1 else pos q, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only at hxy
        by_cases hxm : x = m <;> by_cases hym : y = m <;> simp only [hxm, hym, if_true,
          if_false] at hxy ⊢
        · split_ifs at hxy <;> omega
        · split_ifs at hxy <;> omega
        · refine hinj (Finset.mem_erase.2 ⟨hxm, hx⟩) (Finset.mem_erase.2 ⟨hym, hy⟩) ?_
          split_ifs at hxy <;> omega
      · intro q hq
        have h1 := hlt _ ha
        by_cases hqm : q = m
        · simp only [hqm, if_true]
          omega
        · have h2 := hlt q (Finset.mem_erase.2 ⟨hqm, hq⟩)
          simp only [hqm, if_false]
          split_ifs <;> omega
      · intro c hc
        have hl := hlm c hc
        simp only [hl, if_false]
        by_cases hrm : r c = m
        · have hla : l c = l c₀ := hrl c c₀ (hrm.trans hc₀.symm)
          simp only [hrm, if_true, hla, lt_irrefl, if_false]
        · have h1 := heq c (Finset.mem_erase.2 ⟨hrm, hc⟩)
          have hne' : pos (l c) ≠ pos (l c₀) := fun he =>
            hrm ((hlr c c₀ (hinj (Finset.mem_erase.2 ⟨hl, hS c hc⟩) ha he)).trans hc₀)
          simp only [hrm, if_false]
          split_ifs <;> omega
    · refine ⟨fun q => if q = m then (S.erase m).card else pos q, ?_, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only at hxy
        by_cases hxm : x = m <;> by_cases hym : y = m <;> simp only [hxm, hym, if_true,
          if_false] at hxy ⊢
        · have := hlt y (Finset.mem_erase.2 ⟨hym, hy⟩)
          grind
        · have := hlt x (Finset.mem_erase.2 ⟨hxm, hx⟩)
          grind
        · exact hinj (Finset.mem_erase.2 ⟨hxm, hx⟩) (Finset.mem_erase.2 ⟨hym, hy⟩) hxy
      · intro q hq
        by_cases hqm : q = m
        · simp only [hqm, if_true]
          omega
        · have h2 := hlt q (Finset.mem_erase.2 ⟨hqm, hq⟩)
          simp only [hqm, if_false]
          omega
      · intro c hc
        have hrm : r c ≠ m := fun he => hpre ⟨c, he⟩
        simp only [hrm, hlm c hc, if_false]
        exact heq c (Finset.mem_erase.2 ⟨hrm, hc⟩)

/-- In a periodic sequence on which a key increases through a period, a first return to a
predicate is the cyclic successor for the key among the places with the predicate. -/
theorem cyclicNext_of_strictMono {X : Type*} (a : ℕ → X) (u : X → ℕ) {N i m : ℕ}
    (hper : ∀ j, a (j + N) = a j) (hmono : ∀ x y, x < y → y < N → u (a x) < u (a y))
    (P : X → Prop) (hi : i < N) (hm : 0 < m) (hPi : P (a i))
    (hnone : ∀ j, i < j → j < i + m → ¬ P (a j)) :
    (u (a i) < u (a (i + m)) ∧
        ∀ j < N, P (a j) → u (a j) ≤ u (a i) ∨ u (a (i + m)) ≤ u (a j)) ∨
      (u (a (i + m)) ≤ u (a i) ∧
        ∀ j < N, P (a j) → u (a (i + m)) ≤ u (a j) ∧ u (a j) ≤ u (a i)) := by
  have hmN : m ≤ N := by
    by_contra hlt
    exact hnone (i + N) (by omega) (by omega) (by rwa [hper])
  have hle : ∀ x y, x ≤ y → y < N → u (a x) ≤ u (a y) := fun x y hxy hy => by
    rcases hxy.eq_or_lt with rfl | hlt
    exacts [le_rfl, (hmono x y hlt hy).le]
  by_cases hwrap : i + m < N
  · refine Or.inl ⟨hmono _ _ (by omega) hwrap, fun j hj hP => ?_⟩
    by_cases h1 : j ≤ i
    · exact Or.inl (hle _ _ h1 hi)
    by_cases h2 : i + m ≤ j
    · exact Or.inr (hle _ _ h2 hj)
    exact absurd hP (hnone j (by omega) (by omega))
  · obtain ⟨k, hk⟩ : ∃ k, i + m = k + N := ⟨i + m - N, by omega⟩
    rw [hk, hper]
    refine Or.inr ⟨hle _ _ (by omega) hi, fun j hj hP => ⟨?_, ?_⟩⟩
    · by_contra h
      have hjk : j < k := by
        by_contra h'
        exact h (hle _ _ (by omega) hj)
      exact hnone (j + N) (by omega) (by omega) (by rwa [hper])
    · by_contra h
      have hij : i < j := by
        by_contra h'
        exact h (hle _ _ (by omega) hi)
      exact hnone j hij (by omega) hP

namespace PD

variable {D : PD} {o : D.Orientation}

/-- The step along a circle repeats after the period of a dart. -/
theorem seifertPerm_pow_add_minimalPeriod (d : D.Dart) (j : ℕ) :
    (D.seifertPerm o ^ (j + Function.minimalPeriod (D.seifertPerm o) d)) d =
      (D.seifertPerm o ^ j) d := by
  rw [pow_add, Equiv.Perm.mul_apply]
  congr 1
  rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_minimalPeriod]

/-- The period of a dart along its circle is positive. -/
theorem minimalPeriod_seifertPerm_pos (d : D.Dart) :
    0 < Function.minimalPeriod (D.seifertPerm o) d :=
  Function.minimalPeriod_pos_of_mem_periodicPts
    ((D.seifertPerm o).injective.mem_periodicPts d)

/-- The steps within one period from a dart give different darts. -/
theorem eq_of_seifertPerm_pow_eq {d : D.Dart} {i j : ℕ}
    (hi : i < Function.minimalPeriod (D.seifertPerm o) d)
    (hj : j < Function.minimalPeriod (D.seifertPerm o) d)
    (h : (D.seifertPerm o ^ i) d = (D.seifertPerm o ^ j) d) : i = j := by
  rw [← Equiv.Perm.iterate_eq_pow, ← Equiv.Perm.iterate_eq_pow] at h
  exact Function.iterate_injOn_Iio_minimalPeriod hi hj h

/-- A dart with the direction and the circle of a given one is reached within a period. -/
theorem exists_seifertPerm_index {d d' : D.Dart} (hout : o.out d = o.out d')
    (h : D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) d') :
    ∃ i < Function.minimalPeriod (D.seifertPerm o) d, (D.seifertPerm o ^ i) d = d' := by
  obtain ⟨i, hi⟩ := (D.sameCycle_of_dartCircle_eq o hout h).exists_nat_pow_eq
  refine ⟨i % Function.minimalPeriod (D.seifertPerm o) d,
    Nat.mod_lt _ (minimalPeriod_seifertPerm_pos d), ?_⟩
  rw [← Equiv.Perm.iterate_eq_pow, Function.iterate_mod_minimalPeriod_eq,
    Equiv.Perm.iterate_eq_pow, hi]

/-- The darts reached along a circle from a dart at which a strand leaves lie on its circle, and
strands leave at them. -/
theorem out_and_dartCircle_pow {d : D.Dart} (hd : o.out d = true) (i : ℕ) :
    o.out ((D.seifertPerm o ^ i) d) = true ∧
      D.dartCircle (D.seifertResolution o) ((D.seifertPerm o ^ i) d) = D.dartCircle
          (D.seifertResolution o) d := by
  induction i with
  | zero => exact ⟨hd, rfl⟩
  | succ i ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, out_seifertPerm, dartCircle_seifertPerm]
    exact ih

/-- The two circles beside a crossing are different. -/
theorem leftCircle_ne_rightCircle (c : D.Crossing) : D.leftCircle o c ≠ D.rightCircle o c := by
  obtain ⟨h, hh⟩ := D.exists_circle_numbering o
  intro he
  have := hh c
  rw [he] at this
  linarith

/-- **Keys for the crossings.**  Without defects, and with the circles at strand positions, the
crossings have keys that increase once around every circle below a given position. -/
theorem exists_circle_keys (hD : ¬ D.HasDefect o)
    (pos : D.Circle (D.seifertResolution o) → ℕ)
    (hinj : ∀ d d', pos (D.dartCircle (D.seifertResolution o) d) = pos (D.dartCircle
        (D.seifertResolution o) d') →
      D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) d')
    (hpos : ∀ c, pos (D.rightCircle o c) = pos (D.leftCircle o c) + 1) (p : ℕ) :
    ∃ t : D.Crossing → ℕ, ∀ d, pos (D.dartCircle (D.seifertResolution o) d) < p → ∃ d₀, o.out d₀ =
        true ∧
      D.dartCircle (D.seifertResolution o) d₀ = D.dartCircle (D.seifertResolution o) d ∧
      ∀ i j, i < j → j < Function.minimalPeriod (D.seifertPerm o) d₀ →
        t ((D.seifertPerm o ^ i) d₀).1 < t ((D.seifertPerm o ^ j) d₀).1 := by
  classical
  induction p with
  | zero => exact ⟨fun _ => 0, fun d h => absurd h (Nat.not_lt_zero _)⟩
  | succ p ih =>
    obtain ⟨t, ht⟩ := ih
    by_cases hZ : ∃ d, pos (D.dartCircle (D.seifertResolution o) d) = p
    swap
    · exact ⟨t, fun d hd => ht d (by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
        exacts [h, absurd ⟨d, h⟩ hZ])⟩
    obtain ⟨dZ, hdZ⟩ := hZ
    set Z := D.dartCircle (D.seifertResolution o) dZ with hZdef
    have hR : ∀ x, pos (D.dartCircle (D.seifertResolution o) (x, D.outLeft o x + 1)) = pos
        (D.leftCircle o x) + 1 := hpos
    -- the new keys change nothing on the circles already done
    have hold : ∀ (t' : D.Crossing → ℕ) (f : ℕ → ℕ), StrictMono f →
        (∀ x, D.leftCircle o x ≠ Z → t' x = f (t x)) →
        ∀ d, pos (D.dartCircle (D.seifertResolution o) d) < p → ∃ d₀, o.out d₀ = true ∧
          D.dartCircle (D.seifertResolution o) d₀ = D.dartCircle (D.seifertResolution o) d ∧
          ∀ i j, i < j → j < Function.minimalPeriod (D.seifertPerm o) d₀ →
            t' ((D.seifertPerm o ^ i) d₀).1 < t' ((D.seifertPerm o ^ j) d₀).1 := by
      intro t' f hf ht' d hd
      obtain ⟨d₀, h0, hc, hmono⟩ := ht d hd
      have hne : ∀ i, D.leftCircle o ((D.seifertPerm o ^ i) d₀).1 ≠ Z := by
        intro i he
        have h1 := (out_and_dartCircle_pow h0 i).2
        rw [hc] at h1
        rcases D.dartCircle_eq_left_or_right o ((D.seifertPerm o ^ i) d₀) with e | e
        · rw [← h1, e, he, hdZ] at hd
          exact lt_irrefl _ hd
        · rw [← h1, e, hpos, he, hdZ] at hd
          omega
      exact ⟨d₀, h0, hc, fun i j hij hj => by
        rw [ht' _ (hne i), ht' _ (hne j)]
        exact hf (hmono i j hij hj)⟩
    suffices ∃ (t' : D.Crossing → ℕ) (f : ℕ → ℕ) (e₀ : D.Dart), StrictMono f ∧
        (∀ x, D.leftCircle o x ≠ Z → t' x = f (t x)) ∧ o.out e₀ = true ∧
        D.dartCircle (D.seifertResolution o) e₀ = Z ∧ ∀ i j, i < j → j < Function.minimalPeriod
            (D.seifertPerm o) e₀ →
          t' ((D.seifertPerm o ^ i) e₀).1 < t' ((D.seifertPerm o ^ j) e₀).1 by
      obtain ⟨t', f, e₀, hf, ht', h0, hc, hmono⟩ := this
      refine ⟨t', fun d hd => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h | h
      · exact hold t' f hf ht' d h
      · exact ⟨e₀, h0, hc.trans (hinj dZ d (hdZ.trans h.symm)), hmono⟩
    by_cases hroot : ∃ c, D.rightCircle o c = Z
    swap
    · -- a circle without left neighbour takes any starting point
      obtain ⟨e₀, h0, hc⟩ : ∃ e₀, o.out e₀ = true ∧ D.dartCircle (D.seifertResolution o) e₀ = Z :=
          by
        cases hd : o.out dZ with
        | true => exact ⟨dZ, hd, rfl⟩
        | false => exact ⟨D.edge dZ, by rw [o.out_edge, hd]; rfl, D.dartCircle_edge _ dZ⟩
      have hidx : ∀ x : D.Crossing, ∃ i, D.leftCircle o x = Z →
          i < Function.minimalPeriod (D.seifertPerm o) e₀ ∧
            (D.seifertPerm o ^ i) e₀ = (x, D.outLeft o x) := by
        intro x
        by_cases hx : D.leftCircle o x = Z
        · obtain ⟨i, hi, hi'⟩ := exists_seifertPerm_index (d := e₀) (d' := (x, D.outLeft o x))
            (h0.trans (D.out_outLeft o x).symm) (hc.trans hx.symm)
          exact ⟨i, fun _ => ⟨hi, hi'⟩⟩
        · exact ⟨0, fun h => absurd h hx⟩
      choose idx hidx using hidx
      refine ⟨fun x => if D.leftCircle o x = Z then idx x else t x, id, e₀, strictMono_id,
        fun x hx => if_neg hx, h0, hc, fun i j hij hj => ?_⟩
      have hval : ∀ i, i < Function.minimalPeriod (D.seifertPerm o) e₀ →
          D.leftCircle o ((D.seifertPerm o ^ i) e₀).1 = Z ∧
            idx ((D.seifertPerm o ^ i) e₀).1 = i := by
        intro i hi
        obtain ⟨h1, h2⟩ := out_and_dartCircle_pow h0 i
        rw [hc] at h2
        rcases D.eq_of_out o h1 with e | e
        · rw [e] at h2
          obtain ⟨h3, h4⟩ := hidx _ h2
          exact ⟨h2, eq_of_seifertPerm_pow_eq h3 hi (h4.trans e.symm)⟩
        · rw [e] at h2
          exact absurd ⟨_, h2⟩ hroot
      simp only [(hval i (hij.trans hj)).1, (hval j hj).1, if_true, (hval i (hij.trans hj)).2,
        (hval j hj).2]
      exact hij
    -- otherwise start at the crossing with the least key and keep its order
    obtain ⟨c₁, hc₁⟩ := hroot
    obtain ⟨c₀, hc₀, hmin⟩ := (Finset.univ.filter fun c => D.rightCircle o c = Z).exists_min_image
      t ⟨c₁, by simp [hc₁]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₀ hmin
    set e₀ : D.Dart := (c₀, D.outLeft o c₀ + 1) with he₀
    set N := Function.minimalPeriod (D.seifertPerm o) e₀ with hN
    let a : ℕ → D.Dart := fun i => (D.seifertPerm o ^ i) e₀
    let IsR : ℕ → Prop := fun i => a i = ((a i).1, D.outLeft o (a i).1 + 1)
    have h0 : o.out e₀ = true := D.out_outLeft_add_one o c₀
    have hIsR0 : IsR 0 := rfl
    have hcirc : ∀ i, D.dartCircle (D.seifertResolution o) (a i) = Z := fun i =>
      (out_and_dartCircle_pow h0 i).2.trans hc₀
    have hIsR : ∀ i, IsR i → D.rightCircle o (a i).1 = Z ∧ D.leftCircle o (a i).1 ≠ Z := by
      intro i hi
      have h1 : D.rightCircle o (a i).1 = Z := by
        rw [← hcirc i]
        exact congrArg (D.dartCircle (D.seifertResolution o)) hi.symm
      exact ⟨h1, fun he => leftCircle_ne_rightCircle _ (he.trans h1.symm)⟩
    have hIsL : ∀ i, ¬ IsR i →
        a i = ((a i).1, D.outLeft o (a i).1) ∧ D.leftCircle o (a i).1 = Z := by
      intro i hi
      have h1 := (D.eq_of_out o (out_and_dartCircle_pow h0 i).1).resolve_right hi
      refine ⟨h1, ?_⟩
      rw [← hcirc i]
      exact congrArg (D.dartCircle (D.seifertResolution o)) h1.symm
    -- the order along the left neighbour is the order along this circle
    have hleft : ∀ c, D.rightCircle o c = Z → D.leftCircle o c = D.leftCircle o c₀ :=
      fun c hc => leftCircle_eq_of_rightCircle_eq hD (hc.trans hc₀.symm)
    obtain ⟨d₀, hd₀, hd₀c, hmono⟩ := ht (c₀, D.outLeft o c₀) (by
      have := hpos c₀
      rw [hc₀, hdZ] at this
      change pos (D.leftCircle o c₀) < p
      omega)
    have hidxL : ∀ c, D.rightCircle o c = Z → ∃ i < Function.minimalPeriod (D.seifertPerm o) d₀,
        (D.seifertPerm o ^ i) d₀ = (c, D.outLeft o c) := fun c hc =>
      exists_seifertPerm_index (hd₀.trans (D.out_outLeft o c).symm) (hd₀c.trans (hleft c hc).symm)
    have hconsec : ∀ r j, r < j → j < N → IsR r → IsR j → (∀ i, r < i → i < j → ¬ IsR i) →
        t (a r).1 < t (a j).1 := by
      intro r j hrj hj hr hjR hbetween
      have hpow : ∀ i, (D.seifertPerm o ^ i) ((a r).1, D.outLeft o (a r).1 + 1) = a (i + r) := by
        intro i
        rw [← hr]
        exact (Equiv.Perm.mul_apply _ _ _).symm.trans (by rw [← pow_add])
      obtain ⟨m, hm, hend, hmid⟩ := exists_firstReturn_left hD (c := (a r).1) (c' := (a j).1)
        (m := j - r) (by omega)
        ((hpow (j - r)).trans (by rw [show j - r + r = j by omega]; exact hjR))
        (fun i h1 h2 => ⟨_, (hpow i).trans (hIsL _ (hbetween _ (by omega) (by omega))).1⟩)
      obtain ⟨i₀, hi₀, hi₀'⟩ := hidxL _ (hIsR r hr).1
      have hshift : ∀ i, (D.seifertPerm o ^ (i₀ + i)) d₀ =
          (D.seifertPerm o ^ i) ((a r).1, D.outLeft o (a r).1) := by
        intro i
        rw [← hi₀', add_comm, pow_add, Equiv.Perm.mul_apply]
      rcases cyclicNext_of_strictMono (fun i => (D.seifertPerm o ^ i) d₀) (fun d => t d.1)
        (seifertPerm_pow_add_minimalPeriod d₀) hmono
        (fun d => d = (d.1, D.outLeft o d.1)) hi₀ hm (by rw [hi₀'])
        (fun k hk1 hk2 hk => by
          obtain ⟨x, hx⟩ := hmid (k - i₀) (by grind) (by omega)
          rw [← hshift, show i₀ + (k - i₀) = k by grind] at hx
          simp only [hx] at hk
          have key : ∀ k : ZMod 4, k + 1 ≠ k := by decide
          exact key _ (Prod.mk.inj hk).2) with h | h
      · simpa [hi₀', hshift, hend] using h.1
      · exfalso
        obtain ⟨i₁, hi₁, hi₁'⟩ := hidxL c₀ hc₀
        have h1 := (h.2 i₁ hi₁ (by simp [hi₁'])).1
        simp only [hshift, hend, hi₁'] at h1
        have h2 := hmin _ (hIsR j hjR).1
        obtain ⟨i₂, hi₂, hi₂'⟩ := hidxL _ (hIsR j hjR).1
        have hii : i₂ = i₁ := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
          · have := hmono _ _ hlt hi₁
            rw [hi₁', hi₂'] at this
            simp only at this
            grind
          · have := hmono _ _ hlt hi₂
            rw [hi₁', hi₂'] at this
            simp only at this
            grind
        have hcj : (a j).1 = c₀ := by
          rw [hii, hi₁'] at hi₂'
          exact (congrArg Prod.fst hi₂').symm
        have hj0 : j = 0 := eq_of_seifertPerm_pow_eq hj (minimalPeriod_seifertPerm_pos e₀) (by
          rw [pow_zero, Equiv.Perm.one_apply]
          exact hjR.trans (by rw [hcj]))
        grind
    have hRmono : ∀ j, j < N → IsR j → ∀ i, i < j → IsR i → t (a i).1 < t (a j).1 := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ihj =>
        intro hj hjR i hij hiR
        obtain ⟨hr1, hr2, hr3⟩ : i ≤ Nat.findGreatest IsR (j - 1) ∧
            IsR (Nat.findGreatest IsR (j - 1)) ∧ Nat.findGreatest IsR (j - 1) ≤ j - 1 :=
          ⟨Nat.le_findGreatest (by omega) hiR, Nat.findGreatest_spec (by omega) hiR,
            Nat.findGreatest_le _⟩
        have hstep := hconsec _ j (by omega) hj hr2 hjR fun k hk1 hk2 hk =>
          Nat.findGreatest_is_greatest hk1 (by grind) hk
        rcases hr1.eq_or_lt with he | hlt
        · rwa [← he] at hstep
        · exact (ihj _ (by omega) (by omega) hr2 i hlt hiR).trans hstep
    have hidx : ∀ x : D.Crossing, ∃ i, D.leftCircle o x = Z →
        i < N ∧ a i = (x, D.outLeft o x) := by
      intro x
      by_cases hx : D.leftCircle o x = Z
      · obtain ⟨i, hi, hi'⟩ := exists_seifertPerm_index (d := e₀) (d' := (x, D.outLeft o x))
          (h0.trans (D.out_outLeft o x).symm) ((hcirc 0).trans hx.symm)
        exact ⟨i, fun _ => ⟨hi, hi'⟩⟩
      · exact ⟨0, fun h => absurd h hx⟩
    choose idx hidx using hidx
    let r : ℕ → ℕ := Nat.findGreatest IsR
    refine ⟨fun x => if D.leftCircle o x = Z then
        t (a (r (idx x))).1 * (N + 1) + (idx x - r (idx x)) else t x * (N + 1),
      fun v => v * (N + 1), e₀, fun u v huv => Nat.mul_lt_mul_of_pos_right huv (by grind),
      fun x hx => if_neg hx, h0, hc₀, fun i j hij hj => ?_⟩
    have hval : ∀ i, i < N →
        (if D.leftCircle o (a i).1 = Z then
          t (a (r (idx (a i).1))).1 * (N + 1) + (idx (a i).1 - r (idx (a i).1))
          else t (a i).1 * (N + 1)) = t (a (r i)).1 * (N + 1) + (i - r i) := by
      intro i hi
      by_cases hR : IsR i
      · rw [if_neg (hIsR i hR).2, show r i = i from le_antisymm (Nat.findGreatest_le i)
          (Nat.le_findGreatest le_rfl hR), Nat.sub_self, add_zero]
      · obtain ⟨h1, h2⟩ := hIsL i hR
        obtain ⟨h3, h4⟩ := hidx _ h2
        rw [if_pos h2, eq_of_seifertPerm_pow_eq h3 hi (h4.trans h1.symm)]
    refine (hval i (hij.trans hj)).trans_lt (lt_of_lt_of_eq ?_ (hval j hj).symm)
    have hri : r i ≤ i := Nat.findGreatest_le _
    have hrj : r j ≤ j := Nat.findGreatest_le _
    have hrr : r i ≤ r j := Nat.findGreatest_mono_right _ hij.le
    rcases hrr.eq_or_lt with he | hlt
    · rw [he]
      omega
    · have h1 : t (a (r i)).1 < t (a (r j)).1 := hRmono (r j) (hrj.trans_lt hj)
        (Nat.findGreatest_spec (Nat.zero_le j) hIsR0) (r i) hlt
        (Nat.findGreatest_spec (Nat.zero_le i) hIsR0)
      have h2 := Nat.mul_le_mul_right (N + 1) (Nat.succ_le_of_lt h1)
      rw [Nat.succ_mul] at h2
      omega

/-- The Seifert circles through the crossings and the components without crossings together make
up the circles of the oriented resolution. -/
theorem card_image_dartCircle_add_loops :
    (Finset.univ.image (D.dartCircle (D.seifertResolution o))).card + D.loops =
      D.numCircles (D.seifertResolution o) := by
  have hsplit : (Finset.univ.image (D.dartCircle (D.seifertResolution o)))ᶜ =
      Finset.univ.image (D.loopCircle (D.seifertResolution o)) := by
    ext C
    rcases D.exists_eq_dartCircle_or_eq_loopCircle _ C with ⟨d, rfl⟩ | ⟨l, rfl⟩
    · simpa using fun l => (D.dartCircle_ne_loopCircle _ d l).symm
    · simpa using fun c i => D.dartCircle_ne_loopCircle _ (c, i) l
  have h := Finset.card_add_card_compl
    (Finset.univ.image (D.dartCircle (D.seifertResolution o)))
  rw [hsplit, Finset.card_image_of_injective _ (D.loopCircle_injective _), Finset.card_univ,
    Fintype.card_fin, card_circle] at h
  exact h

/-- **A code without defects is a closed braid.**  An oriented code in which no face is a defect
is, with its directions, a relabelling of the closure diagram of a braid word on as many strands
as the code has Seifert circles. -/
theorem exists_isoCarrying_closureDiagram_of_not_hasDefect (hD : ¬ D.HasDefect o) :
    ∃ w : List (Fin (D.numCircles (D.seifertResolution o) - 1) × Bool),
      PD.IsoCarrying D (Braid.closureDiagram w) o.out (Braid.closureOrientation w).out := by
  classical
  set S := Finset.univ.image (D.dartCircle (D.seifertResolution o)) with hSdef
  have hcount : S.card + D.loops = D.numCircles (D.seifertResolution o) :=
    card_image_dartCircle_add_loops
  generalize hs : D.numCircles (D.seifertResolution o) = s at hcount ⊢
  obtain ⟨g, hg⟩ := D.exists_circle_numbering o
  have hmem : ∀ d, D.dartCircle (D.seifertResolution o) d ∈ S := fun d => Finset.mem_image_of_mem _
      (Finset.mem_univ d)
  obtain ⟨pos, hinjS, hlt, hposS⟩ := exists_adjacent_positions (D.leftCircle o) (D.rightCircle o) g
      hg
    (fun _ _ => rightCircle_eq_of_leftCircle_eq hD) (fun _ _ => leftCircle_eq_of_rightCircle_eq hD)
    S (fun c _ => hmem _)
  have hpos : ∀ c, pos (D.rightCircle o c) = pos (D.leftCircle o c) + 1 := fun c =>
    hposS c (hmem _)
  have hinj : ∀ d d', pos (D.dartCircle (D.seifertResolution o) d) = pos (D.dartCircle
      (D.seifertResolution o) d') →
      D.dartCircle (D.seifertResolution o) d = D.dartCircle (D.seifertResolution o) d' := fun d d'
          h => hinjS (hmem d) (hmem d') h
  obtain ⟨t, ht⟩ := exists_circle_keys hD pos hinj hpos s
  have hletter : ∀ c : D.Crossing, pos (D.leftCircle o c) < s - 1 := by
    intro c
    have h1 := hlt _ (hmem (c, D.outLeft o c + 1))
    have h2 := hpos c
    change pos (D.rightCircle o c) < S.card at h1
    omega
  let w : List (Fin (s - 1) × Bool) := List.ofFn fun j =>
    (⟨pos (D.leftCircle o (Tuple.sort t j)), hletter _⟩,
      D.isOver (Tuple.sort t j, D.outLeft o (Tuple.sort t j) + 2))
  let e : D.Crossing ≃ Fin w.length :=
    (Tuple.sort t).symm.trans (finCongr List.length_ofFn.symm)
  refine ⟨w, ?_⟩
  have hget : ∀ c, (w.get (e c)).1.val = pos (D.leftCircle o c) ∧
      (w.get (e c)).2 = D.isOver (c, D.outLeft o c + 2) := by
    intro c
    have h1 : ∀ (j : Fin w.length) (j' : Fin D.numCrossings), j.val = j'.val →
        w.get j = (⟨pos (D.leftCircle o (Tuple.sort t j')), hletter _⟩,
          D.isOver (Tuple.sort t j', D.outLeft o (Tuple.sort t j') + 2)) := by
      intro j j' hj
      obtain ⟨j, hlt'⟩ := j
      obtain rfl : j = j'.val := hj
      exact List.getElem_ofFn hlt'
    rw [h1 (e c) ((Tuple.sort t).symm c) rfl]
    constructor <;> rw [Equiv.apply_symm_apply]
  -- the order of the letters refines the order of the keys
  have hord : ∀ x y, t x < t y → e x < e y := by
    intro x y hxy
    by_contra hle
    have h1 : ((Tuple.sort t).symm y : Fin _) ≤ (Tuple.sort t).symm x := by
      exact not_lt.1 fun h => hle h
    have h2 := Tuple.monotone_sort t h1
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h2
    grind
  have htouch : ∀ q x, Braid.Touches w q (e x) ↔
      q = pos (D.leftCircle o x) ∨ q = pos (D.rightCircle o x) := by
    intro q x
    rw [hpos]
    unfold Braid.Touches
    rw [(hget x).1]
  -- an arc leaving downwards
  have hout : ∀ c i, o.out (c, i) = true → (Braid.closureDiagram w).edge
      (e c, i + (3 - D.outLeft o c)) =
      (e (D.edge (c, i)).1,
        (D.edge (c, i)).2 + (3 - D.outLeft o (D.edge (c, i)).1)) := by
    intro c i hci
    set d : D.Dart := (c, i) with hd
    set c' := (D.edge d).1 with hc'
    set q := pos (D.dartCircle (D.seifertResolution o) d) with hq
    have hsucc : (D.seifertPerm o d).1 = c' := by
      rw [seifertPerm_apply, hc']
      unfold smooth
      split_ifs <;> rfl
    have hdown : Braid.dartAt w (e c) q true = i + (3 - D.outLeft o c) ∧
        Braid.Touches w q (e c) := by
      rw [htouch]
      have key : ∀ k : ZMod 4, k + (3 - k) = 3 ∧ k + 1 + (3 - k) = 0 := by decide
      rcases D.eq_of_out o hci with h | h
      · have hi : i = D.outLeft o c := (Prod.mk.inj h).2
        refine ⟨?_, Or.inl (by rw [hq, h]; rfl)⟩
        unfold Braid.dartAt
        rw [(hget c).1, if_pos (by rw [hq, h]; rfl), if_pos rfl, hi, (key _).1]
      · have hi : i = D.outLeft o c + 1 := (Prod.mk.inj h).2
        refine ⟨?_, Or.inr (by rw [hq, h]; rfl)⟩
        have hne : q ≠ pos (D.leftCircle o c) := by
          have := hpos c
          simp [hq, hd, hi, rightCircle] at this ⊢
          grind
        unfold Braid.dartAt
        rw [(hget c).1, if_neg hne, if_pos rfl, hi, (key _).2]
    have hup : Braid.dartAt w (e c') q false = (D.edge d).2 + (3 - D.outLeft o c') := by
      have hcirc : D.dartCircle (D.seifertResolution o) (D.edge d) = D.dartCircle
          (D.seifertResolution o) d := D.dartCircle_edge _ d
      have key : ∀ k : ZMod 4, k + 3 + (3 - k) = 2 ∧ k + 2 + (3 - k) = 1 := by decide
      rcases D.eq_of_not_out o (d := D.edge d) (by rw [o.out_edge, hci]; rfl) with h | h
      · rw [h, (D.dartCircle_above o c').1] at hcirc
        have hne : q ≠ pos (D.leftCircle o c') := by
          have := hpos c'
          rw [hq, ← hcirc]
          grind
        unfold Braid.dartAt
        rw [(hget c').1, if_neg hne, if_neg Bool.false_ne_true, congrArg Prod.snd h, (key _).2]
      · rw [h, (D.dartCircle_above o c').2] at hcirc
        unfold Braid.dartAt
        rw [(hget c').1, if_pos (by rw [hq, ← hcirc]), if_neg Bool.false_ne_true,
          congrArg Prod.snd h, (key _).1]
    obtain ⟨d₀, hd₀, hd₀c, hmono⟩ := ht d (by
      have := hlt _ (hmem d)
      omega)
    obtain ⟨i₀, hi₀, hi₀'⟩ := exists_seifertPerm_index (hd₀.trans hci.symm) hd₀c
    have hnext : (D.seifertPerm o ^ (i₀ + 1)) d₀ = D.seifertPerm o d := by
      rw [pow_succ', Equiv.Perm.mul_apply, hi₀']
    -- the crossings that touch the position are those along the circle
    have hon : ∀ x, Braid.Touches w q (e x) → ∃ j < Function.minimalPeriod (D.seifertPerm o) d₀,
        ((D.seifertPerm o ^ j) d₀).1 = x := by
      intro x hx
      obtain ⟨k, hk, hkc⟩ : ∃ k, o.out (x, k) = true ∧ D.dartCircle (D.seifertResolution o) (x, k)
          = D.dartCircle (D.seifertResolution o) d := by
        rcases (htouch q x).1 hx with h | h
        · exact ⟨_, D.out_outLeft o x, (hinj d (x, D.outLeft o x) h).symm⟩
        · exact ⟨_, D.out_outLeft_add_one o x, (hinj d (x, D.outLeft o x + 1) h).symm⟩
      obtain ⟨j, hj, hj'⟩ := exists_seifertPerm_index (hd₀.trans hk.symm) (hd₀c.trans hkc.symm)
      exact ⟨j, hj, by rw [hj']⟩
    have hT' : Braid.Touches w q (e c') := by
      rw [htouch]
      rcases D.dartCircle_eq_left_or_right o (D.edge d) with h | h <;>
        rw [D.dartCircle_edge] at h
      exacts [Or.inl (by rw [hq, h]), Or.inr (by rw [hq, h])]
    -- on one circle the order of the letters is the order of the keys
    have hcmp : ∀ x y, Braid.Touches w q (e x) → Braid.Touches w q (e y) →
        e x < e y → t x < t y := by
      intro x y hx hy hxy
      obtain ⟨jx, hjx, hjx'⟩ := hon x hx
      obtain ⟨jy, hjy, hjy'⟩ := hon y hy
      rcases lt_trichotomy jx jy with h | h | h
      · have := hmono _ _ h hjy
        rwa [hjx', hjy'] at this
      · rw [← hjx', h, hjy'] at hxy
        exact absurd hxy (lt_irrefl _)
      · have := hmono _ _ h hjx
        rw [hjx', hjy'] at this
        exact absurd hxy (lt_asymm (hord _ _ this))
    have hcyc : Braid.IsCyclicNext (Braid.Touches w q) (e c) (e c') := by
      rcases cyclicNext_of_strictMono (fun j => (D.seifertPerm o ^ j) d₀) (fun x => t x.1)
        (seifertPerm_pow_add_minimalPeriod d₀) hmono (fun _ => True) hi₀ one_pos trivial
        (fun j h1 h2 => absurd h2 (by grind)) with h | h <;>
        simp only [hi₀', hnext, hsucc] at h
      · refine ⟨hT', Or.inl ⟨hord _ _ h.1, fun m h1 h2 hm => ?_⟩⟩
        obtain ⟨x, rfl⟩ := e.surjective m
        obtain ⟨j, hj, rfl⟩ := hon x hm
        rcases h.2 j hj trivial with hle | hle
        · exact absurd (hcmp _ _ hdown.2 hm h1) (not_lt.2 hle)
        · exact absurd (hcmp _ _ hm hT' h2) (not_lt.2 hle)
      · refine ⟨hT', Or.inr ⟨not_lt.1 fun hlt' => absurd (hcmp _ _ hdown.2 hT' hlt')
          (not_lt.2 h.1), fun m h1 hm => ?_, fun m h2 hm => ?_⟩⟩
        · obtain ⟨x, rfl⟩ := e.surjective m
          obtain ⟨j, hj, rfl⟩ := hon x hm
          exact absurd (hcmp _ _ hdown.2 hm h1) (not_lt.2 (h.2 j hj trivial).2)
        · obtain ⟨x, rfl⟩ := e.surjective m
          obtain ⟨j, hj, rfl⟩ := hon x hm
          exact absurd (hcmp _ _ hm hT' h2) (not_lt.2 (h.2 j hj trivial).1)
    rw [← hdown.1, ← hup]
    exact Braid.closureEdge_below hdown.2 hcyc
  refine ⟨?_, e, fun c => 3 - D.outLeft o c, fun c i => ?_, fun c i => ?_, fun c i => ?_⟩
  · -- the untouched positions are the loops
    have htouched : (Finset.univ.filter fun q : Fin s => ∃ j, Braid.Touches w q j).card =
        S.card := by
      symm
      refine Finset.card_bij (fun Z hZ => (⟨pos Z, by have := hlt Z hZ; omega⟩ : Fin s))
        (fun Z hZ => ?_) (fun Z hZ Z' hZ' h => hinjS hZ hZ' (Fin.mk.inj h)) fun q hq => ?_
      · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hZ
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, e d.1, (htouch _ _).2 ?_⟩
        rcases D.dartCircle_eq_left_or_right o d with h | h
        exacts [Or.inl (congrArg pos h), Or.inr (congrArg pos h)]
      · obtain ⟨j, hj⟩ := (Finset.mem_filter.1 hq).2
        obtain ⟨x, rfl⟩ := e.surjective j
        rcases (htouch _ _).1 hj with h | h
        exacts [⟨_, hmem (x, D.outLeft o x), Fin.ext h.symm⟩,
          ⟨_, hmem (x, D.outLeft o x + 1), Fin.ext h.symm⟩]
    have huntouched : (Braid.closureDiagram w).loops =
        (Finset.univ.filter fun q : Fin s => ¬ ∃ j, Braid.Touches w q j).card := by
      change (Finset.univ.filter fun q : Fin s =>
        ∀ x ∈ w, q.val ≠ x.1.val ∧ q.val ≠ x.1.val + 1).card = _
      congr 1
      ext q
      simp [List.forall_mem_iff_getElem, Fin.forall_iff, Braid.Touches]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin s)))
      (p := fun q => ∃ j, Braid.Touches w q j)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  · cases hd : o.out (c, i) with
    | true => exact hout c i hd
    | false =>
      have h := hout (D.edge (c, i)).1 (D.edge (c, i)).2
        (by rw [Prod.mk.eta, o.out_edge, hd]; rfl)
      simp only [Prod.mk.eta, D.edge_edge] at h
      exact (congrArg (Braid.closureDiagram w).edge h).symm.trans
        ((Braid.closureDiagram w).edge_edge _)
  · change (decide (_ = 1 ∨ _ = 3) == (w.get (e c)).2) = _
    rw [(hget c).2, D.isOver_eq, D.isOver_eq]
    have key : ∀ (k j : ZMod 4) (b : Bool), (decide (j + (3 - k) = 1 ∨ j + (3 - k) = 3) ==
        (decide (k + 2 = 1 ∨ k + 2 = 3) == b)) = (decide (j = 1 ∨ j = 3) == b) := by decide
    exact key _ _ _
  · change decide (_ = 0 ∨ _ = 3) = _
    rw [out_eq_decide_outLeft]
    have key : ∀ k j : ZMod 4, decide (j + (3 - k) = 0 ∨ j + (3 - k) = 3) =
        decide (j = k ∨ j = k + 1) := by decide
    exact key _ _

end PD

end Diagram
