/-
Chains of squares along a curve in a nice pair of curve families.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsNiceDomain

/-!
# Chains of squares

In a nice pair every region without a marked point lies in a chain of regions to the left of an
arc of a curve of the second family: the first has a marked point, the middle ones are squares
and the last is a bigon or has a marked point.  Otherwise squares and bigons would fill a
component of the complement of that family.

## Main results

* `FloerAnalysis.Cells.CurvePair.IsNice.exists_squareChain`: the chain, with distinct regions.
* `FloerAnalysis.Cells.CurvePair.path_lenSum`: the arc under the chain.
-/

noncomputable section

open Set Function Filter Metric Topology HeegaardFloer HeegaardFloer.CurveFamily

namespace FloerAnalysis.DartMap

variable {H : Type*} (M : DartMap H)

/-- A step back of `next` is a quarter turn followed by a step along the curve. -/
theorem next_flip_rot (h : H) : M.next (M.flip (M.rot h)) = h := by
  rw [next_apply, M.flip_flip, M.rot_four]

/-- Going on along a curve from the opposite side of a square leads to the opposite side of the
region before. -/
theorem east_next_next {h : H} (h4 : M.next^[4] (M.east h) = M.east h) :
    M.east (M.next (M.next (M.east h))) = M.next (M.next h) := by
  have h3 : M.next (M.next (M.next (M.east h))) = M.flip (M.next h) := by
    refine M.next.injective ?_
    rw [M.next_eq_rot_east h, M.next_flip_rot]
    exact h4
  have h5 : M.east (M.next (M.next (M.east h))) =
      M.rot (M.rot (M.rot (M.next (M.next (M.next (M.east h)))))) := by
    rw [M.next_eq_rot_east (M.next (M.next (M.east h))), M.rot_four]
  rw [h5, h3, ← M.next_apply]

/-- The next region along a curve is not the opposite side of the same square. -/
theorem east_ne_next_next (h : H) : M.east h ≠ M.next (M.next h) := fun e => by
  have h1 := congrArg M.rot e
  rw [← M.next_eq_rot_east, M.next_apply (M.next h), M.rot_four] at h1
  exact M.flip_ne _ h1.symm

/-- Two steps of `next` keep the colour. -/
theorem colour_next_next (h : H) : M.colour (M.next (M.next h)) = M.colour h := by
  rw [M.colour_next, M.colour_next, Bool.not_not]

end FloerAnalysis.DartMap

namespace FloerAnalysis.Cells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

namespace CurvePair

variable (P : CurvePair S d)

/-- The length of the first `k` edges from a dart along its curve. -/
def lenSum (e : P.Dart) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, P.len (P.dartMap.east^[j] e)

/-- The arc from a dart along its curve, read from one of the darts on it. -/
theorem path_lenSum (e : P.Dart) (k : ℕ) :
    P.family (P.dartMap.east^[k] e) = P.family e ∧
      P.forward (P.dartMap.east^[k] e) = P.forward e ∧
      P.curveIndex (P.dartMap.east^[k] e) = P.curveIndex e ∧
      Circle.exp (P.angleOf (P.dartMap.east^[k] e)) =
        Circle.exp (P.angleOf e + sgn (P.forward e) * P.lenSum e k) := by
  induction k with
  | zero => simp [lenSum]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨h5, h6, h7, h8⟩ := P.east_spec (P.dartMap.east^[k] e)
    rw [Function.iterate_succ_apply']
    refine ⟨h5.trans h1, h6.trans h2, h7.trans h3, h8.trans ?_⟩
    rw [farAngle, h2, Circle.exp_add, h4, ← Circle.exp_add, lenSum, lenSum,
      Finset.sum_range_succ]
    congr 1
    ring

/-- Every dart returns along its curve. -/
theorem exists_east_iterate_eq (e : P.Dart) : ∃ N, 0 < N ∧ P.dartMap.east^[N] e = e := by
  obtain ⟨N, hN, h⟩ := (isOfFinOrder_of_finite P.dartMap.east).exists_pow_eq_one
  exact ⟨N, hN, by rw [← Equiv.Perm.coe_pow, h]; rfl⟩

/-- An unmarked corner with four corners in its region. -/
def IsSquareCorner (W : Set S) (a : P.Dart) : Prop :=
  ¬ P.IsMarked W a ∧ P.dartMap.next (P.dartMap.next a) ≠ a

variable {P} {W : Set S} [CompactSpace S]

/-- An unmarked corner returns after four steps of `next`, and its region is a bigon when it
returns after two, a square otherwise. -/
theorem IsNice.region_cases (hn : P.IsNice W) {a : P.Dart} (ha : ¬ P.IsMarked W a) :
    P.dartMap.next^[4] a = a ∧
      (P.dartMap.next (P.dartMap.next a) = a → Manifold3.IsPolygonRegion univ (P.union false)
        (P.union true) 2 (P.cornerRegion a)) ∧
      (P.dartMap.next (P.dartMap.next a) ≠ a → Manifold3.IsPolygonRegion univ (P.union false)
        (P.union true) 4 (P.cornerRegion a)) := by
  obtain ⟨n, hn24, hcard, -, hpow⟩ := hn.pow_next_iff ha
  have h2 : P.dartMap.next (P.dartMap.next a) = a ↔ n ∣ 2 := by
    simpa [Function.iterate_succ_apply] using hpow 2
  refine ⟨(hpow 4).2 (by rcases hn24 with rfl | rfl <;> norm_num), ?_⟩
  have huniq : ∀ m, Manifold3.IsPolygonRegion univ (P.union false) (P.union true) m
      (P.cornerRegion a) → m = n := fun m hm => by
    rw [← hcard]; exact (P.ncard_of_isPolygonRegion hm).symm
  rcases hn.isPolygonRegion (P.cornerPoint_mem_off a) (not_not.1 ha) with h | h <;>
    have hm := huniq _ h <;> subst hm
  · exact ⟨fun _ => h, fun hh => absurd (h2.2 dvd_rfl) hh⟩
  · exact ⟨fun hh => by have := h2.1 hh; omega, fun _ => h⟩

/-- Two steps of `next` keep the kind of a corner. -/
theorem IsNice.isSquareCorner_next_next (hn : P.IsNice W) {a : P.Dart}
    (ha : P.IsSquareCorner W a) : P.IsSquareCorner W (P.dartMap.next (P.dartMap.next a)) := by
  refine ⟨by rw [P.isMarked_next_iff, P.isMarked_next_iff]; exact ha.1, fun h => ha.2 ?_⟩
  exact h.symm.trans (by simpa [Function.iterate_succ_apply] using (hn.region_cases ha.1).1)

/-- A corner of the same family in an unmarked region is the corner or the opposite one. -/
theorem IsNice.eq_or_eq_next_next (hn : P.IsNice W) {a b : P.Dart} (ha : ¬ P.IsMarked W a)
    (hb : P.cornerRegion b = P.cornerRegion a) :
    (P.family b = P.family a → b = a ∨ b = P.dartMap.next (P.dartMap.next a)) ∧
      (P.family b ≠ P.family a →
        b = P.dartMap.next a ∨ b = P.dartMap.next (P.dartMap.next (P.dartMap.next a))) := by
  classical
  have : Fintype P.Dart := Fintype.ofFinite _
  obtain ⟨n, -, -, hball, hpow⟩ := hn.pow_next_iff ha
  obtain ⟨k, -, hk⟩ :=
    (P.sameCycle_of_isDisc (x := P.cornerPoint a) hball rfl hb).exists_pow_eq'
  have h4 := (hn.region_cases ha).1
  have hkmod : b = P.dartMap.next^[k % 4] a := by
    rw [← hk, Equiv.Perm.coe_pow]
    conv_lhs => rw [← Nat.mod_add_div k 4, Function.iterate_add_apply, Function.iterate_mul]
    rw [Function.iterate_fixed h4]
  have hcol : ∀ e, P.family (P.dartMap.next e) = !P.family e := P.dartMap.colour_next
  have : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases k % 4 <;> simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    at hkmod <;> subst hkmod <;> simp [hcol]

/-- A run of unmarked regions cannot be closed under crossing the first family. -/
theorem IsNice.no_closed_run (hn : P.IsNice W) (hW : W ⊆ P.off)
    (hcomp : ∀ q ∉ P.union true, ∃ w ∈ W, w ∈ connectedComponentIn (P.union true)ᶜ q)
    {e : P.Dart} (he : P.family e = true) {l : ℕ} (hl : 1 ≤ l)
    (hfree : ∀ j, 1 ≤ j → j ≤ l → ¬ P.IsMarked W (P.dartMap.east^[j] e))
    (h₀ : ∃ j, 1 ≤ j ∧ j ≤ l ∧
      P.cornerRegion (P.dartMap.east^[j] e) = P.cornerRegion e)
    (h₁ : ∃ j, 1 ≤ j ∧ j ≤ l ∧
      P.cornerRegion (P.dartMap.east^[j] e) = P.cornerRegion (P.dartMap.east^[l + 1] e)) :
    False := by
  classical
  set f : ℕ → P.Dart := fun j => P.dartMap.east^[j] e with hf
  set g : P.Dart → ℤ := fun a =>
    if ∃ j, 1 ≤ j ∧ j ≤ l ∧ P.cornerRegion (f j) = P.cornerRegion a then 1 else 0 with hg
  have hfam : ∀ j, P.family (f j) = true := fun j => (P.path_lenSum e j).1.trans he
  have hclosed : ∀ j, j ≤ l + 1 →
      ∃ i, 1 ≤ i ∧ i ≤ l ∧ P.cornerRegion (f i) = P.cornerRegion (f j) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h₀
    rcases hj.eq_or_lt with rfl | hjl
    · exact h₁
    · exact ⟨j, hj0, by omega, rfl⟩
  have hstep : ∀ a, P.family a = false → g a = 1 → g (P.flipDart a) = 1 := by
    intro a hc ha
    obtain ⟨j, hj1, hjl, hja⟩ : ∃ j, 1 ≤ j ∧ j ≤ l ∧ P.cornerRegion (f j) = P.cornerRegion a := by
      by_contra h
      rw [hg] at ha
      simp only [if_neg h] at ha
      exact zero_ne_one ha
    obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hfj := hfree (j + 1) hj1 hjl
    have hsucc : ∀ i, f (i + 1) = P.dartMap.east (f i) := fun i =>
      Function.iterate_succ_apply' _ _ _
    suffices h : ∃ i, i ≤ l + 1 ∧ P.cornerRegion (P.flipDart a) = P.cornerRegion (f i) by
      obtain ⟨i, hi, hia⟩ := h
      obtain ⟨i', h1, h2, h3⟩ := hclosed i hi
      simp only [hg]
      rw [if_pos ⟨i', h1, h2, h3.trans hia.symm⟩]
    have hne : P.family a ≠ P.family (f (j + 1)) := by rw [hc, hfam]; decide
    rcases (hn.eq_or_eq_next_next hfj hja.symm).2 hne with rfl | rfl
    · refine ⟨j + 2, by omega, ?_⟩
      rw [hsucc (j + 1), ← P.dartMap_flip, P.dartMap.next_eq_rot_east (f (j + 1)),
        ← P.cornerRegion_next (P.dartMap.flip _), P.dartMap.next_flip_rot]
    · refine ⟨j, by omega, ?_⟩
      have h3 : P.dartMap.next (P.dartMap.next (P.dartMap.next (f (j + 1)))) =
          P.dartMap.flip (P.dartMap.rot (f (j + 1))) := by
        refine P.dartMap.next.injective ?_
        rw [P.dartMap.next_flip_rot]
        exact (hn.region_cases hfj).1
      rw [h3, ← P.dartMap_flip, P.dartMap.flip_flip, hsucc j, ← P.dartMap.next_eq_rot_east,
        P.cornerRegion_next]
  have hface : P.dartMap.IsFaceConstant g := fun a => by
    simp only [hg, P.cornerRegion_next]
  have hmark : ∀ a, P.IsMarked W a → g a = 0 := fun a ha => by
    simp only [hg]
    rw [if_neg]
    rintro ⟨j, h1, h2, h3⟩
    exact hfree j h1 h2 (by rw [IsMarked, h3]; exact ha)
  have hg01 : ∀ a, g a = 0 ∨ g a = 1 := fun a => by
    simp only [hg]; split_ifs <;> simp
  have h0 := hn.eq_zero_of_no_jump hW (c := false) hcomp hface hmark fun a hc => by
    have hc' : P.family (P.flipDart a) = false := (P.flipDart_spec a).1.trans hc
    rcases hg01 a with h | h
    · rcases hg01 (P.flipDart a) with h' | h'
      · rw [h, h']
      · have := hstep _ hc' h'
        rw [P.flipDart_flipDart, h] at this
        exact absurd this zero_ne_one
    · rw [h, hstep a hc h]
  have h1 : g (f 1) = 1 := by
    simp only [hg]; rw [if_pos ⟨1, le_rfl, hl, rfl⟩]
  rw [h0] at h1
  exact zero_ne_one h1

/-- Behind every corner of the second family along its curve the first corner which is
not a square corner is reached through squares. -/
theorem IsNice.exists_back (hn : P.IsNice W) (hW : W ⊆ P.off)
    (hcomp : ∀ q ∉ P.union true, ∃ w ∈ W, w ∈ connectedComponentIn (P.union true)ᶜ q)
    {a : P.Dart} (ha : P.family a = true) :
    ∃ b k, 1 ≤ k ∧ P.family b = true ∧ ¬ P.IsSquareCorner W b ∧ P.dartMap.east^[k] b = a ∧
      ∀ j, 1 ≤ j → j < k → P.IsSquareCorner W (P.dartMap.east^[j] b) := by
  classical
  obtain ⟨N, hN, hNa⟩ := P.exists_east_iterate_eq a
  have hfam : ∀ j, P.family (P.dartMap.east^[j] a) = true := fun j =>
    (P.path_lenSum a j).1.trans ha
  by_cases hex : ∃ k, 1 ≤ k ∧ k ≤ N ∧ ¬ P.IsSquareCorner W (P.dartMap.east^[N - k] a)
  · obtain ⟨hk1, hkN, hk⟩ := Nat.find_spec hex
    set k := Nat.find hex
    refine ⟨_, k, hk1, hfam _, hk, ?_, fun j hj hjk => ?_⟩
    · rw [← Function.iterate_add_apply, show k + (N - k) = N by omega, hNa]
    · have := Nat.find_min hex (show k - j < k by omega)
      rw [not_and, not_and, not_not] at this
      have := this (by omega) (by omega)
      rwa [← Function.iterate_add_apply, show j + (N - k) = N - (k - j) by omega]
  · have hall : ∀ j, 1 ≤ j → j ≤ N → P.IsSquareCorner W (P.dartMap.east^[j] a) := fun j h1 h2 => by
      rcases h2.eq_or_lt with rfl | h
      · by_contra hh
        exact hex ⟨j, h1, le_rfl, by rw [Nat.sub_self]; simpa [hNa] using hh⟩
      · by_contra hh
        exact hex ⟨N - j, by omega, by omega, by rwa [show N - (N - j) = j by omega]⟩
    refine (hn.no_closed_run hW hcomp ha (Nat.one_le_of_lt hN)
      (fun j h1 h2 => (hall j h1 h2).1) ⟨N, hN, le_rfl, by rw [hNa]⟩
      ⟨1, le_rfl, hN, ?_⟩).elim
    rw [Function.iterate_succ_apply' _ N, hNa, Function.iterate_one]

/-- An unmarked region is reached along a curve of the second family from a marked corner
through squares. -/
theorem IsNice.exists_start (hn : P.IsNice W) (hW : W ⊆ P.off)
    (hcomp : ∀ q ∉ P.union true, ∃ w ∈ W, w ∈ connectedComponentIn (P.union true)ᶜ q)
    {a : P.Dart} (ha : P.family a = true) (hfree : ¬ P.IsMarked W a) :
    ∃ e i, 1 ≤ i ∧ P.family e = true ∧ P.IsMarked W e ∧
      P.cornerRegion (P.dartMap.east^[i] e) = P.cornerRegion a ∧
      ∀ j, 1 ≤ j → j < i → P.IsSquareCorner W (P.dartMap.east^[j] e) := by
  obtain ⟨b, k, hk, hbf, hbns, hbk, hbsq⟩ := hn.exists_back hW hcomp ha
  by_cases hbm : P.IsMarked W b
  · exact ⟨b, k, hk, hbf, hbm, by rw [hbk], hbsq⟩
  set f : ℕ → P.Dart := fun j => P.dartMap.east^[j] b with hf
  have hbb : P.dartMap.next (P.dartMap.next b) = b := by
    by_contra h
    exact hbns ⟨hbm, h⟩
  have hsucc : ∀ i, f (i + 1) = P.dartMap.east (f i) := fun i =>
    Function.iterate_succ_apply' _ _ _
  have hfree' : ∀ j, j ≤ k → ¬ P.IsMarked W (f j) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact hbm
    rcases hj.eq_or_lt with rfl | h
    · rw [hf]; simp only [hbk]; exact hfree
    · exact (hbsq j hj0 h).1
  -- the other side of the squares runs backwards
  have hback : ∀ m, m ≤ k → P.dartMap.east^[m] (P.dartMap.next (P.dartMap.next a)) =
      P.dartMap.next (P.dartMap.next (f (k - m))) := by
    intro m
    induction m with
    | zero => intro _; simp [hf, hbk]
    | succ m ih =>
      intro hm
      rw [Function.iterate_succ_apply', ih (by omega)]
      obtain ⟨t, ht⟩ : ∃ t, k - m = t + 1 := ⟨k - m - 1, by omega⟩
      rw [show k - (m + 1) = t by omega, ht, hsucc]
      exact P.dartMap.east_next_next (hsucc t ▸ (hn.region_cases (hfree' _ (by omega))).1)
  have hback' : P.dartMap.east^[k] (P.dartMap.next (P.dartMap.next a)) = b := by
    rw [hback k le_rfl, Nat.sub_self]
    exact hbb
  obtain ⟨e, l, hl, hef, hens, hel, hesq⟩ := hn.exists_back hW hcomp hbf
  have hem : P.IsMarked W e := by
    by_contra hem
    have hee : P.dartMap.next (P.dartMap.next e) = e := by
      by_contra h
      exact hens ⟨hem, h⟩
    -- two bigons close a run
    have hturn : ∀ c : P.Dart, ¬ P.IsMarked W c → P.dartMap.next (P.dartMap.next c) = c →
        ∀ c', P.dartMap.east c' = c →
          P.cornerRegion c' = P.cornerRegion (P.dartMap.east c) := by
      intro c _ hc c' hc'
      have h1 : P.dartMap.next c' = P.dartMap.rot c := by rw [P.dartMap.next_eq_rot_east, hc']
      have h2 : P.dartMap.next c = P.dartMap.flip (P.dartMap.rot c) := by
        refine P.dartMap.next.injective ?_
        rw [hc, P.dartMap.next_flip_rot]
      have h3 := congrArg P.dartMap.flip h2
      rw [P.dartMap.flip_flip, P.dartMap.next_eq_rot_east] at h3
      rw [← P.cornerRegion_next c', h1, ← P.cornerRegion_next (P.dartMap.east c), ← h3,
        ← P.cornerRegion_next (P.dartMap.flip _), P.dartMap.next_flip_rot,
        P.cornerRegion_next]
    obtain ⟨N, hN, hNe⟩ := P.exists_east_iterate_eq e
    set e₀ := P.dartMap.east^[N - 1] e
    have he₀ : P.dartMap.east e₀ = e := by
      rw [← Function.iterate_succ_apply' (⇑P.dartMap.east), show (N - 1).succ = N by omega, hNe]
    refine hn.no_closed_run hW hcomp (e := e₀) ((P.path_lenSum e _).1.trans hef)
      (l := l + 1) (by omega) (fun j h1 h2 => ?_) ⟨2, by omega, by omega, ?_⟩
      ⟨l, hl, by omega, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
      rw [Function.iterate_succ_apply, he₀]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact hem
      rcases (show j ≤ l by omega).eq_or_lt with rfl | h
      · rw [hel]; exact hbm
      · exact (hesq j hj h).1
    · rw [Function.iterate_succ_apply, he₀, Function.iterate_one]
      exact (hturn e hem hee e₀ he₀).symm
    · rw [show l + 1 + 1 = (l + 1).succ from rfl, Function.iterate_succ_apply, he₀,
        Function.iterate_succ_apply', hel]
      obtain ⟨t, ht⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
      rw [ht, Function.iterate_succ_apply, he₀]
      refine hturn b hbm hbb _ ?_
      rw [← Function.iterate_succ_apply' (⇑P.dartMap.east), show t.succ = l by omega, hel]
  -- the chain passes the region before it reaches the bigon
  have hkl : k < l := by
    by_contra hle
    have hlk : l ≤ k := not_lt.1 hle
    have h1 : P.dartMap.east^[l] (P.dartMap.east^[k - l] (P.dartMap.next (P.dartMap.next a))) =
        P.dartMap.east^[l] e := by
      rw [← Function.iterate_add_apply, show l + (k - l) = k by omega, hback', hel]
    have h2 := (P.dartMap.east.injective.iterate l) h1
    rw [hback (k - l) (by omega)] at h2
    refine hfree' (k - (k - l)) (by omega) ?_
    rw [← P.isMarked_next_iff, ← P.isMarked_next_iff, h2]
    exact hem
  refine ⟨e, l - k, by omega, hef, hem, ?_, fun j h1 h2 => hesq j h1 (by omega)⟩
  have h1 : P.dartMap.east^[k] (P.dartMap.east^[l - k] e) =
      P.dartMap.east^[k] (P.dartMap.next (P.dartMap.next a)) := by
    rw [hback', ← Function.iterate_add_apply, show k + (l - k) = l by omega, hel]
  rw [(P.dartMap.east.injective.iterate k) h1, P.cornerRegion_next, P.cornerRegion_next]

/-- **The chain of squares.**  A region without marked point is one of the regions to the left of
an arc of the second family which runs from a marked region through squares to a bigon or a
marked region; the regions after the first are distinct up to the last. -/
theorem IsNice.exists_squareChain (hn : P.IsNice W) (hW : W ⊆ P.off)
    (hcomp : ∀ q ∉ P.union true, ∃ w ∈ W, w ∈ connectedComponentIn (P.union true)ᶜ q)
    {x : S} (hx : x ∈ P.off) (hxW : Disjoint (P.regionOf x) W) :
    ∃ (e : P.Dart) (n i : ℕ), 1 ≤ i ∧ i ≤ n ∧ P.family e = true ∧ P.IsMarked W e ∧
      P.cornerRegion (P.dartMap.east^[i] e) = P.regionOf x ∧
      (∀ j, 1 ≤ j → j < n → Disjoint (P.cornerRegion (P.dartMap.east^[j] e)) W ∧
        Manifold3.IsPolygonRegion univ (P.union false) (P.union true) 4
          (P.cornerRegion (P.dartMap.east^[j] e))) ∧
      (Disjoint (P.cornerRegion (P.dartMap.east^[n] e)) W →
        Manifold3.IsPolygonRegion univ (P.union false) (P.union true) 2
          (P.cornerRegion (P.dartMap.east^[n] e))) ∧
      ∀ j k, 1 ≤ j → j < k → k ≤ n →
        P.cornerRegion (P.dartMap.east^[j] e) ≠ P.cornerRegion (P.dartMap.east^[k] e) := by
  classical
  obtain ⟨a, ha⟩ := hn.exists_corner hx hxW
  have hmk : ∀ c, P.cornerRegion c = P.regionOf x → ¬ P.IsMarked W c := fun c hc =>
    not_not.2 (hc ▸ hxW)
  obtain ⟨a', ha'f, ha'⟩ : ∃ a', P.family a' = true ∧ P.cornerRegion a' = P.regionOf x := by
    by_cases h : P.family a = true
    · exact ⟨a, h, ha⟩
    · exact ⟨P.dartMap.next a, (P.dartMap.colour_next a).trans (by simpa using h),
        (P.cornerRegion_next a).trans ha⟩
  obtain ⟨e, i, hi, hef, hem, hei, hesq⟩ := hn.exists_start hW hcomp ha'f (hmk a' ha')
  obtain ⟨N, hN, hNe⟩ := P.exists_east_iterate_eq e
  have hex : ∃ m, i ≤ m ∧ ¬ P.IsSquareCorner W (P.dartMap.east^[m] e) :=
    ⟨N * i, Nat.le_mul_of_pos_left i hN, fun h => h.1 (by
      rwa [Function.iterate_mul, Function.iterate_fixed hNe])⟩
  obtain ⟨hin, hns⟩ := Nat.find_spec hex
  set n := Nat.find hex
  have hsq : ∀ j, 1 ≤ j → j < n → P.IsSquareCorner W (P.dartMap.east^[j] e) := fun j h1 h2 => by
    rcases lt_or_ge j i with h | h
    · exact hesq j h1 h
    · by_contra hh
      exact Nat.find_min hex h2 ⟨h, hh⟩
  have hpoly : ∀ c, P.IsSquareCorner W c →
      Manifold3.IsPolygonRegion univ (P.union false) (P.union true) 4 (P.cornerRegion c) :=
    fun c hc => (hn.region_cases hc.1).2.2 hc.2
  refine ⟨e, n, i, hi, hin, hef, hem, hei.trans ha', fun j h1 h2 =>
    ⟨not_not.1 (hsq j h1 h2).1, hpoly _ (hsq j h1 h2)⟩, fun hd => ?_, ?_⟩
  · have hd' : ¬ P.IsMarked W (P.dartMap.east^[n] e) := not_not.2 hd
    have hb : P.dartMap.next (P.dartMap.next (P.dartMap.east^[n] e)) = P.dartMap.east^[n] e := by
      by_contra h
      exact hns ⟨hd', h⟩
    exact (hn.region_cases hd').2.1 hb
  -- the chain does not return
  have hfold : ∀ m j k, k = j + m → 1 ≤ j → k < n →
      P.dartMap.east^[k] e ≠ P.dartMap.next (P.dartMap.next (P.dartMap.east^[j] e)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro j k hk hj hkn heq
      match m, ih, hk with
      | 0, _, hk =>
        obtain rfl : k = j := hk
        exact (hsq k hj hkn).2 heq.symm
      | 1, _, hk =>
        subst hk
        rw [Function.iterate_succ_apply'] at heq
        exact P.dartMap.east_ne_next_next _ heq
      | m + 2, ih, hk =>
        subst hk
        refine ih m (by omega) (j + 1) (j + 1 + m) rfl (by omega) (by omega) ?_
        refine P.dartMap.east.injective ?_
        rw [← Function.iterate_succ_apply' (⇑P.dartMap.east), show (j + 1 + m).succ = j + (m + 2) by omega,
          heq,
          Function.iterate_succ_apply' _ j]
        refine (P.dartMap.east_next_next ?_).symm
        rw [← Function.iterate_succ_apply' (⇑P.dartMap.east) j]
        exact (hn.region_cases (hsq (j + 1) (by omega) (by omega)).1).1
  intro j k hj hjk hkn heq
  have hj' := hsq j hj (by omega)
  have hkm : ¬ P.IsMarked W (P.dartMap.east^[k] e) := by
    rw [IsMarked, ← heq]; exact hj'.1
  have hk' : P.IsSquareCorner W (P.dartMap.east^[k] e) := by
    refine ⟨hkm, fun h => ?_⟩
    have h2 := (hn.region_cases hkm).2.1 h
    rw [← heq] at h2
    have := P.ncard_of_isPolygonRegion h2
    rw [P.ncard_of_isPolygonRegion (hpoly _ hj')] at this
    norm_num at this
  have hkn' : k < n := hkn.lt_of_ne fun h => hns (h ▸ hk')
  rcases (hn.eq_or_eq_next_next hj'.1 heq.symm).1
    ((P.path_lenSum e k).1.trans (P.path_lenSum e j).1.symm) with h | h
  · refine hns ?_
    have h1 := congrArg (P.dartMap.east^[n - k]) h
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show n - k + k = n by omega] at h1
    rw [h1]
    exact hsq _ (by omega) (by omega)
  · exact hfold (k - j) j k (by omega) hj hkn' h

end CurvePair

end FloerAnalysis.Cells
