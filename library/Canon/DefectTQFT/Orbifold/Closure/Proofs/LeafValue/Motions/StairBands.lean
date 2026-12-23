/-
The lines in the bands of a picture of stairs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Motions.StairMiddle
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.Runs.LineBranches

/-!
# The bands of the stairs

In a band of a run the spectators are lines in a fixed order: the near side of the outer layer for
the inner run, the strands passed, then those still to pass and the far sides.  Between them is
the strand of the band with the moving line, or the four legs at its coupon, and beyond the last
level the turn.

## Main definitions

* `FurtherProofs.Orbifold.StairPicture.bandLeft`, `bandRight`: the spectators.

## Main results

* `FurtherProofs.Orbifold.StairPicture.isRowLines_band`: their order.
* `FurtherProofs.Orbifold.StairPicture.isRowLines_crossing`, `runner_front`: a crossing.
* `FurtherProofs.Orbifold.StairPicture.corner_between`, `apex_between`: the legs and the turn.
* `FurtherProofs.Orbifold.StairPicture.band_point`, `turn_point`: there is nothing else.
* `FurtherProofs.Orbifold.StairPicture.band_coupon`, `turn_coupon`: the coupons.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open FieldTheoryResults.Orbifold
open scoped ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {C : Type u} [Category.{v} C] {g : ℕ} {F : Figure C} {T : C} {sl : Fin g → C}
  {coupon : RegionIndex g → Bool → Arrow C}

namespace StairPicture

variable (P : StairPicture F T sl coupon)

/-- The near side of the outer layer, passed by the inner run only. -/
def outerSide (i : Fin 2) (right : Bool) : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ)) :=
  if i = 0 then [((T, !right), P.side 1 right)] else []

/-- The lines of the strands of a list on a side of the middle. -/
def strandLines (h : Bool) (l : List (RegionStrand g)) :
    List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ)) :=
  l.map fun s => (regionFactor T sl s, P.thread s h)

/-- The spectators on the left of the band after `m` strands. -/
def bandLeft (h : Bool) (i : Fin 2) (m : ℕ) : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ)) :=
  P.outerSide i false ++ P.strandLines h ((regionOrder g).take m)

/-- The spectators on the right of the band after `m` strands. -/
def bandRight (h : Bool) (i : Fin 2) (m : ℕ) : List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ)) :=
  P.strandLines h ((regionOrder g).drop (m + 1)) ++
    ([((T, false), P.side i true)] ++ P.outerSide i true)

/-- The times of a band. -/
def bandTimes (h : Bool) (i : Fin 2) (m : ℕ) : Set ℝ :=
  Icc (min (P.step h i m) (P.step h i (m + 1))) (max (P.step h i m) (P.step h i (m + 1)))

/-- The times of a turn: beyond the last level, short of the next cut or of a face. -/
def turnTimes (h : Bool) (i : Fin 2) : Set ℝ :=
  runTime h (P.step h i (regionOrder g).length) (bif h then ![P.cut 3, 1] i else ![P.cut 0, 0] i) ∩
    Ioo 0 1

theorem bandTimes_eq (h : Bool) (i : Fin 2) {m : ℕ} (hm : m < (regionOrder g).length) {z : ℝ} :
    z ∈ P.bandTimes h i m ↔
      outward h * z ∈ Icc (outward h * P.step h i m) (outward h * P.step h i (m + 1)) :=
  (mem_band_iff (P.step_lt h i m hm)).2

/-- Two stretches of layers that share a time are one. -/
theorem stretch_eq {h h' : Bool} {i i' : Fin 2} {z : ℝ}
    (h₁ : outward h * P.step h i 0 ≤ outward h * z)
    (h₂ : i = 0 → outward h * z < outward h * P.step h 1 0)
    (h₁' : outward h' * P.step h' i' 0 ≤ outward h' * z)
    (h₂' : i' = 0 → outward h' * z < outward h' * P.step h' 1 0) : h' = h ∧ i' = i := by
  have hh : h' = h := P.side_eq ((P.inner_le h i).trans h₁) ((P.inner_le h' i').trans h₁')
  subst hh
  refine ⟨rfl, ?_⟩
  fin_cases i <;> fin_cases i'
  · rfl
  · exact absurd h₁' (h₂ rfl).not_ge
  · exact absurd h₁ (h₂' rfl).not_ge
  · rfl

/-- The times of a band in the stretch of its layer. -/
theorem band_stretch {h : Bool} {i : Fin 2} {m : ℕ} (hm : m < (regionOrder g).length) {z : ℝ}
    (hz : z ∈ P.bandTimes h i m) :
    outward h * P.step h i 0 ≤ outward h * z ∧
      (i = 0 → outward h * z < outward h * P.step h 1 0) := by
  obtain ⟨h₁, h₂⟩ := (P.bandTimes_eq h i hm).1 hz
  refine ⟨(P.step_mono h i (Nat.zero_le _) hm.le).trans h₁, fun h0 => ?_⟩
  subst h0
  exact h₂.trans_lt ((P.step_mono h 0 (Nat.succ_le_of_lt hm) le_rfl).trans_lt (P.last_lt h))

/-- The times beyond the levels up to the faces. -/
theorem mem_Ioo_of_band {h : Bool} {i : Fin 2} {m : ℕ} (hm : m < (regionOrder g).length) {z : ℝ}
    (hz : z ∈ P.bandTimes h i m) : z ∈ Ioo (0 : ℝ) 1 ∧ z ∈ Ioc 0 (P.cut 1) ∪ Ico (P.cut 2) 1 := by
  obtain ⟨h₁, h₂⟩ := (P.bandTimes_eq h i hm).1 hz
  have h₀ := (P.inner_le h i).trans ((P.step_mono h i (Nat.zero_le _) hm.le).trans h₁)
  have h₃ := h₂.trans (P.step_mono h i (Nat.succ_le_of_lt hm) le_rfl)
  have h₄ := P.step_last h i
  have c := P.cut_mono (show (1 : Fin 4) < 2 by decide)
  obtain ⟨a₀, a₁⟩ := P.cut_mem 1
  obtain ⟨b₀, b₁⟩ := P.cut_mem 2
  obtain ⟨d₀, d₁⟩ := P.cut_mem 0
  obtain ⟨e₀, e₁⟩ := P.cut_mem 3
  rw [P.step_zero] at h₀
  cases h <;> fin_cases i <;> simp [outward] at h₀ h₃ h₄
  exacts [⟨⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩⟩,
    ⟨⟨by linarith, by linarith⟩, .inl ⟨by linarith, by linarith⟩⟩,
    ⟨⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩⟩,
    ⟨⟨by linarith, by linarith⟩, .inr ⟨by linarith, by linarith⟩⟩]

/-- **The spectators are shown over their band.** -/
theorem band_mem_threadSpan {h : Bool} {i : Fin 2} {m : Fin (regionOrder g).length} {z : ℝ}
    (hz : z ∈ P.bandTimes h i m) {s : RegionStrand g}
    (hs : s ≠ (regionOrder g)[m] ∨ ∀ x, s = .inl x → layerOf x ≠ i) :
    z ∈ threadSpan P.cut P.step s h := by
  obtain ⟨h₁, h₂⟩ := (P.bandTimes_eq h i m.2).1 hz
  obtain ⟨hin, hout⟩ := P.mem_Ioo_of_band m.2 hz
  have h₀ := (P.inner_le h i).trans ((P.step_mono h i (Nat.zero_le _) m.2.le).trans h₁)
  refine ⟨⟨mem_runTime_iff.2 ⟨by rw [P.step_zero] at h₀; cases h <;> simpa using h₀, ?_⟩, hin⟩,
    fun x hx n hn hns hb => ?_⟩
  · cases h <;> simp [outward] <;> linarith [hin.1, hin.2]
  have hb' := ((mem_band_iff (P.step_lt h (layerOf x) n hn)).1.1 hb)
  obtain ⟨-, hj⟩ := P.stretch_eq (h' := h) (i' := layerOf x) (P.band_stretch m.2 hz).1
    (P.band_stretch m.2 hz).2
    ((P.step_mono h (layerOf x) (Nat.zero_le _) hn.le).trans hb'.1.le) fun h0 => by
      rw [h0] at hb'
      exact hb'.2.trans ((P.step_mono h 0 (Nat.succ_le_of_lt hn) le_rfl).trans_lt (P.last_lt h))
  rw [hj] at hb'
  obtain ⟨hb₁, hb₂⟩ := hb'
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact hb₂.not_ge ((P.step_mono h i (Nat.succ_le_of_lt hlt) m.2.le).trans h₁)
  · subst heq
    rcases hs with hs | hs
    · exact hs hns.symm
    · exact hs x hx hj
  · exact hb₁.not_ge (h₂.trans (P.step_mono h i (Nat.succ_le_of_lt hgt) hn.le))

/-- **The sides are shown over a band.** -/
theorem band_mem_sideSpan {h : Bool} {i : Fin 2} {m : ℕ} (hm : m < (regionOrder g).length)
    {z : ℝ} (hz : z ∈ P.bandTimes h i m) :
    z ∈ sideSpan P.step g i true ∧ (i = 0 → ∀ right, z ∈ sideSpan P.step g 1 right) := by
  refine ⟨(P.band_mem h i hm hz).1, fun h0 right => ?_⟩
  obtain ⟨h₁, h₂⟩ := P.band_stretch hm hz
  subst h0
  set k := bif right then (regionOrder g).length else 0
  have hk : k ≤ (regionOrder g).length := by cases right <;> simp [k]
  have h₃ := (h₂ rfl).le.trans (P.step_mono h 1 (Nat.zero_le _) hk)
  have o₀ := (P.inner_le false 1).trans (P.step_mono false 1 (Nat.zero_le _) hk)
  have o₁ := (P.inner_le true 1).trans (P.step_mono true 1 (Nat.zero_le _) hk)
  have c := P.cut_mono (show (1 : Fin 4) < 2 by decide)
  simp only [P.step_zero _ 0] at h₁ o₀ o₁
  show z ∈ Icc (P.step false 1 k) (P.step true 1 k)
  simp [outward] at o₀ o₁
  cases h <;> simp [outward] at h₁ h₃ <;> constructor <;> linarith

/-- The strands are shown in their order across. -/
theorem pairwise_strandLines {h : Bool} {z : ℝ} {l : List (RegionStrand g)}
    (hl : l.Sublist (regionOrder g)) (hz : ∀ s ∈ l, z ∈ threadSpan P.cut P.step s h) :
    (P.strandLines h l).Pairwise fun c c' => (c.2 z).2.1 < (c'.2 z).2.1 := by
  rw [strandLines, List.pairwise_map]
  have hplace : (regionOrder g).Pairwise fun s t => P.place s + 3 * P.gap < P.place t :=
    List.pairwise_iff_getElem.2 fun a b ha hb hab => by
      simpa only [Fin.getElem_fin] using P.place_apart ⟨a, ha⟩ ⟨b, hb⟩ hab
  refine (hplace.sublist hl).imp_of_mem fun {a b} ha hb hab => ?_
  linarith [(abs_lt.1 (P.thread_place a h z (hz a ha))).2,
    (abs_lt.1 (P.thread_place b h z (hz b hb))).1, P.gap_pos]

/-- The other strands of a band are passed or still to pass. -/
theorem take_drop_ne (m : Fin (regionOrder g).length) {s : RegionStrand g} :
    (s ∈ (regionOrder g).take m → s ≠ (regionOrder g)[m] ∧
      P.place s + 3 * P.gap < P.place (regionOrder g)[m] ∧
        ∃ m' : Fin (regionOrder g).length, m' < m ∧ (regionOrder g)[m'] = s) ∧
    (s ∈ (regionOrder g).drop (m + 1) → s ≠ (regionOrder g)[m] ∧
      P.place (regionOrder g)[m] + 3 * P.gap < P.place s ∧
        ∃ m' : Fin (regionOrder g).length, m < m' ∧ (regionOrder g)[m'] = s) := by
  constructor <;> intro hs
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hs
    rw [List.getElem_take] at *
    simp only [List.length_take, lt_min_iff] at hn
    have hlt : (⟨n, hn.2⟩ : Fin (regionOrder g).length) < m := hn.1
    have := P.place_apart _ _ hlt
    refine ⟨fun e => ?_, this, _, hlt, rfl⟩
    simp only [Fin.getElem_fin] at this
    rw [e, Fin.getElem_fin] at this
    linarith [P.gap_pos]
  · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hs
    rw [List.getElem_drop] at *
    simp only [List.length_drop] at hn
    have hn' : m + 1 + n < (regionOrder g).length := by omega
    have hlt : m < (⟨m + 1 + n, hn'⟩ : Fin (regionOrder g).length) := by
      show (m : ℕ) < m + 1 + n
      omega
    have := P.place_apart _ _ hlt
    refine ⟨fun e => ?_, this, _, hlt, rfl⟩
    simp only [Fin.getElem_fin] at this
    rw [e, Fin.getElem_fin] at this
    linarith [P.gap_pos]

variable {P}

/-- Membership of the spectators. -/
theorem forall_bandLeft {p : (C × Bool) × (ℝ → ℝ × ℝ × ℝ) → Prop} {h : Bool} {i : Fin 2}
    {m : ℕ} :
    (∀ c ∈ P.bandLeft h i m, p c) ↔ (i = 0 → p ((T, true), P.side 1 false)) ∧
      ∀ s ∈ (regionOrder g).take m, p (regionFactor T sl s, P.thread s h) := by
  simp only [bandLeft, outerSide, strandLines, List.forall_mem_append, List.forall_mem_map]
  fin_cases i <;> simp

theorem forall_bandRight {p : (C × Bool) × (ℝ → ℝ × ℝ × ℝ) → Prop} {h : Bool} {i : Fin 2}
    {m : ℕ} :
    (∀ c ∈ P.bandRight h i m, p c) ↔
      (∀ s ∈ (regionOrder g).drop (m + 1), p (regionFactor T sl s, P.thread s h)) ∧
        p ((T, false), P.side i true) ∧ (i = 0 → p ((T, false), P.side 1 true)) := by
  simp only [bandRight, outerSide, strandLines, List.forall_mem_append, List.forall_mem_map,
    List.forall_mem_singleton]
  fin_cases i <;> simp

/-- A point between the strands passed and those to pass, inside the sides of its layer and of
the outer one, is between the spectators. -/
theorem between_spectators {h : Bool} {i : Fin 2} {m : Fin (regionOrder g).length}
    {z : ℝ} (hz : z ∈ P.bandTimes h i m) {u : ℝ}
    (hleft : ∀ m' : Fin (regionOrder g).length, m' < m →
      P.place (regionOrder g)[m'] + P.gap < u)
    (hright : ∀ m' : Fin (regionOrder g).length, m < m' →
      u + P.gap < P.place (regionOrder g)[m'])
    (hside : u < (P.side i true z).2.1)
    (houter : i = 0 → (P.side 1 false z).2.1 < u ∧ u < (P.side 1 true z).2.1) :
    (∀ c ∈ P.bandLeft h i m, (c.2 z).2.1 < u) ∧ ∀ c ∈ P.bandRight h i m, u < (c.2 z).2.1 := by
  refine ⟨forall_bandLeft.2 ⟨fun h0 => (houter h0).1, fun s hs => ?_⟩,
    forall_bandRight.2 ⟨fun s hs => ?_, hside, fun h0 => (houter h0).2⟩⟩
  · obtain ⟨hne, -, m', hm', rfl⟩ := (P.take_drop_ne m).1 hs
    linarith [hleft m' hm', (abs_lt.1 (P.thread_place _ h z
      (P.band_mem_threadSpan hz (.inl hne)))).2]
  · obtain ⟨hne, -, m', hm', rfl⟩ := (P.take_drop_ne m).2 hs
    linarith [hright m' hm', (abs_lt.1 (P.thread_place _ h z
      (P.band_mem_threadSpan hz (.inl hne)))).1]

/-- **The spectators of a band are lines in their order.** -/
theorem isRowLines_band (hn : P.IsNested) (h : Bool) (i : Fin 2)
    (m : Fin (regionOrder g).length) :
    IsRowLines F (P.bandTimes h i m) (P.bandLeft h i m ++ P.bandRight h i m) := by
  have hshow : ∀ s ∈ (regionOrder g).take m ++ (regionOrder g).drop (m + 1),
      ∀ z ∈ P.bandTimes h i m, z ∈ threadSpan P.cut P.step s h := fun s hs z hz =>
    P.band_mem_threadSpan hz (.inl ((List.mem_append.1 hs).elim
      (fun h' => ((P.take_drop_ne m).1 h').1) fun h' => ((P.take_drop_ne m).2 h').1))
  refine ⟨List.forall_mem_append.2 ⟨forall_bandLeft.2 ⟨fun h0 => ?_, fun s hs => ?_⟩,
    forall_bandRight.2 ⟨fun s hs => ?_, ?_, fun h0 => ?_⟩⟩, fun z hz => ?_⟩
  · exact (P.side_shows 1 false).mono fun z hz => (P.band_mem_sideSpan m.2 hz).2 h0 _
  · exact (P.thread_shows s h).mono (hshow s (List.mem_append_left _ hs))
  · exact (P.thread_shows s h).mono (hshow s (List.mem_append_right _ hs))
  · exact (P.side_shows i true).mono fun z hz => (P.band_mem_sideSpan m.2 hz).1
  · exact (P.side_shows 1 true).mono fun z hz => (P.band_mem_sideSpan m.2 hz).2 h0 _
  obtain ⟨hT, hO⟩ := P.band_mem_sideSpan m.2 hz
  set tl := P.strandLines h ((regionOrder g).take m)
  set dl := P.strandLines h ((regionOrder g).drop (m + 1))
  have hstrands : (tl ++ dl).Pairwise fun c c' => (c.2 z).2.1 < (c'.2 z).2.1 := by
    rw [show tl ++ dl =
      P.strandLines h ((regionOrder g).take m ++ (regionOrder g).drop (m + 1)) by
        simp [tl, dl, strandLines]]
    refine P.pairwise_strandLines ?_ fun s hs => hshow s hs z hz
    conv_rhs => rw [← List.take_append_drop m (regionOrder g)]
    exact (List.Sublist.refl _).append (List.drop_sublist_drop_left _ (Nat.le_succ _))
  have hlt : ∀ c ∈ tl ++ dl, (c.2 z).2.1 < (P.side i true z).2.1 ∧
      (i = 0 → (P.side 1 false z).2.1 < (c.2 z).2.1 ∧ (c.2 z).2.1 < (P.side 1 true z).2.1) := by
    intro c hc
    rw [show tl ++ dl =
      P.strandLines h ((regionOrder g).take m ++ (regionOrder g).drop (m + 1)) by
        simp [tl, dl, strandLines], strandLines, List.mem_map] at hc
    obtain ⟨s, hs, rfl⟩ := hc
    have e₁ := P.thread_lt_side (hshow s hs z hz) hT
    refine ⟨by simpa [outward] using e₁, fun h0 => ⟨?_, ?_⟩⟩
    · simpa [outward] using P.thread_lt_side (hshow s hs z hz) (hO h0 false)
    · simpa [outward] using P.thread_lt_side (hshow s hs z hz) (hO h0 true)
  have hoo : i = 0 → (P.side 1 false z).2.1 < (P.side 0 true z).2.1 ∧
      (P.side 0 true z).2.1 < (P.side 1 true z).2.1 := fun h0 => by
    subst h0
    set s₀ : RegionStrand g := .inl (.inr (0, false))
    have a₁ := P.side_beyond 1 false z (hO rfl _) s₀
    have a₂ := P.side_beyond 0 true z hT s₀
    have a₃ := hn.side true z (hO rfl _) hT
    simp [outward] at a₁ a₂ a₃
    exact ⟨by linarith [P.gap_pos], by linarith⟩
  rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl
  · simp only [bandLeft, bandRight, outerSide, one_ne_zero, if_false, List.nil_append,
      List.append_nil, ← List.append_assoc]
    exact List.pairwise_append.2 ⟨hstrands, List.pairwise_singleton _ _,
      fun c hc d hd => by rw [List.mem_singleton.1 hd]; exact (hlt c hc).1⟩
  · obtain ⟨o₁, o₂⟩ := hoo rfl
    simp only [bandLeft, bandRight, outerSide, if_true, List.cons_append, List.nil_append,
      Bool.not_false, Bool.not_true, ← List.append_assoc]
    refine List.pairwise_cons.2 ⟨fun d hd => ?_, List.pairwise_append.2 ⟨hstrands,
      List.pairwise_cons.2 ⟨fun d hd => by rw [List.mem_singleton.1 hd]; exact o₂,
        List.pairwise_singleton _ _⟩, fun c hc d hd => ?_⟩⟩
    · rcases List.mem_append.1 hd with hd | hd
      · exact ((hlt d hd).2 rfl).1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl
        exacts [o₁, o₁.trans o₂]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      exacts [(hlt c hc).1, ((hlt c hc).2 rfl).2]

/-- **A crossing**: the strand and the moving line each keep their place among the spectators and
pass each other. -/
theorem isRowLines_crossing (hn : P.IsNested) (h : Bool) (i : Fin 2)
    (m : Fin (regionOrder g).length)
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) :
    IsRowLines F (P.bandTimes h i m) (P.bandLeft h i m ++
        (regionFactor T sl (regionOrder g)[m], P.thread (regionOrder g)[m] h) ::
          P.bandRight h i m) ∧
      IsRowLines F (P.bandTimes h i m)
        (P.bandLeft h i m ++ ((T, true), P.runner h i m) :: P.bandRight h i m) ∧
      (P.runner h i m (P.step h i m)).2.1 < (P.thread (regionOrder g)[m] h (P.step h i m)).2.1 ∧
      (P.thread (regionOrder g)[m] h (P.step h i (m + 1))).2.1 <
        (P.runner h i m (P.step h i (m + 1))).2.1 := by
  obtain ⟨hshow, hord⟩ := isRowLines_band hn h i m
  have hspan : ∀ z ∈ P.bandTimes h i m, z ∈ threadSpan P.cut P.step (regionOrder g)[m] h :=
    fun z hz => P.band_mem_threadSpan hz (.inr hm)
  have hrun : ∀ z ∈ P.bandTimes h i m,
      z ∈ runTime h (P.step h i m) (P.step h i (m + 1)) := fun z hz =>
    mem_runTime_iff.2 ((P.bandTimes_eq h i m.2).1 hz)
  obtain ⟨⟨e₀, e₁⟩, hcross⟩ := P.runner_crosses h i m hm
  have insert_ok : ∀ (c : (C × Bool) × (ℝ → ℝ × ℝ × ℝ)),
      ShowsThread F c.1 c.2 (P.bandTimes h i m) →
      (∀ z ∈ P.bandTimes h i m, (∀ d ∈ P.bandLeft h i m, (d.2 z).2.1 < (c.2 z).2.1) ∧
        ∀ d ∈ P.bandRight h i m, (c.2 z).2.1 < (d.2 z).2.1) →
      IsRowLines F (P.bandTimes h i m) (P.bandLeft h i m ++ c :: P.bandRight h i m) := by
    intro c hc hb
    refine ⟨fun d hd => ?_, fun z hz => ?_⟩
    · simp only [List.mem_append, List.mem_cons] at hd
      rcases hd with hd | rfl | hd
      exacts [hshow d (List.mem_append_left _ hd), hc, hshow d (List.mem_append_right _ hd)]
    · obtain ⟨h₁, h₂, h₃⟩ := List.pairwise_append.1 (hord z hz)
      refine List.pairwise_append.2 ⟨h₁, List.pairwise_cons.2 ⟨(hb z hz).2, h₂⟩,
        fun a ha b hb' => ?_⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      exacts [(hb z hz).1 a ha, h₃ a ha b hb']
  refine ⟨insert_ok _ ((P.thread_shows _ h).mono hspan) fun z hz => ?_,
    insert_ok _ ((P.runner_shows h i m hm).mono hrun) fun z hz => ?_, ?_, ?_⟩
  · obtain ⟨hp₁, hp₂⟩ := abs_lt.1 (P.thread_place _ h z (hspan z hz))
    have hT := P.thread_lt_side (hspan z hz) (P.band_mem_sideSpan m.2 hz).1
    refine between_spectators hz (fun m' hm' => ?_) (fun m' hm' => ?_)
      (by simpa [outward] using hT) fun h0 => ⟨?_, ?_⟩
    · linarith [P.place_apart m' m hm', P.gap_pos]
    · linarith [P.place_apart m m' hm', P.gap_pos]
    · simpa [outward] using
        P.thread_lt_side (hspan z hz) ((P.band_mem_sideSpan m.2 hz).2 h0 false)
    · simpa [outward] using
        P.thread_lt_side (hspan z hz) ((P.band_mem_sideSpan m.2 hz).2 h0 true)
  · obtain ⟨-, hs, hl, hr⟩ := hcross z (hrun z hz)
    refine between_spectators hz hl hr hs fun h0 => ?_
    subst h0
    have a₁ := hn.runner h m false hm z (hrun z hz) ((P.band_mem_sideSpan m.2 hz).2 rfl _)
    have a₂ := hn.runner h m true hm z (hrun z hz) ((P.band_mem_sideSpan m.2 hz).2 rfl _)
    simp [outward] at a₁ a₂
    exact ⟨a₁, a₂⟩
  · have hz : P.step h i m ∈ P.bandTimes h i m :=
      (P.bandTimes_eq h i m.2).2 ⟨le_rfl, (P.step_lt h i m m.2).le⟩
    linarith [(abs_lt.1 (P.thread_place _ h _ (hspan _ hz))).1]
  · have hz : P.step h i (m + 1) ∈ P.bandTimes h i m :=
      (P.bandTimes_eq h i m.2).2 ⟨(P.step_lt h i m m.2).le, le_rfl⟩
    linarith [(abs_lt.1 (P.thread_place _ h _ (hspan _ hz))).2]

/-- **The upper layer passes nearer the viewer, the lower behind.** -/
theorem runner_front (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length)
    (hm : ∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) {z : ℝ}
    (hz : z ∈ P.bandTimes h i m) :
    if i = 1 then (P.runner h i m z).1 < (P.thread (regionOrder g)[m] h z).1
    else (P.thread (regionOrder g)[m] h z).1 < (P.runner h i m z).1 := by
  obtain ⟨hd₁, hd₂⟩ := ((P.runner_crosses h i m hm).2 z
    (mem_runTime_iff.2 ((P.bandTimes_eq h i m.2).1 hz))).1
  obtain ⟨hT, hO⟩ := P.band_mem_sideSpan m.2 hz
  have h1 : z ∈ sideSpan P.step g 1 true := by
    fin_cases i
    exacts [hO rfl true, hT]
  obtain ⟨hx, hk⟩ := P.thread_depth _ h z (P.band_mem_threadSpan hz (.inr hm)) h1
  generalize hs : (regionOrder g)[m] = s at hx hk hm ⊢
  rcases s with x | k
  · obtain ⟨he₁, he₂⟩ := hx x rfl
    have hne := hm x rfl
    generalize layerOf x = j at hne he₁ he₂
    fin_cases i <;> fin_cases j <;> simp [layerSide] at hd₁ hd₂ he₁ he₂ hne ⊢ <;> linarith
  · rw [hk k rfl]
    fin_cases i <;> simp [layerSide] at hd₁ hd₂ ⊢ <;> linarith

/-- **The legs at a coupon are between the spectators of their band.** -/
theorem corner_between (hn : P.IsNested) (h : Bool) (x : RegionIndex g)
    (m : Fin (regionOrder g).length) (hm : (regionOrder g)[m] = .inl x) (k : Bool × Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.corner h x k t).2.2 ∈ P.bandTimes h (layerOf x) m ∧
      (∀ c ∈ P.bandLeft h (layerOf x) m,
        (c.2 (P.corner h x k t).2.2).2.1 < (P.corner h x k t).2.1) ∧
      ∀ c ∈ P.bandRight h (layerOf x) m,
        (P.corner h x k t).2.1 < (c.2 (P.corner h x k t).2.2).2.1 := by
  obtain ⟨hz, -, hs, -, hl, hr⟩ := (P.corner_shape h x m hm).2.2.2.2 k t ht
  refine ⟨hz, between_spectators hz hl hr hs fun h0 => ⟨?_, ?_⟩⟩
  · simpa [outward] using hn.corner h x k false h0 t ht ((P.band_mem_sideSpan m.2 hz).2 h0 _)
  · simpa [outward] using hn.corner h x k true h0 t ht ((P.band_mem_sideSpan m.2 hz).2 h0 _)

/-- **In an open band there are only the spectators and the piece of the strand.** -/
theorem band_point (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length)
    {y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hy : y ∈ F.1)
    (hz : y.1.2.2 ∈ Ioo (min (P.step h i m) (P.step h i (m + 1)))
      (max (P.step h i m) (P.step h i (m + 1)))) :
    (∃ c ∈ P.bandLeft h i m ++ P.bandRight h i m, y.1 = c.2 y.1.2.2) ∨
      ((∀ x, (regionOrder g)[m] = .inl x → layerOf x ≠ i) ∧
        (y.1 = P.thread (regionOrder g)[m] h y.1.2.2 ∨ y.1 = P.runner h i m y.1.2.2)) ∨
      ∃ x k, (regionOrder g)[m] = .inl x ∧ layerOf x = i ∧ y.1 ∈ P.corner h x k '' Icc 0 1 := by
  have hzb : y.1.2.2 ∈ P.bandTimes h i m := Ioo_subset_Icc_self hz
  obtain ⟨hu₁, hu₂⟩ := (mem_band_iff (P.step_lt h i m m.2)).1.1 hz
  obtain ⟨hb₁, hb₂⟩ := P.band_stretch m.2 hzb
  -- a band of the same time is this band
  have same : ∀ h' i' (n : Fin (regionOrder g).length), outward h' * y.1.2.2 ∈
      Icc (outward h' * P.step h' i' n) (outward h' * P.step h' i' (n + 1)) →
      h' = h ∧ i' = i ∧ n = m := fun h' i' n hn' => by
    have hs := P.band_stretch n.2 ((P.bandTimes_eq h' i' n.2).2 hn')
    obtain ⟨rfl, rfl⟩ := P.stretch_eq hb₁ hb₂ hs.1 hs.2
    refine ⟨rfl, rfl, ?_⟩
    rcases lt_trichotomy n m with hlt | heq | hgt
    · exact absurd ((P.step_mono h' i' (Nat.succ_le_of_lt hlt) m.2.le).trans hu₁.le)
        fun e => (hn'.2.trans (P.step_mono h' i' (Nat.succ_le_of_lt hlt) m.2.le)).not_gt hu₁
    · exact heq
    · exact absurd (P.step_mono h' i' (Nat.succ_le_of_lt hgt) n.2.le)
        fun e => (e.trans hn'.1).not_gt hu₂
  rcases P.covered y hy (P.mem_Ioo_of_band m.2 hzb).2 with ⟨s, h', hs, e⟩ | ⟨j, right, hj, e⟩ |
    ⟨h', i', n, hn', hnt, e⟩ | ⟨h', x, k, t, ht, e⟩ | ⟨h', i', t, ht, e⟩
  · obtain rfl : h' = h := P.side_eq ((P.inner_le h i).trans hb₁) (by
      have := (mem_runTime_iff.1 hs.1.1).1
      rw [P.step_zero h' 0]
      cases h' <;> simpa using this)
    obtain ⟨n, hn', rfl⟩ := List.getElem_of_mem (mem_regionOrder s)
    rcases lt_trichotomy n m with hlt | heq | hgt
    · refine .inl ⟨(regionFactor T sl _, P.thread _ _), List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.2 ⟨_, ?_, rfl⟩)), e⟩
      exact List.mem_iff_getElem.2 ⟨n, by simp [hlt], List.getElem_take⟩
    · subst heq
      refine .inr (.inl ⟨fun x hx hxi => ?_, .inl e⟩)
      refine hs.2 x hx m m.2 rfl ?_
      rw [hxi]
      exact hz
    · refine .inl ⟨(regionFactor T sl _, P.thread _ _), List.mem_append_right _
        (List.mem_append_left _ (List.mem_map.2 ⟨_, ?_, rfl⟩)), e⟩
      exact List.mem_iff_getElem.2 ⟨n - (m + 1), by simp; omega,
        by simp [List.getElem_drop, Nat.add_sub_cancel' (Nat.succ_le_of_lt hgt)]⟩
  · refine .inl ⟨((T, !right), P.side j right), ?_, e⟩
    set k := bif right then (regionOrder g).length else 0
    obtain ⟨hj₁, hj₂⟩ : y.1.2.2 ∈ Icc (P.step false j k) (P.step true j k) := hj
    have hle : outward h * y.1.2.2 ≤ outward h * P.step h j k := by
      cases h <;> simp [outward] <;> linarith
    rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl
    · -- the inner layer does not reach, nor the left side of the outer
      have hj1 : j = 1 := by
        by_contra hne
        obtain rfl : j = 0 := by omega
        have := (P.step_mono h 0 (show k ≤ _ by cases right <;> simp [k]) le_rfl).trans_lt
          (P.last_lt h)
        exact (hb₁.trans hle).not_gt this
      subst hj1
      cases right
      · exact absurd hle ((P.step_mono h 1 (Nat.zero_le _) m.2.le).trans_lt hu₁).not_ge
      · simp [bandRight]
    · fin_cases j <;> cases right
      · exact absurd hle ((P.step_mono h 0 (Nat.zero_le _) m.2.le).trans_lt hu₁).not_ge
      all_goals simp [bandLeft, bandRight, outerSide]
  · obtain ⟨rfl, rfl, rfl⟩ := same h' i' n (mem_runTime_iff.1 hnt)
    exact .inr (.inl ⟨hn', .inr e⟩)
  · obtain ⟨n, hn'⟩ := List.mem_iff_get.1 (mem_regionOrder (.inl x : RegionStrand g))
    have hc := ((P.corner_shape h' x n hn').2.2.2.2 k t ht).1
    rw [e] at hc
    obtain ⟨rfl, hi, rfl⟩ :=
      same h' (layerOf x) n ((mem_band_iff (P.step_lt h' (layerOf x) n n.2)).2.1 hc)
    exact .inr (.inr ⟨x, k, hn', hi, t, ht, e⟩)
  · have hlow := P.apex_height h' i' ht
    rw [e] at hlow
    obtain ⟨rfl, rfl⟩ := P.stretch_eq hb₁ hb₂
      ((P.step_mono h' i' (Nat.zero_le _) le_rfl).trans hlow) fun h0 => by
        subst h0
        have hb := ((P.apex_shape h' 0).2.2.1 t ht).2.2.2
        rw [e] at hb
        rw [P.step_zero h' 1]
        cases h' <;> simpa using hb
    exact absurd ((P.step_mono h' i' (Nat.succ_le_of_lt m.2) le_rfl).trans hlow) hu₂.not_ge

/-- **The spectators keep off the place of the strand of their band.** -/
theorem line_off_place (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length) {z : ℝ}
    (hz : z ∈ P.bandTimes h i m) :
    ∀ c ∈ P.bandLeft h i m ++ P.bandRight h i m,
      P.gap < |(c.2 z).2.1 - P.place (regionOrder g)[m]| := by
  obtain ⟨hT, hO⟩ := P.band_mem_sideSpan m.2 hz
  have hside : ∀ j right, z ∈ sideSpan P.step g j right →
      P.gap < |(P.side j right z).2.1 - P.place (regionOrder g)[m]| := fun j right hj => by
    have := P.side_beyond j right z hj (regionOrder g)[m]
    cases right <;> simp only [outward, Bool.false_eq_true, if_false, if_true, neg_mul, one_mul]
      at this
    · rw [abs_sub_comm]
      exact lt_of_lt_of_le (by linarith) (le_abs_self _)
    · exact lt_of_lt_of_le this (le_abs_self _)
  refine List.forall_mem_append.2
    ⟨forall_bandLeft.2 ⟨fun h0 => hside _ _ (hO h0 _), fun s hs => ?_⟩,
    forall_bandRight.2 ⟨fun s hs => ?_, hside _ _ hT, fun h0 => hside _ _ (hO h0 _)⟩⟩
  · obtain ⟨hne, hp, -⟩ := (P.take_drop_ne m).1 hs
    have := (abs_lt.1 (P.thread_place s h z (P.band_mem_threadSpan hz (.inl hne)))).2
    rw [abs_sub_comm]
    exact lt_of_lt_of_le (by linarith [P.gap_pos]) (le_abs_self _)
  · obtain ⟨hne, hp, -⟩ := (P.take_drop_ne m).2 hs
    have := (abs_lt.1 (P.thread_place s h z (P.band_mem_threadSpan hz (.inl hne)))).1
    exact lt_of_lt_of_le (by linarith [P.gap_pos]) (le_abs_self _)

/-- **The coupons of the bands**: none at a crossing, at a coupon only that of the strand. -/
theorem band_coupon (h : Bool) (i : Fin 2) (m : Fin (regionOrder g).length)
    {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ F.2) {a : unitSquare}
    (ha : (w.1 a).2.2 ∈ P.bandTimes h i m) :
    ∃ x, (regionOrder g)[m] = .inl x ∧ layerOf x = i := by
  obtain ⟨hb₁, hb₂⟩ := P.band_stretch m.2 ha
  rcases P.boxes w hw with hmid | ⟨h', x, n, hn, -, hb⟩
  · exfalso
    have h₀ := (P.inner_le h i).trans hb₁
    rw [P.step_zero] at h₀
    cases h <;> simp [outward] at h₀ <;> linarith [(hmid a).1, (hmid a).2]
  have hm := (hb a).2.2
  rw [(mem_band_iff (P.step_lt h' (layerOf x) n n.2)).1] at hm
  have hs := P.band_stretch n.2 ((P.bandTimes_eq h' (layerOf x) n.2).2 ⟨hm.1.le, hm.2.le⟩)
  obtain ⟨rfl, hi⟩ := P.stretch_eq hb₁ hb₂ hs.1 hs.2
  rw [hi] at hm
  obtain ⟨h₁, h₂⟩ := (P.bandTimes_eq h' i m.2).1 ha
  refine ⟨x, ?_, hi⟩
  rw [← hn]
  congr 1
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact absurd hm.1 ((h₂.trans (P.step_mono h' i (Nat.succ_le_of_lt hlt) n.2.le))).not_gt
  · exact heq
  · exact absurd hm.2 ((P.step_mono h' i (Nat.succ_le_of_lt hgt) m.2.le).trans h₁).not_gt

/-- The spectators on the left of a turn: all strands are passed. -/
def turnLeft (P : StairPicture F T sl coupon) (h : Bool) (i : Fin 2) :
    List ((C × Bool) × (ℝ → ℝ × ℝ × ℝ)) :=
  P.outerSide i false ++ P.strandLines h (regionOrder g)

/-- The times of a turn in the stretch of its layer. -/
theorem turn_stretch {h : Bool} {i : Fin 2} {z : ℝ} (hz : z ∈ P.turnTimes h i) :
    outward h * P.step h i (regionOrder g).length ≤ outward h * z ∧
      outward h * P.step h i 0 ≤ outward h * z ∧
      (i = 0 → outward h * z ≤ outward h * P.step h 1 0) ∧
      z ∈ Ioc 0 (P.cut 1) ∪ Ico (P.cut 2) 1 := by
  obtain ⟨h₁, h₂⟩ := mem_runTime_iff.1 hz.1
  have h₀ := (P.step_mono h i (Nat.zero_le _) le_rfl).trans h₁
  refine ⟨h₁, h₀, fun h0 => ?_, ?_⟩
  · subst h0
    rw [P.step_zero h 1]
    cases h <;> simpa using h₂
  · have := (P.inner_le h i).trans h₀
    rw [P.step_zero] at this
    cases h <;> simp [outward] at this
    exacts [.inl ⟨hz.2.1, this⟩, .inr ⟨this, hz.2.2⟩]

/-- Every strand and, for the inner layer, both sides of the outer are shown over a turn. -/
theorem turn_mem_span {h : Bool} {i : Fin 2} {z : ℝ} (hz : z ∈ P.turnTimes h i) :
    (∀ s : RegionStrand g, z ∈ threadSpan P.cut P.step s h) ∧
      (i = 0 → ∀ right, z ∈ sideSpan P.step g 1 right) := by
  obtain ⟨h₁, h₀, h₂, -⟩ := P.turn_stretch hz
  have hin := (P.inner_le h i).trans h₀
  refine ⟨fun s => ⟨⟨mem_runTime_iff.2 ⟨by rw [P.step_zero] at hin; cases h <;> simpa using hin,
    ?_⟩, hz.2⟩, fun x _ m hm _ hb => ?_⟩, fun h0 right => ?_⟩
  · cases h <;> simp [outward] <;> linarith [hz.2.1, hz.2.2]
  · rw [(mem_band_iff (P.step_lt h (layerOf x) m hm)).1] at hb
    generalize layerOf x = j at hb
    have hmn := P.step_mono h j (Nat.succ_le_of_lt hm) le_rfl
    fin_cases i <;> fin_cases j
    · exact hb.2.not_ge (hmn.trans h₁)
    · exact hb.1.not_ge ((h₂ rfl).trans (P.step_mono h 1 (Nat.zero_le _) hm.le))
    · exact hb.2.not_ge (hmn.trans ((P.last_lt h).le.trans h₀))
    · exact hb.2.not_ge (hmn.trans h₁)
  · subst h0
    set k := bif right then (regionOrder g).length else 0
    have hk : k ≤ (regionOrder g).length := by cases right <;> simp [k]
    have h₃ := (h₂ rfl).trans (P.step_mono h 1 (Nat.zero_le _) hk)
    have o₀ := (P.inner_le false 1).trans (P.step_mono false 1 (Nat.zero_le _) hk)
    have o₁ := (P.inner_le true 1).trans (P.step_mono true 1 (Nat.zero_le _) hk)
    have c := P.cut_mono (show (1 : Fin 4) < 2 by decide)
    show z ∈ Icc (P.step false 1 k) (P.step true 1 k)
    simp only [P.step_zero _ 0] at hin o₀ o₁
    simp [outward] at o₀ o₁
    cases h <;> simp [outward] at hin h₃ <;> constructor <;> linarith

/-- **The spectators of a turn are lines in their order.** -/
theorem isRowLines_turn (h : Bool) (i : Fin 2) :
    IsRowLines F (P.turnTimes h i) (P.turnLeft h i ++ P.outerSide i true) := by
  have hthreads : ∀ c ∈ P.strandLines h (regionOrder g),
      ∃ s, c = (regionFactor T sl s, P.thread s h) := fun c hc => by
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨s, rfl⟩
  have houter : ∀ right, ∀ c ∈ P.outerSide i right, i = 0 ∧ c = ((T, !right), P.side 1 right) :=
    fun right c hc => by
      unfold outerSide at hc
      split at hc <;> simp_all
  refine ⟨fun c hc => ?_, fun z hz => ?_⟩
  · simp only [turnLeft, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · obtain ⟨h0, rfl⟩ := houter _ c hc
      exact (P.side_shows 1 false).mono fun z hz => (P.turn_mem_span hz).2 h0 _
    · obtain ⟨s, rfl⟩ := hthreads c hc
      exact (P.thread_shows s h).mono fun z hz => (P.turn_mem_span hz).1 s
    · obtain ⟨h0, rfl⟩ := houter _ c hc
      exact (P.side_shows 1 true).mono fun z hz => (P.turn_mem_span hz).2 h0 _
  obtain ⟨hth, hO⟩ := P.turn_mem_span hz
  have hst := P.pairwise_strandLines (h := h) (List.Sublist.refl _) fun s _ => hth s
  unfold turnLeft
  rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl
  · simpa [outerSide] using hst
  simp only [outerSide, if_true, List.cons_append, List.nil_append, Bool.not_false, Bool.not_true]
  refine List.pairwise_cons.2 ⟨fun d hd => ?_, List.pairwise_append.2 ⟨hst,
    List.pairwise_singleton _ _, fun c hc d hd => ?_⟩⟩
  · rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨s, rfl⟩ := hthreads d hd
      simpa [outward] using P.thread_lt_side (hth s) (hO rfl false)
    · obtain rfl := List.mem_singleton.1 hd
      set s₀ : RegionStrand g := .inl (.inr (0, false))
      have e₁ := P.thread_lt_side (hth s₀) (hO rfl false)
      have e₂ := P.thread_lt_side (hth s₀) (hO rfl true)
      simp [outward] at e₁ e₂ ⊢
      linarith
  · obtain rfl := List.mem_singleton.1 hd
    obtain ⟨s, rfl⟩ := hthreads c hc
    simpa [outward] using P.thread_lt_side (hth s) (hO rfl true)

/-- **A turn is between the spectators.** -/
theorem apex_between (hn : P.IsNested) (h : Bool) (i : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.apex h i t).2.2 ∈ P.turnTimes h i ∧
      (∀ c ∈ P.turnLeft h i, (c.2 (P.apex h i t).2.2).2.1 < (P.apex h i t).2.1) ∧
      ∀ c ∈ P.outerSide i true, (P.apex h i t).2.1 < (c.2 (P.apex h i t).2.2).2.1 := by
  obtain ⟨-, hall, -, hbound⟩ := (P.apex_shape h i).2.2.1 t ht
  have hlow := P.apex_height h i ht
  have hin : (P.apex h i t).2.2 ∈ Ioo (0 : ℝ) 1 := by
    have h₀ := (P.inner_le h i).trans ((P.step_mono h i (Nat.zero_le _) le_rfl).trans hlow)
    obtain ⟨a₀, a₁⟩ := P.cut_mem 0
    obtain ⟨b₀, b₁⟩ := P.cut_mem 1
    obtain ⟨c₀, c₁⟩ := P.cut_mem 2
    obtain ⟨d₀, d₁⟩ := P.cut_mem 3
    rw [P.step_zero] at h₀
    rcases (show i = 1 ∨ i = 0 by fin_cases i <;> simp) with rfl | rfl <;>
      cases h <;> simp [outward] at h₀ hbound <;> constructor <;> linarith
  have hz : (P.apex h i t).2.2 ∈ P.turnTimes h i := ⟨mem_runTime_iff.2 ⟨hlow, hbound.le⟩, hin⟩
  obtain ⟨hth, hO⟩ := P.turn_mem_span hz
  refine ⟨hz, fun c hc => ?_, fun c hc => ?_⟩
  · rcases List.mem_append.1 hc with hc | hc
    · unfold outerSide at hc
      split at hc
      next h0 =>
        obtain rfl := List.mem_singleton.1 hc
        set s₀ : RegionStrand g := .inl (.inr (0, false))
        have a := P.side_beyond 1 false _ (hO h0 false) s₀
        simp [outward] at a ⊢
        linarith [hall s₀, P.gap_pos]
      next => simp at hc
    · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hc
      linarith [hall s, (abs_lt.1 (P.thread_place s h _ (hth s))).2]
  · unfold outerSide at hc
    split at hc
    next h0 =>
      obtain rfl := List.mem_singleton.1 hc
      subst h0
      exact hn.apex h t ht (hO rfl true)
    next => simp at hc

/-- **Beyond the last level there are only the spectators and the turn.** -/
theorem turn_point (h : Bool) (i : Fin 2)
    {y : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hy : y ∈ F.1)
    (hz : y.1.2.2 ∈ P.turnTimes h i)
    (hlo : outward h * P.step h i (regionOrder g).length < outward h * y.1.2.2)
    (hhi : i = 0 → outward h * y.1.2.2 < outward h * P.step h 1 0) :
    (∃ c ∈ P.turnLeft h i ++ P.outerSide i true, y.1 = c.2 y.1.2.2) ∨
      y.1 ∈ P.apex h i '' Icc 0 1 := by
  obtain ⟨-, hb₁, -, hcov⟩ := P.turn_stretch hz
  rcases P.covered y hy hcov with ⟨s, h', hs, e⟩ | ⟨j, right, hj, e⟩ |
    ⟨h', i', n, -, hnt, e⟩ | ⟨h', x, k, t, ht, e⟩ | ⟨h', i', t, ht, e⟩
  · obtain rfl : h' = h := P.side_eq ((P.inner_le h i).trans hb₁) (by
      have := (mem_runTime_iff.1 hs.1.1).1
      rw [P.step_zero h' 0]
      cases h' <;> simpa using this)
    exact .inl ⟨(regionFactor T sl s, P.thread s _), List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, mem_regionOrder s, rfl⟩)), e⟩
  · refine .inl ⟨((T, !right), P.side j right), ?_, e⟩
    set k := bif right then (regionOrder g).length else 0
    have hk : k ≤ (regionOrder g).length := by cases right <;> simp [k]
    obtain ⟨hj₁, hj₂⟩ : y.1.2.2 ∈ Icc (P.step false j k) (P.step true j k) := hj
    have hle : outward h * y.1.2.2 ≤ outward h * P.step h j (regionOrder g).length := by
      refine le_trans ?_ (P.step_mono h j hk le_rfl)
      cases h <;> simp [outward] <;> linarith
    fin_cases i <;> fin_cases j
    · exact absurd hle hlo.not_ge
    · cases right <;> simp [turnLeft, outerSide]
    · exact absurd (hb₁.trans hle) (P.last_lt h).not_ge
    · exact absurd hle hlo.not_ge
  · have hn' := mem_runTime_iff.1 hnt
    have hs := P.band_stretch n.2 ((P.bandTimes_eq h' i' n.2).2 hn')
    obtain ⟨rfl, rfl⟩ := P.stretch_eq hb₁ hhi hs.1 hs.2
    exact absurd (hn'.2.trans (P.step_mono h' i' (Nat.succ_le_of_lt n.2) le_rfl)) hlo.not_ge
  · obtain ⟨n, hn'⟩ := List.mem_iff_get.1 (mem_regionOrder (.inl x : RegionStrand g))
    have hc := ((P.corner_shape h' x n hn').2.2.2.2 k t ht).1
    rw [e] at hc
    have hs := P.band_stretch n.2 hc
    obtain ⟨rfl, hi⟩ := P.stretch_eq hb₁ hhi hs.1 hs.2
    have hc' := (P.bandTimes_eq h' (layerOf x) n.2).1 hc
    rw [hi] at hc'
    exact absurd (hc'.2.trans (P.step_mono h' i (Nat.succ_le_of_lt n.2) le_rfl)) hlo.not_ge
  · refine .inr ?_
    have hlow := P.apex_height h' i' ht
    rw [e] at hlow
    obtain ⟨rfl, rfl⟩ := P.stretch_eq hb₁ hhi
      ((P.step_mono h' i' (Nat.zero_le _) le_rfl).trans hlow) fun h0 => by
        subst h0
        have hb := ((P.apex_shape h' 0).2.2.1 t ht).2.2.2
        rw [e] at hb
        rw [P.step_zero h' 1]
        cases h' <;> simpa using hb
    exact ⟨t, ht, e⟩

/-- **A turn has no coupon.** -/
theorem turn_coupon (h : Bool) (i : Fin 2) {w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C} (hw : w ∈ F.2)
    (a : unitSquare) : (w.1 a).2.2 ∉ P.turnTimes h i := by
  intro hz
  obtain ⟨hlo, hb₁, hb₂, -⟩ := P.turn_stretch hz
  rcases P.boxes w hw with hmid | ⟨h', x, n, -, -, hb⟩
  · have h₀ := (P.inner_le h i).trans hb₁
    rw [P.step_zero] at h₀
    cases h <;> simp [outward] at h₀ <;> linarith [(hmid a).1, (hmid a).2]
  have hm := (hb a).2.2
  rw [(mem_band_iff (P.step_lt h' (layerOf x) n n.2)).1] at hm
  have hs := P.band_stretch n.2 ((P.bandTimes_eq h' (layerOf x) n.2).2 ⟨hm.1.le, hm.2.le⟩)
  have htop := P.step_mono h' (layerOf x) (Nat.succ_le_of_lt n.2) le_rfl
  have hh : h' = h := P.side_eq ((P.inner_le h i).trans hb₁)
    ((P.inner_le h' (layerOf x)).trans hs.1)
  subst hh
  generalize layerOf x = j at hm htop
  have hjn := P.step_mono h' j (Nat.zero_le n) n.2.le
  fin_cases i <;> fin_cases j
  · exact hm.2.not_ge (htop.trans hlo)
  · exact hm.1.not_ge ((hb₂ rfl).trans hjn)
  · exact hm.2.not_ge (htop.trans ((P.last_lt h').le.trans hb₁))
  · exact hm.2.not_ge (htop.trans hlo)

end StairPicture

end FurtherProofs.Orbifold

end
