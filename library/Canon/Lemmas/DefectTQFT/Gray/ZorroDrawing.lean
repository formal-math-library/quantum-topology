import Canon.Lemmas.DefectTQFT.Gray.Drawing.Folds
import Canon.Lemmas.DefectTQFT.Gray.DualSequenceLaws
import Canon.Lemmas.DefectTQFT.Gray.ZigzagStrata
import Canon.Lemmas.DefectTQFT.Gray.ZorroSpots

/-!
# The drawing of Zorro's Z is a zigzag

Carried along by the homeomorphism that sends the markers of the drawing of the Z of a word to
those of a zigzag, the drawing shows at every point the mark which the word, at equally spaced
levels, shows at the height of the zigzag there, with the signs reversed on the middle leg, or
the crease of that surface.

## Main definitions and results

* `DefectTQFT.zorroLevel n i`: the level of the letter `i`.
* `DefectTQFT.FoldedSequence.isBentMark_drawingAt_zorro`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- The level of the letter `i` of a word of `n` letters. -/
def zorroLevel (n i : ℕ) : ℝ := (2 * ((n - 1 - i : ℕ) : ℝ) + 1) / (2 * n)

/-- The mark `μ` is the mark `m` of a stack on the leg through the middle coordinate `y`, reversed
on the middle leg, or the crease of that surface. -/
def IsBentMark {L : Fin 4 → Type u} (μ m : Mark L) (y : ℝ) : Prop :=
  μ = (if 1 < y ∧ y < 2 then m.reverseSurface else m) ∨
    ∃ x, μ = .crease x.1 ∧ m = .surface x

/-- A bent mark shows the same stratum. -/
theorem IsBentMark.stratum_eq {L : Fin 4 → Type u} {μ m : Mark L} {y : ℝ}
    (h : IsBentMark μ m y) : μ.stratum = m.stratum := by
  rcases h with rfl | ⟨x, rfl, rfl⟩
  · split_ifs
    · cases m <;> rfl
    · rfl
  · rfl

/-- The marker of the letter `k` of a bent word. -/
def markerIndex (n lo hi k : ℕ) : ℕ :=
  if k < hi then 3 * n - k
  else if k < hi + (hi - lo) then n + (hi - 1 - (k - hi)) + 1
  else n - (lo + (k - (hi + (hi - lo))))

/-- The letters of a word and of its reverse have the same labels. -/
theorem fst_getElem_flip {α : Type u} (l : List (α × ℤˣ)) {j : ℕ} (hj : j < l.length) :
    ((l.map fun x => (x.1, -x.2)).reverse[(l.map fun x => (x.1, -x.2)).reverse.length - 1 - j]'(by
      simp; omega)).1 = l[j].1 := by
  simp [show l.length - 1 - (l.length - 1 - j) = j by omega]

theorem zorroLevel_mem {n i : ℕ} (hi : i < n) : zorroLevel n i ∈ Ioo (0 : ℝ) 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have h : ((n - 1 - i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (show n - 1 - i + 1 ≤ n by omega)
  refine ⟨by unfold zorroLevel; positivity, ?_⟩
  rw [zorroLevel, div_lt_one (by positivity)]
  linarith

theorem strictAntiOn_zorroLevel (n : ℕ) : StrictAntiOn (zorroLevel n) (Iio n) := by
  intro i hi j hj hij
  simp only [mem_Iio] at hi hj
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have h : ((n - 1 - j : ℕ) : ℝ) < ((n - 1 - i : ℕ) : ℝ) := by
    exact_mod_cast (show n - 1 - j < n - 1 - i by omega)
  exact div_lt_div_of_pos_right (by linarith) (by positivity)

/-- A comparison of a height with a level is one of whole numbers. -/
theorem div_le_zorroLevel_iff {n i : ℕ} (hi : i < n) (τ : ℝ) :
    (τ / n ≤ zorroLevel n i ↔ τ ≤ (n : ℝ) - i - 1 / 2) ∧
      (zorroLevel n i < τ / n ↔ (n : ℝ) - i - 1 / 2 < τ) ∧
      (τ / n < 1 + zorroLevel n i ↔ τ < 2 * (n : ℝ) - i - 1 / 2) ∧
      (1 + zorroLevel n i ≤ τ / n ↔ 2 * (n : ℝ) - i - 1 / 2 ≤ τ) ∧
      (τ / n = zorroLevel n i ↔ τ = (n : ℝ) - i - 1 / 2) ∧
      (τ / n = 1 + zorroLevel n i ↔ τ = 2 * (n : ℝ) - i - 1 / 2) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  have e : zorroLevel n i = ((n : ℝ) - i - 1 / 2) / n := by
    rw [zorroLevel, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    field_simp
    ring
  have e' : 1 + zorroLevel n i = (2 * (n : ℝ) - i - 1 / 2) / n := by
    rw [e]
    field_simp
    ring
  rw [e', e]
  refine ⟨div_le_div_iff_of_pos_right hn, div_lt_div_iff_of_pos_right hn,
    div_lt_div_iff_of_pos_right hn, div_le_div_iff_of_pos_right hn, div_left_inj' hn.ne',
    div_left_inj' hn.ne'⟩

/-- A position in the drawing is a slot. -/
theorem zorroSpot_eq_spot {n m u N k : ℕ} (hden : n + min u (4 * n - u) = N)
    (hnum : zorroNum n m u = 2 * ((N : ℤ) - k)) : zorroSpot n m u = spot N k := by
  rw [zorroSpot, hden, hnum, spot]
  push_cast
  field_simp
  ring

/-- A position in the second half of the drawing is a slot. -/
theorem zorroSpot_mirror_eq_spot {n m v N k : ℕ} (hv : v ≤ 2 * n) (hm : m ≤ 3 * n + 1)
    (hden : n + v = N)
    (hnum : 2 * ((n + v + 1 : ℕ) : ℤ) - zorroHalf n (3 * n + 1 - m) v = 2 * ((N : ℤ) - k)) :
    zorroSpot n m (4 * n - v) = spot N k := by
  refine zorroSpot_eq_spot (by omega) ?_
  rw [← hnum, zorroNum]
  split_ifs with h
  · obtain rfl : v = 2 * n := by omega
    simp only [show 4 * n - 2 * n = 2 * n by omega, zorroHalf]
    omega
  · rw [show 4 * n - (4 * n - v) = v by omega]

/-- A path through the half steps, paused at the whole ones, over the step `j`. -/
theorem knotPath_halfStep {N j : ℕ} (hj : j < N) (g : ℕ → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    knotPath (4 * N) (fun v => g (halfStep v)) (4 * (j + t)) =
      if t ≤ 1 / 2 then converge (g (2 * j)) (g (2 * j + 1))
          (max 0 (1 - |4 * t - 2|))
      else converge (g (2 * j + 2)) (g (2 * j + 1))
          (max 0 (1 - |4 * t - 2|)) := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have key : ∀ q : ℕ, q < 4 → 4 * t - q ∈ Icc (0 : ℝ) 1 →
      knotPath (4 * N) (fun v => g (halfStep v)) (4 * (j + t)) = converge (g (halfStep (4 * j + q)))
        (g (halfStep (4 * j + q + 1))) (4 * t - q) := fun q hq hπ => by
    rw [show 4 * ((j : ℝ) + t) = ((4 * j + q : ℕ) : ℝ) + (4 * t - q) by push_cast; ring,
      knotPath_add _ _ (by omega) hπ]
  rcases le_or_gt t (1 / 4) with h | h
  · rw [key 0 (by norm_num) ⟨by simpa using ht₀, by push_cast; linarith⟩, if_pos (by linarith),
      max_eq_left (by rw [abs_of_nonpos (by linarith)]; linarith),
      show halfStep (4 * j + 0) = 2 * j by simp only [halfStep]; omega,
      show halfStep (4 * j + 0 + 1) = 2 * j by simp only [halfStep]; omega]
    simp [converge]
  rcases le_or_gt t (1 / 2) with h' | h'
  · rw [key 1 (by norm_num) ⟨by push_cast; linarith, by push_cast; linarith⟩, if_pos h',
      abs_of_nonpos (by linarith), max_eq_right (by linarith),
      show halfStep (4 * j + 1) = 2 * j by simp only [halfStep]; omega,
      show halfStep (4 * j + 1 + 1) = 2 * j + 1 by simp only [halfStep]; omega]
    simp only [converge]
    push_cast
    ring
  rcases le_or_gt t (3 / 4) with h'' | h''
  · rw [key 2 (by norm_num) ⟨by push_cast; linarith, by push_cast; linarith⟩, if_neg (by linarith),
      abs_of_nonneg (by linarith), max_eq_right (by linarith),
      show halfStep (4 * j + 2) = 2 * j + 1 by simp only [halfStep]; omega,
      show halfStep (4 * j + 2 + 1) = 2 * j + 2 by simp only [halfStep]; omega]
    simp only [converge]
    push_cast
    ring
  · rw [key 3 (by norm_num) ⟨by push_cast; linarith, by push_cast; linarith⟩, if_neg (by linarith),
      abs_of_nonneg (by linarith), max_eq_left (by linarith),
      show halfStep (4 * j + 3) = 2 * j + 2 by simp only [halfStep]; omega,
      show halfStep (4 * j + 3 + 1) = 2 * j + 2 by simp only [halfStep]; omega]
    simp [converge]

/-- The positions of the markers over the step `j`. -/
theorem zorroPath_step {n j : ℕ} (hj : j < 2 * n) (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    zorroPath n k (4 * (j + t)) =
      if t ≤ 1 / 2 then converge (zorroSpot n k (2 * j)) (zorroSpot n k (2 * j + 1))
          (max 0 (1 - |4 * t - 2|))
      else converge (zorroSpot n k (2 * j + 2)) (zorroSpot n k (2 * j + 1))
          (max 0 (1 - |4 * t - 2|)) := by
  rw [zorroPath, show 8 * n = 4 * (2 * n) by omega]
  exact knotPath_halfStep hj (zorroSpot n k) ht

/-- The whole step and the rest of a time in `[0, n]`. -/
theorem exists_step {n : ℕ} (hn : 0 < n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) n) :
    ∃ j < n, ∃ t ∈ Icc (0 : ℝ) 1, τ = j + t := by
  rcases lt_or_eq_of_le hτ.2 with h | h
  · exact ⟨⌊τ⌋₊, (Nat.floor_lt hτ.1).2 h, τ - ⌊τ⌋₊, ⟨sub_nonneg.2 (Nat.floor_le hτ.1),
      by linarith [Nat.lt_floor_add_one τ]⟩, by ring⟩
  · exact ⟨n - 1, by omega, 1, ⟨zero_le_one, le_rfl⟩, by rw [h, Nat.cast_sub (by omega)]; ring⟩

namespace StepSequence

variable {D : DefectData₃.{u}} {a b c : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- Whiskering before a sequence does not change the number of steps. -/
theorem length_gens_whiskerLeft (e : SurfaceWord D a b) {f : SurfaceWord D b c} :
    ∀ {g : SurfaceWord D b c} (X : StepSequence G f g),
      (whiskerLeft e X).gens.length = X.gens.length
  | _, .nil => rfl
  | _, .cons p s => by simp [whiskerLeft, gens, length_gens_whiskerLeft e p]

/-- Whiskering after a sequence does not change the number of steps. -/
theorem length_gens_whiskerRight (e : SurfaceWord D b c) {f : SurfaceWord D a b} :
    ∀ {g : SurfaceWord D a b} (X : StepSequence G f g),
      (whiskerRight X e).gens.length = X.gens.length
  | _, .nil => rfl
  | _, .cons p s => by simp [whiskerRight, gens, length_gens_whiskerRight e p]

end StepSequence

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3} {n : ℕ}
  {Ψ : ℝ × ℝ → ℝ × ℝ} (hmono : ∀ e, StrictMono fun x => (Ψ (x, e)).1)
  (hmark : ∀ k ≤ 3 * n + 1, ∀ e, (Ψ (zorroPath n k e, e)).1 = zigzagPath n k e)

include hmono hmark in
/-- A stack of the bent word at the markers shows the zigzag, its middle leg reversed. -/
theorem stackMark_zorro {l : List (D.Label 2 × ℤˣ)} (hl : IsChainFrom A.data a l b)
    (hn : l.length = n) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ n) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (2 * n)) (h₁ : ∀ i < lo, τ / n ≤ zorroLevel n i)
    (h₂ : ∀ i, lo ≤ i → i < n → zorroLevel n i < τ / n)
    (h₃ : ∀ i < hi, τ / n < 1 + zorroLevel n i)
    (h₄ : ∀ i, hi ≤ i → i < n → 1 + zorroLevel n i ≤ τ / n) {pos : ℕ → ℝ}
    (hpos : ∀ k < hi + (hi - lo) + (n - lo), pos k = zorroPath n (markerIndex n lo hi k) (4 * τ))
    {x : ℝ} (hx₁ : (Ψ (x, 4 * τ)).1 = 1 → ∀ i < lo, τ / n ≠ zorroLevel n i)
    (hx₂ : (Ψ (x, 4 * τ)).1 = 2 → ∀ i, hi ≤ i → i < n → τ / n ≠ 1 + zorroLevel n i) :
    stackMark A.source A.target a (placed (bentWord l lo hi) pos) x =
      if 1 < (Ψ (x, 4 * τ)).1 ∧ (Ψ (x, 4 * τ)).1 < 2 then
        (stackMark A.source A.target a (placed l (zorroLevel n))
          (zigzagHeight 0 (Ψ (x, 4 * τ)).1 (τ / n))).reverseSurface
      else stackMark A.source A.target a (placed l (zorroLevel n))
          (zigzagHeight 0 (Ψ (x, 4 * τ)).1 (τ / n)) := by
  subst hn
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · obtain rfl := List.length_eq_zero_iff.1 h0
    simp [bentWord, stackMark, placed, bulkAfter]
  have hz : τ / l.length ∈ Icc (0 : ℝ) 2 := ⟨div_nonneg hτ.1 (by positivity),
    (div_le_iff₀ (by exact_mod_cast h0)).2 hτ.2⟩
  rw [← stackMark_map (hmono (4 * τ))]
  erw [map_placed (ψ := fun r => (Ψ (r, 4 * τ)).1)]
  rw [placed_congr fun k hk => ?_]
  · exact stackMark_bent hl (strictAntiOn_zorroLevel _) (fun i hi => zorroLevel_mem hi) hz
      hlo hhi h₁ h₂ h₃ h₄ hx₁ hx₂
  rw [length_bentWord l hlo hhi] at hk
  simp only [markerIndex] at hpos
  rw [hpos k hk, hmark _ (by split_ifs <;> omega), bentSpot]
  split_ifs with hk₁ hk₂
  · exact (zigzagPath_legs (i := k) (by omega) hτ).1
  · exact (zigzagPath_legs (i := hi - 1 - (k - hi)) (by omega) hτ).2.1
  · exact (zigzagPath_legs (i := lo + (k - (hi + (hi - lo)))) (by omega) hτ).2.2

namespace FoldedSequence

variable {glyph : Glyph A (FoldedLabel (D := A.data))}
  (hfold : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldLabel src tgt),
    glyph (Sum.inr x) = .crease x.letter.1)

include hmono hmark hfold in
/-- The first half of a Z, in which the fold is born beside the word. -/
theorem isBentMark_drawingAt_zorro_first (f : SurfaceWord A.data a b) (hn : f.letters.length = n)
    {τ : ℝ} (h0 : 0 < n) (hτ : τ ∈ Icc (0 : ℝ) n) (x : ℝ) :
    IsBentMark (StepSequence.drawingAt glyph (StepSequence.whiskerRight
      (StepSequence.whiskerLeft f (coev f)) (SurfaceWord.id (D := A.data) b)) τ x)
      (stackMark A.source A.target a (placed f.letters (zorroLevel n))
        (zigzagHeight 0 (Ψ (x, 4 * τ)).1 (τ / n))) (Ψ (x, 4 * τ)).1 := by
  obtain ⟨j, hj, t, ht, rfl⟩ := exists_step h0 hτ
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hτ' : (j : ℝ) + t ∈ Icc (0 : ℝ) (2 * n) := ⟨hτ.1, by linarith [ht.2]⟩
  have hword : ∀ i ≤ n, foldWord f.letters f.letters [] i = bentWord f.letters (n - i) n := by
    intro i _
    simp [foldWord, bentWord, List.take_of_length_le hn.le, hn]
  have hcast : ∀ i ≤ n, ((n - i : ℕ) : ℝ) = n - i := fun i hi => Nat.cast_sub hi
  have h := drawingAt_coevList hfold f.letters f.isChain f (SurfaceWord.id (D := A.data) b)
    (hn.symm ▸ hj) ht x
  refine (congrArg (IsBentMark · _ _) h).mpr ?_
  simp only [SurfaceWord.id, List.length_nil, Nat.add_zero, hn, converging_eq]
  have hcrease : t = 1 / 2 →
      (Ψ (spot (n + j + 1 + j) ((n + j : ℕ) : ℝ), 4 * ((j : ℝ) + t))).1 = 1 ∧
        ((j : ℝ) + t) / n = zorroLevel n (n - 1 - j) := by
    intro ht₂
    have hz : ((j : ℝ) + t) / n = zorroLevel n (n - 1 - j) := by
      rw [(div_le_zorroLevel_iff (by omega) _).2.2.2.2.1, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), ht₂]
      ring
    have e : zorroPath n (j + 1) (4 * ((j : ℝ) + t)) =
        spot (n + j + 1 + j) ((n + j : ℕ) : ℝ) := by
      rw [zorroPath_step (by omega) _ ht, if_pos ht₂.le,
        show max (0 : ℝ) (1 - |4 * t - 2|) = 1 by rw [ht₂]; norm_num, converge,
        zorroSpot_eq_spot (u := 2 * j + 1) (N := n + j + 1 + j) (k := n + j) (by omega) (by
          simp only [zorroNum, zorroHalf]; split_ifs <;> first | contradiction | omega)]
      ring
    refine ⟨?_, hz⟩
    rw [← e, hmark _ (by omega), show j + 1 = n - (n - 1 - j) by omega,
      (zigzagPath_legs (by omega) hτ').2.2, hz]
    simp only [zorroLevel, sub_add_cancel, min_self]
    exact max_eq_right (zorroLevel_mem (show n - 1 - j < n by omega)).2.le
  split_ifs with hc ht'
  · -- the crease
    obtain ⟨ht₂, rfl⟩ := hc
    obtain ⟨hy, hz⟩ := hcrease ht₂
    rw [hy, hz, show zigzagHeight 0 1 (zorroLevel n (n - 1 - j)) = zorroLevel n (n - 1 - j) by
      have := zorroLevel_mem (show n - 1 - j < n by omega)
      simp only [mem_Ioo] at this
      simp only [zigzagHeight, zigzagLevel]
      grind]
    erw [stackMark_placed_level a (hn.symm ▸ strictAntiOn_zorroLevel n) (l := f.letters)
      (i := n - 1 - j)
      (lt_of_lt_of_eq (show n - 1 - j < n by omega) hn.symm)]
    subst hn
    exact Or.inr ⟨_, rfl, rfl⟩
  · -- before the birth
    erw [hword j hj.le, length_bentWord _ (Nat.sub_le _ _) hn.ge]
    refine Or.inl (stackMark_zorro hmono hmark f.isChain hn (Nat.sub_le _ _) le_rfl hτ'
      (fun i hi => ?_) (fun i hi hi' => ?_) (fun i hi => ?_) (fun i hi hi' => by omega)
      (fun k hk => ?_) (fun hy i hi e => ?_) fun _ i hi hi' => by omega)
    · have : (i : ℝ) + 1 ≤ n - j := by rw [← hcast j hj.le]; exact_mod_cast hi
      rw [(div_le_zorroLevel_iff (by omega) _).1]
      linarith
    · have : (n : ℝ) - j ≤ i := by rw [← hcast j hj.le]; exact_mod_cast hi
      rw [(div_le_zorroLevel_iff hi' _).2.1]
      linarith [ht.1]
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      rw [(div_le_zorroLevel_iff hi _).2.2.1]
      linarith [ht.2]
    · rw [zorroPath_step (by omega) _ ht, if_pos ht', convergeSpot, hn]
      congr 1 <;> symm <;> refine zorroSpot_eq_spot (by omega) ?_ <;>
        simp only [markerIndex, convergeIndex, zorroNum, zorroHalf] <;> split_ifs <;>
        first | contradiction | omega
    · rw [(div_le_zorroLevel_iff (by omega) _).2.2.2.2.1] at e
      have hij : i = n - 1 - j := by
        have h1 : (i : ℝ) + 1 ≤ n - j := by rw [← hcast j hj.le]; exact_mod_cast hi
        by_contra hne
        have h2 : (i : ℝ) + 2 ≤ n - j := by
          rw [← hcast j hj.le]; exact_mod_cast (show i + 2 ≤ n - j by omega)
        linarith
      subst hij
      have ht₂ : t = 1 / 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at e
        push_cast at e
        linarith
      subst ht₂
      refine hc ⟨rfl, (hmono (4 * ((j : ℝ) + 1 / 2))).injective ?_⟩
      simp only [hy, (hcrease rfl).1]
  · -- after the birth
    rw [not_le] at ht'
    erw [hword (j + 1) hj, length_bentWord _ (Nat.sub_le _ _) hn.ge]
    refine Or.inl (stackMark_zorro hmono hmark f.isChain hn (Nat.sub_le _ _) le_rfl hτ'
      (fun i hi => ?_) (fun i hi hi' => ?_) (fun i hi => ?_) (fun i hi hi' => by omega)
      (fun k hk => ?_) (fun _ i hi e => ?_) fun _ i hi hi' => by omega)
    · have : (i : ℝ) + 1 ≤ n - (j + 1 : ℕ) := by rw [← hcast _ hj]; exact_mod_cast hi
      rw [(div_le_zorroLevel_iff (by omega) _).1]
      push_cast at this
      linarith [ht.2]
    · have : (n : ℝ) - (j + 1 : ℕ) ≤ i := by rw [← hcast _ hj]; exact_mod_cast hi
      rw [(div_le_zorroLevel_iff hi' _).2.1]
      push_cast at this
      linarith
    · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      rw [(div_le_zorroLevel_iff hi _).2.2.1]
      linarith [ht.2]
    · rw [zorroPath_step (by omega) _ ht, if_neg (not_le.2 ht'), convergeSpot, hn]
      congr 1 <;> symm <;> refine zorroSpot_eq_spot (by omega) ?_ <;>
        simp only [markerIndex, convergeIndex, zorroNum, zorroHalf] <;> split_ifs <;>
        first | contradiction | omega
    · have : (i : ℝ) + 1 ≤ n - (j + 1 : ℕ) := by rw [← hcast _ hj]; exact_mod_cast hi
      rw [(div_le_zorroLevel_iff (by omega) _).2.2.2.2.1] at e
      push_cast at this
      linarith [ht.2]

include hmono hmark hfold in
/-- The second half of a Z read backwards: the reversed fold is born in front of the word. -/
theorem isBentMark_drawingAt_zorro_second (f : SurfaceWord A.data a b) (hn : f.letters.length = n)
    {σ : ℝ} (h0 : 0 < n) (hσ : σ ∈ Icc (0 : ℝ) n) (x : ℝ) :
    IsBentMark (StepSequence.drawingAt glyph (StepSequence.whiskerRight
      (StepSequence.whiskerLeft (SurfaceWord.id (D := A.data) a) (coev f.reverse)) f) σ x)
      (stackMark A.source A.target a (placed f.letters (zorroLevel n))
        (zigzagHeight 0 (Ψ (x, 4 * (2 * n - σ))).1 ((2 * n - σ) / n)))
      (Ψ (x, 4 * (2 * n - σ))).1 := by
  obtain ⟨j, hj, t, ht, rfl⟩ := exists_step h0 hσ
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  set τ := 2 * (n : ℝ) - ((j : ℝ) + t) with hτdef
  have hτ' : τ ∈ Icc (0 : ℝ) (2 * n) := ⟨by linarith [ht.2], by linarith [hσ.1]⟩
  have hrev : f.reverse.letters.length = n := by simp [SurfaceWord.reverse, hn]
  have hword : ∀ i ≤ n,
      foldWord [] f.reverse.letters f.letters i = bentWord f.letters 0 i := by
    intro i hi
    simp [foldWord, bentWord, SurfaceWord.reverse, hn, List.drop_reverse, ← List.map_take,
      List.map_reverse, Function.comp_def, show n - (n - i) = i by omega]
  have hpath : ∀ k, zorroPath n k (4 * τ) =
      if t < 1 / 2 then converge (zorroSpot n k (4 * n - 2 * j))
          (zorroSpot n k (4 * n - (2 * j + 1)))
          (max 0 (1 - |4 * t - 2|))
      else converge (zorroSpot n k (4 * n - (2 * j + 2))) (zorroSpot n k (4 * n - (2 * j + 1)))
          (max 0 (1 - |4 * t - 2|)) := fun k => by
    have h := zorroPath_step (show 2 * n - 1 - j < 2 * n by omega) k
      (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [show ((2 * n - 1 - j : ℕ) : ℝ) + (1 - t) = τ by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), hτdef]; push_cast; ring,
      show 4 * (1 - t) - 2 = -(4 * t - 2) by ring, abs_neg,
      show 2 * (2 * n - 1 - j) + 2 = 4 * n - 2 * j by omega,
      show 2 * (2 * n - 1 - j) + 1 = 4 * n - (2 * j + 1) by omega,
      show 2 * (2 * n - 1 - j) = 4 * n - (2 * j + 2) by omega] at h
    rw [h]
    split_ifs with h₁ h₂ h₂ <;> first | rfl | linarith
  have h := drawingAt_coevList hfold f.reverse.letters f.reverse.isChain
    (SurfaceWord.id (D := A.data) a) f
    (hrev.symm ▸ hj) ht x
  refine (congrArg (IsBentMark · _ _) h).mpr ?_
  simp only [SurfaceWord.id, List.length_nil, Nat.zero_add, converging_eq]
  erw [hn]
  have hcrease : t = 1 / 2 →
      zorroPath n (3 * n - j) (4 * τ) = spot (j + 1 + (j + n)) (j : ℝ) ∧
        (Ψ (spot (j + 1 + (j + n)) (j : ℝ), 4 * τ)).1 = 2 ∧ τ / n = 1 + zorroLevel n j := by
    intro ht₂
    have e : zorroPath n (3 * n - j) (4 * τ) = spot (j + 1 + (j + n)) (j : ℝ) := by
      rw [hpath, if_neg (by linarith), show max (0 : ℝ) (1 - |4 * t - 2|) = 1 by
          rw [ht₂]; norm_num, converge,
        zorroSpot_mirror_eq_spot (v := 2 * j + 1) (N := j + 1 + (j + n)) (k := j) (by omega)
          (by omega) (by omega) (by simp only [zorroHalf]; omega)]
      ring
    have hz : τ / n = 1 + zorroLevel n j := by
      rw [(div_le_zorroLevel_iff hj _).2.2.2.2.2, hτdef, ht₂]
      ring
    refine ⟨e, ?_, hz⟩
    rw [← e, hmark _ (by omega), (zigzagPath_legs hj hτ').1]
    have := (zorroLevel_mem hj).1
    rw [zorroLevel] at hz this
    rw [hz]
    simp only [show (3 : ℝ) + (2 * ((n - 1 - j : ℕ) : ℝ) + 1) / (2 * n) -
      (1 + (2 * ((n - 1 - j : ℕ) : ℝ) + 1) / (2 * n)) = 2 by ring]
    simp [this.le]
  split_ifs with hc ht'
  · -- the crease
    obtain ⟨ht₂, rfl⟩ := hc
    obtain ⟨-, hy, hz⟩ := hcrease ht₂
    rw [hy, hz, show zigzagHeight 0 2 (1 + zorroLevel n j) = zorroLevel n j by
      have := zorroLevel_mem hj
      simp only [mem_Ioo] at this
      simp only [zigzagHeight, zigzagLevel]
      norm_num
      grind]
    erw [stackMark_placed_level a (hn.symm ▸ strictAntiOn_zorroLevel n) (l := f.letters)
      (hn.symm ▸ hj)]
    exact Or.inr ⟨_, congrArg Mark.crease (fst_getElem_flip f.letters (hn.symm ▸ hj)), rfl⟩
  · -- before the reversed birth
    erw [hword j hj.le, length_bentWord _ (Nat.zero_le _) (hn.symm ▸ hj.le)]
    refine Or.inl (stackMark_zorro hmono hmark f.isChain hn (Nat.zero_le _) hj.le hτ'
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i _ hi' => ?_) (fun i hi => ?_)
      (fun i hi hi' => ?_) (fun k hk => ?_) (fun _ i hi => absurd hi (Nat.not_lt_zero i))
      fun hy i hi hi' e => ?_)
    · rw [(div_le_zorroLevel_iff hi' _).2.1]
      linarith [ht.2, (i.cast_nonneg : (0 : ℝ) ≤ i)]
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
      rw [(div_le_zorroLevel_iff (by omega) _).2.2.1]
      linarith [ht.1]
    · have : (j : ℝ) ≤ i := by exact_mod_cast hi
      rw [(div_le_zorroLevel_iff hi' _).2.2.2.1]
      linarith
    · rw [hpath, convergeSpot, hn]
      rcases lt_or_eq_of_le ht' with hlt | heq
      · rw [if_pos hlt]
        congr 1 <;> symm <;> refine zorroSpot_mirror_eq_spot (by omega)
            (by simp only [markerIndex]; split_ifs <;> omega) (by omega) ?_ <;>
          simp only [markerIndex, convergeIndex, zorroHalf] <;> split_ifs <;>
          first | contradiction | omega
      · rw [if_neg heq.ge.not_gt, heq, show max (0 : ℝ) (1 - |4 * (1 / 2) - 2|) = 1 by norm_num]
        simp only [converge, one_mul, add_sub_cancel]
        symm
        refine zorroSpot_mirror_eq_spot (by omega) (by simp only [markerIndex]; split_ifs <;> omega)
          (by omega) ?_
        simp only [markerIndex, convergeIndex, zorroHalf] <;> split_ifs <;>
          first | contradiction | omega
    · rw [(div_le_zorroLevel_iff hi' _).2.2.2.2.2] at e
      obtain rfl : i = j := by
        by_contra hne
        have : (j : ℝ) + 1 ≤ i := by exact_mod_cast (show j + 1 ≤ i by omega)
        linarith
      have ht₂ : t = 1 / 2 := by linarith
      refine hc ⟨ht₂, (hmono (4 * τ)).injective ?_⟩
      simp only [hy, (hcrease ht₂).2.1]
  · -- after the reversed birth
    rw [not_le] at ht'
    erw [hword (j + 1) hj, length_bentWord _ (Nat.zero_le _) (hn.symm ▸ hj)]
    refine Or.inl (stackMark_zorro hmono hmark f.isChain hn (Nat.zero_le _) hj hτ'
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun i _ hi' => ?_) (fun i hi => ?_)
      (fun i hi hi' => ?_) (fun k hk => ?_) (fun _ i hi => absurd hi (Nat.not_lt_zero i))
      fun _ i hi hi' e => ?_)
    · rw [(div_le_zorroLevel_iff hi' _).2.1]
      linarith [ht.2, (i.cast_nonneg : (0 : ℝ) ≤ i)]
    · have : (i : ℝ) ≤ j := by exact_mod_cast (Nat.lt_succ_iff.1 hi)
      rw [(div_le_zorroLevel_iff (by omega) _).2.2.1]
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hi
      rw [(div_le_zorroLevel_iff hi' _).2.2.2.1]
      linarith [ht.2]
    · rw [hpath, convergeSpot, hn, if_neg (not_lt.2 ht'.le)]
      congr 1 <;> symm <;> refine zorroSpot_mirror_eq_spot (by omega)
          (by simp only [markerIndex]; split_ifs <;> omega) (by omega) ?_ <;>
        simp only [markerIndex, convergeIndex, zorroHalf] <;> split_ifs <;>
        first | contradiction | omega
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hi
      rw [(div_le_zorroLevel_iff hi' _).2.2.2.2.2] at e
      linarith [ht.2]

include hmono hmark hfold in
/-- Carried along by the markers, the drawing of a Z shows the strata of the word at the height of
a zigzag. -/
theorem isBentMark_drawingAt_zorro
    (hdagger : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldedLabel src tgt),
      glyph x.dagger = (glyph x).reverseLine)
    (f : SurfaceWord A.data a b) (hn : f.letters.length = n) (h0 : 0 < n) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (2 * n)) (x : ℝ) :
    IsBentMark (StepSequence.drawingAt glyph (zorro f) τ x)
      (stackMark A.source A.target a (placed f.letters (zorroLevel n))
        (zigzagHeight 0 (Ψ (x, 4 * τ)).1 (τ / n))) (Ψ (x, 4 * τ)).1 := by
  have hlen : (StepSequence.whiskerLeft f (coev f)).gens.length = n :=
    ((StepSequence.length_gens_whiskerLeft (D := A.data) f (coev f)).trans
      (length_gens_coevList (A := A) f.letters f.isChain)).trans hn
  erw [zorro, StepSequence.drawingAt_comp, hlen]
  by_cases h : τ ≤ n
  · rw [if_pos h]
    refine (congrArg (IsBentMark · _ _) (StepSequence.drawingAt_of_heq glyph
      (SurfaceWord.comp_id _).symm (SurfaceWord.comp_id _).symm
      (StepSequence.whiskerRight_id _).symm τ x)).mpr ?_
    exact isBentMark_drawingAt_zorro_first hmono hmark hfold f hn h0 ⟨hτ.1, h⟩ x
  · rw [if_neg h, StepSequence.drawingAt_copy]
    have hcopy : ∀ {p q p' q' : SurfaceWord A.data a a} (X : FoldedSequence p q) (hp : p = p')
        (hq : q = q') (s : ℝ), StepSequence.drawingAt glyph
          (StepSequence.whiskerRight (X.copy hp hq) f) s x =
          StepSequence.drawingAt glyph (StepSequence.whiskerRight X f) s x := by
      intro p q p' q' X hp hq s
      subst hp hq; rfl
    unfold ev
    erw [hcopy, ← dagger_whiskerRight, drawingAt_dagger hdagger]
    have hlen' : (StepSequence.whiskerRight (coev f.reverse) f).gens.length = n :=
      ((StepSequence.length_gens_whiskerRight (D := A.data) f (coev f.reverse)).trans
        (length_gens_coevList (A := A) f.reverse.letters f.reverse.isChain)).trans
        ((List.length_reverse.trans (List.length_map _)).trans hn)
    erw [hlen']
    rw [not_le] at h
    have := isBentMark_drawingAt_zorro_second hmono hmark hfold f hn h0
      (σ := (n : ℝ) - (τ - n)) ⟨by linarith [hτ.2], by linarith⟩ x
    erw [eq_of_heq (StepSequence.id_whiskerLeft (coev f.reverse))] at this
    rw [show 2 * (n : ℝ) - ((n : ℝ) - (τ - n)) = τ by ring] at this
    rcases this with e | ⟨y, e, e'⟩
    · refine Or.inl ?_
      erw [e]
      split_ifs
      · simp only [stackMark]
        split <;> rfl
      · exact reverseLine_stackMark _ _ _ _ _
    · exact Or.inr ⟨y, (congrArg Mark.reverseLine e).trans (Mark.reverseLine_crease _), e'⟩

end FoldedSequence

end DefectTQFT

end
