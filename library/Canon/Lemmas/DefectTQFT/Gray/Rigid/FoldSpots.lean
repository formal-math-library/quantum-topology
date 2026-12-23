import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips
import Canon.Lemmas.DefectTQFT.Gray.ZorroDrawing

/-!
# A fold read as a half of a zigzag

In the drawing of the fold of a word the pairs are born in the middle of the line one after the
other and move apart. A piecewise affine map increasing along every line carries their positions
to the places `± max 0 (z - ρ)` at the height `z` of the nested valleys `z - |w| = ρ`: the fold
shows the surfaces at their levels read along `z - |w|`, on the leg `w > 0` with the signs
reversed.

## Main definitions and results

* `DefectTQFT.foldSpot`, `DefectTQFT.foldPlace`: the markers and their targets.
* `DefectTQFT.exists_fold_markerHomeomorph`.
* `DefectTQFT.FoldedSequence.isBentMark_drawingAt_coev`.
-/

open Set

noncomputable section

namespace DefectTQFT

universe u

/-- Up to the middle marker, the position at the half step `h` in units of `1 / (2 (h + 1))`: the
`k`th from below among those born, the middle for those not yet born; the upper ones mirrored. -/
def foldNum (n k h : ℕ) : ℤ :=
  if k ≤ n then min (2 * k) (h + 1) else 2 * (h + 1) - min (2 * ((2 * n + 1 - k : ℕ) : ℤ)) (h + 1)

/-- The position of the marker `k` in the drawing of a fold at the half step `h`. -/
def foldSpot (n k h : ℕ) : ℝ := (foldNum n k h : ℝ) / ((2 * (h + 1) : ℕ) : ℝ)

/-- The target of the marker `k` at the quarter step `v` in units of `1 / (4 n)`; the walls go to
`∓ 4 n`. -/
def foldTarget (n k v : ℕ) : ℤ :=
  if k = 0 then -(4 * n)
  else if k ≤ n then -max 0 (min (4 * n : ℤ) ((v : ℤ) - (4 * k - 2)))
  else if k ≤ 2 * n then max 0 (min (4 * n : ℤ) ((v : ℤ) - (4 * ((2 * n + 1 - k : ℕ) : ℤ) - 2)))
  else 4 * n

/-- The position of the marker `k` over the quarter steps of a fold. -/
def foldPath (n k : ℕ) : ℝ → ℝ := knotPath (4 * n) fun v => foldSpot n k (halfStep v)

/-- The target of the marker `k` over the quarter steps. -/
def foldPlace (n k : ℕ) : ℝ → ℝ :=
  knotPath (4 * n) fun v => (foldTarget n k v : ℝ) / (4 * n)

/-- A position in the drawing is a slot. -/
theorem foldSpot_eq_spot {n k u N i : ℕ} (hu : u = N) (h : foldNum n k u = 2 * ((N : ℤ) - i)) :
    foldSpot n k u = spot N i := by
  subst hu
  rw [foldSpot, h, spot]
  push_cast
  field_simp
  ring

/-- The markers are in order and meet exactly where their targets do. -/
theorem foldNum_le_and_eq_iff {n k v : ℕ} (hn : 0 < n) (hk : k < 2 * n + 1) (hv : v ≤ 4 * n) :
    foldNum n k (halfStep v) ≤ foldNum n (k + 1) (halfStep v) ∧
      foldTarget n k v ≤ foldTarget n (k + 1) v ∧
      (foldNum n k (halfStep v) = foldNum n (k + 1) (halfStep v) ↔
        foldTarget n k v = foldTarget n (k + 1) v) := by
  simp only [foldNum, foldTarget, halfStep]
  split_ifs <;> first | contradiction | omega

/-- A piecewise affine homeomorphism increasing along every line carries the markers of a fold to
their targets, the walls to `-1` and `1`. -/
theorem exists_fold_markerHomeomorph {n : ℕ} (hn : 0 < n) :
    ∃ Ψ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), IsPiecewiseAffine Ψ ∧ IsPiecewiseAffine Ψ.symm ∧
      (∀ z, (Ψ z).2 = z.2) ∧ (∀ e, StrictMono fun x => (Ψ (x, e)).1) ∧
      (∀ k ≤ 2 * n + 1, ∀ e, Ψ (foldPath n k e, e) = (foldPlace n k e, e)) ∧
      (∀ x ≤ 0, ∀ e, Ψ (x, e) = (x - 1, e)) ∧ ∀ x, 1 ≤ x → ∀ e, Ψ (x, e) = (x, e) := by
  have h2 : (0 : ℝ) < 4 * n := by positivity
  obtain ⟨ε, M, h⟩ := exists_markerPair_knotPath (N := 4 * n) (by omega) (2 * n + 1)
    (fun k v => foldSpot n k (halfStep v)) (fun k v => (foldTarget n k v : ℝ) / (4 * n))
    (fun k hk v hv => div_le_div_of_nonneg_right
      (Int.cast_le.2 (foldNum_le_and_eq_iff hn hk hv).1) (Nat.cast_nonneg _))
    (fun k hk v hv => div_le_div_of_nonneg_right
      (Int.cast_le.2 (foldNum_le_and_eq_iff hn hk hv).2.1) h2.le)
    fun k hk v hv => by
      simp only [foldSpot]
      rw [div_left_inj' (by positivity), div_left_inj' h2.ne', Int.cast_inj, Int.cast_inj]
      exact (foldNum_le_and_eq_iff hn hk hv).2.2
  obtain ⟨Ψ, h₁, h₂, h₃, h₄, h₅, hle, hge⟩ := exists_markerHomeomorph h
    (fun k _ => isPiecewiseAffine_knotPath _ _) fun k _ => isPiecewiseAffine_knotPath _ _
  have ends : ∀ v, foldSpot n 0 (halfStep v) = 0 ∧ foldSpot n (2 * n + 1) (halfStep v) = 1 ∧
      (foldTarget n 0 v : ℝ) / (4 * n) = -1 ∧
      (foldTarget n (2 * n + 1) v : ℝ) / (4 * n) = 1 := fun v => by
    have e : foldNum n (2 * n + 1) (halfStep v) = ((2 * (halfStep v + 1) : ℕ) : ℤ) := by
      simp only [foldNum]; split_ifs <;> first | contradiction | omega
    have e' : foldTarget n (2 * n + 1) v = 4 * n := by
      simp only [foldTarget]; split_ifs <;> first | contradiction | omega
    refine ⟨?_, ?_, by simp [foldTarget]; field_simp, ?_⟩
    · rw [foldSpot, show foldNum n 0 (halfStep v) = 0 by simp [foldNum]; omega]
      simp
    · rw [foldSpot, e]
      push_cast
      exact div_self (by positivity)
    · rw [e']
      push_cast
      exact div_self h2.ne'
  refine ⟨Ψ, h₁, h₂, h₃, h₄, h₅, fun x hx e => ?_, fun x hx e => ?_⟩
  all_goals obtain ⟨i, hi, π, -, hv⟩ := exists_knotPath_eq (N := 4 * n) (by omega) e
  · have := hle x e
    simp [hv, converge, (ends i).1, (ends (i + 1)).1, (ends i).2.2.1, (ends (i + 1)).2.2.1] at this
    exact Prod.ext ((this hx).trans (by ring)) (h₃ _)
  · have := hge x e
    simp [hv, converge, (ends i).2.1, (ends (i + 1)).2.1, (ends i).2.2.2,
      (ends (i + 1)).2.2.2] at this
    exact Prod.ext ((this hx).trans (by ring)) (h₃ _)

/-- The targets in closed form. -/
theorem foldPlace_legs {n i : ℕ} (hi : i < n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) n) :
    foldPlace n (n - i) (4 * τ) = -max 0 (τ / n - zorroLevel n i) ∧
      foldPlace n (n + i + 1) (4 * τ) = max 0 (τ / n - zorroLevel n i) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_lt_of_lt hi)
  obtain ⟨j, hj, t, ht, rfl⟩ := exists_step (Nat.zero_lt_of_lt hi) hτ
  obtain ⟨v, hv, π, hπ, e⟩ : ∃ v < 4 * n, ∃ π ∈ Icc (0 : ℝ) 1, 4 * ((j : ℝ) + t) = v + π := by
    rcases lt_or_eq_of_le ht.2 with h | h
    · refine ⟨4 * j + ⌊4 * t⌋₊, ?_, 4 * t - ⌊4 * t⌋₊,
        ⟨sub_nonneg.2 (Nat.floor_le (by linarith [ht.1])),
          by linarith [Nat.lt_floor_add_one (4 * t)]⟩, by push_cast; ring⟩
      have : ⌊4 * t⌋₊ < 4 := (Nat.floor_lt (by linarith [ht.1])).2 (by push_cast; linarith)
      omega
    · exact ⟨4 * j + 3, by omega, 1, ⟨zero_le_one, le_rfl⟩, by rw [h]; push_cast; ring⟩
  set r : ℤ := 4 * (n - i : ℕ) - 2 with hr
  have key := converge_clamp_add 0 (4 * n) (-r) v hπ
  have hlev : ((j : ℝ) + t) / n - zorroLevel n i = ((-r : ℤ) + (((v : ℤ) : ℝ) + π)) / (4 * n) := by
    rw [zorroLevel, hr, Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n),
      show ((v : ℤ) : ℝ) + π = 4 * ((j : ℝ) + t) by rw [e]; simp]
    push_cast [Nat.cast_sub hi.le]
    field_simp
    ring
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hle : (((-r : ℤ) : ℝ) + (((v : ℤ) : ℝ) + π)) ≤ 4 * n := by
    have : (0 : ℝ) ≤ zorroLevel n i := (zorroLevel_mem hi).1.le
    have h1 : ((j : ℝ) + t) / n - zorroLevel n i ≤ 1 := by
      have : ((j : ℝ) + t) / n ≤ 1 := (div_le_one hn).2 (by linarith [ht.2])
      linarith
    rw [hlev, div_le_one (by positivity)] at h1
    exact h1
  have hmax : max 0 (((j : ℝ) + t) / n - zorroLevel n i) =
      max 0 (((-r : ℤ) : ℝ) + (((v : ℤ) : ℝ) + π)) / (4 * n) := by
    rw [hlev, ← max_div_div_right (by positivity), zero_div]
  push_cast at key hmax hle ⊢
  rw [min_eq_right hle] at key
  have tgt : ∀ w : ℕ, foldTarget n (n - i) w = -max (0 : ℤ) (min (4 * n) (-r + w)) ∧
      foldTarget n (n + i + 1) w = max (0 : ℤ) (min (4 * n) (-r + w)) := fun w => by
    simp only [foldTarget, hr]
    split_ifs <;> first | contradiction | omega
  constructor <;> rw [foldPlace, e, knotPath_add _ _ hv hπ, hmax]
  · rw [(tgt v).1, (tgt (v + 1)).1, ← key]
    simp only [converge]
    push_cast
    ring
  · rw [(tgt v).2, (tgt (v + 1)).2, ← key]
    simp only [converge]
    push_cast
    ring

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {glyph : Glyph A (FoldedLabel (D := A.data))}
  (hfold : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldLabel src tgt),
    glyph (Sum.inr x) = .crease x.letter.1)
  {n : ℕ} {Ψ : ℝ × ℝ → ℝ × ℝ} (hmono : ∀ e, StrictMono fun x => (Ψ (x, e)).1)
  (hmark : ∀ k ≤ 2 * n + 1, ∀ e, (Ψ (foldPath n k e, e)).1 = foldPlace n k e)

include hmono hmark in
/-- A stack of the half word at the markers shows the nested valleys, the upper leg reversed. -/
theorem stackMark_fold {l : List (D.Label 2 × ℤˣ)} (hl : IsChainFrom A.data a l b)
    (hn : l.length = n) {i : ℕ} (hi : i ≤ n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) n)
    (h₁ : ∀ m < n - i, τ / n ≤ zorroLevel n m)
    (h₂ : ∀ m, n - i ≤ m → m < n → zorroLevel n m < τ / n) {pos : ℕ → ℝ}
    (hpos : ∀ k < i + i, pos k = foldPath n (if k < i then 2 * n - k else 2 * i - k) (4 * τ))
    {x : ℝ} (hw : (Ψ (x, 4 * τ)).1 ∈ Ioo (-1 : ℝ) 1)
    (hx : (Ψ (x, 4 * τ)).1 = 0 → ∀ m < n - i, τ / n ≠ zorroLevel n m) :
    stackMark A.source A.target b (placed (foldWord [] l [] i) pos) x =
      if 1 < (Ψ (x, 4 * τ)).1 + 1 ∧ (Ψ (x, 4 * τ)).1 + 1 < 2 then
        (stackMark A.source A.target a (placed l (zorroLevel n))
          (τ / n - |(Ψ (x, 4 * τ)).1|)).reverseSurface
      else stackMark A.source A.target a (placed l (zorroLevel n))
          (τ / n - |(Ψ (x, 4 * τ)).1|) := by
  subst hn
  obtain ⟨hw₀, hw₁⟩ := hw
  set y := (Ψ (x, 4 * τ)).1 + 1 with hy
  set z := τ / (l.length : ℝ) with hz
  have hz₀ : 0 ≤ z := div_nonneg hτ.1 (Nat.cast_nonneg _)
  have hz₁ : z ≤ 1 := div_le_one_of_le₀ hτ.2 (Nat.cast_nonneg _)
  have hψ : StrictMono fun r => (Ψ (r, 4 * τ)).1 + 1 := fun r s h => by
    have := hmono (4 * τ) h
    simpa using this
  have hword : bentWord l (l.length - i) l.length = l ++ foldWord [] l [] i := by
    simp [foldWord, bentWord]
  have hlen : (foldWord [] l [] i).length = i + i := by
    simp [foldWord]
    omega
  have hbent := stackMark_bent (A := A) hl (strictAntiOn_zorroLevel l.length)
    (fun m hm => zorroLevel_mem hm) (z := z) ⟨hz₀, by linarith⟩ (Nat.sub_le _ _) le_rfl h₁ h₂
    (fun m hm => by
      have := (zorroLevel_mem hm).1
      linarith)
    (fun m hm hm' => absurd hm' (not_lt.2 hm)) (y := y)
    (fun e m hm => hx (by linarith) m hm) fun _ m hm hm' => absurd hm' (not_lt.2 hm)
  rw [hword, placed_append, stackMark_append_right a _ _ fun p hp => ?_] at hbent
  · rw [map_fst_placed, length_placed, show bulkAfter A.source A.target a l l.length = b from
      IsChainFrom.bulkAfter_length hl] at hbent
    rw [← stackMark_map hψ]
    erw [map_placed (ψ := fun r => (Ψ (r, 4 * τ)).1 + 1)]
    rw [placed_congr (h' := fun k => bentSpot (zorroLevel l.length) z (l.length - i) l.length
      (l.length + k)) fun k hk => ?_]
    · erw [hbent]
      have hcongr : stackMark A.source A.target a (placed l (zorroLevel l.length))
          (zigzagHeight 0 y z) = stackMark A.source A.target a (placed l (zorroLevel l.length))
            (z - |(Ψ (x, 4 * τ)).1|) := by
        refine stackMark_placed_congr a (strictAntiOn_zorroLevel _) (strictAntiOn_zorroLevel _)
          fun m hm => ?_
        have := (zorroLevel_mem hm).1
        simp only [zigzagHeight, zigzagLevel, hy, add_sub_cancel_right]
        constructor <;> constructor <;> intro h <;> grind
      rw [hcongr]
    · rw [hlen] at hk
      simp only [hpos k hk]
      rw [hmark _ (by split_ifs <;> omega)]
      simp only [bentSpot, if_neg (show ¬l.length + k < l.length by omega)]
      split_ifs with h h' h'
      · rw [show 2 * l.length - k = l.length + (l.length - 1 - k) + 1 by omega,
          (foldPlace_legs (by omega) hτ).2, show l.length + k - l.length = k by omega,
          show l.length - 1 - k = l.length - 1 - k from rfl]
        have := (zorroLevel_mem (show l.length - 1 - k < l.length by omega)).1
        grind
      · omega
      · omega
      · rw [show 2 * i - k = l.length - (l.length - i + (k - i)) by omega,
          (foldPlace_legs (by omega) hτ).1,
          show l.length - i + (l.length + k - (l.length + (l.length - (l.length - i)))) =
            l.length - i + (k - i) by omega]
        have := (zorroLevel_mem (show l.length - i + (k - i) < l.length by omega)).1
        have := (zorroLevel_mem (show l.length - i + (k - i) < l.length by omega)).2
        grind
  · obtain ⟨m, hm, e⟩ := exists_index_of_mem_placed hp
    rw [e]
    simp only [bentSpot, if_pos hm, lt_max_iff]
    left
    linarith

namespace FoldedSequence

include hmono hmark hfold in
/-- The fold of a word shows the surfaces along the nested valleys. -/
theorem isBentMark_drawingAt_coev (f : SurfaceWord A.data a b) (hn : f.letters.length = n)
    (h0 : 0 < n) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) n) {x : ℝ}
    (hw : (Ψ (x, 4 * τ)).1 ∈ Ioo (-1 : ℝ) 1) :
    IsBentMark (StepSequence.drawingAt glyph (coev f) τ x)
      (stackMark A.source A.target a (placed f.letters (zorroLevel n))
        (τ / n - |(Ψ (x, 4 * τ)).1|)) ((Ψ (x, 4 * τ)).1 + 1) := by
  obtain ⟨j, hj, t, ht, rfl⟩ := exists_step h0 hτ
  have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hcast : ∀ i ≤ n, ((n - i : ℕ) : ℝ) = n - i := fun i hi => Nat.cast_sub hi
  have h := drawingAt_coevList hfold f.letters f.isChain (SurfaceWord.id (D := A.data) b)
    (SurfaceWord.id (D := A.data) b) (hn.symm ▸ hj) ht x
  have hwhisk : StepSequence.drawingAt glyph (coev f) ((j : ℝ) + t) x =
      StepSequence.drawingAt glyph (StepSequence.whiskerRight (StepSequence.whiskerLeft
        (SurfaceWord.id (D := A.data) b) (coev f)) (SurfaceWord.id (D := A.data) b))
          ((j : ℝ) + t) x :=
    StepSequence.drawingAt_of_heq glyph (SurfaceWord.comp_id _).symm (SurfaceWord.comp_id _).symm
      ((StepSequence.id_whiskerLeft (coev f)).symm.trans
        (StepSequence.whiskerRight_id _).symm) _ x
  refine (congrArg (IsBentMark · _ _) (hwhisk.trans h)).mpr ?_
  simp only [SurfaceWord.id, List.length_nil, Nat.zero_add, Nat.add_zero, converging_eq]
  have hcrease : t = 1 / 2 →
      (Ψ (spot (j + 1 + j) (j : ℝ), 4 * ((j : ℝ) + t))).1 = 0 ∧
        ((j : ℝ) + t) / n = zorroLevel n (n - 1 - j) := by
    intro ht₂
    have hz : ((j : ℝ) + t) / n = zorroLevel n (n - 1 - j) := by
      rw [(div_le_zorroLevel_iff (by omega) _).2.2.2.2.1, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega), ht₂]
      ring
    have e : foldPath n (j + 1) (4 * ((j : ℝ) + t)) = spot (j + 1 + j) (j : ℝ) := by
      rw [foldPath, knotPath_halfStep hj (foldSpot n (j + 1)) ht, if_pos ht₂.le,
        show max (0 : ℝ) (1 - |4 * t - 2|) = 1 by rw [ht₂]; norm_num, converge,
        foldSpot_eq_spot (N := 2 * j + 1) (i := j) rfl (by
          simp only [foldNum]; split_ifs <;> first | contradiction | omega)]
      rw [show 2 * j + 1 = j + 1 + j by omega]
      ring
    refine ⟨?_, hz⟩
    rw [← e, hmark _ (by omega), show j + 1 = n - (n - 1 - j) by omega,
      (foldPlace_legs (by omega) hτ).1, hz, sub_self, max_self, neg_zero]
  split_ifs with hc ht'
  · -- the crease
    obtain ⟨ht₂, rfl⟩ := hc
    obtain ⟨hy, hz⟩ := hcrease ht₂
    rw [hy, hz, abs_zero, sub_zero]
    erw [stackMark_placed_level a (hn.symm ▸ strictAntiOn_zorroLevel n) (l := f.letters)
      (i := n - 1 - j) (lt_of_lt_of_eq (show n - 1 - j < n by omega) hn.symm)]
    subst hn
    exact Or.inr ⟨_, rfl, rfl⟩
  · -- before the birth
    refine Or.inl (stackMark_fold hmono hmark f.isChain hn hj.le hτ (fun m hm => ?_)
      (fun m hm hm' => ?_) (fun k hk => ?_) hw fun hy m hm e => ?_)
    · have : (m : ℝ) + 1 ≤ n - j := by rw [← hcast j hj.le]; exact_mod_cast hm
      rw [(div_le_zorroLevel_iff (by omega) _).1]
      linarith
    · have : (n : ℝ) - j ≤ m := by rw [← hcast j hj.le]; exact_mod_cast hm
      rw [(div_le_zorroLevel_iff hm' _).2.1]
      linarith [ht.1]
    · rw [foldPath, knotPath_halfStep hj (foldSpot n _) ht, if_pos ht', convergeSpot]
      erw [show (foldWord [] f.letters [] j).length = j + j by simp [foldWord]; omega]
      congr 1 <;> symm <;> refine foldSpot_eq_spot (by omega) ?_ <;>
        simp only [convergeIndex, foldNum] <;> split_ifs <;>
        first | contradiction | omega
    · rw [(div_le_zorroLevel_iff (by omega) _).2.2.2.2.1] at e
      have hmj : m = n - 1 - j := by
        have h1 : (m : ℝ) + 1 ≤ n - j := by rw [← hcast j hj.le]; exact_mod_cast hm
        by_contra hne
        have h2 : (m : ℝ) + 2 ≤ n - j := by
          rw [← hcast j hj.le]; exact_mod_cast (show m + 2 ≤ n - j by omega)
        linarith
      subst hmj
      have ht₂ : t = 1 / 2 := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at e
        push_cast at e
        linarith
      subst ht₂
      refine hc ⟨rfl, (hmono (4 * ((j : ℝ) + 1 / 2))).injective ?_⟩
      simp only [hy, (hcrease rfl).1]
  · -- after the birth
    rw [not_le] at ht'
    refine Or.inl (stackMark_fold hmono hmark f.isChain hn hj hτ (fun m hm => ?_)
      (fun m hm hm' => ?_) (fun k hk => ?_) hw fun _ m hm e => ?_)
    · have : (m : ℝ) + 1 ≤ n - (j + 1 : ℕ) := by rw [← hcast _ hj]; exact_mod_cast hm
      rw [(div_le_zorroLevel_iff (by omega) _).1]
      push_cast at this
      linarith [ht.2]
    · have : (n : ℝ) - (j + 1 : ℕ) ≤ m := by rw [← hcast _ hj]; exact_mod_cast hm
      rw [(div_le_zorroLevel_iff hm' _).2.1]
      push_cast at this
      linarith
    · rw [foldPath, knotPath_halfStep hj (foldSpot n _) ht, if_neg (not_le.2 ht'), convergeSpot]
      erw [show (foldWord [] f.letters [] (j + 1)).length = (j + 1) + (j + 1) by
        simp [foldWord]; omega]
      congr 1 <;> symm <;> refine foldSpot_eq_spot (by omega) ?_ <;>
        simp only [convergeIndex, foldNum] <;> split_ifs <;>
        first | contradiction | omega
    · have : (m : ℝ) + 1 ≤ n - (j + 1 : ℕ) := by rw [← hcast _ hj]; exact_mod_cast hm
      rw [(div_le_zorroLevel_iff (by omega) _).2.2.2.2.1] at e
      push_cast at this
      linarith [ht.2]

end FoldedSequence

end DefectTQFT

end
