import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StackReading
import Canon.Lemmas.DefectTQFT.Gray.Engine.Strips

/-!
# Drawings of sequences consist of strips

Between the middles of two consecutive windows the drawing of a sequence is the stack of one word
at piecewise affine heights that are strictly decreasing in the index, and at the middle of a
window it is a stack with the point of a generator. So, when generators are drawn as lines or as
turning points of surfaces, it consists of strips in the sense of `DefectTQFT.IsStrips`.

## Main results

* `DefectTQFT.Glyph.IsLineOrTurn`, true of the glyphs of lines and of lines and bends.
* `DefectTQFT.StepSequence.exists_stacks`.
* `DefectTQFT.StepSequence.exists_isStrips`, `DefectTQFT.SurfaceWord.exists_isStrips`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

/-- Before the block has met, converging keeps the order. -/
theorem convergeSpot_lt {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hp1 : p ≠ 1) (K m N : ℕ) {i j : ℕ}
    (hij : i < j) : convergeSpot p K m N j < convergeSpot p K m N i := by
  have h₁ : spot N (j : ℝ) < spot N i := spot_lt_spot N (Nat.cast_lt.2 hij)
  have h₂ : spot (N - m + 1) (convergeIndex K m j) ≤ spot (N - m + 1) (convergeIndex K m i) :=
    spot_le_spot _ (Nat.cast_le.2 (by simp only [convergeIndex]; split_ifs <;> lia))
  have hp' : p < 1 := lt_of_le_of_ne hp.2 hp1
  simp only [convergeSpot, converge]
  nlinarith [hp.1]

/-- Converging keeps the weak order. -/
theorem convergeSpot_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (K m N : ℕ) {i j : ℕ} (hij : i ≤ j) :
    convergeSpot p K m N j ≤ convergeSpot p K m N i := by
  have h₁ : spot N (j : ℝ) ≤ spot N i := spot_le_spot N (Nat.cast_le.2 hij)
  have h₂ : spot (N - m + 1) (convergeIndex K m j) ≤ spot (N - m + 1) (convergeIndex K m i) :=
    spot_le_spot _ (Nat.cast_le.2 (by simp only [convergeIndex]; split_ifs <;> lia))
  simp only [convergeSpot, converge]
  nlinarith [hp.1, hp.2]

/-- The block has met only half way through the step. -/
theorem meetShare_ne_one {t : ℝ} (ht : t ≠ 1 / 2) : meetShare t ≠ 1 := by
  have : (0 : ℝ) < |4 * t - 2| := abs_pos.2 fun h => ht (by linarith)
  exact (max_lt zero_lt_one (by linarith)).ne

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G)

/-- Every generator is drawn as a line, or as a crease when one of its sides is empty and the
other is not. -/
def Glyph.IsLineOrTurn (glyph : Glyph A G) : Prop :=
  ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (gen : G src tgt),
    (glyph gen).stratum.1 = 1 ∨ ∃ x, glyph gen = .crease x ∧
      (src.letters = [] ∧ tgt.letters ≠ [] ∨ tgt.letters = [] ∧ src.letters ≠ [])

/-- Lines and bends are drawn as lines and as creases with one side empty. -/
theorem FoldedLabel.isLineOrTurn_glyph : (FoldedLabel.glyph (A := A)).IsLineOrTurn := by
  intro c d src tgt gen
  rcases gen with (v | v) | x
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr ⟨x.letter.1, rfl, x.ends_eq.imp (fun h => ⟨h.1, by simp [h.2]⟩)
      fun h => ⟨h.1, by simp [h.2]⟩⟩

/-- A converging position as a function of time is piecewise affine. -/
theorem isPiecewiseAffine_convergeSpot (K m N i : ℕ) (d : ℝ) :
    IsPiecewiseAffine fun τ : ℝ => convergeSpot (meetShare (τ - d)) K m N i := by
  simp only [convergeSpot, converge]
  exact (IsPiecewiseAffine.const _).add ((isPiecewiseAffine_meetShare.comp
    (IsPiecewiseAffine.id.sub (IsPiecewiseAffine.const _))).mul_const _)

namespace StepSequence

/-- Near each whole time a drawing is the stack of one chain, at piecewise affine heights that
decrease strictly in the index away from the middles of the windows; at these middles it is a
stack with the point of a generator. -/
theorem exists_stacks {f : SurfaceWord A.data a b} : ∀ {g : SurfaceWord A.data a b}
    (X : StepSequence G f g), ∃ (l : ℕ → List (D.Label 2 × ℤˣ)) (h : ℕ → ℕ → ℝ → ℝ),
    l X.gens.length = g.letters ∧
    (∀ τ, (X.gens.length : ℝ) - 1 / 4 ≤ τ → ∀ j,
      h X.gens.length j τ = spot g.letters.length j) ∧
    (∀ i ≤ X.gens.length, IsChainFrom A.data a (l i) b) ∧
    (∀ i ≤ X.gens.length, ∀ j, IsPiecewiseAffine (h i j)) ∧
    (∀ i ≤ X.gens.length, ∀ τ, ∀ j < (l i).length, h i j τ ∈ Ioo (0 : ℝ) 1) ∧
    (∀ i ≤ X.gens.length, ∀ τ, ∀ j k, j ≤ k → h i k τ ≤ h i j τ) ∧
    (∀ i ≤ X.gens.length, ∀ τ ∈ Ioo ((i : ℝ) - 1 / 2) (i + 1 / 2),
      (∀ j k, j < k → h i k τ < h i j τ) ∧ ∀ x, X.drawingAt glyph τ x =
        stackMark A.source A.target a (placed (l i) fun j => h i j τ) x) ∧
    ∀ i, 1 ≤ i → i ≤ X.gens.length → ∃ (x₀ : ℝ) (c d : A.data.D3)
      (src tgt : SurfaceWord A.data c d) (gen : G src tgt) (w : List ((D.Label 2 × ℤˣ) × ℝ)),
      x₀ ∈ Ioo (0 : ℝ) 1 ∧ (∀ p ∈ w, p.2 ∈ Ioo (0 : ℝ) 1) ∧
      (l (i - 1)).length + tgt.letters.length = (l i).length + src.letters.length ∧ ∀ x,
        X.drawingAt glyph ((i : ℝ) - 1 / 2) x =
          if x = x₀ then glyph gen else stackMark A.source A.target a w x
  | _, .nil => by
    refine ⟨fun _ => f.letters, fun _ j _ => spot f.letters.length j, rfl, fun _ _ _ => rfl,
      fun _ _ => f.isChain, fun _ _ _ => IsPiecewiseAffine.const _,
      fun _ _ _ j hj => spot_natCast_mem hj,
      fun _ _ _ j k hjk => spot_le_spot _ (Nat.cast_le.2 hjk),
      fun _ _ τ _ => ⟨fun j k hjk => spot_lt_spot _ (Nat.cast_lt.2 hjk), fun _ => rfl⟩,
      fun i hi hi' => absurd hi' (by simp [gens]; lia)⟩
  | _, @StepSequence.cons _ _ _ _ _ g g' p s => by
    obtain ⟨l, h, hl, hlast, hchain, hpa, hmem, hle, hstr, hlev⟩ := exists_stacks p
    obtain ⟨hg, hg'⟩ := s.length_letters
    set n := p.gens.length with hn
    have hlen : (StepSequence.cons p s).gens.length = n + 1 := by simp [gens, hn]
    set K := s.left.letters.length
    set l' : ℕ → List (D.Label 2 × ℤˣ) := fun i => if i ≤ n then l i else g'.letters with hl'
    set h' : ℕ → ℕ → ℝ → ℝ := fun i j τ =>
      if i < n then h i j τ
      else if i = n then
        if τ ≤ n then h n j τ
        else convergeSpot (meetShare (τ - n)) K s.src.letters.length g.letters.length j
      else convergeSpot (meetShare (τ - n)) K s.tgt.letters.length g'.letters.length j with hh'
    have conv0 : ∀ (t : ℝ) (m N j : ℕ), meetShare t = 0 → convergeSpot (meetShare t) K m N j =
        spot N j := fun t m N j ht => by simp [ht, convergeSpot, converge]
    have top : ∀ {i}, i ≤ (StepSequence.cons p s).gens.length → i ≤ n ∨ i = n + 1 :=
      fun {i} hi => by
        rw [hlen] at hi
        lia
    refine ⟨l', h', ?_, fun τ hτ j => ?_, fun i hi => ?_, fun i hi j => ?_, fun i hi τ j hj => ?_,
      fun i hi τ j k hjk => ?_, fun i hi τ hτ => ?_, fun i hi hi' => ?_⟩
    · simp only [hl', hlen, show ¬n + 1 ≤ n by lia]
      rfl
    · rw [hlen] at hτ ⊢
      push_cast at hτ
      simp only [hh', show ¬n + 1 < n by lia, show n + 1 ≠ n by lia, if_false]
      exact conv0 _ _ _ _ (meetShare_eq_zero (.inr (by linarith)))
    · rcases top hi with hi | rfl
      · simpa [hl', hi] using hchain i hi
      · simpa [hl'] using g'.isChain
    · rcases top hi with hi | rfl
      · rcases hi.lt_or_eq with hi' | rfl
        · simpa [hh', hi'] using hpa i hi j
        · simp only [hh', lt_irrefl, if_false, if_true]
          refine IsPiecewiseAffine.if_le (hpa _ hi j) (isPiecewiseAffine_convergeSpot _ _ _ _ _)
            continuous_id continuous_const fun τ hτ => ?_
          subst hτ
          rw [hlast _ (by linarith) j, conv0 _ _ _ _ (meetShare_eq_zero (.inl (by simp)))]
      · simp only [hh', show ¬n + 1 < n by lia, show n + 1 ≠ n by lia, if_false]
        exact isPiecewiseAffine_convergeSpot _ _ _ _ _
    · rcases top hi with hi | rfl
      · rw [show l' i = l i by simp [hl', hi]] at hj
        rcases hi.lt_or_eq with hi' | rfl
        · simpa [hh', hi'] using hmem i hi τ j hj
        · simp only [hh', lt_irrefl, if_false, if_true]
          split_ifs with hτ
          · exact hmem _ hi τ j hj
          · rw [hl] at hj
            exact convergeSpot_mem (meetShare_mem _) (by erw [hg]; lia) hj
      · simp only [hl', show ¬n + 1 ≤ n by lia] at hj
        simp only [hh', show ¬n + 1 < n by lia, show n + 1 ≠ n by lia, if_false]
        exact convergeSpot_mem (meetShare_mem _) (by erw [hg']; lia) hj
    · rcases top hi with hi | rfl
      · rcases hi.lt_or_eq with hi' | rfl
        · simpa [hh', hi'] using hle i hi τ j k hjk
        · simp only [hh', lt_irrefl, if_false, if_true]
          split_ifs
          exacts [hle _ hi τ j k hjk, convergeSpot_le (meetShare_mem _) _ _ _ hjk]
      · simp only [hh', show ¬n + 1 < n by lia, show n + 1 ≠ n by lia, if_false]
        exact convergeSpot_le (meetShare_mem _) _ _ _ hjk
    · have hms : max 0 (1 - |4 * (τ - n) - 2|) = meetShare (τ - n) := rfl
      rcases top hi with hi | rfl
      · rcases hi.lt_or_eq with hi' | rfl
        · have : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi'
          simp only [hh', hl', hi', hi, if_true, drawingAt, ← hn,
            show τ ≤ (n : ℝ) by linarith [hτ.2]]
          exact hstr i hi τ hτ
        · simp only [hh', hl', lt_irrefl, le_refl, if_false, if_true, drawingAt, ← hn]
          by_cases hτn : τ ≤ (n : ℝ)
          · simp only [hτn, if_true]
            exact hstr _ le_rfl τ hτ
          · simp only [hτn, if_false]
            have ht : τ - n < 1 / 2 := by linarith [hτ.2]
            refine ⟨fun j k hjk => convergeSpot_lt (meetShare_mem _) (meetShare_ne_one ht.ne) _ _ _
              hjk, fun x => ?_⟩
            simp only [Step.drawing, show ¬(τ - (n : ℝ) = 1 / 2) from ht.ne, false_and, if_false,
              ht.le, if_true, hms]
            erw [converging_eq, hl]
            rfl
      · simp only [hh', hl', show ¬n + 1 < n by lia, show n + 1 ≠ n by lia,
          show ¬n + 1 ≤ n by lia, if_false, drawingAt, ← hn]
        push_cast at hτ
        have ht : 1 / 2 < τ - n := by linarith [hτ.1]
        simp only [show ¬τ ≤ (n : ℝ) by linarith, if_false]
        refine ⟨fun j k hjk => convergeSpot_lt (meetShare_mem _) (meetShare_ne_one ht.ne') _ _ _
          hjk, fun x => ?_⟩
        simp only [Step.drawing, show ¬(τ - (n : ℝ) = 1 / 2) from ht.ne', false_and, if_false,
          not_le.2 ht, hms]
        erw [converging_eq]
        rfl
    · rcases top hi' with hi₂ | rfl
      · have : (i : ℝ) ≤ n := by exact_mod_cast hi₂
        simp only [drawingAt, ← hn, show (i : ℝ) - 1 / 2 ≤ n by linarith, if_true, hl',
          show i - 1 ≤ n by lia, hi₂]
        exact hlev i hi hi₂
      · refine ⟨slot (K + 1 + s.right.letters.length) K, s.start, s.finish, s.src, s.tgt, s.gen,
          converging (meetShare (1 / 2)) K s.src.letters.length g.letters,
          spot_natCast_mem (by lia), fun q hq => ?_, ?_, fun x => ?_⟩
        · erw [converging_eq] at hq
          obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hq
          exact e ▸ convergeSpot_mem (meetShare_mem _) (by erw [hg]; lia) hj
        · simp only [hl', Nat.add_sub_cancel, le_refl, show ¬n + 1 ≤ n by lia]
          erw [hl, hg, hg']
          lia
        · push_cast
          simp only [drawingAt, ← hn, show ¬(n : ℝ) + 1 - 1 / 2 ≤ n by linarith, if_false,
            show (n : ℝ) + 1 - 1 / 2 - n = 1 / 2 by ring, Step.drawing, true_and, le_refl, if_true]
          rfl

end StepSequence

/-- The stratum of a stack is a surface exactly at its heights, and never a line. -/
theorem stratum_placed {L : Fin 4 → Type u} {s t : L 2 → L 3} (a : L 3) {l : List (L 2 × ℤˣ)}
    {h : ℕ → ℝ} (hh : StrictAntiOn h (Iio l.length)) (x : ℝ) :
    ((stackMark s t a (placed l h) x).stratum.1 ≠ 3 ↔ ∃ j < l.length, x = h j) ∧
      (stackMark s t a (placed l h) x).stratum.1 ≠ 1 := by
  by_cases hx : ∃ j < l.length, h j = x
  · obtain ⟨j, hj, rfl⟩ := hx
    rw [stackMark_placed_level a hh hj]
    exact ⟨⟨fun _ => ⟨j, hj, rfl⟩, fun _ => (by decide : (2 : Fin 4) ≠ 3)⟩,
      (by decide : (2 : Fin 4) ≠ 1)⟩
  · push Not at hx
    obtain ⟨k, hk, habove, hbelow⟩ := exists_between hh hx
    rw [stackMark_placed_between a hk habove hbelow]
    exact ⟨⟨fun h => absurd rfl h, fun ⟨j, hj, e⟩ => absurd e.symm (hx j hj)⟩,
      (by decide : (3 : Fin 4) ≠ 1)⟩

/-- Two stacks of one word agree at points in the same position. -/
theorem stackMark_placed_congr {L : Fin 4 → Type u} {s t : L 2 → L 3} (a : L 3)
    {l : List (L 2 × ℤˣ)} {h h' : ℕ → ℝ} (hh : StrictAntiOn h (Iio l.length))
    (hh' : StrictAntiOn h' (Iio l.length)) {x x' : ℝ}
    (hx : ∀ j < l.length, (x ≤ h j ↔ x' ≤ h' j) ∧ (h j ≤ x ↔ h' j ≤ x')) :
    stackMark s t a (placed l h) x = stackMark s t a (placed l h') x' := by
  by_cases hl : ∃ j < l.length, h j = x
  · obtain ⟨j, hj, rfl⟩ := hl
    have e : h' j = x' := le_antisymm ((hx j hj).2.1 le_rfl) ((hx j hj).1.1 le_rfl)
    rw [← e, stackMark_placed_level a hh hj, stackMark_placed_level a hh' hj]
  · push Not at hl
    obtain ⟨k, hk, habove, hbelow⟩ := exists_between hh hl
    rw [stackMark_placed_between a hk habove hbelow,
      stackMark_placed_between a hk
        (fun i hi => lt_of_not_ge fun hle =>
          (habove i hi).not_ge ((hx i (hi.trans_le hk)).2.2 hle))
        fun i hi hi' => lt_of_not_ge fun hle => (hbelow i hi hi').not_ge ((hx i hi').1.2 hle)]

variable {f g : SurfaceWord A.data a b}

/-- The drawing of a sequence of generators drawn as lines or turns consists of strips, and
there is no crease inside a strip. -/
theorem StepSequence.exists_isStrips (hglyph : glyph.IsLineOrTurn) (X : StepSequence G f g) :
    ∃ m s N p, IsStrips (fun x y => (X.drawing glyph x y).stratum) m s N p ∧
      ∀ l < m, ∀ t ∈ Ioo (s l) (s (l + 1)), ∀ x c, X.drawing glyph x t ≠ .crease c := by
  obtain ⟨l, h, -, -, -, hpa, hmem, hle, hstr, hlev⟩ := X.exists_stacks glyph
  set n := X.gens.length
  set s : ℕ → ℝ := fun i =>
    if i = 0 then 0 else if i = n + 1 then 1 else ((i : ℝ) - 1 / 2) / n with hs
  set τ : ℝ → ℝ := fun y => (1 - y) * n with hτdef
  set N : ℕ → ℕ := fun i => (l (n - i)).length + 1 with hN
  set p : ℕ → ℕ → ℝ → ℝ := fun i k y =>
    if k = 0 then 0 else if N i ≤ k then 1 else h (n - i) (N i - 1 - k) (τ y) with hp
  have hd : ∀ x y, X.drawing glyph x y = X.drawingAt glyph (τ y) x := fun _ _ => rfl
  have hn0 : ∀ i, 1 ≤ i → i ≤ n → (0 : ℝ) < n :=
    fun i h1 h2 => by exact_mod_cast lt_of_lt_of_le h1 h2
  have hsi : ∀ i, 1 ≤ i → i ≤ n → s i = ((i : ℝ) - 1 / 2) / n := fun i h1 h2 => by
    simp [hs, show i ≠ 0 by lia, show i ≠ n + 1 by lia]
  have hlast : s (n + 1) = 1 := by simp [hs]
  have hzero : s 0 = 0 := by simp [hs]
  -- the times of a strip
  have htime : ∀ i < n + 1, ∀ y ∈ Ioo (s i) (s (i + 1)),
      τ y ∈ Ioo (((n - i : ℕ) : ℝ) - 1 / 2) ((n - i : ℕ) + 1 / 2) := by
    intro i hi y hy
    have hi' : i ≤ n := Nat.le_of_lt_succ hi
    rw [Nat.cast_sub hi']
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · obtain rfl : i = 0 := by lia
      simp [hτdef, h0]
    have hn : (0 : ℝ) < n := Nat.cast_pos.2 hpos
    have hlo : ((i : ℝ) - 1 / 2) / n < y := by
      rcases Nat.eq_zero_or_pos i with rfl | h1
      · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn.le) (hzero ▸ hy.1)
      · exact hsi i h1 hi' ▸ hy.1
    have hhi : y < ((i : ℝ) + 1 / 2) / n := by
      rcases hi'.eq_or_lt with rfl | h1
      · exact (hlast ▸ hy.2).trans (by rw [lt_div_iff₀ hn]; linarith)
      · have := hsi (i + 1) (by lia) (by lia)
        rw [this] at hy
        push_cast at hy
        exact lt_of_lt_of_eq hy.2 (by ring)
    rw [div_lt_iff₀ hn] at hlo
    rw [lt_div_iff₀ hn] at hhi
    constructor <;> simp only [hτdef] <;> linarith
  have hanti : ∀ i < n + 1, ∀ y ∈ Ioo (s i) (s (i + 1)),
      StrictAntiOn (fun j => h (n - i) j (τ y)) (Iio (l (n - i)).length) := fun i hi y hy =>
    fun j _ k _ hjk => (hstr _ (Nat.sub_le n i) _ (htime i hi y hy)).1 j k hjk
  have hdraw : ∀ i < n + 1, ∀ y ∈ Ioo (s i) (s (i + 1)), ∀ x, X.drawing glyph x y =
      stackMark A.source A.target a (placed (l (n - i)) fun j => h (n - i) j (τ y)) x :=
    fun i hi y hy x => (hd x y).trans ((hstr _ (Nat.sub_le n i) _ (htime i hi y hy)).2 x)
  -- what lies on a level
  have hlevel : ∀ i ≤ n + 1, ∃ (g₀ : Option (ℝ × Mark D.Label))
      (w : List ((D.Label 2 × ℤˣ) × ℝ)),
      (∀ q ∈ g₀, q.1 ∈ Ioo (0 : ℝ) 1 ∧ q.2.stratum.1 ≠ 3) ∧
      (0 < i → i < n + 1 → ∃ q ∈ g₀, q.2.stratum.1 = 1 ∨ N (i - 1) ≠ N i) ∧
        (∀ q ∈ w, q.2 ∈ Ioo (0 : ℝ) 1) ∧
      ∀ x, X.drawing glyph x (s i) = match g₀ with
        | some q => if x = q.1 then q.2 else stackMark A.source A.target a w x
        | none => stackMark A.source A.target a w x := by
    intro i hi
    have hends : ∀ i₀ ≤ n, ∀ y, (τ y : ℝ) = i₀ → ∀ x, X.drawing glyph x y =
        stackMark A.source A.target a (placed (l i₀) fun j => h i₀ j (τ y)) x :=
      fun i₀ hi₀ y e x =>
        (hd x y).trans ((hstr i₀ hi₀ (τ y) ⟨by linarith, by linarith⟩).2 x)
    have hplaced : ∀ i₀ ≤ n, ∀ y, ∀ q ∈ placed (l i₀) (fun j => h i₀ j (τ y)),
        q.2 ∈ Ioo (0 : ℝ) 1 := fun i₀ hi₀ y q hq => by
      obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hq
      exact e ▸ hmem i₀ hi₀ _ j hj
    rcases Nat.eq_zero_or_pos i with rfl | h1
    · exact ⟨none, _, by simp, fun h => absurd h (lt_irrefl 0), hplaced n le_rfl 0, fun x => by
        rw [hzero]; exact hends n le_rfl 0 (by simp [hτdef]) x⟩
    rcases hi.eq_or_lt with rfl | h2
    · exact ⟨none, _, by simp, fun _ h => absurd h (lt_irrefl _), hplaced 0 (Nat.zero_le _) 1,
        fun x => by rw [hlast]; exact hends 0 (Nat.zero_le _) 1 (by simp [hτdef]) x⟩
    have h2' : i ≤ n := Nat.le_of_lt_succ h2
    obtain ⟨x₀, c, d, src, tgt, gen, w, hx₀, hw, hlen, e⟩ := hlev (n - i + 1) (by lia) (by lia)
    refine ⟨some (x₀, glyph gen), w, fun q hq => ?_, fun _ _ => ⟨_, rfl, ?_⟩, hw, fun x => ?_⟩
    · obtain rfl := Option.some_inj.1 hq
      refine ⟨hx₀, ?_⟩
      rcases hglyph gen with h | ⟨x, h, -⟩
      · simp only [h]; decide
      · simp only [h, Mark.stratum]; decide
    · refine (hglyph gen).imp id fun ⟨_, _, h⟩ => ?_
      simp only [hN, show n - (i - 1) = n - i + 1 by lia]
      rw [Nat.add_sub_cancel] at hlen
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
        (have := congrArg List.length h₁
         have := List.length_pos_of_ne_nil h₂
         simp only [List.length_nil] at *
         lia)
    · rw [hd]
      refine (congrArg (X.drawingAt glyph · x) ?_).trans (e x)
      have := hn0 i h1 h2'
      push_cast [Nat.cast_sub h2', hτdef, hsi i h1 h2']
      field_simp
      ring
  refine ⟨n + 1, s, N, p, ⟨hzero, hlast, fun i hi => ?_, fun i hi k hk => ?_,
    fun i hi y => by simp [hp], fun i hi y => by simp [hp, hN],
    fun i hi y hy k hk => ?_, fun i hi y hy k hk => ?_, fun i hi y hy x => ?_,
    fun i hi y hy x => ?_, fun i hi y hy y' hy' x x' hxx => ?_, fun i hi => ?_,
    fun i hi x hx => ?_, fun i hi x x' hxx => ?_, fun i h1 hi => ?_⟩,
    fun i hi y hy x c => (hdraw i hi y hy x).symm ▸ stackMark_ne_crease a _ _ c⟩
  · rcases Nat.eq_zero_or_pos i with rfl | h1
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · simp [hs, h0]
      · rw [hzero, hsi 1 le_rfl hpos]
        have : (0 : ℝ) < n := Nat.cast_pos.2 hpos
        positivity
    · rw [hsi i h1 (Nat.le_of_lt_succ hi)]
      have hn := hn0 i h1 (Nat.le_of_lt_succ hi)
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | h2
      · rw [hlast, div_lt_one hn]
        linarith
      · rw [hsi (i + 1) (by lia) (by lia)]
        push_cast
        exact div_lt_div_of_pos_right (by linarith) hn
  · simp only [hp]
    split_ifs
    exacts [IsPiecewiseAffine.const _, IsPiecewiseAffine.const _, (hpa _ (Nat.sub_le n i) _).comp
      (((IsPiecewiseAffine.const 1).sub IsPiecewiseAffine.id).mul_const _)]
  · have hk' : k ≤ (l (n - i)).length := by simp only [hN] at hk; lia
    simp only [hp, hN, Nat.add_sub_cancel]
    split_ifs <;> try lia
    · exact zero_le_one
    · exact (hmem _ (Nat.sub_le n i) _ _ (by lia)).1.le
    · exact (hmem _ (Nat.sub_le n i) _ _ (by lia)).2.le
    · exact hle _ (Nat.sub_le n i) _ _ _ (by lia)
  · have hk' : k ≤ (l (n - i)).length := by simp only [hN] at hk; lia
    simp only [hp, hN, Nat.add_sub_cancel]
    split_ifs <;> try lia
    · exact zero_lt_one
    · exact (hmem _ (Nat.sub_le n i) _ _ (by lia)).1
    · exact (hmem _ (Nat.sub_le n i) _ _ (by lia)).2
    · exact (hstr _ (Nat.sub_le n i) _ (htime i hi y hy)).1 _ _ (by lia)
  · simp only [hdraw i hi y hy x, (stratum_placed a (hanti i hi y hy) x).1, hp, hN,
      Nat.add_sub_cancel]
    constructor
    · rintro ⟨j, hj, e⟩
      refine ⟨(l (n - i)).length - j, by lia, by lia, ?_⟩
      rw [if_neg (by lia), if_neg (by lia),
        show (l (n - i)).length - ((l (n - i)).length - j) = j by lia, e]
    · rintro ⟨k, h1, h2, e⟩
      rw [if_neg (by lia), if_neg (by lia)] at e
      exact ⟨_, by lia, e⟩
  · simp only [hdraw i hi y hy x]
    exact (stratum_placed a (hanti i hi y hy) x).2
  · simp only [hdraw i hi y hy x, hdraw i hi y' hy' x']
    refine congrArg Mark.stratum (stackMark_placed_congr a (hanti i hi y hy) (hanti i hi y' hy')
      fun j hj => ?_)
    have hk := hxx ⟨(l (n - i)).length - j, by simp only [hN]; lia⟩
    simp only [hp, hN, Nat.add_sub_cancel, show (l (n - i)).length - j ≠ 0 by lia,
      show ¬(l (n - i)).length + 1 ≤ (l (n - i)).length - j by lia, if_false,
      show (l (n - i)).length - ((l (n - i)).length - j) = j by lia] at hk
    exact hk
  · obtain ⟨g₀, w, -, -, -, e⟩ := hlevel i hi
    refine ((g₀.toList.map Prod.fst ++ w.map Prod.snd).toFinset.finite_toSet).subset fun x hx => ?_
    simp only [mem_ofPred_eq, e] at hx
    by_contra hne
    simp only [List.coe_toFinset, mem_ofPred_eq, List.mem_append, List.mem_map, not_or, not_exists,
      not_and] at hne
    refine hx ?_
    have hb : (stackMark A.source A.target a w x).stratum.1 = 3 := by
      have : w.find? (fun q => decide (q.2 = x)) = none :=
        List.find?_eq_none.2 fun q hq => by simpa using hne.2 q hq
      simp [stackMark, this, Mark.stratum]
    rcases g₀ with _ | q
    · exact hb
    · simp only
      rw [if_neg fun h => hne.1 q (by simp) h.symm]
      exact hb
  · obtain ⟨g₀, w, hg₀, -, hw, e⟩ := hlevel i hi
    by_contra hout
    refine hx ?_
    simp only [e]
    have hb : (stackMark A.source A.target a w x).stratum.1 = 3 := by
      have : w.find? (fun q => decide (q.2 = x)) = none :=
        List.find?_eq_none.2 fun q hq => by
          simp only [decide_eq_true_eq]
          exact fun h => hout (by rw [← h]; exact hw q hq)
      simp [stackMark, this, Mark.stratum]
    rcases g₀ with _ | q
    · exact hb
    · simp only
      rw [if_neg fun h => hout (by rw [h]; exact (hg₀ q rfl).1)]
      exact hb
  · obtain ⟨g₀, w, hg₀, -, hw, e⟩ := hlevel i hi
    have hspec : ∀ r, (r ∈ w.map Prod.snd ∨ ∃ q ∈ g₀, r = q.1) →
        (X.drawing glyph r (s i)).stratum.1 ≠ 3 := by
      intro r hr
      rw [e]
      have hsurf : r ∈ w.map Prod.snd → (stackMark A.source A.target a w r).stratum.1 ≠ 3 := by
        intro hr'
        obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr'
        obtain ⟨q', hq'⟩ : ∃ q', w.find? (fun p => decide (p.2 = q.2)) = some q' :=
          Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨q, hq, by simp⟩)
        simp [stackMark, hq', Mark.stratum]
      rcases g₀ with _ | q
      · exact hsurf (hr.resolve_right fun ⟨_, h', _⟩ => Option.not_mem_none _ h')
      · simp only
        split_ifs with hq
        · exact (hg₀ q rfl).2
        · refine hsurf (hr.resolve_right fun ⟨q', h', e'⟩ => hq ?_)
          rw [e', Option.some.inj h']
    have cmp : ∀ r, (r ∈ w.map Prod.snd ∨ ∃ q ∈ g₀, r = q.1) →
        (x ≤ r ↔ x' ≤ r) ∧ (r ≤ x ↔ r ≤ x') :=
      fun r hr => hxx ⟨r, .inr (.inr (hspec r hr))⟩
    have hst : stackMark A.source A.target a w x = stackMark A.source A.target a w x' :=
      stackMark_congr_compare a w fun q hq => by
        have hc := cmp q.2 (.inl (List.mem_map.2 ⟨q, hq, rfl⟩))
        exact ⟨by rw [← not_le, ← not_le, hc.2], by rw [← not_le, ← not_le, hc.1]⟩
    simp only [e]
    rcases g₀ with _ | q
    · simp only [hst]
    · have hc := cmp q.1 (.inr ⟨q, rfl, rfl⟩)
      have hiff : x = q.1 ↔ x' = q.1 := by rw [le_antisymm_iff, le_antisymm_iff, hc.1, hc.2]
      simp only [hiff, hst]
  · obtain ⟨g₀, w, -, hjump, -, e⟩ := hlevel i hi.le
    obtain ⟨q, hq, hq'⟩ := hjump h1 hi
    obtain rfl : g₀ = some q := hq
    exact hq'.imp (fun h => ⟨q.1, by simp [e, h]⟩) id

/-- The straight drawing of a word is one strip. -/
theorem SurfaceWord.exists_isStrips (f : SurfaceWord A.data a b) :
    ∃ m s N p, IsStrips (fun x _ => (f.drawing x).stratum) m s N p := by
  obtain ⟨m, s, N, p, h, -⟩ := StepSequence.exists_isStrips (G := fun _ _ => PEmpty)
    (fun _ _ _ _ e => e.elim) (fun e => e.elim) (.nil (f := f))
  exact ⟨m, s, N, p, h⟩

end DefectTQFT

end
