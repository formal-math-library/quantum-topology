import Canon.Lemmas.DefectTQFT.Gray.Drawing.Blocks
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Dagger
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips

/-!
# The pictures of lines and bends are tame

When the generators are drawn as lines or as turning points of surfaces, diagrams, cells, blocks
and lanes of cells are regular pictures, so the pictures of the identities, vertical composition
and the crossing are tame.

## Main results

* `DefectTQFT.StepSequence.isRegularPicture`, `DefectTQFT.isRegularPicture_sphereCell`.
* `DefectTQFT.isRegularPicture_blockMark`, `DefectTQFT.isRegularPicture_laneMark`.
* `DefectTQFT.isTame_productMark`, `DefectTQFT.isTame_vcompMark`,
  `DefectTQFT.isTame_crossingMark`.
-/

noncomputable section

open Set Function Filter Topology

namespace DefectTQFT

universe u

/-- Converging surfaces only meet at the point where the block has met. -/
theorem convergeSpot_injective_of_ne {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (K m N : ℕ) {i j : ℕ}
    {x : ℝ} (hi : convergeSpot p K m N i = x) (hj : convergeSpot p K m N j = x)
    (hx : p = 1 → x ≠ spot (N - m + 1) (K : ℝ)) : i = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this hj hi (le_of_not_ge hij)).symm
  rcases hij.eq_or_lt with h | hij
  · exact h
  by_cases hp1 : p = 1
  · simp only [convergeSpot, converge, hp1, one_mul, add_sub_cancel] at hi hj
    rcases lt_or_eq_of_le (show convergeIndex K m i ≤ convergeIndex K m j by
        simp only [convergeIndex]; split_ifs <;> lia) with h | h
    · exact absurd (hj.trans hi.symm) (spot_lt_spot _ (Nat.cast_lt.2 h)).ne
    · have : convergeIndex K m i = K := by
        simp only [convergeIndex] at h ⊢
        split_ifs at h ⊢ <;> lia
      exact absurd (by rw [← hi, this]) (hx hp1)
  · exact absurd (hj.trans hi.symm) (convergeSpot_lt hp hp1 K m N hij).ne

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G)

/-- A word times a square is regular. -/
theorem SurfaceWord.isRegularPicture (f : SurfaceWord A.data a b) :
    IsRegularPicture (fun q => f.drawing (q 0)) univ :=
  isRegularPicture_stack (h := fun j _ => spot f.letters.length j) a f.letters
    (fun _ => continuous_const) fun q _ i j _ _ hi hj => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd (hj.trans hi.symm) (spot_lt_spot _ (Nat.cast_lt.2 h)).ne
      · exact h
      · exact absurd (hi.trans hj.symm) (spot_lt_spot _ (Nat.cast_lt.2 h)).ne

variable (hglyph : glyph.IsLineOrTurn)

include hglyph in
/-- A step times an interval is regular. -/
theorem Step.isRegularPicture {f g : SurfaceWord A.data a b} (s : Step G f g) :
    IsRegularPicture (fun q => s.drawing glyph (q 1) (q 0)) univ := by
  obtain ⟨hf, hg⟩ := s.length_letters
  set K := s.left.letters.length
  set x₀ := spot (K + 1 + s.right.letters.length) (K : ℝ)
  have hc : ∀ m N j, Continuous fun t : ℝ => convergeSpot (meetShare t) K m N j := fun m N j => by
    simpa using ((isPiecewiseAffine_convergeSpot K m N j 0).continuous)
  have side : ∀ (w : SurfaceWord A.data a b) (m : ℕ),
      w.letters.length - m + 1 = K + 1 + s.right.letters.length →
      IsRegularPicture (fun q => stackMark A.source A.target a
          (converging (meetShare (q 1)) K m w.letters) (q 0))
        {q | ¬(q 1 = 1 / 2 ∧ q 0 = x₀)} := fun w m hw => by
    have h := isRegularPicture_stack (s := A.source) (t := A.target) a w.letters
      (h := fun j t => convergeSpot (meetShare t) K m w.letters.length j) (hc m _)
      (S := {q | ¬(q 1 = 1 / 2 ∧ q 0 = x₀)}) fun q hq i j _ _ hi hj =>
        convergeSpot_injective_of_ne (meetShare_mem _) K m _ hi hj fun h1 e =>
          hq ⟨by_contra fun ht => meetShare_ne_one ht h1, e.trans (by rw [hw])⟩
    exact h.congr fun q _ => by simp only; erw [converging_eq]; rfl
  set seg : (Fin 3 → ℝ) → Prop := fun q => q 1 = 1 / 2 ∧ q 0 = x₀ with hseg
  set νA : (Fin 3 → ℝ) → Mark D.Label := fun q => stackMark A.source A.target a
    (converging (meetShare (q 1)) K s.src.letters.length f.letters) (q 0) with hνA
  set νB : (Fin 3 → ℝ) → Mark D.Label := fun q => stackMark A.source A.target a
    (converging (meetShare (q 1)) K s.tgt.letters.length g.letters) (q 0) with hνB
  -- an empty block leaves the point free
  have free : ∀ (w : SurfaceWord A.data a b) (m : ℕ), m = 0 →
      w.letters.length - m + 1 = K + 1 + s.right.letters.length →
      ∀ q : Fin 3 → ℝ, seg q → ∀ᶠ r in 𝓝 q, (stackMark A.source A.target a
        (converging (meetShare (r 1)) K m w.letters) (r 0)).stratum.1 ≠ 2 := by
    rintro w m rfl hw q ⟨hq₁, hq₀⟩
    have hne : ∀ j < w.letters.length,
        convergeSpot (meetShare (q 1)) K 0 w.letters.length j ≠ q 0 := fun j _ => by
      have h1 : meetShare (1 / 2) = 1 := by norm_num [meetShare]
      have hk : convergeIndex K 0 j ≠ K := by simp only [convergeIndex]; split_ifs <;> lia
      rw [hq₁, hq₀, h1]
      simp only [convergeSpot, converge, one_mul, add_sub_cancel]
      rw [hw]
      rcases lt_or_gt_of_ne hk with h | h
      exacts [(spot_lt_spot _ (Nat.cast_lt.2 h)).ne', (spot_lt_spot _ (Nat.cast_lt.2 h)).ne]
    have hev : ∀ᶠ r in 𝓝 q, ∀ j < w.letters.length,
        convergeSpot (meetShare (r 1)) K 0 w.letters.length j ≠ r 0 :=
      (eventually_all_finite (finite_Iio _)).2 fun j hj =>
        (isOpen_ne_fun ((hc 0 _ j).comp (continuous_apply 1)) (continuous_apply 0)).eventually_mem
          (show ((fun t => convergeSpot (meetShare t) K 0 w.letters.length j) ∘
            fun r : Fin 3 → ℝ => r 1) q ≠ q 0 from hne j hj)
    filter_upwards [hev] with r hr h
    erw [converging_eq] at h
    rcases stackMark_cases (s := A.source) (t := A.target) a
      (placed w.letters fun j => convergeSpot (meetShare (r 1)) K 0 w.letters.length j) (r 0) with
      ⟨p, hp, hpx, -⟩ | ⟨u, e⟩
    · obtain ⟨j, hj, e⟩ := exists_index_of_mem_placed hp
      exact hr j hj (e.symm.trans hpx)
    · exact absurd ((congrArg (fun m => m.stratum.1) e).symm.trans h)
        (by decide : (3 : Fin 4) ≠ 2)
  have eA : ∀ q : Fin 3 → ℝ, q 1 ≤ 1 / 2 →
      s.drawing glyph (q 1) (q 0) = if seg q then glyph s.gen else νA q := fun q hq => by
    simp only [Step.drawing, hq, if_true, slot_eq_spot]
    rfl
  have eB : ∀ q : Fin 3 → ℝ, 1 / 2 ≤ q 1 →
      s.drawing glyph (q 1) (q 0) = if seg q then glyph s.gen else νB q := fun q hq => by
    simp only [Step.drawing, slot_eq_spot]
    by_cases h₁ : q 1 = 1 / 2 ∧
        q 0 = spot (K + 1 + s.right.letters.length) (K : ℝ)
    · erw [if_pos h₁, if_pos h₁]
    · erw [if_neg h₁, if_neg h₁]
      by_cases h₂ : q 1 ≤ 1 / 2
      · have e : q 1 = 1 / 2 := le_antisymm h₂ hq
        have h1 : meetShare (1 / 2) = 1 := by norm_num [meetShare]
        rw [if_pos h₂, show max 0 (1 - |4 * q 1 - 2|) = meetShare (q 1) from rfl, e, h1,
          hνB]
        simp only [e, h1]
        exact stackMark_converging_meet s fun h => h₁ ⟨e, h⟩
      · rw [if_neg h₂]
        rfl
  -- near a crease one of the two sides is empty
  have hturn : ∀ x, glyph s.gen = .crease x → ∃ σ : ℝ, σ ≠ 0 ∧ ∀ q, seg q → ∀ᶠ r in 𝓝 q,
      (r 1 ≤ 1 / 2 → (νA r).stratum.1 = 2 → 0 ≤ σ * (r 1 - 1 / 2)) ∧
        (1 / 2 ≤ r 1 → (νB r).stratum.1 = 2 → 0 ≤ σ * (r 1 - 1 / 2)) := fun x hx => by
    obtain ⟨-, -, h⟩ := (hglyph s.gen).resolve_left fun h => by
      rw [hx] at h; exact absurd h (by decide : (2 : Fin 4) ≠ 1)
    rcases h with ⟨h₁, -⟩ | ⟨h₁, -⟩
    · refine ⟨1, one_ne_zero, fun q hq => ?_⟩
      filter_upwards [free f _ (List.length_eq_zero_iff.2 h₁) (by rw [hf]; lia) q hq] with r hr
      exact ⟨fun _ h => absurd h hr, fun h _ => by linarith⟩
    · refine ⟨-1, by norm_num, fun q hq => ?_⟩
      filter_upwards [free g _ (List.length_eq_zero_iff.2 h₁) (by rw [hg]; lia) q hq] with r hr
      exact ⟨fun h _ => by linarith, fun _ h => absurd h hr⟩
  have hA := IsRegularPicture.insertPoint (S := {q : Fin 3 → ℝ | q 1 ≤ 1 / 2}) (g := glyph s.gen)
    x₀ (1 / 2) (by
      rcases hglyph s.gen with h | ⟨x, h, -⟩
      · exact .inl h
      obtain ⟨σ, hσ, h'⟩ := hturn x h
      exact .inr ⟨x, h, σ, hσ, fun q h₁ h₀ => (h' q ⟨h₁, h₀⟩).mono fun r hr => hr.1⟩)
    ((side f s.src.letters.length (by rw [hf]; lia)).mono fun q hq => hq.2)
    (fun q => stratum_stackMark_ne_one _ _ _) fun q => stackMark_ne_crease _ _ _
  have hB := IsRegularPicture.insertPoint (S := {q : Fin 3 → ℝ | 1 / 2 ≤ q 1}) (g := glyph s.gen)
    x₀ (1 / 2) (by
      rcases hglyph s.gen with h | ⟨x, h, -⟩
      · exact .inl h
      obtain ⟨σ, hσ, h'⟩ := hturn x h
      exact .inr ⟨x, h, σ, hσ, fun q h₁ h₀ => (h' q ⟨h₁, h₀⟩).mono fun r hr => hr.2⟩)
    ((side g s.tgt.letters.length (by rw [hg]; lia)).mono fun q hq => hq.2)
    (fun q => stratum_stackMark_ne_one _ _ _) fun q => stackMark_ne_crease _ _ _
  refine ((hA.congr (μ := fun q => s.drawing glyph (q 1) (q 0)) fun q hq => eA q hq).union
    (hB.congr fun q hq => eB q hq) (isClosed_le (continuous_apply 1) continuous_const)
    (isClosed_le continuous_const (continuous_apply 1)) fun q hq y hy => ?_).mono fun q _ =>
      le_total (q 1) (1 / 2)
  -- on the middle plane only the point of the generator may be a crease
  by_cases hqs : seg q
  swap
  · rw [eA q hq.1, if_neg hqs] at hy
    exact absurd hy (stackMark_ne_crease _ _ _ _)
  have hval : ∀ r : Fin 3 → ℝ, (r 1 ≤ 1 / 2 ∧ s.drawing glyph (r 1) (r 0) =
        if seg r then glyph s.gen else νA r) ∨ (1 / 2 ≤ r 1 ∧ s.drawing glyph (r 1) (r 0) =
          if seg r then glyph s.gen else νB r) := fun r =>
    (le_total (r 1) (1 / 2)).imp (fun h => ⟨h, eA r h⟩) fun h => ⟨h, eB r h⟩
  have hq' : s.drawing glyph (q 1) (q 0) = glyph s.gen := by rw [eA q hq.1, if_pos hqs]
  obtain ⟨x, h⟩ : ∃ x, glyph s.gen = .crease x := ⟨y, hq'.symm.trans hy⟩
  obtain ⟨σ, hσ, h'⟩ := hturn x h
  refine isTurn_of_side (by rw [hq', h]; rfl) hσ ?_
  filter_upwards [h' q hqs] with r hr _ e
  rw [hqs.1]
  by_cases hrs : seg r
  · simp [hrs.1]
  rw [hq', h] at e
  rcases hval r with ⟨hle, er⟩ | ⟨hle, er⟩ <;> rw [er, if_neg hrs] at e
  exacts [hr.1 hle (congrArg Sigma.fst e), hr.2 hle (congrArg Sigma.fst e)]

include hglyph in
/-- The cylinder over a drawing of a sequence is regular. -/
theorem StepSequence.isRegularPicture_drawingAt {f : SurfaceWord A.data a b} :
    ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g),
      IsRegularPicture (fun q => X.drawingAt glyph (q 1) (q 0)) univ
  | _, .nil => f.isRegularPicture
  | _, .cons p s => by
    have hp := isRegularPicture_drawingAt p
    set n : ℝ := (p.gens.length : ℝ)
    have hs := (s.isRegularPicture glyph hglyph).comp (S := {q : Fin 3 → ℝ | n ≤ q 1})
      (h := fun q => ![q 0, q 1 - n, q 2]) (by fun_prop) (mapsTo_univ _ _)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h _ => ⟨by simp [h], id⟩)
      (fun q _ r _ _ _ e => funext fun i => by
        have e₀ := congrFun e 0
        have e₁ := congrFun e 1
        have e₂ := congrFun e 2
        simp at e₀ e₁ e₂
        fin_cases i <;> assumption)
      fun q _ _ _ ht => ht.comp (h := fun q => ![q 0, q 1 - n, q 2]) (by fun_prop) (mapsTo_univ _ _)
        (g := fun w => (w.1 + n, w.2)) (by fun_prop) (by simp)
        (fun r _ w e => by simp [Prod.ext_iff] at e ⊢; exact ⟨by linarith [e.1], e.2.symm⟩)
        fun r _ z e => by simpa using e.symm
    refine (((hp.mono (subset_univ {q : Fin 3 → ℝ | q 1 ≤ n})).congr
      (μ := fun q => (StepSequence.cons p s).drawingAt glyph (q 1) (q 0)) fun q hq => ?_).union
      (hs.congr fun q hq => ?_) (isClosed_le (continuous_apply 1) continuous_const)
      (isClosed_le continuous_const (continuous_apply 1)) fun q hq x hm => ?_).mono
        fun q _ => le_total (q 1) n
    · simp only [StepSequence.drawingAt]
      exact if_pos hq
    · simp only [StepSequence.drawingAt, Matrix.cons_val_zero, Matrix.cons_val_one]
      split_ifs with h
      · rw [le_antisymm h hq, sub_self, s.drawing_of_le_quarter glyph (by norm_num),
          p.drawingAt_of_quarter_le glyph (by linarith)]
      · rfl
    · have e : q 1 = n := le_antisymm hq.1 hq.2
      simp only [StepSequence.drawingAt, e] at hm
      rw [if_pos le_rfl, p.drawingAt_of_quarter_le glyph (by linarith)] at hm
      exact absurd hm (stackMark_ne_crease _ _ _ _)

variable {f g : SurfaceWord A.data a b}

include hglyph in
/-- A diagram times an interval is regular. -/
theorem StepSequence.isRegularPicture (X : StepSequence G f g) :
    IsRegularPicture (diagramCell glyph X) univ := by
  by_cases hn : X.gens.length = 0
  · refine f.isRegularPicture.congr fun q _ => ?_
    exact X.drawingAt_of_le_quarter glyph (by norm_num [hn]) _
  refine (X.isRegularPicture_drawingAt glyph hglyph).comp
    (h := fun q => ![q 0, (1 - q 1) * X.gens.length, q 2]) (by fun_prop) (mapsTo_univ _ _)
    (fun _ _ _ _ h => h) (fun _ _ _ _ h _ => ⟨by simp [h], id⟩)
    (fun q _ r _ _ _ e => funext fun i => ?_) fun q _ _ _ ht => ?_
  · have e₀ := congrFun e 0
    have e₁ := congrFun e 1
    have e₂ := congrFun e 2
    simp [hn] at e₀ e₁ e₂
    fin_cases i <;> assumption
  · have hn' : (X.gens.length : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    refine ht.comp (h := fun q => ![q 0, (1 - q 1) * X.gens.length, q 2]) (by fun_prop)
      (mapsTo_univ _ _)
      (g := fun w => (1 - w.1 / X.gens.length, w.2)) (by fun_prop)
      (by simp [hn']) (fun r _ w e => ?_) fun r _ z e => by simpa using e.symm
    simp [Prod.ext_iff] at e ⊢
    refine ⟨?_, e.2.symm⟩
    rw [← e.1]
    field_simp
    ring

include hglyph in
/-- A cell of a sphere is regular outside the open cube. -/
theorem isRegularPicture_sphereCell (X X' : StepSequence G f g) :
    IsRegularPicture (sphereCell glyph X X') {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i} := by
  have hle : ∀ i : Fin 3, IsClosed {r : Fin 3 → ℝ | r i ≤ 0} := fun i =>
    isClosed_le (continuous_apply i) continuous_const
  have hge : ∀ i : Fin 3, IsClosed {r : Fin 3 → ℝ | 1 ≤ r i} := fun i =>
    isClosed_le continuous_const (continuous_apply i)
  have h₀ := ((IsRegularPicture.bulk b {r : Fin 3 → ℝ | r 0 ≤ 0}).congr
    (μ := sphereCell glyph X X') fun r hr => sphereMark_behind glyph X X' hr).union
    ((IsRegularPicture.bulk a {r : Fin 3 → ℝ | 1 ≤ r 0}).congr
      fun r hr => sphereMark_front glyph X X' hr) (hle 0) (hge 0) fun r hr x hm => by
        simp only [sphereCell] at hm
        rw [sphereMark_behind glyph X X' hr.1] at hm
        cases hm
  have h₁ := ((g.isRegularPicture.mono (subset_univ {r : Fin 3 → ℝ | r 1 ≤ 0})).congr
    (μ := sphereCell glyph X X') fun r hr => sphereMark_low glyph X X' hr).union
    ((f.isRegularPicture.mono (subset_univ {r : Fin 3 → ℝ | 1 ≤ r 1})).congr
      fun r hr => sphereMark_high glyph X X' hr) (hle 1) (hge 1) fun r hr x hm => by
        simp only [sphereCell] at hm
        rw [sphereMark_low glyph X X' hr.1] at hm
        exact absurd hm (stackMark_ne_crease _ _ _ _)
  have h₂ := (((X.isRegularPicture glyph hglyph).mono
    (subset_univ {r : Fin 3 → ℝ | r 2 ≤ 0})).congr
    (μ := sphereCell glyph X X') fun r hr => sphereMark_below glyph X X' hr).union
    (((X'.isRegularPicture glyph hglyph).mono (subset_univ {r : Fin 3 → ℝ | 1 ≤ r 2})).congr
      fun r hr => sphereMark_above glyph X X' hr) (hle 2) (hge 2) fun r hr _ _ => by
        have h₁ : r 2 ≤ 0 := hr.1
        have h₂ : 1 ≤ r 2 := hr.2
        linarith
  have plain : ∀ r : Fin 3 → ℝ, (r 0 ≤ 0 ∨ 1 ≤ r 0) ∨ (r 1 ≤ 0 ∨ 1 ≤ r 1) →
      ∀ x, sphereCell glyph X X' r ≠ .crease x := fun r hr x hm => by
    simp only [sphereCell] at hm
    rcases hr with (h | h) | (h | h)
    · rw [sphereMark_behind glyph X X' h] at hm; cases hm
    · rw [sphereMark_front glyph X X' h] at hm; cases hm
    · rw [sphereMark_low glyph X X' h] at hm; exact stackMark_ne_crease _ _ _ _ hm
    · rw [sphereMark_high glyph X X' h] at hm; exact stackMark_ne_crease _ _ _ _ hm
  refine ((h₀.union h₁ ((hle 0).union (hge 0)) ((hle 1).union (hge 1))
      fun r hr x hm => absurd hm (plain r (.inl hr.1) x)).union h₂
    (((hle 0).union (hge 0)).union ((hle 1).union (hge 1))) ((hle 2).union (hge 2))
      fun r hr x hm => absurd hm (plain r hr.1 x)).mono ?_
  rintro r ⟨i, hi⟩
  fin_cases i
  exacts [.inl (.inl hi), .inl (.inr hi), .inr hi]

section Blocks

variable {L : Fin 4 → Type u} {P : ℕ → (Fin 3 → ℝ) → Mark L} {T : ℕ → Set (Fin 3 → ℝ)}

/-- Regular cells that agree near the planes where they are parted form a regular block. -/
theorem isRegularPicture_blockMark (i : Fin 3) : ∀ (n : ℕ) {S : Set (Fin 3 → ℝ)},
    (∀ l ≤ n, IsRegularPicture (P l) (T l)) →
    (∀ l ≤ n, ∀ r ∈ S, update r i (r i - 2 * l) ∈ T l) →
    (∀ l < n, ∀ r ∈ S, r i ∈ Ioo (2 * l + 1 : ℝ) (2 * l + 2) →
      P l (update r i (r i - 2 * l)) = P (l + 1) (update r i (r i - (2 * l + 2)))) →
    IsRegularPicture (blockMark i n P) S := by
  intro n
  induction n with
  | zero =>
    intro S hP hT _
    refine ((hP 0 le_rfl).mono fun r hr => ?_)
    simpa using hT 0 le_rfl r hr
  | succ n ih =>
    intro S hP hT hagree
    have prev : ∀ r : Fin 3 → ℝ, 2 * (n : ℝ) + 1 < r i →
        blockMark i n P r = P n (update r i (r i - 2 * n)) := fun r hr => by
      rcases n with _ | m
      · simp [blockMark]
      · simp only [blockMark]
        push_cast at hr ⊢
        rw [if_pos (by linarith), show 2 * ((m : ℝ) + 1) = 2 * m + 2 by ring]
    have h₁ := (ih (S := S ∩ {r | r i < 2 * n + 2})
      (fun l hl => hP l (Nat.le_succ_of_le hl))
        (fun l hl r hr => hT l (Nat.le_succ_of_le hl) r hr.1)
      fun l hl r hr => hagree l (Nat.lt_succ_of_lt hl) r hr.1).congr
      (μ := blockMark i (n + 1) P) fun r ⟨hr, (hlt : r i < 2 * n + 2)⟩ => by
        by_cases h : 2 * n + 3 / 2 ≤ r i
        · simp only [blockMark, if_pos h]
          rw [prev r (by linarith), hagree n (Nat.lt_succ_self n) r hr ⟨by linarith, hlt⟩]
        · simp only [blockMark, if_neg h]
    have h₂ := ((hP (n + 1) le_rfl).comp (S := S ∩ {r | 2 * n + 1 < r i})
      (h := fun r => update r i (r i - (2 * n + 2)))
      (continuous_id.update i ((continuous_apply i).sub continuous_const))
      (fun r hr => by
        have := hT (n + 1) le_rfl r hr.1; push_cast at this; convert this using 3; ring)
      (fun q _ r _ h => by by_cases hi : (2 : Fin 3) = i <;> simp [hi, ← h]; subst hi; linarith)
      (fun q _ r _ e₁ _ => by
        constructor
        · by_cases hi : (1 : Fin 3) = i
          · subst hi; simp [e₁]
          · simp [update_of_ne hi, e₁]
        · by_cases hi : (0 : Fin 3) = i
          · subst hi; simp
          · simp [update_of_ne hi])
      (fun q _ r _ _ _ e => funext fun j => by
        by_cases hj : j = i
        · subst hj
          simpa using congrFun e j
        · simpa [update_of_ne hj] using congrFun e j)
      fun q _ _ _ ht => ht.comp (h := fun r => update r i (r i - (2 * n + 2)))
        (continuous_id.update i ((continuous_apply i).sub continuous_const))
        (fun r hr => by
          have := hT (n + 1) le_rfl r hr.1; push_cast at this; convert this using 3; ring)
        (g := fun w => (w.1 + if i = 1 then 2 * n + 2 else 0, w.2 + if i = 2 then 2 * n + 2 else 0))
        (by fun_prop) (by fin_cases i <;> simp)
        (fun r _ w e => by
          simp [Prod.ext_iff] at e ⊢
          fin_cases i <;> simp at e ⊢ <;> constructor <;> linarith [e.1, e.2])
        fun r _ z e => by fin_cases i <;> simp at e ⊢ <;> linarith).congr
      (μ := blockMark i (n + 1) P) fun r ⟨hr, (hgt : 2 * (n : ℝ) + 1 < r i)⟩ => by
        by_cases h : 2 * n + 3 / 2 ≤ r i
        · simp only [blockMark, if_pos h]
        · simp only [blockMark, if_neg h]
          rw [prev r hgt, hagree n (Nat.lt_succ_self n) r hr ⟨hgt, by linarith⟩]
    exact h₁.union_of_isOpen h₂ (isOpen_lt (continuous_apply i) continuous_const)
      (isOpen_lt continuous_const (continuous_apply i)) fun r _ =>
        (lt_or_ge (r i) (2 * n + 2)).imp id fun h => show 2 * (n : ℝ) + 1 < r i by linarith

variable {h : ℝ → ℝ} {a : (Fin 3 → ℝ) → ℝ} {τ : ℕ → ℝ × ℝ → ℝ}

/-- Regular cells in the lanes of a frame that agree in the gaps form a regular picture, provided
each lane coordinate is injective on horizontal planes where a line is seen and has, at creases,
a continuous right inverse. -/
theorem isRegularPicture_laneMark (ha : Continuous a)
    (hinj : ∀ q r : Fin 3 → ℝ, q 1 = r 1 → q 2 = r 2 → a q = a r → q 0 = r 0)
    (hh : Continuous h) : ∀ (n : ℕ) {S : Set (Fin 3 → ℝ)},
    (∀ l ≤ n, Continuous (τ l)) → (∀ l ≤ n, IsRegularPicture (P l) (T l)) →
    (∀ l ≤ n, ∀ q ∈ S, ![a q - 2 * l, τ l (q 1, q 2), h (q 2)] ∈ T l) →
    (∀ l < n, ∀ q ∈ S, a q ∈ Ioo (2 * l + 1 : ℝ) (2 * l + 2) →
      P l ![a q - 2 * l, τ l (q 1, q 2), h (q 2)] =
      P (l + 1) ![a q - (2 * l + 2), τ (l + 1) (q 1, q 2), h (q 2)]) →
    (∀ l ≤ n, ∀ q ∈ S, ∀ x, P l ![a q - 2 * l, τ l (q 1, q 2), h (q 2)] = .crease x →
      ∃ g : ℝ × ℝ → ℝ × ℝ, ContinuousAt g (τ l (q 1, q 2), h (q 2)) ∧
        g (τ l (q 1, q 2), h (q 2)) = (q 1, q 2) ∧ ∀ w, (τ l (g w), h (g w).2) = w) →
    (∀ l ≤ n, ∀ q ∈ S, (P l ![a q - 2 * l, τ l (q 1, q 2), h (q 2)]).stratum.1 = 1 →
      ∀ y, τ l (y, q 2) = τ l (q 1, q 2) → y = q 1) →
    IsRegularPicture (fun q => laneMark n P (a q) (fun l => τ l (q 1, q 2)) (h (q 2))) S := by
  intro n
  have lane : ∀ (l : ℕ) {S : Set (Fin 3 → ℝ)}, Continuous (τ l) → IsRegularPicture (P l) (T l) →
      (∀ q ∈ S, ![a q - 2 * l, τ l (q 1, q 2), h (q 2)] ∈ T l) →
      (∀ q ∈ S, (P l ![a q - 2 * l, τ l (q 1, q 2), h (q 2)]).stratum.1 = 1 →
        ∀ y, τ l (y, q 2) = τ l (q 1, q 2) → y = q 1) →
      (∀ q ∈ S, ∀ x, P l ![a q - 2 * l, τ l (q 1, q 2), h (q 2)] = .crease x →
        ∃ g : ℝ × ℝ → ℝ × ℝ, ContinuousAt g (τ l (q 1, q 2), h (q 2)) ∧
          g (τ l (q 1, q 2), h (q 2)) = (q 1, q 2) ∧ ∀ w, (τ l (g w), h (g w).2) = w) →
      IsRegularPicture (fun q => P l ![a q - 2 * l, τ l (q 1, q 2), h (q 2)]) S := by
    intro l S hτ hP hT hl hopen
    refine hP.comp (h := fun q => ![a q - 2 * l, τ l (q 1, q 2), h (q 2)]) (by fun_prop) hT
      (fun q _ r _ e => by simp [e]) (fun q _ r _ e₁ e₂ => ⟨by simp [e₁, e₂], fun e => ?_⟩)
      (fun q hq r _ e₂ hline e => ?_) fun q hq x hm ht => ?_
    · simp at e
      exact hinj q r e₁ e₂ e
    · have e' := congrFun e 1
      simp [← e₂] at e'
      have e₁ := (hl q hq hline (r 1) e'.symm).symm
      have e₀ := congrFun e 0
      simp at e₀
      funext i
      fin_cases i
      exacts [hinj q r e₁ e₂ e₀, e₁, e₂]
    · obtain ⟨g, hg, hg₀, hg'⟩ := hopen q hq x hm
      refine ht.comp (h := fun q => ![a q - 2 * l, τ l (q 1, q 2), h (q 2)]) (by fun_prop) hT
        (g := g) (by simpa using hg) (by simpa using hg₀)
        (fun r _ w e => ?_) fun r _ z e => ?_
      · have := hg' w
        rw [e] at this
        simpa using this
      · have := congrArg Prod.snd (hg' (τ l (q 1, q 2), z))
        simp at e this
        simpa [← e] using this
  induction n with
  | zero =>
    intro S hτ hP hT _ hopen hl
    refine (lane 0 (hτ 0 le_rfl) (hP 0 le_rfl) (hT 0 le_rfl) (hl 0 le_rfl)
      (hopen 0 le_rfl)).congr fun q _ => ?_
    simp [laneMark_zero]
  | succ n ih =>
    intro S hτ hP hT hagree hopen hl
    have prev : ∀ q : Fin 3 → ℝ, 2 * (n : ℝ) + 1 < a q →
        laneMark n P (a q) (fun l => τ l (q 1, q 2)) (h (q 2)) =
          P n ![a q - 2 * n, τ n (q 1, q 2), h (q 2)] := fun q hq => by
      rcases n with _ | m
      · simp [laneMark_zero]
      · rw [laneMark_succ, if_pos (by push_cast at hq; linarith)]
        push_cast
        rw [show 2 * ((m : ℝ) + 1) = 2 * m + 2 by ring]
    have h₁ := (ih (S := S ∩ {q | a q < 2 * n + 2})
      (fun l hl' => hτ l (Nat.le_succ_of_le hl')) (fun l hl' => hP l (Nat.le_succ_of_le hl'))
      (fun l hl' q hq => hT l (Nat.le_succ_of_le hl') q hq.1)
      (fun l hl' q hq => hagree l (Nat.lt_succ_of_lt hl') q hq.1)
      (fun l hl' q hq => hopen l (Nat.le_succ_of_le hl') q hq.1)
      fun l hl' q hq => hl l (Nat.le_succ_of_le hl') q hq.1).congr
      (μ := fun q => laneMark (n + 1) P (a q) (fun l => τ l (q 1, q 2)) (h (q 2)))
      fun q ⟨hq, (hlt : a q < 2 * n + 2)⟩ => by
        simp only [laneMark_succ]
        split_ifs with hge
        · rw [prev q (by linarith), hagree n (Nat.lt_succ_self n) q hq ⟨by linarith, hlt⟩]
        · rfl
    have h₂ := (lane (n + 1) (S := S ∩ {q | 2 * n + 1 < a q}) (hτ _ le_rfl) (hP _ le_rfl)
      (fun q hq => hT _ le_rfl q hq.1) (fun q hq => hl _ le_rfl q hq.1)
      fun q hq => hopen _ le_rfl q hq.1).congr
      (μ := fun q => laneMark (n + 1) P (a q) (fun l => τ l (q 1, q 2)) (h (q 2)))
      fun q ⟨hq, (hgt : 2 * (n : ℝ) + 1 < a q)⟩ => by
        simp only [laneMark_succ]
        split_ifs with hge
        · push_cast
          rw [show 2 * ((n : ℝ) + 1) = 2 * n + 2 by ring]
        · rw [prev q hgt, hagree n (Nat.lt_succ_self n) q hq ⟨hgt, by linarith⟩]
          push_cast
          rw [show 2 * ((n : ℝ) + 1) = 2 * n + 2 by ring]
    exact h₁.union_of_isOpen h₂ (isOpen_lt ha continuous_const) (isOpen_lt continuous_const ha)
      fun q _ => (lt_or_ge (a q) (2 * n + 2)).imp id
        fun h => show 2 * (n : ℝ) + 1 < a q by linarith

end Blocks

section Pictures

/-- A point outside a hole has inner coordinates outside the open cube. -/
theorem innerCoord_outside {q o : Fin 3 → ℝ} (h : ∃ i, q i - o i ≤ 1 / 4 ∨ 3 / 4 ≤ q i - o i) :
    ∃ i, innerCoord (q i) - 2 * o i ≤ 0 ∨ 1 ≤ innerCoord (q i) - 2 * o i := by
  obtain ⟨i, h | h⟩ := h <;> exists i <;> [left; right] <;> simp only [innerCoord] <;> linarith

variable {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

include hglyph in
/-- The picture of an identity is tame. -/
theorem isTame_productMark (X : StepSequence G f f') (S : Set (Fin 3 → ℝ)) :
    IsTame S (productMark glyph X) (fun _ => []) 0 :=
  ((X.isRegularPicture glyph hglyph).mono (subset_univ S)).isTame

include hglyph in
/-- The picture of vertical composition is regular. -/
theorem isRegularPicture_vcompMark (X Y W : StepSequence G f f') (size : Fin 3 → ℝ) :
    IsRegularPicture (vcompMark glyph X Y W) (boxWithHoles size [0, Pi.single 2 1]) := by
  refine IsRegularPicture.congr ?_ fun q _ => vcompMark_eq_block glyph X Y W q
  refine (isRegularPicture_blockMark (T := fun _ => {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i}) 2 1
    (S := (fun r i => (r i + 1 / 2) / 2) ⁻¹' boxWithHoles size [0, Pi.single 2 1])
    (fun l _ => ?_) (fun l hl r hr => ?_)
    fun l hl r _ e => ?_).comp (h := fun q i => innerCoord (q i))
    (by simp only [innerCoord]; fun_prop)
    (fun q hq => by
      show (fun i => (innerCoord (q i) + 1 / 2) / 2) ∈ boxWithHoles size _
      rwa [show (fun i => (innerCoord (q i) + 1 / 2) / 2) = q from funext fun i => by
        simp only [innerCoord]; ring])
    (fun q _ r _ e => by simp [e])
    (fun q _ r _ e _ => ⟨by simp [e], by simp [innerCoord]⟩)
    (fun q _ r _ _ _ e => funext fun i => by simpa [innerCoord] using congrFun e i)
    fun q _ _ _ ht =>
      ht.comp (h := fun q i => innerCoord (q i)) (by simp only [innerCoord]; fun_prop)
      (fun q hq => by
        show (fun i => (innerCoord (q i) + 1 / 2) / 2) ∈ boxWithHoles size _
        rwa [show (fun i => (innerCoord (q i) + 1 / 2) / 2) = q from funext fun i => by
          simp only [innerCoord]; ring])
      (g := fun w => ((w.1 + 1 / 2) / 2, (w.2 + 1 / 2) / 2)) (by fun_prop)
      (by simp [innerCoord])
      (fun r _ w e => by
        simp [innerCoord, Prod.ext_iff] at e ⊢
        exact ⟨by linarith [e.1], by linarith [e.2]⟩)
      fun r _ z e => by simp [innerCoord] at e ⊢; linarith
  · split_ifs <;> exact isRegularPicture_sphereCell glyph hglyph _ _
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
    · obtain ⟨i, hi⟩ := innerCoord_outside (hr.2 0 (by simp))
      refine ⟨i, ?_⟩
      simp [innerCoord] at hi ⊢
      grind
    · obtain ⟨i, hi⟩ := innerCoord_outside (hr.2 (Pi.single 2 1) (by simp))
      refine ⟨i, ?_⟩
      fin_cases i <;> simp [innerCoord] at hi ⊢ <;> grind
  · obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, one_ne_zero, if_true, if_false,
      update_eq_self]
    exact (sphereMark_above glyph X Y (by simp at e; linarith [e.1])).trans
      ((sphereMark_below glyph Y W (by simp at e ⊢; linarith [e.2])).trans (by simp)).symm

include hglyph in
/-- The picture of vertical composition is tame. -/
theorem isTame_vcompMark (X Y W : StepSequence G f f') (size : Fin 3 → ℝ) :
    IsTame (boxWithHoles size [0, Pi.single 2 1]) (vcompMark glyph X Y W) (fun _ => []) 0 :=
  (isRegularPicture_vcompMark glyph hglyph X Y W size).isTame

include hglyph in
/-- The picture of horizontal composition is regular. -/
theorem isRegularPicture_hcompMark {h : SurfaceWord A.data a b} (X X' : StepSequence G f f')
    (Y Y' : StepSequence G f' h) (size : Fin 3 → ℝ) :
    IsRegularPicture (hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y'))
      (boxWithHoles size [Pi.single 1 1, 0]) := by
  refine IsRegularPicture.congr ?_ fun q _ => hcompMark_eq_block glyph X X' Y Y' q
  refine (isRegularPicture_blockMark (T := fun _ => {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i}) 1 1
    (S := (fun r i => (r i + 1 / 2) / 2) ⁻¹' boxWithHoles size [Pi.single 1 1, 0])
    (fun l _ => ?_) (fun l hl r hr => ?_)
    fun l hl r _ e => ?_).comp (h := fun q i => innerCoord (q i))
    (by simp only [innerCoord]; fun_prop)
    (fun q hq => by
      show (fun i => (innerCoord (q i) + 1 / 2) / 2) ∈ boxWithHoles size _
      rwa [show (fun i => (innerCoord (q i) + 1 / 2) / 2) = q from funext fun i => by
        simp only [innerCoord]; ring])
    (fun q _ r _ e => by simp [e])
    (fun q _ r _ e _ => ⟨by simp [e], by simp [innerCoord]⟩)
    (fun q _ r _ _ _ e => funext fun i => by simpa [innerCoord] using congrFun e i)
    fun q _ _ _ ht =>
      ht.comp (h := fun q i => innerCoord (q i)) (by simp only [innerCoord]; fun_prop)
      (fun q hq => by
        show (fun i => (innerCoord (q i) + 1 / 2) / 2) ∈ boxWithHoles size _
        rwa [show (fun i => (innerCoord (q i) + 1 / 2) / 2) = q from funext fun i => by
          simp only [innerCoord]; ring])
      (g := fun w => ((w.1 + 1 / 2) / 2, (w.2 + 1 / 2) / 2)) (by fun_prop)
      (by simp [innerCoord])
      (fun r _ w e => by
        simp [innerCoord, Prod.ext_iff] at e ⊢
        exact ⟨by linarith [e.1], by linarith [e.2]⟩)
      fun r _ z e => by simp [innerCoord] at e ⊢; linarith
  · split_ifs <;> exact isRegularPicture_sphereCell glyph hglyph _ _
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
    · obtain ⟨i, hi⟩ := innerCoord_outside (hr.2 0 (by simp))
      refine ⟨i, ?_⟩
      simp [innerCoord] at hi ⊢
      grind
    · obtain ⟨i, hi⟩ := innerCoord_outside (hr.2 (Pi.single 1 1) (by simp))
      refine ⟨i, ?_⟩
      fin_cases i <;> simp [innerCoord] at hi ⊢ <;> grind
  · obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add, one_ne_zero, if_true, if_false,
      update_eq_self]
    exact (sphereMark_high glyph Y Y' (by simp at e; linarith [e.1])).trans
      ((sphereMark_low glyph X X' (by simp at e ⊢; linarith [e.2])).trans (by simp)).symm

include hglyph in
/-- The picture of the Gray product is regular. -/
theorem isRegularPicture_boxMark (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    (size : Fin 3 → ℝ) :
    IsRegularPicture (boxMark glyph X X' Y Y')
      (boxWithHoles size [Pi.single 0 1 + Pi.single 1 1, 0]) := by
  refine IsRegularPicture.congr ?_ fun q _ => boxMark_eq_lanes glyph X X' Y Y' q
  refine isRegularPicture_laneMark (T := fun _ => {r | ∃ i, r i ≤ 0 ∨ 1 ≤ r i})
    (a := fun q => innerCoord (q 0)) (h := innerCoord)
    (τ := fun l y => if l = 0 then innerCoord y.1 else innerCoord (y.1 - 1))
    (by simp only [innerCoord]; fun_prop) (fun q r _ _ e => by simpa [innerCoord] using e)
    (by unfold innerCoord; fun_prop) 1
    (fun l _ => by simp only [innerCoord]; split_ifs <;> fun_prop) (fun l _ => ?_)
    (fun l hl q hq => ?_) (fun l hl q _ e => ?_) (fun l _ q _ _ _ =>
      ⟨fun w => ((w.1 + 1 / 2) / 2 + if l = 0 then 0 else 1, (w.2 + 1 / 2) / 2), by fun_prop,
        by by_cases hl : l = 0 <;> simp [hl, innerCoord],
        fun w => by by_cases hl : l = 0 <;> simp [hl, innerCoord] <;> ring_nf⟩)
    fun l _ q _ _ y e => ?_
  · split_ifs <;> exact isRegularPicture_sphereCell glyph hglyph _ _
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hl with rfl | rfl
    · obtain ⟨i, hi⟩ := innerCoord_outside (hq.2 0 (by simp))
      refine ⟨i, ?_⟩
      fin_cases i <;> simp [innerCoord] at hi ⊢ <;> grind
    · obtain ⟨i, hi⟩ := innerCoord_outside (hq.2 (Pi.single 0 1 + Pi.single 1 1) (by simp))
      refine ⟨i, ?_⟩
      fin_cases i <;> simp [innerCoord] at hi ⊢ <;> grind
  · obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    simp only [zero_add, one_ne_zero, if_true, if_false]
    simp at e
    exact (sphereMark_front glyph Y Y' (by simp; linarith [e.1])).trans
      (sphereMark_behind glyph X X' (by simp; linarith [e.2])).symm
  · by_cases hl : l = 0 <;> simp [hl, innerCoord] at e <;> linarith

include hglyph in
/-- The crossing is a regular picture. -/
theorem isRegularPicture_crossingMark (X : StepSequence G f f') (Y : StepSequence G g g')
    (S : Set (Fin 3 → ℝ)) : IsRegularPicture (crossingMark glyph X Y) S := by
  refine IsRegularPicture.mono ?_ (subset_univ S)
  refine IsRegularPicture.congr ?_ fun q _ => crossingMark_eq_lanes glyph X Y q
  refine isRegularPicture_laneMark (T := fun _ => univ)
    (a := fun q => innerCoord (q 0)) (h := innerCoord)
    (τ := fun l y => if l = 0 then innerCoord (y.1 - y.2) else innerCoord (y.1 - (1 - y.2)))
    (by simp only [innerCoord]; fun_prop) (fun q r _ _ e => by simpa [innerCoord] using e)
    (by unfold innerCoord; fun_prop) 1
    (fun l _ => by simp only [innerCoord]; split_ifs <;> fun_prop) (fun l _ => ?_)
    (fun _ _ _ _ => mem_univ _) (fun l hl q _ e => ?_) (fun l _ q _ _ _ =>
      ⟨fun w => ((w.1 + 1 / 2) / 2 + if l = 0 then (w.2 + 1 / 2) / 2 else 1 - (w.2 + 1 / 2) / 2,
        (w.2 + 1 / 2) / 2), by split_ifs <;> fun_prop,
        by by_cases hl : l = 0 <;> simp [hl, innerCoord],
        fun w => by by_cases hl : l = 0 <;> simp [hl, innerCoord] <;> ring_nf⟩)
    fun l _ q _ _ y e => ?_
  · split_ifs <;> exact StepSequence.isRegularPicture glyph hglyph _
  · obtain rfl : l = 0 := Nat.lt_one_iff.1 hl
    simp only [zero_add, one_ne_zero, if_true, if_false]
    simp at e
    exact ((Y.drawingAt_outside glyph _ _).1 (by simp; linarith [e.1])).trans
      ((X.drawingAt_outside glyph _ _).2 (by simp; linarith [e.2])).symm
  · by_cases hl : l = 0 <;> simp [hl, innerCoord] at e <;> linarith

include hglyph in
/-- The crossing is tame. -/
theorem isTame_crossingMark (X : StepSequence G f f') (Y : StepSequence G g g')
    (S : Set (Fin 3 → ℝ)) : IsTame S (crossingMark glyph X Y) (fun _ => []) 0 :=
  (isRegularPicture_crossingMark glyph hglyph X Y S).isTame

end Pictures

end DefectTQFT

end
