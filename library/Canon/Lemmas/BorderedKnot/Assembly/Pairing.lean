/-
The pairing of the points of a line by the strands above it.
-/
import Canon.BorderedKnot.Maximum
import Canon.Lemmas.BorderedKnot.Assembly.Circles

/-!
# The pairing of the points of a line

The strands above a line of a row diagram pair its points.  A pairing is traced by a set of
points, closed under the strands of the rows above, for each of its pairs.  In a diagram of one
component no pair lies at the ends of a minimum above the last row.

## Main results

* `BorderedKnot.StateSum.IsPairing.crossing`, `.maximum`, `.minimum`: one more row.
* `BorderedKnot.StateSum.IsPairing.ne_minimum`: the two ends of a minimum are not paired.
-/

namespace BorderedKnot.StateSum

open Diagram Diagram.Sliced BorderedKnot.Regions Finset

variable {w : List (List Elementary)} {o : List (List Bool)} {j p q : ℕ} {e : Elementary}

/-- `f` pairs the points of the line `j`, and each pair is the trace on the line of a set of
points that respects the rows above it. -/
def IsPairing (w : List (List Elementary)) (j : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ t ∈ Icc 1 (lineCount w j), f t ∈ Icc 1 (lineCount w j) ∧ f (f t) = t ∧ f t ≠ t ∧
    ∃ Z : ℕ → ℕ → Prop, (∀ i < j, RespectsRow w Z i) ∧ (∀ i, j < i → ∀ s, ¬ Z i s) ∧
      ∀ s ∈ Icc 1 (lineCount w j), (Z j s ↔ s = t ∨ s = f t)

/-- A row sees only the two lines next to it. -/
theorem respectsRow_congr {Z Z' : ℕ → ℕ → Prop} {i : ℕ} (h₀ : ∀ s, Z i s ↔ Z' i s)
    (h₁ : ∀ s, Z (i + 1) s ↔ Z' (i + 1) s) (h : RespectsRow w Z i) : RespectsRow w Z' i := by
  have key : ∀ (g : ℕ × Bool × ℕ) (s : ℕ), g.1 = i → (Z (levelOf g) s ↔ Z' (levelOf g) s) := by
    rintro ⟨k, side, a⟩ s rfl
    cases side
    · exact h₁ s
    · exact h₀ s
  intro side a ha
  rw [← key _ _ rfl, ← key (exit w (i, side, a)) _ rfl]
  exact h side a ha

/-- A set of points with one more line. -/
theorem respects_update {Z : ℕ → ℕ → Prop} {P : ℕ → Prop}
    (h : ∀ i < j, RespectsRow w Z i) (hj : RespectsRow w (Function.update Z (j + 1) P) j) :
    ∀ i < j + 1, RespectsRow w (Function.update Z (j + 1) P) i := by
  intro i hi
  rcases Nat.lt_or_ge i j with hlt | hge
  · refine respectsRow_congr (fun s => ?_) (fun s => ?_) (h i hlt) <;>
      rw [Function.update_of_ne (by omega)]
  · obtain rfl : i = j := by omega
    exact hj

/-- The empty pairing above all rows. -/
theorem isPairing_zero (hd : IsRowDiagram w o) (f : ℕ → ℕ) : IsPairing w 0 f := fun t ht => by
  rw [lineCount_zero hd, mem_Icc] at ht
  omega

variable {f g : ℕ → ℕ}

/-- A crossing exchanges two points. -/
theorem IsPairing.crossing (hf : IsPairing w j f) (h : RowShape w o j p e q)
    (he : e.isCross = true)
    (hg : ∀ t, g t = Equiv.swap (p + 1) (p + 2) (f (Equiv.swap (p + 1) (p + 2) t))) :
    IsPairing w (j + 1) g := by
  have hm : lineCount w j = p + 2 + q ∧ lineCount w (j + 1) = p + 2 + q := by
    have h₁ : lineCount w j = _ := h.top
    have h₂ : lineCount w (j + 1) = _ := h.bottom
    cases e <;> simp [Elementary.isCross, Elementary.ends] at he h₁ h₂ ⊢ <;> omega
  have hmem : ∀ s ∈ Icc 1 (p + 2 + q), Equiv.swap (p + 1) (p + 2) s ∈ Icc 1 (p + 2 + q) := by
    intro s hs
    rw [mem_Icc] at hs ⊢
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  intro t ht
  rw [hm.2] at ht ⊢
  obtain ⟨h₁, h₂, h₃, Z, hZ, hbeyond, hline⟩ := hf _ (hm.1 ▸ hmem t ht)
  rw [hm.1] at h₁ hline
  refine ⟨hg t ▸ hmem _ h₁, ?_, fun e => h₃ ?_,
    Function.update Z (j + 1) fun s => Z j (Equiv.swap (p + 1) (p + 2) s),
    respects_update hZ (h.respectsRow ?_ ?_ ?_), fun i hi s => ?_, fun s hs => ?_⟩
  · rw [hg, hg t, Equiv.swap_apply_self, h₂, Equiv.swap_apply_self]
  · rw [hg] at e
    simpa using congrArg (Equiv.swap (p + 1) (p + 2)) e
  · intro s _ hs
    rw [Function.update_of_ne (by omega), Function.update_self,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · intro i _
    have het : e.ends true = 2 ∧ e.ends false = 2 := by
      cases e <;> simp [Elementary.isCross, Elementary.ends] at he ⊢
    rw [Function.update_of_ne (by omega), Function.update_self, het.1, het.2,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  · intro side a ha
    have h₁ : p + 1 + 1 = p + 2 := rfl
    cases e <;> simp [Elementary.isCross] at he <;> cases side <;>
      simp [Elementary.ends] at ha <;> rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
      simp [levelOf, Elementary.through, h₁]
  · rw [Function.update_of_ne (by omega)]
    exact hbeyond i (by omega) s
  · rw [Function.update_self, hline _ (hmem s hs), hg, Equiv.apply_eq_iff_eq,
      Equiv.swap_apply_eq_iff]

/-- A maximum puts in a pair. -/
theorem IsPairing.maximum (hf : IsPairing w j f) (h : RowShape w o j p e q)
    (he : e = Elementary.max) (hg₁ : g (p + 1) = p + 2) (hg₂ : g (p + 2) = p + 1)
    (hg : ∀ t, t ≠ p + 1 → t ≠ p + 2 →
      g t = shiftUp (p + 1) (f (if t < p + 1 then t else t - 2))) :
    IsPairing w (j + 1) g := by
  subst he
  have hm : lineCount w j = p + q ∧ lineCount w (j + 1) = p + 2 + q := ⟨h.top, h.bottom⟩
  intro t ht
  rw [hm.2, mem_Icc] at ht
  rw [hm.2]
  by_cases hcap : t = p + 1 ∨ t = p + 2
  · refine ⟨?_, ?_, ?_, fun i s => i = j + 1 ∧ (s = p + 1 ∨ s = p + 2), fun i hi => ?_,
      fun i hi s e => by omega, fun s _ => ?_⟩
    · rcases hcap with rfl | rfl <;> simp [hg₁, hg₂]; omega
    · rcases hcap with rfl | rfl <;> simp [hg₁, hg₂]
    · rcases hcap with rfl | rfl <;> simp [hg₁, hg₂]
    · rcases Nat.lt_or_ge i j with hlt | hge
      · refine respectsRow_congr (Z := fun _ _ => False) (fun s => ?_) (fun s => ?_)
          (fun _ _ _ => Iff.rfl) <;> exact iff_of_false id fun e => by omega
      · obtain rfl : i = j := by omega
        refine h.respectsRow (fun s _ _ => ?_) (fun i _ => ?_) fun side a ha => ?_
        · simp; omega
        · simp [Elementary.ends]; omega
        · cases side <;> simp [Elementary.ends] at ha
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
            simp [levelOf, Elementary.through]
    · rcases hcap with rfl | rfl
      · simp [hg₁]
      · simp [hg₂, or_comm]
  obtain ⟨hne₁, hne₂⟩ := not_or.1 hcap
  set u := if t < p + 1 then t else t - 2 with hu
  obtain ⟨h₁, h₂, h₃, Z, hZ, hbeyond, hline⟩ :=
    hf u (by rw [hm.1, mem_Icc, hu]; split_ifs <;> omega)
  rw [hm.1] at h₁ hline
  rw [mem_Icc] at h₁
  have htu : shiftUp (p + 1) u = t := by
    rw [hu, shiftUp]
    split_ifs <;> omega
  have hgt : g t = shiftUp (p + 1) (f u) := hg t hne₁ hne₂
  refine ⟨?_, ?_, ?_, Function.update Z (j + 1) fun s =>
    s ≠ p + 1 ∧ s ≠ p + 2 ∧ Z j (if s < p + 1 then s else s - 2),
    respects_update hZ (h.respectsRow ?_ ?_ ?_), fun i hi s => ?_, fun s hs => ?_⟩
  · rw [hgt, mem_Icc, shiftUp]
    split_ifs <;> omega
  · rw [hgt, hg _ (by rw [shiftUp]; split_ifs <;> omega) (by rw [shiftUp]; split_ifs <;> omega)]
    rw [show (if shiftUp (p + 1) (f u) < p + 1 then shiftUp (p + 1) (f u)
      else shiftUp (p + 1) (f u) - 2) = f u by unfold shiftUp; split_ifs <;> omega, h₂, htu]
  · rw [hgt, ← htu]
    intro e
    refine h₃ ?_
    unfold shiftUp at e
    split_ifs at e <;> omega
  · intro s _ hs
    rw [Function.update_of_ne (by omega), Function.update_self, if_pos (by omega)]
    exact ⟨fun e => ⟨by omega, by omega, e⟩, fun e => e.2.2⟩
  · intro i _
    rw [Function.update_of_ne (by omega), Function.update_self,
      show Elementary.max.ends true = 0 from rfl, show Elementary.max.ends false = 2 from rfl,
      Nat.add_zero, if_neg (by omega), show p + 2 + i + 1 - 2 = p + i + 1 by omega]
    exact ⟨fun e => ⟨by omega, by omega, e⟩, fun e => e.2.2⟩
  · intro side a ha
    cases side <;> simp [Elementary.ends] at ha
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;> simp [levelOf, Elementary.through]
  · rw [Function.update_of_ne (by omega)]
    exact hbeyond i (by omega) s
  · rw [mem_Icc] at hs
    rw [Function.update_self, hgt]
    by_cases hs' : s = p + 1 ∨ s = p + 2
    · refine iff_of_false (fun e => by omega) ?_
      rw [shiftUp]
      split_ifs <;> omega
    · rw [hline _ (by rw [mem_Icc]; split_ifs <;> omega), hu, shiftUp]
      split_ifs <;> omega

/-- A minimum joins two pairs. -/
theorem IsPairing.minimum (hf : IsPairing w j f) (h : RowShape w o j p e q)
    (he : e = Elementary.min) (hne : f (p + 1) ≠ p + 2)
    (hg : ∀ t, g t = (fun s => if s < p + 1 then s else s - 2)
      (if f (shiftUp (p + 1) t) = p + 1 then f (p + 2)
        else if f (shiftUp (p + 1) t) = p + 2 then f (p + 1) else f (shiftUp (p + 1) t))) :
    IsPairing w (j + 1) g := by
  subst he
  have hm : lineCount w j = p + 2 + q ∧ lineCount w (j + 1) = p + q := ⟨h.top, h.bottom⟩
  intro t ht
  rw [hm.2, mem_Icc] at ht
  rw [hm.2]
  have hu : shiftUp (p + 1) t ∈ Icc 1 (p + 2 + q) ∧ shiftUp (p + 1) t ≠ p + 1 ∧
      shiftUp (p + 1) t ≠ p + 2 := by
    rw [mem_Icc, shiftUp]
    split_ifs <;> omega
  have hdown : (if shiftUp (p + 1) t < p + 1 then shiftUp (p + 1) t
      else shiftUp (p + 1) t - 2) = t := by
    unfold shiftUp
    split_ifs <;> omega
  set u := shiftUp (p + 1) t with hu'
  rw [← hm.1] at hu
  have hA := hf _ (show p + 1 ∈ Icc 1 (lineCount w j) by rw [hm.1, mem_Icc]; omega)
  have hB := hf _ (show p + 2 ∈ Icc 1 (lineCount w j) by rw [hm.1, mem_Icc]; omega)
  obtain ⟨k₁, k₂, k₃, Z₀, hZ₀, hbeyond₀, hline₀⟩ := hf u hu.1
  obtain ⟨a₁, a₂, a₃, ZA, hZA, hbeyondA, hlineA⟩ := hA
  obtain ⟨b₁, b₂, b₃, ZB, hZB, hbeyondB, hlineB⟩ := hB
  -- the pair of `u` after the join, and a set with both
  obtain ⟨v, hv, hv₁, hv₂, hvu, hvback, Z, hZ, hbeyond, hline⟩ : ∃ v, g t =
      (if v < p + 1 then v else v - 2) ∧ v ∈ Icc 1 (lineCount w j) ∧ (v ≠ p + 1 ∧ v ≠ p + 2) ∧
      v ≠ u ∧ (if f v = p + 1 then f (p + 2) else if f v = p + 2 then f (p + 1) else f v) = u ∧
      ∃ Z : ℕ → ℕ → Prop, (∀ i < j, RespectsRow w Z i) ∧ (∀ i, j < i → ∀ s, ¬ Z i s) ∧
        (Z j (p + 1) ↔ Z j (p + 2)) ∧ ∀ s ∈ Icc 1 (lineCount w j), s ≠ p + 1 → s ≠ p + 2 →
          (Z j s ↔ s = u ∨ s = v) := by
    rcases eq_or_ne (f u) (p + 1) with hc | hc
    · have hfu : f (p + 1) = u := hc ▸ k₂
      refine ⟨f (p + 2), by rw [hg, ← hu', if_pos hc], b₁,
        ⟨fun e => hne (by rw [← e, b₂]), b₃⟩, fun e => ?_, ?_,
        fun i s => Z₀ i s ∨ ZB i s, fun i hi => ?_, fun i hi s => ?_, ?_, fun s hs hs₁ hs₂ => ?_⟩
      · rw [← e, b₂] at hc
        omega
      · rw [b₂, if_neg (by omega), if_pos rfl, hfu]
      · exact fun side a ha => or_congr (hZ₀ i hi side a ha) (hZB i hi side a ha)
      · exact not_or.2 ⟨hbeyond₀ i hi s, hbeyondB i hi s⟩
      · refine iff_of_true (Or.inl ?_) (Or.inr ?_)
        · exact (hline₀ _ (by rw [hm.1, mem_Icc]; omega)).2 (Or.inr hc.symm)
        · exact (hlineB _ (by rw [hm.1, mem_Icc]; omega)).2 (Or.inl rfl)
      · dsimp only
        rw [hline₀ s hs, hlineB s hs, hc]
        omega
    rcases eq_or_ne (f u) (p + 2) with hc' | hc'
    · have hfu : f (p + 2) = u := hc' ▸ k₂
      refine ⟨f (p + 1), by rw [hg, ← hu', if_neg hc, if_pos hc'], a₁, ⟨a₃, hne⟩, fun e => ?_, ?_,
        fun i s => Z₀ i s ∨ ZA i s, fun i hi => ?_, fun i hi s => ?_, ?_, fun s hs hs₁ hs₂ => ?_⟩
      · rw [← e, a₂] at hc'
        omega
      · rw [a₂, if_pos rfl, hfu]
      · exact fun side a ha => or_congr (hZ₀ i hi side a ha) (hZA i hi side a ha)
      · exact not_or.2 ⟨hbeyond₀ i hi s, hbeyondA i hi s⟩
      · refine iff_of_true (Or.inr ?_) (Or.inl ?_)
        · exact (hlineA _ (by rw [hm.1, mem_Icc]; omega)).2 (Or.inl rfl)
        · exact (hline₀ _ (by rw [hm.1, mem_Icc]; omega)).2 (Or.inr hc'.symm)
      · dsimp only
        rw [hline₀ s hs, hlineA s hs, hc']
        omega
    · refine ⟨f u, by rw [hg, ← hu', if_neg hc, if_neg hc'], k₁, ⟨hc, hc'⟩, k₃, ?_, Z₀, hZ₀,
        hbeyond₀, ?_, fun s hs _ _ => hline₀ s hs⟩
      · rw [k₂, if_neg hu.2.1, if_neg hu.2.2]
      · rw [hline₀ _ (by rw [hm.1, mem_Icc]; omega), hline₀ _ (by rw [hm.1, mem_Icc]; omega)]
        omega
  have hvt : shiftUp (p + 1) (g t) = v := by
    rw [hv, shiftUp]
    split_ifs <;> omega
  rw [hm.1, mem_Icc] at hv₁
  refine ⟨?_, ?_, ?_, Function.update Z (j + 1) fun s => Z j (shiftUp (p + 1) s),
    respects_update hZ (h.respectsRow ?_ ?_ ?_), fun i hi s => ?_, fun s hs => ?_⟩
  · rw [hv, mem_Icc]
    split_ifs <;> omega
  · rw [hg (g t), hvt]
    simp only [hvback]
    exact hdown
  · intro e
    rw [e] at hvt
    exact hvu hvt.symm
  · intro s _ hs
    rw [Function.update_of_ne (by omega), Function.update_self, shiftUp, if_pos (by omega)]
  · intro i _
    rw [Function.update_of_ne (by omega), Function.update_self]
    simp only [Elementary.ends, Nat.add_zero]
    rw [shiftUp, if_neg (by omega), show p + i + 1 + 2 = p + 2 + i + 1 by omega]
  · intro side a ha
    cases side <;> simp [Elementary.ends] at ha
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
      simp [levelOf, Elementary.through, hline.1]
  · rw [Function.update_of_ne (by omega)]
    exact hbeyond i (by omega) s
  · rw [mem_Icc] at hs
    rw [Function.update_self, hline.2 _ (by rw [hm.1, mem_Icc, shiftUp]; split_ifs <;> omega)
      (by rw [shiftUp]; split_ifs <;> omega) (by rw [shiftUp]; split_ifs <;> omega), hu', ← hvt]
    unfold shiftUp
    split_ifs <;> omega

/-- **The two ends of a minimum above the last row are not paired.** -/
theorem IsPairing.ne_minimum (hf : IsPairing w j f) (hd : IsRowDiagram w o)
    (hone : ∀ g h : Entering w o, (stepPerm hd ∅).SameCycle g h) (h : RowShape w o j p e q)
    (he : e = Elementary.min) (hj : j + 1 < w.length) : f (p + 1) ≠ p + 2 := by
  subst he
  intro hfc
  have hm : lineCount w j = p + 2 + q := h.top
  obtain ⟨-, -, -, Z, hZ, hbeyond, hline⟩ := hf (p + 1) (by rw [hm, mem_Icc]; omega)
  have hc : ∀ s ∈ Icc 1 (p + 2 + q), (Z j s ↔ s = p + 1 ∨ s = p + 2) := fun s hs => by
    rw [hline s (hm ▸ hs), hfc]
  refine hd.not_of_respects hone (Z := Z) (i := j) (t := p + 1) (fun i hi => ?_)
    (hbeyond _ (by omega) 1) (by omega) (by omega)
    ((hc (p + 1) (by rw [mem_Icc]; omega)).2 (Or.inl rfl))
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact hZ i hlt
  · refine h.respectsRow (fun s hs hs' => iff_of_false ?_ (hbeyond _ (by omega) s))
      (fun a ha => iff_of_false ?_ (hbeyond _ (by omega) _)) fun side a ha => ?_
    · rw [hc s (by rw [mem_Icc]; omega)]
      omega
    · rw [hc _ (by simp only [Elementary.ends, mem_Icc]; omega)]
      simp only [Elementary.ends]
      omega
    · cases side <;> simp [Elementary.ends] at ha
      have h₁ := (hc (p + 1) (by rw [mem_Icc]; omega)).2 (Or.inl rfl)
      have h₂ := (hc (p + 2) (by rw [mem_Icc]; omega)).2 (Or.inr rfl)
      rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
        simp [levelOf, Elementary.through, h₁, h₂]
  · exact respectsRow_congr (Z := fun _ _ => False)
      (fun s => iff_of_false id (hbeyond i hgt s))
      (fun s => iff_of_false id (hbeyond (i + 1) (by omega) s)) fun _ _ _ => Iff.rfl

end BorderedKnot.StateSum
