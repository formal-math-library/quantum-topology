/-
Colourings of the all-A state of the drawings of rational tangles.
-/
import Canon.Lemmas.Diagram.Montesinos.Drawing
import Canon.Lemmas.Diagram.Montesinos.TangleColouring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The all-`A` state of a band drawing

In a tangle of positive slope that is not an integer the two left ends are on one state arc and
the two right ends on another, and these arcs may have any two different colours.  In a tangle of
negative slope of absolute value below one the two top ends are on one arc and the two bottom ends
on another, and these arcs may also have the same colour.

## Main results

* `Diagram.Montesinos.bandDrawing_pos`
* `Diagram.Montesinos.bandDrawing_neg`
-/

namespace Diagram.Montesinos

open Sum (inl inr)

variable {T : TangleB.PD 2 2} {l r m t b : ℕ}

/-- One colour at the two left ends, one at the two right ends. -/
def sideEnds {β : Type*} (l r : β) : Fin 2 ⊕ Fin 2 → β := Sum.elim ![l, r] ![l, r]

/-- One colour at the two top ends, one at the two bottom ends. -/
def capEnds {β : Type*} (t b : β) : Fin 2 ⊕ Fin 2 → β := Sum.elim ![b, b] ![t, t]

/-- Renaming the colours at the sides. -/
theorem comp_sideEnds {β γ : Type*} (φ : β → γ) (l r : β) :
    φ ∘ sideEnds l r = sideEnds (φ l) (φ r) := by
  funext z
  rcases z with k | k <;> fin_cases k <;> rfl

/-- Renaming the colours at top and bottom. -/
theorem comp_capEnds {β γ : Type*} (φ : β → γ) (t b : β) :
    φ ∘ capEnds t b = capEnds (φ t) (φ b) := by
  funext z
  rcases z with k | k <;> fin_cases k <;> rfl

/-- Two colours can be renamed to any two different ones. -/
theorem exists_rename (hlr : l ≠ r) (hmt : m ≠ t) :
    ∃ φ : ℕ → ℕ, Function.Injective φ ∧ φ l = m ∧ φ r = t := by
  refine ⟨Equiv.swap (Equiv.swap l m r) t ∘ Equiv.swap l m,
    (Equiv.injective _).comp (Equiv.injective _), ?_, Equiv.swap_apply_left _ _⟩
  have h : Equiv.swap l m r ≠ m := fun h =>
    hlr ((Equiv.injective _) (h.trans (Equiv.swap_apply_left l m).symm)).symm
  rw [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h.symm hmt]

/-- Different colours at the sides may be any. -/
theorem HasColouring.sideEnds_of (h : HasColouring T (sideEnds l r)) (hlr : l ≠ r) (hmt : m ≠ t) :
    HasColouring T (sideEnds m t) := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_rename hlr hmt
  have := h.comp hφ
  rwa [comp_sideEnds, h₁, h₂] at this

/-- Different colours at top and bottom may be any. -/
theorem HasColouring.capEnds_of (h : HasColouring T (capEnds l r)) (hlr : l ≠ r) (hmt : m ≠ t) :
    HasColouring T (capEnds m t) := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_rename hlr hmt
  have := h.comp hφ
  rwa [comp_capEnds, h₁, h₂] at this

/-- The darts that a crossing of a tangle of the sign `pos` smooths together with its dart `0`. -/
def firstArc (pos : Bool) (i : ZMod 4) : Bool := decide (i = 0 ∨ i = if pos then 1 else 3)

/-- The smoothing keeps the two arcs of a crossing apart. -/
theorem firstArc_aPartner : ∀ pos i, firstArc pos (aPartner pos i) = firstArc pos i := by decide

/-- Opposite darts are on different arcs. -/
theorem firstArc_add_two : ∀ pos i, firstArc pos (i + 2) = !firstArc pos i := by decide

section

variable {κ : ZMod 4 → ZMod 4} {hκ : ∀ i, κ (κ i) = i} {hκ' : ∀ i, κ i ≠ i}
  {b₁ b₂ : Fin 2 ⊕ Fin 2} {i₁ i₂ : ZMod 4} {pos : Bool} {hP}

/-- A colouring extends over a crossing whose two smoothing arcs get the colours `x` and `y`. -/
theorem HasColouring.addCrossing_two {β : Type*} {e e' : Fin 2 ⊕ Fin 2 → β}
    (h : HasColouring T e) {x y : β} (hxy : x ≠ y) (hb : b₁ ≠ b₂) (hi : i₁ ≠ i₂) (hκi : κ i₁ ≠ i₂)
    (hcov : ∀ i, i = i₁ ∨ i = i₂ ∨ i = κ i₁ ∨ i = κ i₂)
    (h₁ : (if firstArc pos (κ i₁) then x else y) = e b₁)
    (h₂ : (if firstArc pos (κ i₂) then x else y) = e b₂)
    (h₁' : e' b₁ = if firstArc pos i₁ then x else y)
    (h₂' : e' b₂ = if firstArc pos i₂ then x else y)
    (ho : ∀ z, z ≠ b₁ → z ≠ b₂ → e' z = e z) :
    HasColouring (Diagram.addCrossing T κ hκ hκ' b₁ b₂ i₁ i₂ pos hP) e' :=
  h.addCrossing (fun i => if firstArc pos i then x else y) hb hi hκi hcov
    (fun i => by simp only [firstArc_aPartner])
    (fun i => by
      simp only [firstArc_add_two]
      cases firstArc pos i
      exacts [hxy, hxy.symm])
    h₁ h₂ h₁' h₂' ho

end

/-- A crossing on the right of a positive tangle closes the arc of its right ends. -/
theorem hTwist_sideEnds (h : HasColouring T (sideEnds l m)) (hmr : m ≠ r) :
    HasColouring (hTwist true T) (sideEnds l r) :=
  h.addCrossing_two hmr (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl <| by
    rintro (k | k) <;> fin_cases k <;> simp [sideEnds]

/-- A crossing on the left of a positive tangle closes the arc of its left ends. -/
theorem leftTwist_sideEnds (h : HasColouring T (sideEnds m r)) (hlm : l ≠ m) :
    HasColouring (leftTwist true T) (sideEnds l r) :=
  h.addCrossing_two hlm (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl <| by
    rintro (k | k) <;> fin_cases k <;> simp [sideEnds]

/-- A crossing on top of a positive tangle joins its two sides by an edge. -/
theorem vTwist_sideEnds (h : HasColouring T (sideEnds l r)) (hlr : l ≠ r) :
    HasColouring (vTwist true T) (sideEnds l r) :=
  h.addCrossing_two hlr (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    fun _ _ _ => rfl

/-- A crossing at the bottom of a positive tangle joins its two sides by an edge. -/
theorem bottomTwist_sideEnds (h : HasColouring T (sideEnds l r)) (hlr : l ≠ r) :
    HasColouring (bottomTwist true T) (sideEnds l r) :=
  h.addCrossing_two hlr (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    fun _ _ _ => rfl

/-- A crossing on the right of a negative tangle joins top and bottom by an edge. -/
theorem hTwist_capEnds (h : HasColouring T (capEnds t b)) (htb : t ≠ b) :
    HasColouring (hTwist false T) (capEnds t b) :=
  h.addCrossing_two htb (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    fun _ _ _ => rfl

/-- A crossing on the left of a negative tangle joins top and bottom by an edge. -/
theorem leftTwist_capEnds (h : HasColouring T (capEnds t b)) (htb : t ≠ b) :
    HasColouring (leftTwist false T) (capEnds t b) :=
  h.addCrossing_two htb (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    fun _ _ _ => rfl

/-- A crossing on top of a negative tangle closes the arc of its top ends. -/
theorem vTwist_capEnds (h : HasColouring T (capEnds m b)) (htm : t ≠ m) :
    HasColouring (vTwist false T) (capEnds t b) :=
  h.addCrossing_two htm (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl <| by
    rintro (k | k) <;> fin_cases k <;> simp [capEnds]

/-- A crossing at the bottom of a negative tangle closes the arc of its bottom ends. -/
theorem bottomTwist_capEnds (h : HasColouring T (capEnds t m)) (hmb : m ≠ b) :
    HasColouring (bottomTwist false T) (capEnds t b) :=
  h.addCrossing_two hmb (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl <| by
    rintro (k | k) <;> fin_cases k <;> simp [capEnds]

/-- The crossingless tangle with horizontal arcs is coloured by the colours of its two arcs. -/
theorem hasColouring_zeroTangle {β : Type*} (t b : β) :
    HasColouring zeroTangle (capEnds t b) := by
  refine ⟨Sum.elim (fun d => d.1.elim0) (capEnds t b),
    ⟨?_, fun c => c.elim0, fun c => c.elim0⟩, fun _ => rfl⟩
  rintro (⟨c, -⟩ | k | k)
  · exact c.elim0
  all_goals fin_cases k <;> rfl

/-- The crossingless tangle with vertical arcs is coloured by the colours of its two arcs. -/
theorem hasColouring_inftyTangle {β : Type*} (l r : β) :
    HasColouring inftyTangle (sideEnds l r) := by
  refine ⟨Sum.elim (fun d => d.1.elim0) (sideEnds l r),
    ⟨?_, fun c => c.elim0, fun c => c.elim0⟩, fun _ => rfl⟩
  rintro (⟨c, -⟩ | k | k)
  · exact c.elim0
  all_goals fin_cases k <;> rfl

/-- A twist keeps a linked tangle linked. -/
theorem IsLinked.twist (h : IsLinked T) (pos : Bool) :
    IsLinked (hTwist pos T) ∧ IsLinked (leftTwist pos T) ∧ IsLinked (vTwist pos T) ∧
      IsLinked (bottomTwist pos T) :=
  ⟨.addCrossing (.inl h) (by decide) (by decide) (by decide) (by decide),
    .addCrossing (.inl h) (by decide) (by decide) (by decide) (by decide),
    .addCrossing (.inl h) (by decide) (by decide) (by decide) (by decide),
    .addCrossing (.inl h) (by decide) (by decide) (by decide) (by decide)⟩

/-- A horizontal twist links horizontal arcs, a vertical one vertical arcs. -/
theorem isLinked_twist_crossingless (pos : Bool) :
    IsLinked (hTwist pos zeroTangle) ∧ IsLinked (leftTwist pos zeroTangle) ∧
      IsLinked (vTwist pos inftyTangle) ∧ IsLinked (bottomTwist pos inftyTangle) :=
  ⟨.addCrossing (.inr ⟨rfl, rfl, by decide⟩) (by decide) (by decide) (by decide) (by decide),
    .addCrossing (.inr ⟨rfl, rfl, by decide⟩) (by decide) (by decide) (by decide) (by decide),
    .addCrossing (.inr ⟨rfl, rfl, by decide⟩) (by decide) (by decide) (by decide) (by decide),
    .addCrossing (.inr ⟨rfl, rfl, by decide⟩) (by decide) (by decide) (by decide) (by decide)⟩

/-- A band of two kinds of twists, each of which keeps a property that one of them gives. -/
theorem band_induction {P : TangleB.PD 2 2 → Prop} {f g : TangleB.PD 2 2 → TangleB.PD 2 2}
    (hf : ∀ X, P X → P (f X)) (hg : ∀ X, P X → P (g X)) {X : TangleB.PD 2 2} {i j : ℕ}
    (h : P X ∨ (0 < i + j ∧ P (f X) ∧ P (g X))) : P (f^[i] (g^[j] X)) := by
  have it : ∀ (u : TangleB.PD 2 2 → TangleB.PD 2 2), (∀ X, P X → P (u X)) →
      ∀ n X, P X → P (u^[n] X) := fun u hu n => by
    induction n with
    | zero => exact fun X h => h
    | succ n ih => exact fun X h => ih _ (hu _ h)
  rcases h with h | ⟨hpos, hfX, hgX⟩
  · exact it f hf i _ (it g hg j _ h)
  rcases j with - | j
  · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact it f hf i _ hfX
  · exact it f hf i _ (it g hg j _ hgX)

/-- The bands of a tangle of positive slope, the first one horizontal if `h` is true. -/
theorem bandDrawing_pos_aux : ∀ (l : List (ℕ × ℕ)) (h : Bool), l ≠ [] →
    (∀ b ∈ l, 0 < b.1 + b.2) →
    IsLinked (bandDrawing true h l) ∧ HasColouring (bandDrawing true h l) (sideEnds 0 1)
  | [], _, hl, _ => absurd rfl hl
  | (i, j) :: l, h, _, hb => by
    let P : TangleB.PD 2 2 → Prop := fun X => IsLinked X ∧ HasColouring X (sideEnds 0 1)
    have hm : ∀ {X}, P X → ∀ m n : ℕ, m ≠ n → HasColouring X (sideEnds m n) :=
      fun hX m n hmn => hX.2.sideEnds_of zero_ne_one hmn
    have ih : l = [] ∨ P (bandDrawing true (!h) l) := by
      by_cases hl : l = []
      exacts [.inl hl,
        .inr (bandDrawing_pos_aux l _ hl fun b hb' => hb b (List.mem_cons_of_mem _ hb'))]
    have hij : 0 < i + j := hb (i, j) (List.mem_cons_self ..)
    cases h
    · refine band_induction (P := P)
        (fun X hX => ⟨(hX.1.twist true).2.2.2, bottomTwist_sideEnds hX.2 zero_ne_one⟩)
        (fun X hX => ⟨(hX.1.twist true).2.2.1, vTwist_sideEnds hX.2 zero_ne_one⟩) ?_
      rcases ih with rfl | ih
      · exact .inr ⟨hij,
          ⟨(isLinked_twist_crossingless true).2.2.2,
            bottomTwist_sideEnds (hasColouring_inftyTangle 0 1) zero_ne_one⟩,
          ⟨(isLinked_twist_crossingless true).2.2.1,
            vTwist_sideEnds (hasColouring_inftyTangle 0 1) zero_ne_one⟩⟩
      · exact .inl ih
    · refine band_induction (P := P)
        (fun X hX => ⟨(hX.1.twist true).2.1,
          leftTwist_sideEnds (hm hX 2 1 (by decide)) (by decide)⟩)
        (fun X hX => ⟨(hX.1.twist true).1,
          hTwist_sideEnds (hm hX 0 2 (by decide)) (by decide)⟩) ?_
      rcases ih with rfl | ih
      · exact .inr ⟨hij,
          ⟨(isLinked_twist_crossingless true).2.1,
            leftTwist_sideEnds (hasColouring_zeroTangle 1 1) zero_ne_one⟩,
          ⟨(isLinked_twist_crossingless true).1,
            hTwist_sideEnds (hasColouring_zeroTangle 0 0) zero_ne_one⟩⟩
      · exact .inl ih

/-- The bands of a tangle of negative slope, the first one horizontal if `h` is true: top and
bottom get different colours, and also the same one if the first band is vertical and is not a
single crossing on vertical arcs. -/
theorem bandDrawing_neg_aux : ∀ (l : List (ℕ × ℕ)) (h : Bool), l ≠ [] →
    (∀ b ∈ l, 0 < b.1 + b.2) →
    IsLinked (bandDrawing false h l) ∧ HasColouring (bandDrawing false h l) (capEnds 0 1) ∧
      (h = false → (∀ b, l = [b] → 2 ≤ b.1 + b.2) →
        HasColouring (bandDrawing false h l) (capEnds 0 0))
  | [], _, hl, _ => absurd rfl hl
  | (i, j) :: l, h, _, hb => by
    let P : TangleB.PD 2 2 → Prop := fun X => IsLinked X ∧ HasColouring X (capEnds 0 1)
    let Q : TangleB.PD 2 2 → Prop := fun X => P X ∧ HasColouring X (capEnds 0 0)
    have hij : 0 < i + j := hb (i, j) (List.mem_cons_self ..)
    have ih : l = [] ∨ P (bandDrawing false (!h) l) := by
      by_cases hl : l = []
      · exact .inl hl
      · have := bandDrawing_neg_aux l (!h) hl fun b hb' => hb b (List.mem_cons_of_mem _ hb')
        exact .inr ⟨this.1, this.2.1⟩
    cases h
    · have hv : ∀ X, P X → Q (vTwist false X) := fun X hX =>
        ⟨⟨(hX.1.twist false).2.2.1, vTwist_capEnds (hX.2.capEnds_of (m := 2) (t := 1)
          zero_ne_one (by decide)) (by decide)⟩,
          vTwist_capEnds (hX.2.capEnds_of (m := 1) (t := 0) zero_ne_one (by decide)) (by decide)⟩
      have hw : ∀ X, P X → Q (bottomTwist false X) := fun X hX =>
        ⟨⟨(hX.1.twist false).2.2.2, bottomTwist_capEnds (hX.2.capEnds_of (m := 0) (t := 2)
          zero_ne_one (by decide)) (by decide)⟩,
          bottomTwist_capEnds (hX.2.capEnds_of (m := 0) (t := 1) zero_ne_one (by decide))
            (by decide)⟩
      have hv₀ : P (vTwist false inftyTangle) :=
        ⟨(isLinked_twist_crossingless false).2.2.1,
          vTwist_capEnds (m := 1) (b := 1) (hasColouring_inftyTangle 1 1) (by decide)⟩
      have hw₀ : P (bottomTwist false inftyTangle) :=
        ⟨(isLinked_twist_crossingless false).2.2.2,
          bottomTwist_capEnds (t := 0) (m := 0) (hasColouring_inftyTangle 0 0) (by decide)⟩
      have hP : P (bandDrawing false false ((i, j) :: l)) :=
        band_induction (P := P) (fun X hX => (hw X hX).1) (fun X hX => (hv X hX).1) <| by
          rcases ih with rfl | ih
          exacts [.inr ⟨hij, hw₀, hv₀⟩, .inl ih]
      refine ⟨hP.1, hP.2, fun _ h2 => ?_⟩
      have it : ∀ u : TangleB.PD 2 2 → TangleB.PD 2 2, (∀ X, P X → Q (u X)) →
          ∀ n X, P X → 0 < n → Q (u^[n] X) := fun u hu n => by
        induction n with
        | zero => exact fun X _ h => absurd h (lt_irrefl 0)
        | succ n ihn =>
          intro X hX _
          rcases Nat.eq_zero_or_pos n with rfl | hn
          exacts [hu X hX, ihn _ (hu X hX).1 hn]
      rcases ih with rfl | ih
      · have h2' : 2 ≤ i + j := h2 (i, j) rfl
        rcases j with - | j
        · obtain ⟨i, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
          exact (it _ hw i _ hw₀ (by omega)).2
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact (it _ hw i _ hv₀ (by omega)).2
        · exact (band_induction (P := Q) (i := i) (j := 0) (fun X hX => hw X hX.1)
            (fun X hX => hv X hX.1) (.inl (it _ hv j _ hv₀ hj))).2
      · rcases Nat.eq_zero_or_pos j with rfl | hj
        · exact (it _ hw i _ ih (by omega)).2
        · exact (band_induction (P := Q) (i := i) (j := 0) (fun X hX => hw X hX.1)
            (fun X hX => hv X hX.1) (.inl (it _ hv j _ ih hj))).2
    · have hP : P (bandDrawing false true ((i, j) :: l)) := by
        refine band_induction (P := P)
          (fun X hX => ⟨(hX.1.twist false).2.1, leftTwist_capEnds hX.2 zero_ne_one⟩)
          (fun X hX => ⟨(hX.1.twist false).1, hTwist_capEnds hX.2 zero_ne_one⟩) ?_
        rcases ih with rfl | ih
        · exact .inr ⟨hij,
            ⟨(isLinked_twist_crossingless false).2.1,
              leftTwist_capEnds (hasColouring_zeroTangle 0 1) zero_ne_one⟩,
            ⟨(isLinked_twist_crossingless false).1,
              hTwist_capEnds (hasColouring_zeroTangle 0 1) zero_ne_one⟩⟩
        · exact .inl ih
      exact ⟨hP.1, hP.2, fun h => Bool.noConfusion h⟩

/-- The sign of a band's entries. -/
def bandSign (pos : Bool) : ℤ := if pos then 1 else -1

/-- A continued fraction of entries of one sign has a value of that sign. -/
theorem fraction_sign (pos : Bool) : ∀ l : List (ℕ × ℕ), l ≠ [] → (∀ b ∈ l, 0 < b.1 + b.2) →
    0 < bandSign pos * (fraction (bandEntries pos l)).1 * (fraction (bandEntries pos l)).2
  | [], h, _ => absurd rfl h
  | (i, j) :: l, _, hb => by
    have hij : (1 : ℤ) ≤ ((i + j : ℕ) : ℤ) := by exact_mod_cast hb (i, j) (List.mem_cons_self ..)
    by_cases hl : l = []
    · subst hl
      cases pos <;> simp [bandSign, bandEntries, fraction] at hij ⊢ <;> omega
    have ih := fraction_sign pos l hl fun b hb' => hb b (List.mem_cons_of_mem _ hb')
    have key : bandEntries pos ((i, j) :: l) =
        (bandSign pos * ((i + j : ℕ) : ℤ)) :: bandEntries pos l := by
      cases pos <;> simp [bandSign, bandEntries]
    rw [key]
    simp only [fraction]
    have hs : bandSign pos * bandSign pos = 1 := by cases pos <;> rfl
    have expand : bandSign pos * (bandSign pos * ((i + j : ℕ) : ℤ) *
          (fraction (bandEntries pos l)).1 + (fraction (bandEntries pos l)).2) *
        (fraction (bandEntries pos l)).1 =
        ((i + j : ℕ) : ℤ) * (fraction (bandEntries pos l)).1 ^ 2 +
          bandSign pos * (fraction (bandEntries pos l)).1 *
            (fraction (bandEntries pos l)).2 := by
      linear_combination (((i + j : ℕ) : ℤ) * (fraction (bandEntries pos l)).1 ^ 2) * hs
    rw [expand]
    nlinarith [sq_nonneg (fraction (bandEntries pos l)).1]

/-- The bands of a slope that is not an integer: there are two or more, the inner ones are not a
single crossing, and the outer one is empty for a slope of absolute value below one. -/
theorem shape_of_isConstantSignBands {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l)
    (hq : q.den ≠ 1) :
    ∃ b₀ l', l = b₀ :: l' ∧ l' ≠ [] ∧ (∀ b ∈ l', 0 < b.1 + b.2) ∧
      (∀ b, l' = [b] → 2 ≤ b.1 + b.2) ∧ (|q| < 1 → b₀.1 + b₀.2 = 0) := by
  obtain ⟨ht, hd, hv⟩ := h
  set pos := decide (0 < q)
  have hint : ∀ z : ℤ, q ≠ (z : ℚ) := fun z hz => hq (by rw [hz, Rat.den_intCast])
  rcases l with - | ⟨b₀, l'⟩
  · simp [bandEntries, fraction] at hd
  simp only [List.tail_cons] at ht
  have key : bandEntries pos (b₀ :: l') =
      (bandSign pos * ((b₀.1 + b₀.2 : ℕ) : ℤ)) :: bandEntries pos l' := by
    cases pos <;> simp [bandSign, bandEntries]
  rw [key] at hv hd
  simp only [fraction] at hv hd
  have hl' : l' ≠ [] := by
    rintro rfl
    refine hint (bandSign pos * ((b₀.1 + b₀.2 : ℕ) : ℤ)) ?_
    rw [← hv]
    simp [bandEntries, fraction]
  refine ⟨b₀, l', rfl, hl', ht, fun b hb => ?_, fun habs => ?_⟩
  · by_contra h2
    have hb1 : b.1 + b.2 = 1 := by
      have := ht b (hb ▸ List.mem_singleton_self b)
      omega
    refine hint (bandSign pos * ((b₀.1 + b₀.2 : ℕ) : ℤ) + bandSign pos) ?_
    have he : bandEntries pos [b] = [bandSign pos] := by
      cases pos <;> simp [bandSign, bandEntries] <;> omega
    rw [← hv, hb, he]
    cases pos <;> simp [bandSign, fraction] <;> ring
  by_contra h0
  have hs := fraction_sign pos l' hl' ht
  set P := (fraction (bandEntries pos l')).1
  set Q := (fraction (bandEntries pos l')).2
  set a := ((b₀.1 + b₀.2 : ℕ) : ℤ)
  have ha : (1 : ℚ) ≤ (a : ℚ) := by
    have : (1 : ℤ) ≤ a := by simp only [a]; omega
    exact_mod_cast this
  have hP : (P : ℚ) ≠ 0 := by exact_mod_cast hd
  have hrat : (0 : ℚ) < (bandSign pos : ℚ) * (Q / P) := by
    have h' : (0 : ℚ) < (bandSign pos : ℚ) * P * Q := by exact_mod_cast hs
    have e : (bandSign pos : ℚ) * (Q / P) = (bandSign pos : ℚ) * P * Q / (P * P) := by
      field_simp
    rw [e]
    exact div_pos h' (mul_self_pos.2 hP)
  have hq' : q = (bandSign pos : ℚ) * a + Q / P := by
    rw [← hv]
    push_cast
    field_simp
  rw [abs_lt, hq'] at habs
  cases hpos : pos <;> rw [hpos] at habs hrat <;> simp [bandSign] at habs hrat <;> linarith

/-- **A tangle of positive slope that is not an integer.** -/
theorem bandDrawing_pos {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l) (hq : q.den ≠ 1)
    (hpos : 0 < q) :
    IsLinked (bandDrawing (decide (0 < q)) true l) ∧
      HasColouring (bandDrawing (decide (0 < q)) true l) (sideEnds 0 1) := by
  obtain ⟨⟨i, j⟩, l', rfl, hl', ht, -, -⟩ := shape_of_isConstantSignBands h hq
  rw [decide_eq_true hpos]
  exact band_induction (P := fun X => IsLinked X ∧ HasColouring X (sideEnds 0 1))
    (fun X hX => ⟨(hX.1.twist true).2.1, leftTwist_sideEnds
      (hX.2.sideEnds_of (m := 2) (t := 1) zero_ne_one (by decide)) (by decide)⟩)
    (fun X hX => ⟨(hX.1.twist true).1, hTwist_sideEnds
      (hX.2.sideEnds_of (m := 0) (t := 2) zero_ne_one (by decide)) (by decide)⟩)
    (.inl (bandDrawing_pos_aux l' false hl' ht))

/-- **A tangle of negative slope of absolute value below one that is not an integer.** -/
theorem bandDrawing_neg {q : ℚ} {l : List (ℕ × ℕ)} (h : IsConstantSignBands q l) (hq : q.den ≠ 1)
    (hneg : ¬ 0 < q) (habs : |q| < 1) :
    IsLinked (bandDrawing (decide (0 < q)) true l) ∧
      HasColouring (bandDrawing (decide (0 < q)) true l) (capEnds 0 0) := by
  obtain ⟨⟨i, j⟩, l', rfl, hl', ht, h2, h0⟩ := shape_of_isConstantSignBands h hq
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by
    have := h0 habs
    simp only at this
    omega
  rw [decide_eq_false hneg]
  obtain ⟨h₁, -, h₃⟩ := bandDrawing_neg_aux l' false hl' ht
  exact ⟨h₁, h₃ rfl h2⟩

end Diagram.Montesinos
