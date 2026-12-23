/-
Moves of rows of one colour carrying twists of intervals to twists of intervals.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Intervals
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.Regroup

/-!
# Intervals carried by moves of rows

A move of rows carries the first `t` letters to the first `t'` when it carries the twist of the one
segment to that of the other, also with a letter in front.  This is kept by composites and by a
letter in front, so behind the ends of the newest pairs such a move carries the intervals which end
there to the intervals which end where it says, and keeps those of the ends.

## Main definitions

* `Push.CarriesFirst`: first letters carried to first letters.
* `Push.rowBehind`: an automorphism of a row behind the newest ends.

## Main results

* `Push.carriesFirst_merge`, `Push.carriesFirst_exchange`, `Push.carriesFirst_unit`: the moves of
  layers.
* `Push.rowLift_intervalTwist`, `Push.rowLift_intervalTwist_ends`: the intervals behind ends.
-/

universe o w v u₁ u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

section Generic

variable {M : Type u₁} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {q : ℕ} {c : Fin q}
  {μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c)}
  {σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d)}
  {θ : Aut (𝟙 a)}

variable (μ σ θ) in
/-- A move carries the first `t` letters to the first `t'`, also behind a further letter. -/
structure CarriesFirst {L L' : List PUnit.{o + 1}} (ν : Move (row m i c L') (row m i c L))
    (t t' : ℕ) : Prop where
  /-- The segments themselves. -/
  pull : ν.pull (intervalTwist m i c μ σ θ L' 0 t) = intervalTwist m i c μ σ θ L 0 t'
  /-- The segments with a letter in front. -/
  lift : (ν.lift (p := Forest.act m q c)).pull
      (intervalTwist m i c μ σ θ (PUnit.unit :: L') 0 (t + 1)) =
    intervalTwist m i c μ σ θ (PUnit.unit :: L) 0 (t' + 1)

/-- No letter is a trivial segment. -/
@[simp]
theorem intervalTwist_zero (L : List PUnit.{o + 1}) (s : ℕ) :
    intervalTwist m i c μ σ θ L s 0 = 1 := by
  cases L <;> rfl

/-- A segment over a letter is merged from the segment behind it. -/
theorem intervalTwist_merge (L : List PUnit.{o + 1}) (t : ℕ) :
    intervalTwist m i c μ σ θ (PUnit.unit :: PUnit.unit :: L) 0 (t + 2) =
      (Move.merge (row m i c L) (μ c)).pull
        (intervalTwist m i c μ σ θ (PUnit.unit :: L) 0 (t + 1)) :=
  headSegment_cons_self c PUnit.unit L (constNest c L) t

variable {L L' L'' : List PUnit.{o + 1}}

/-- Every move carries no letter to no letter. -/
theorem CarriesFirst.zero (ν : Move (row m i c L') (row m i c L)) :
    CarriesFirst μ σ θ ν 0 0 := by
  refine ⟨by simp, ?_⟩
  simp only [intervalTwist, headSegment]
  exact Move.pull_lift_letterLoop ν θ

/-- Composites compose. -/
theorem CarriesFirst.comp {μ₁ : Move (row m i c L'') (row m i c L')}
    {ν : Move (row m i c L') (row m i c L)} {t t' t'' : ℕ}
    (h₁ : CarriesFirst μ σ θ μ₁ t'' t') (h₂ : CarriesFirst μ σ θ ν t' t) :
    CarriesFirst μ σ θ (μ₁.comp ν) t'' t :=
  ⟨by rw [Move.pull_comp, h₁.pull, h₂.pull], by rw [Move.pull_lift_comp, h₁.lift, h₂.lift]⟩

/-- A letter in front lengthens both segments. -/
theorem CarriesFirst.behind (hs : HasSegmentLaws m c θ (μ c) (σ c c))
    {ν : Move (row m i c L') (row m i c L)} {t t' : ℕ} (h : CarriesFirst μ σ θ ν t t') :
    CarriesFirst μ σ θ (L := PUnit.unit :: L) (L' := PUnit.unit :: L') ν.lift (t + 1) (t' + 1) := by
  refine ⟨h.lift, ?_⟩
  rw [intervalTwist_merge, intervalTwist_merge]
  exact (hs.merge_natural ν _).trans (congrArg _ h.lift)

/-- Agreeing moves carry alike. -/
theorem CarriesFirst.congr {ν ν' : Move (row m i c L') (row m i c L)} {t t' : ℕ}
    (h : CarriesFirst μ σ θ ν t t') (e : Move.Agrees ν' ν) : CarriesFirst μ σ θ ν' t t' :=
  ⟨by rw [e.pull_eq, h.pull], by rw [e.lift.pull_eq, h.lift]⟩

/-- The move which changes nothing keeps segments. -/
theorem carriesFirst_refl (L : List PUnit.{o + 1}) (t : ℕ) :
    CarriesFirst μ σ θ (Move.refl (row m i c L)) t t :=
  ⟨Move.pull_refl _ _, by
    rw [(Move.agrees_lift_refl (p := Forest.act m q c) (row m i c L)).pull_eq]
    exact Move.pull_refl _ _⟩

/-- A merge at the head puts a letter into the segments. -/
theorem carriesFirst_merge (hs : HasSegmentLaws m c θ (μ c) (σ c c)) (L : List PUnit.{o + 1})
    (t : ℕ) :
    CarriesFirst μ σ θ (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: L)
      (Move.merge (row m i c L) (μ c)) (t + 1) (t + 2) := by
  refine ⟨(intervalTwist_merge L t).symm, ?_⟩
  rw [intervalTwist_merge, intervalTwist_merge, intervalTwist_merge]
  exact hs.merge_assoc (row m i c L) _

/-- An exchange absorbed by the merge keeps the segments through both letters. -/
theorem carriesFirst_exchange (hs : HasSegmentLaws m c θ (μ c) (σ c c))
    {σ₀ : Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c) (Forest.act m q c)}
    {L : List PUnit.{o + 1}}
    (ha : Move.Agrees ((Move.merge (row m i c L) (μ c)).comp (Move.exchange (row m i c L) σ₀))
      (Move.merge (row m i c L) (μ c))) (t : ℕ) :
    CarriesFirst μ σ θ (L := PUnit.unit :: PUnit.unit :: L) (L' := PUnit.unit :: PUnit.unit :: L)
      (Move.exchange (row m i c L) σ₀) (t + 2) (t + 2) := by
  refine ⟨?_, ?_⟩
  · rw [intervalTwist_merge, ← Move.pull_comp, ha.pull_eq]
  · rw [intervalTwist_merge, intervalTwist_merge]
    exact (congrArg _ (hs.merge_assoc (row m i c L) _).symm).trans
      ((Move.pull_lift_comp _ _ _).symm.trans
        ((congrFun (congrArg DFunLike.coe ha.lift.pull_eq) _).trans
          (hs.merge_assoc (row m i c L) _)))

/-- A cup at the head forgets the letter. -/
theorem carriesFirst_unit
    {υ : (c : Fin q) → (Forest.cupHead i (Forest.slots a q) ≫ Forest.act m q c ≅ 𝟙 _)}
    (hu : HasUnitLaws m i μ σ υ θ) (L : List PUnit.{o + 1}) :
    CarriesFirst μ σ θ (L := L) (L' := PUnit.unit :: L) (Move.unit (υ c) (row m i c L)) 1 0 := by
  refine ⟨?_, ?_⟩
  · simp only [intervalTwist_zero, intervalTwist, headSegment]
    exact hu.unit_letterLoop c _
  · rw [intervalTwist_merge]
    exact hu.lift_unit_merge c _ _

end Generic

open MappingClass

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- An automorphism of a row, behind the newest ends. -/
def rowBehind : (g : ℕ) → (L : List PUnit.{u + 1}) →
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L) →*
      Aut (row D.mul D.unit (0 : Fin (q + 1)) (newestEnds q g L))
  | 0, _ => MonoidHom.id _
  | g + 1, L => (rowBehind g (PUnit.unit :: PUnit.unit :: L)).comp
      ((behindLetter (Forest.act D.mul (q + 1) 0) _).comp
        (behindLetter (Forest.act D.mul (q + 1) 0) _))

/-- The twist of an interval of a row of the newest colour. -/
abbrev newestInterval (L : List PUnit.{u + 1}) (s t : ℕ) :
    Aut (row D.mul D.unit (0 : Fin (q + 1)) L) :=
  intervalTwist D.mul D.unit 0 (Forest.merge D.mul D.assoc (q + 1))
    (Forest.pass D.mul D.assoc D.braid (q + 1)) D.twist L s t

/-- A move of rows carries the first letters of the newest colour. -/
abbrev CarriesNewest {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    (t t' : ℕ) : Prop :=
  CarriesFirst (Forest.merge D.mul D.assoc (q + 1))
    (Forest.pass D.mul D.assoc D.braid (q + 1)) D.twist ν t t'

variable {D}

/-- Intervals behind the newest ends are intervals. -/
theorem rowBehind_intervalTwist : ∀ (g : ℕ) (L : List PUnit.{u + 1}) (s t : ℕ),
    rowBehind D (q := q) g L (newestInterval D L s t) =
      newestInterval D (newestEnds q g L) (2 * g + s) (2 * g + t)
  | 0, L, s, t => by
    show newestInterval D L s t = newestInterval D L _ _
    rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add]
  | g + 1, L, s, t => by
    refine (rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: L) (s + 2) (t + 2)).trans ?_
    rw [show 2 * g + (s + 2) = 2 * (g + 1) + s by omega,
      show 2 * g + (t + 2) = 2 * (g + 1) + t by omega]
    rfl

/-- An automorphism behind the ends is carried by the move behind them. -/
theorem rowLift_rowBehind : ∀ (g : ℕ) {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    (x : Aut (row D.mul D.unit (0 : Fin (q + 1)) L')),
    (rowLift D g ν).pull (rowBehind D g L' x) = rowBehind D g L (ν.pull x)
  | 0, _, _, _, _ => rfl
  | g + 1, L, L', ν, _ =>
    (rowLift_rowBehind g (L := PUnit.unit :: PUnit.unit :: L)
      (L' := PUnit.unit :: PUnit.unit :: L') ν.lift.lift _).trans
      (congrArg _ ((Move.pull_lift _ _).trans (congrArg _ (Move.pull_lift _ _))))

variable (hl : HasPlanarColourLaws D (q + 1))
include hl

/-- **Intervals which end behind the ends end where the move says.** -/
theorem rowLift_intervalTwist : ∀ (g : ℕ) {L L' : List PUnit.{u + 1}}
    {ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L)}
    {t t' : ℕ}, CarriesNewest D ν t t' → ∀ {s : ℕ}, s ≤ 2 * g →
      (rowLift D g ν).pull (newestInterval D (newestEnds q g L') s (2 * g + t)) =
        newestInterval D (newestEnds q g L) s (2 * g + t')
  | 0, L, L', ν, t, t', h, s, hs => by
    obtain rfl : s = 0 := Nat.le_zero.1 hs
    rw [Nat.mul_zero, Nat.zero_add, Nat.zero_add]
    exact h.pull
  | g + 1, L, L', ν, t, t', h, s, hs => by
    have h₁ := h.behind (hl.self 0)
    have h₂ := h₁.behind (hl.self 0)
    rcases (show s ≤ 2 * g ∨ s = 2 * g + 1 ∨ s = 2 * g + 2 by omega) with hs' | rfl | rfl
    · rw [show 2 * (g + 1) + t = 2 * g + (t + 1 + 1) by omega,
        show 2 * (g + 1) + t' = 2 * g + (t' + 1 + 1) by omega]
      exact rowLift_intervalTwist g h₂ hs'
    · rw [show 2 * (g + 1) + t = 2 * g + (t + 1 + 1) by omega,
        show 2 * (g + 1) + t' = 2 * g + (t' + 1 + 1) by omega]
      show (rowLift D g ν.lift.lift).pull
          (newestInterval D (newestEnds q g (PUnit.unit :: PUnit.unit :: L')) _ _) =
        newestInterval D (newestEnds q g (PUnit.unit :: PUnit.unit :: L)) _ _
      rw [← rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: L') 1 (t + 1 + 1),
        ← rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: L) 1 (t' + 1 + 1)]
      refine (rowLift_rowBehind g (L := PUnit.unit :: PUnit.unit :: L)
        (L' := PUnit.unit :: PUnit.unit :: L') ν.lift.lift _).trans (congrArg _ ?_)
      exact (Move.pull_lift _ _).trans (congrArg _ h₁.pull)
    · rw [show 2 * (g + 1) + t = 2 * g + (t + 1 + 1) by omega,
        show 2 * (g + 1) + t' = 2 * g + (t' + 1 + 1) by omega]
      show (rowLift D g ν.lift.lift).pull
          (newestInterval D (newestEnds q g (PUnit.unit :: PUnit.unit :: L')) _ _) =
        newestInterval D (newestEnds q g (PUnit.unit :: PUnit.unit :: L)) _ _
      rw [← rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: L') 2 (t + 1 + 1),
        ← rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: L) 2 (t' + 1 + 1)]
      refine (rowLift_rowBehind g (L := PUnit.unit :: PUnit.unit :: L)
        (L' := PUnit.unit :: PUnit.unit :: L') ν.lift.lift _).trans (congrArg _ ?_)
      exact (Move.pull_lift _ _).trans (congrArg _ ((Move.pull_lift _ _).trans
        (congrArg _ h.pull)))

/-- **Intervals of the ends are kept.** -/
theorem rowLift_intervalTwist_ends : ∀ (g : ℕ) {L L' : List PUnit.{u + 1}}
    (ν : Move (row D.mul D.unit (0 : Fin (q + 1)) L') (row D.mul D.unit (0 : Fin (q + 1)) L))
    {s t : ℕ}, s ≤ t → t ≤ 2 * g →
      (rowLift D g ν).pull (newestInterval D (newestEnds q g L') s t) =
        newestInterval D (newestEnds q g L) s t
  | 0, L, L', ν, s, t, hs, ht => by
    obtain rfl : t = 0 := Nat.le_zero.1 ht
    exact (congrArg _ (intervalTwist_zero _ _)).trans
      ((map_one _).trans (intervalTwist_zero _ _).symm)
  | g + 1, L, L', ν, s, t, hs, ht => by
    rcases (show t ≤ 2 * g ∨ t = 2 * g + 1 ∨ t = 2 * g + 2 by omega) with ht' | rfl | rfl
    · exact rowLift_intervalTwist_ends g (L := PUnit.unit :: PUnit.unit :: L)
        (L' := PUnit.unit :: PUnit.unit :: L') ν.lift.lift hs ht'
    · rcases (show s ≤ 2 * g ∨ s = 2 * g + 1 by omega) with hs' | rfl
      · exact rowLift_intervalTwist hl g (L := PUnit.unit :: PUnit.unit :: L)
          (L' := PUnit.unit :: PUnit.unit :: L') (ν := ν.lift.lift)
          ((CarriesFirst.zero (L := PUnit.unit :: L) (L' := PUnit.unit :: L') ν.lift).behind
            (hl.self 0)) hs'
      · show (rowLift D g ν.lift.lift).pull
            (newestInterval D (newestEnds q g (PUnit.unit :: PUnit.unit :: L')) _ (2 * g + 1)) =
          newestInterval D (newestEnds q g (PUnit.unit :: PUnit.unit :: L)) _ (2 * g + 1)
        rw [← rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: L') 1 1,
          ← rowBehind_intervalTwist g (PUnit.unit :: PUnit.unit :: L) 1 1]
        refine (rowLift_rowBehind g (L := PUnit.unit :: PUnit.unit :: L)
          (L' := PUnit.unit :: PUnit.unit :: L') ν.lift.lift _).trans (congrArg _ ?_)
        exact (Move.pull_lift _ _).trans (congrArg _
          (CarriesFirst.zero (L := PUnit.unit :: L) (L' := PUnit.unit :: L') ν.lift).pull)
    · exact rowLift_intervalTwist hl (g + 1) (t := 0) (t' := 0) (CarriesFirst.zero ν) hs

end BordismPresentation.Push
