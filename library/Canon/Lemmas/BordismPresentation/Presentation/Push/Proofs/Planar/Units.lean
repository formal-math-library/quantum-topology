/-
A cup keeps the twists of segments of coloured letters.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Planar.SegmentExchange

/-!
# Cups at letters

A cup at a letter forgets it, its loop becomes trivial, and merged into a segment it leaves the
segment without that letter.  So a cup keeps the twists of segments.

## Main definitions

* `Push.Move.unit`: the cup at the first letter.
* `Push.HasUnitLaws`: the laws of cups used.

## Main results

* `Push.HasUnitLaws.isSegmentStable_unit`.
-/

universe o w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}

/-- A cup at the first letter, absorbed by its action. -/
def Move.unit {X Y : M} {p : tensorObj a X ⟶ X} {i : SymmetricMonoidalBicategoryData.unit ⟶ a}
    (l : Forest.cupHead i X ≫ p ≅ 𝟙 X) (f : Y ⟶ X) : Move (cons p f) f where
  map := Forest.cupHead i Y
  iso := (α_ _ _ _).symm ≪≫ whiskerRightIso (Forest.cupHeadNat i f).symm _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ l ≪≫ ρ_ _

variable (m : tensorObj a a ⟶ a) (i : SymmetricMonoidalBicategoryData.unit ⟶ a) {q : ℕ}
  (μ : (c : Fin q) → Forest.Carries (Forest.pantsHead m (Forest.slots a q)) (Forest.act m q c)
    (Forest.act m q c))
  (σ : (c d : Fin q) → Forest.Carries (Forest.shift (Forest.act m q c)) (Forest.act m q c)
    (Forest.act m q d))
  (υ : (c : Fin q) → (Forest.cupHead i (Forest.slots a q) ≫ Forest.act m q c ≅ 𝟙 _))
  (θ : Aut (𝟙 a))

/-- The laws of cups which keep the twists of segments. -/
structure HasUnitLaws : Prop where
  /-- A cup carries what is behind its letter to itself. -/
  unit_behind (c : Fin q) {Y : M} (f : Y ⟶ Forest.slots a q) (x : Aut f) :
    (Move.unit (υ c) f).pull (behindLetter (Forest.act m q c) f x) = x
  /-- A cup kills the loop of its letter. -/
  unit_letterLoop (c : Fin q) {Y : M} (f : Y ⟶ Forest.slots a q) :
    (Move.unit (υ c) f).pull (letterLoop (Forest.act m q c) f θ) = 1
  /-- A cup merged into a letter from the left disappears. -/
  unit_merge (c : Fin q) {Y : M} (f : Y ⟶ Forest.slots a q)
    (x : Aut (cons (Forest.act m q c) f)) :
    (Move.unit (υ c) (cons _ f)).pull ((Move.merge f (μ c)).pull x) = x
  /-- A cup merged into a letter from the right disappears. -/
  lift_unit_merge (c : Fin q) {Y : M} (f : Y ⟶ Forest.slots a q)
    (x : Aut (cons (Forest.act m q c) f)) :
    ((Move.unit (υ c) f).lift).pull ((Move.merge f (μ c)).pull x) = x
  /-- A cup behind a letter of another colour is a cup before it, exchanged. -/
  unit_exchange {c d : Fin q} (h : c ≠ d) {Y : M} (f : Y ⟶ Forest.slots a q)
    (x : Aut (cons (Forest.act m q c) (cons (Forest.act m q d) f))) :
    ((Move.unit (υ c) f).lift).pull ((Move.exchange f (σ d c)).pull x) =
      (Move.unit (υ c) (cons _ f)).pull x

variable {m i μ σ υ θ}

/-- A cup at the first letter of a segment leaves the twist of the rest. -/
theorem HasUnitLaws.pull_headSegment_mem (hu : HasUnitLaws m i μ σ υ θ)
    (hl : HasColourLaws m μ σ θ) (c : Fin q) :
    ∀ (L : List PUnit.{o + 1}) (cs : NestColouring q L) (j : ℕ),
      (Move.unit (υ c) (Forest.openForest m i q cs)).pull (headSegment m i c μ σ θ L cs j) ∈
        segmentSubgroup m i μ σ θ L cs
  | L, cs, 0 => by
    rw [headSegment, hu.unit_letterLoop]
    exact one_mem _
  | [], _, j + 1 => by
    rw [headSegment, map_one]
    exact one_mem _
  | x :: L, (d, cs), j + 1 => by
    cases x
    by_cases h : d = c
    · cases h
      rw [headSegment_cons_self, hu.unit_merge]
      exact headSegment_mem _ L cs j
    · rw [headSegment_cons_ne h, ← hu.unit_exchange (Ne.symm h),
        hl.pull_exchange_exchange (Ne.symm h), Move.pull_lift]
      exact behindLetter_mem _ (hu.pull_headSegment_mem hl c L cs (j + 1))

/-- **A cup keeps the twists of segments.** -/
theorem HasUnitLaws.isSegmentStable_unit (hu : HasUnitLaws m i μ σ υ θ)
    (hl : HasColourLaws m μ σ θ) (x : PUnit.{o + 1}) (c : Fin q) (L : List PUnit.{o + 1})
    (cs : NestColouring q L) :
    IsSegmentStable m i μ σ θ (L := L) (L' := x :: L) cs (c, cs)
      (Move.unit (υ c) (Forest.openForest m i q cs)) := by
  cases x
  constructor
  · rw [Subgroup.map_le_iff_le_comap, segmentSubgroup]
    refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
    · rintro _ ⟨g, hg, rfl⟩
      rw [Subgroup.mem_comap, hu.unit_behind]
      exact hg
    · rintro _ ⟨j, rfl⟩
      exact hu.pull_headSegment_mem hl c L cs j
  · rintro d (_ | j)
    · rw [headSegment, Move.pull_lift_letterLoop]
      exact letterLoop_mem PUnit.unit L cs
    · by_cases hd : c = d
      · cases hd
        rw [headSegment_cons_self, hu.lift_unit_merge]
        exact headSegment_mem PUnit.unit L cs j
      · rw [headSegment_cons_ne hd, hu.unit_exchange hd, hu.unit_behind]
        exact headSegment_mem PUnit.unit L cs (j + 1)

end BordismPresentation.Push
