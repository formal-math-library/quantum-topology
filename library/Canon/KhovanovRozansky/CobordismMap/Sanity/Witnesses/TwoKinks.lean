import Canon.KhovanovRozansky.CobordismMap

/-!
# A strand with two kinks

The closed strand with two kinks has two crossings, a loop at each and two segments between them.
With both crossings, one loop and one of the segments inside, the numbers inside are those of a
bigon, for the tests of the maps assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

/-- A closed strand with two kinks, one after the other. -/
abbrev twoKinks : Σ P : Diagram.PD, P.Orientation :=
  ⟨@Diagram.PD.mk 2 (fun d => (if d.2.val < 2 then d.1 else 1 - d.1, 1 - d.2)) (by decide)
      (by decide) (Diagram.PD.overOfOdd (fun _ => true)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 0 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩⟩

/-- The segment of the mark starts at the first crossing. -/
def startsAtFirst : (minimalMarking twoKinks).MarkVar → Bool
  | .inr (.inl ⟨⟨.inl d, _⟩, _⟩) => d.1.val == 0
  | _ => false

/-- Inside are both crossings, the loop of the first kink and the segment from there to the
second. -/
def twoKinksMatching : DiscMatching twoKinks twoKinks :=
  ⟨minimalMarking _, minimalMarking _, ⊥, PEquiv.ofSet {x | startsAtFirst x = false}⟩

theorem twoKinks_marks (x : (minimalMarking twoKinks).MarkVar) :
    twoKinksMatching.marks x = none ↔ startsAtFirst x = true := by
  change PEquiv.ofSet {x | startsAtFirst x = false} x = none ↔ _
  cases h : startsAtFirst x <;> simp [PEquiv.ofSet, h]

/-- The two marks inside. -/
def insideMark (i : Fin 2) : (minimalMarking twoKinks).MarkVar :=
  (minimalMarking twoKinks).markAt ((0 : Fin 2), ![0, 3] i)

theorem exists_insideMark : ∀ x, startsAtFirst x = true → ∃ i, insideMark i = x := by
  rintro (p | ⟨⟨⟨c, j⟩ | p, hd⟩, r⟩ | ⟨l, r⟩) h
  · exact isEmptyElim p
  · have key : ∀ (c : Fin 2) (j : ZMod 4), (c.val == 0) = true →
        (linkOrientation twoKinks.1 twoKinks.2).out (.inl (c, j)) = true →
        c = 0 ∧ (j = 0 ∨ j = 3) := by decide +kernel
    obtain ⟨rfl, rfl | rfl⟩ := key c j h hd <;>
      obtain rfl : r = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  · exact isEmptyElim p
  · exact l.elim0

/-- Inside are two crossings, no arc and two marks. -/
theorem hasInside_twoKinks : twoKinksMatching.HasInside 2 0 2 := by
  have hmem : ∀ i, startsAtFirst (insideMark i) = true := by decide +kernel
  have hloc : ∀ i j, twoKinksMatching.marking.markLocation (insideMark i) =
      twoKinksMatching.marking.markLocation (insideMark j) → i = j := by decide +kernel
  exact ⟨(Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans (Nat.card_fin _),
    Nat.card_eq_zero.2 (.inl ⟨fun x => Fin.elim0 (α := False) (Fin.cast (by decide +kernel) x.1)⟩),
    (Nat.card_congr (Equiv.ofBijective
      (fun i : Fin 2 => (⟨insideMark i, (twoKinks_marks _).2 (hmem i)⟩ :
        {x // twoKinksMatching.marks x = none}))
      ⟨fun i j h => hloc i j (congrArg (fun x => twoKinksMatching.marking.markLocation x.1) h),
        fun x => (exists_insideMark x.1 ((twoKinks_marks _).1 x.2)).imp
          fun _ h => Subtype.ext h⟩)).symm.trans (Nat.card_fin 2)⟩

end KhovanovRozansky.Test

end
