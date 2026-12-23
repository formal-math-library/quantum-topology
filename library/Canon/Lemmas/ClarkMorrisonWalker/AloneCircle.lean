/-
A circle that the joins of a surface do not touch bounds a disc.
-/
import Canon.ClarkMorrisonWalker.StateSurface
import Canon.Lemmas.ClarkMorrisonWalker.Components

/-!
# A circle that is joined to nothing

Of a surface given by seams and joins, a circle without marks that is joined to nothing is alone on
its component, a disc.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.componentEuler_ofJoins_circle`.
-/

open Sum

namespace ClarkMorrisonWalker.DisorientedSurface

variable {S T : DisorientedSmoothing} {mate : EndMark S T → EndMark S T}
  (h : IsSeamPairing mate) {join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop}
  {P : BoundaryPiece S T (PairingSeam S T)}
  (hP : ∀ p q, JoinStep h.seamOf join p q → (p = P ↔ q = P))

include hP in
/-- A piece that no step leaves is alone in its region. -/
theorem regionOf_eq_iff_of_alone (p : BoundaryPiece S T (PairingSeam S T)) :
    (ofJoins h join).regionOf p = (ofJoins h join).regionOf P ↔ p = P := by
  refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
  have key : ∀ u v, Relation.EqvGen (JoinStep h.seamOf join) u v → (u = P ↔ v = P) := by
    intro u v huv
    induction huv with
    | rel u v huv => exact hP u v huv
    | refl u => rfl
    | symm u v _ ih => exact ih.symm
    | trans u v w _ _ ih ih' => exact ih.trans ih'
  exact (key p P (Quot.eqvGen_exact e)).2 rfl

include hP in
/-- The region of a piece that no step leaves is a disc. -/
theorem euler_of_alone : (ofJoins h join).euler ((ofJoins h join).regionOf P) = 1 := by
  show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ _) = 1
  have : Subsingleton ((ofJoins h join).BoundaryCurve ((ofJoins h join).regionOf P)) := ⟨fun x y =>
    Quot.induction_on₂ x y fun p q => congrArg _ (Subtype.ext
      (((regionOf_eq_iff_of_alone h hP _).1 p.2).trans
        ((regionOf_eq_iff_of_alone h hP _).1 q.2).symm))⟩
  have : Nonempty ((ofJoins h join).BoundaryCurve ((ofJoins h join).regionOf P)) :=
    ⟨Quot.mk _ ⟨P, rfl⟩⟩
  have hc : Nat.card ((ofJoins h join).BoundaryCurve ((ofJoins h join).regionOf P)) = 1 :=
    Nat.card_of_subsingleton (Classical.arbitrary _)
  exact (congrArg (fun n : ℕ => (2 : ℤ) - n) hc).trans rfl

omit hP P

/-- A circle without marks that no step leaves is the boundary of a component of Euler
characteristic one. -/
theorem componentEuler_ofJoins_circle (c : S.Circle ⊕ T.Circle)
    (hc : ∀ a b, join a b →
      a ≠ Sum.map inl inl c ∧ b ≠ Sum.map inl inl c) :
    (ofJoins h join).componentEuler ((ofJoins h join).endComp
      (Sum.map (fun c => Quot.mk _ (inl c)) (fun c => Quot.mk _ (inl c)) c)) = 1 := by
  let P : BoundaryPiece S T (PairingSeam S T) := Sum.elim inl (inr ∘ inl) c
  have hend : ∀ a, endPiece h.seamOf a = P → a = Sum.map inl inl c := by
    intro a ha
    rcases c with c | c <;> rcases a with (a | a) | (a | a) <;>
      simp_all [P, endPiece, sidePiece]
  have hP : ∀ p q, JoinStep h.seamOf join p q → (p = P ↔ q = P) := by
    rintro p q (hs | ⟨a, b, hab, rfl, rfl⟩)
    · rcases hs with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;> rcases c with c | c <;>
        simp [P, sidePiece]
    · exact ⟨fun e => absurd (hend a e) (hc a b hab).1,
        fun e => absurd (hend b e) (hc a b hab).2⟩
  have hside : ∀ z b, (ofJoins h join).regionOf (inr (inr (z, b))) ≠ (ofJoins h join).regionOf P :=
    fun z b e => by
      have := (regionOf_eq_iff_of_alone h hP _).1 e
      rcases c with c | c
      · exact inr_ne_inl this
      · exact inr_ne_inl (inr_injective this)
  have hK : ∀ r, (ofJoins h join).compOf r = (ofJoins h join).compOf ((ofJoins h join).regionOf P) ↔
      r = (ofJoins h join).regionOf P := by
    refine fun r => ⟨fun hr => ?_, fun hr => hr ▸ rfl⟩
    have key : ∀ u v, Relation.EqvGen (ofJoins h join).Adjacent u v →
        (u = (ofJoins h join).regionOf P ↔ v = (ofJoins h join).regionOf P) := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        obtain ⟨z, rfl, rfl⟩ := huv
        exact iff_of_false (hside z true) (hside z false)
      | refl u => rfl
      | symm u v _ ih => exact ih.symm
      | trans u v w _ _ ih ih' => exact ih.trans ih'
    exact (key _ _ (Quot.eqvGen_exact hr)).2 rfl
  have hc' : (ofJoins h join).endComp (Sum.map (fun c => Quot.mk _ (inl c))
      (fun c => Quot.mk _ (inl c)) c) = (ofJoins h join).compOf ((ofJoins h join).regionOf P) := by
    rcases c with c | c <;> rfl
  have : IsEmpty {m : EndMark S T // m.isEntry = true ∧ (ofJoins h join).seamComp
      ((ofJoins h join).seamOf m) = (ofJoins h join).compOf ((ofJoins h join).regionOf P)} :=
    ⟨fun m => hside _ true ((hK _).1 m.2.2)⟩
  let _ : Unique {r // (ofJoins h join).compOf r =
      (ofJoins h join).compOf ((ofJoins h join).regionOf P)} :=
    ⟨⟨⟨_, rfl⟩⟩, fun r => Subtype.ext ((hK _).1 r.2)⟩
  rw [hc', componentEuler, finsum_unique, Nat.card_of_isEmpty, Nat.cast_zero, sub_zero]
  exact euler_of_alone h hP

end ClarkMorrisonWalker.DisorientedSurface
