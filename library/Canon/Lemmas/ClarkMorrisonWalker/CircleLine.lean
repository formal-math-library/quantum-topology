/-
The complex of one circle is not contractible.
-/
import Canon.Lemmas.ClarkMorrisonWalker.BornDisc
import Canon.Lemmas.ClarkMorrisonWalker.EmptyLine

/-!
# The complex of a circle

The identity of one circle without marks is not zero, as a disc born on it is not.  So in the
homotopy category the complex of a diagram without crossings with one circle is not zero, and a
map to it that is a homotopy equivalence is not zero.

## Main results

* `ClarkMorrisonWalker.DisCob.id_ne_zero_of_circle`.
* `ClarkMorrisonWalker.hom_ne_zero_of_circle`.
-/

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace BornDisc

variable {T : DisorientedSmoothing}

/-- The disc without dots born on a smoothing of one circle without marks. -/
noncomputable def floor [Subsingleton T.Circle] [Nonempty T.Circle] [IsEmpty T.Source]
    [IsEmpty T.Sink] : DisorientedSurface DisorientedSmoothing.empty T where
  Seam := PEmpty
  Region := Unit
  seamOf := fun m => isEmptyElim (α := EndMark DisorientedSmoothing.empty T) m
  regionOf _ := ()
  regionOf_step _ _ _ := rfl
  euler _ := 1
  dots _ := 0
  seam_ends z := z.elim
  exists_genus r := by
    refine ⟨0, ?_⟩
    obtain ⟨c⟩ := ‹Nonempty T.Circle›
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty,
      Nat.card_eq_one_iff_exists.2 ⟨⟨inr (inl c), rfl⟩, ?_⟩]
    · norm_num
    · rintro ⟨p | p | ⟨z, -⟩, h⟩
      · exact p.elim
      · exact Subtype.ext (congrArg (fun x => inr (inl x)) (Subsingleton.elim p c))
      · exact z.elim

end BornDisc

/-- The identity of one circle without marks is not zero, over a ring that maps to the field with
two elements. -/
theorem DisCob.id_ne_zero_of_circle {R : Type} [CommRing R] [Algebra R (ZMod 2)] (ω : Rˣ)
    (T : DisorientedSmoothing) [Subsingleton T.Circle] [Nonempty T.Circle] [IsEmpty T.Source]
    [IsEmpty T.Sink] : (𝟙 (DisCob.of T) : (DisCob.of T : DisCob R ω) ⟶ DisCob.of T) ≠ 0 := by
  have : IsEmpty DisorientedSmoothing.empty.Circle := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty DisorientedSmoothing.empty.Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty DisorientedSmoothing.empty.Sink := inferInstanceAs (IsEmpty PEmpty)
  intro h
  have : Subsingleton (BornDisc.floor (T := T)).Region := inferInstanceAs (Subsingleton Unit)
  refine DisCob.ofSurface_ne_zero_of_disc ω (BornDisc.floor (T := T)) ?_ (fun _ => rfl)
    ((Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h).trans Limits.comp_zero))
  rw [DisorientedSurface.eulerChar, DisorientedSurface.natCard_entry, Nat.card_of_isEmpty,
    Nat.card_of_isEmpty]
  show ∑ᶠ _r : Unit, (1 : ℤ) - ((0 + 0 : ℕ) : ℤ) = 1
  simp [finsum_eq_sum_of_fintype]

/-- A homotopy equivalence onto the complex of a diagram without crossings with one circle is not
zero. -/
theorem hom_ne_zero_of_circle {R : Type} [CommRing R] [Algebra R (ZMod 2)] {ω : Rˣ}
    {C : CochainComplex (Mat_ (DisCob R ω)) ℤ} (D : Diagram.PD) [IsEmpty D.Crossing]
    (o : D.Orientation) (s : D.State) [Subsingleton (D.disorientedSmoothing o s).Circle]
    [Nonempty (D.disorientedSmoothing o s).Circle]
    (e : HomotopyEquiv C (D.disorientedComplex o R ω).1) : e.hom ≠ 0 := by
  intro h
  have hmap := HomotopyCategory.eq_of_homotopy _ _ e.homotopyInvHomId
  rw [h, Limits.comp_zero] at hmap
  have he := EmptyLine.eq_of_quotient_map_eq (R := R) (ω := ω)
    (fun r hr => EmptyLine.isEmpty_stateLayer D o hr)
    (fun r hr => EmptyLine.isEmpty_stateLayer D o hr) hmap.symm
  have : IsEmpty (D.disorientedSmoothing o s).Source := ⟨fun x => isEmptyElim x.1⟩
  have : IsEmpty (D.disorientedSmoothing o s).Sink := ⟨fun x => isEmptyElim x.1⟩
  refine DisCob.id_ne_zero_of_circle ω (D.disorientedSmoothing o s) ?_
  have := congrFun (congrFun (congrArg (fun f => f.f (D.stateHeight o s)) he) ⟨s, rfl⟩) ⟨s, rfl⟩
  exact (Mat_.id_apply_self (C := DisCob R ω) _ _).symm.trans this

end ClarkMorrisonWalker
