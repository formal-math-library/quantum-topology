import Canon.AltlandZirnbauer.SymmetryClass.Statements
import Canon.Lemmas.AltlandZirnbauer.SymmetryClass
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Proof of the tenfold way
-/

noncomputable section

namespace AltlandZirnbauer

open CartanLabel TwistedExtension

/-- The label of a symmetry class, as an equivalence with the ten Cartan labels. -/
theorem exists_labelEquiv : ∃ e : SymmetryClass ≃ CartanLabel,
    (∀ (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)) (L : CartanLabel),
      L.Describes A τ ↔ e (SymmetryClass.mk A τ) = L) ∧
    ∀ x : SymmetryClass,
      (∀ g ∈ x.1, antiunitarySign g = 1) ↔ e x = .A ∨ e x = .AIII := by
  choose f hf huniq using fun (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)) =>
    existsUnique_describes τ
  let F : SymmetryClass → CartanLabel := fun x =>
    Quotient.lift (f x.1) (fun τ τ' h => huniq _ _ _ ((hf _ τ).of_iso h)) x.2
  have hF : ∀ A τ, F (SymmetryClass.mk A τ) = f A τ := fun A τ => rfl
  have hbij : Function.Bijective F := by
    refine ⟨?_, fun L => ?_⟩
    · rintro ⟨A, q⟩ ⟨A', q'⟩ h
      induction q using Quotient.inductionOn with | h τ => ?_
      induction q' using Quotient.inductionOn with | h τ' => ?_
      have hd : (f A τ).Describes A τ := hf A τ
      have hd' : (f A τ).Describes A' τ' := (show f A τ = f A' τ' from h) ▸ hf A' τ'
      obtain rfl : A = A' := hd.1.trans hd'.1.symm
      exact congrArg (Sigma.mk A) (Quotient.sound (iso_of_describes hd hd'))
    · obtain ⟨τ, hτ⟩ := exists_describes L
      exact ⟨SymmetryClass.mk _ τ, (huniq _ τ L hτ).symm⟩
  refine ⟨Equiv.ofBijective F hbij, fun A τ L => ⟨fun h => (huniq A τ L h).symm, ?_⟩, ?_⟩
  · rintro rfl
    exact hf A τ
  · rintro ⟨A, q⟩
    induction q using Quotient.inductionOn with | h τ => ?_
    show (∀ g ∈ A, antiunitarySign g = 1) ↔ f A τ = .A ∨ f A τ = .AIII
    rw [← unitary_symmetries_iff, (hf A τ).1.symm]

/-- The tenfold way.

Route: the page combines its Propositions 2.16, 9.4 and 9.16, three lists of relativistic symmetry
groups.  Departure: none of the three is used; the twisted extensions of the subgroups of the Klein
four-group are classified directly.  The steps are the five subgroups
(`AltlandZirnbauer.subgroup_cases`); the sign of a squared lift, by conjugation invariance
(`AltlandZirnbauer.TwistedExtension.existsUnique_hasLiftSquare`); the classification by these signs,
by rescaling lifts with square roots in the circle and comparing multiplication tables with a model
(`AltlandZirnbauer.TwistedExtension.exists_iso_model`); and the ten labels
(`AltlandZirnbauer.exists_labelEquiv`). -/
theorem tenfold_way_proved :
    (∀ (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)) (g : A),
      restrictedSign A g = -1 → ∃! ε : ℤˣ, τ.HasLiftSquare g ε) ∧
    Nat.card SymmetryClass = 10 ∧
    (∃ e : SymmetryClass ≃ CartanLabel,
      (∀ (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)) (L : CartanLabel),
        L.Describes A τ ↔ e (SymmetryClass.mk A τ) = L) ∧
      ∀ x : SymmetryClass,
        (∀ g ∈ x.1, antiunitarySign g = 1) ↔ e x = .A ∨ e x = .AIII) ∧
    Nat.card {x : SymmetryClass // ∀ g ∈ x.1, antiunitarySign g = 1} = 2 := by
  obtain ⟨e, he, hu⟩ := exists_labelEquiv
  refine ⟨fun A τ g hg => τ.existsUnique_hasLiftSquare hg
    (Subtype.ext (Prod.ext (Int.units_mul_self _) (Int.units_mul_self _))), ?_, ⟨e, he, hu⟩, ?_⟩
  · rw [Nat.card_congr e, Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr (e.subtypeEquiv (q := fun L => L = .A ∨ L = .AIII) hu),
      Nat.card_eq_fintype_card]
    decide

end AltlandZirnbauer
