/-
Reduction of the rows without positive excess to their normal forms.
-/
import Canon.Bridge.Proofs.Montesinos.Small.Bracket
import Canon.Bridge.Proofs.Montesinos.Small.Types

/-!
# Reduction to normal forms

Rows with Reidemeister equivalent standard diagrams and no positive excess have the same
invariants as soon as this holds for the normal forms.

## Main definitions

* `Montesinos.HaveEqualInvariants`

## Main results

* `Montesinos.code_of_haveEqualInvariants`, `Montesinos.haveEqualInvariants_of_smallType`
-/

namespace Montesinos

/-- The lengths and Euler numbers agree, and the classes modulo one up to a dihedral symmetry. -/
def HaveEqualInvariants (e : ℤ) (r : List ℚ) (e' : ℤ) (r' : List ℚ) : Prop :=
  r.length = r'.length ∧ (e : ℚ) + r.sum = (e' : ℚ) + r'.sum ∧
    ((r.map Int.fract).IsRotated (r'.map Int.fract) ∨
      (r.map Int.fract).reverse.IsRotated (r'.map Int.fract))

/-- Equality of invariants is symmetric. -/
theorem HaveEqualInvariants.symm {e e' : ℤ} {r r' : List ℚ}
    (h : HaveEqualInvariants e r e' r') : HaveEqualInvariants e' r' e r := by
  refine ⟨h.1.symm, h.2.1.symm, h.2.2.imp List.IsRotated.symm fun h' => ?_⟩
  have h'' := h'.symm.reverse
  rwa [List.reverse_reverse] at h''

/-- Equality of invariants is transitive. -/
theorem HaveEqualInvariants.trans {e e' e'' : ℤ} {r r' r'' : List ℚ}
    (h : HaveEqualInvariants e r e' r') (h' : HaveEqualInvariants e' r' e'' r'') :
    HaveEqualInvariants e r e'' r'' := by
  refine ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, ?_⟩
  rcases h.2.2 with a | a <;> rcases h'.2.2 with b | b
  · exact .inl (a.trans b)
  · exact .inr (a.reverse.trans b)
  · exact .inr (a.trans b)
  · refine .inl ?_
    have := a.reverse
    rw [List.reverse_reverse] at this
    exact this.trans b

section

open Canon.RowBracket

/-- Related standard rows from equivalent standard codes. -/
theorem related_of_code {e e' : ℤ} {l l' : List ℚ} (hl : ∀ x ∈ l, 2 ≤ x.den)
    (hl' : ∀ x ∈ l', 2 ≤ x.den)
    (h : (Diagram.montesinosOfRat e l).toUnoriented.ReidemeisterEquiv
      (Diagram.montesinosOfRat e' l').toUnoriented) :
    Related (montesinosRow e l) (montesinosRow e' l') :=
  related_of_reidemeisterEquiv (.trans _ _ _
    (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e hl))) (.trans _ _ _ h
      (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e' hl').symm))))

/-- Standard codes of equal invariants are equivalent. -/
theorem code_of_haveEqualInvariants {e e' : ℤ} {l l' : List ℚ} (hl : ∀ x ∈ l, 2 ≤ x.den)
    (hl' : ∀ x ∈ l', 2 ≤ x.den) (h : HaveEqualInvariants e l e' l') :
    (Diagram.montesinosOfRat e l).toUnoriented.ReidemeisterEquiv
      (Diagram.montesinosOfRat e' l').toUnoriented :=
  .trans _ _ _ (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e hl).symm))
    (.trans _ _ _ (reidemeisterEquiv_rowCode hl hl' h.2.1 h.2.2)
      (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e' hl'))))

end

open Canon.RowBracket in
/-- **The reduction.** -/
theorem haveEqualInvariants_of_smallType
    (key : ∀ (e e' : ℤ) (r r' : List ℚ), IsSmallType r → IsSmallType r' →
      (rowCode (montesinosRow e r)).numeratorClosure.ReidemeisterEquiv
        (rowCode (montesinosRow e' r')).numeratorClosure →
      HaveEqualInvariants e r e' r')
    {e e' : ℤ} {r r' : List ℚ} (hr : 3 ≤ r.length) (hr' : 3 ≤ r'.length)
    (hden : ∀ x ∈ r, 2 ≤ x.den) (hden' : ∀ x ∈ r', 2 ≤ x.den) (hA : hyperbolicExcess r ≤ 0)
    (hA' : hyperbolicExcess r' ≤ 0)
    (h : (Diagram.montesinosOfRat e r).toUnoriented.ReidemeisterEquiv
      (Diagram.montesinosOfRat e' r').toUnoriented) :
    HaveEqualInvariants e r e' r' := by
  obtain ⟨e₀, r₀, h₀, hd₀, hl₀, hs₀, hσ₀⟩ := exists_smallType e hr hden hA
  obtain ⟨e₁, r₁, h₁, hd₁, hl₁, hs₁, hσ₁⟩ := exists_smallType e' hr' hden' hA'
  refine .trans (⟨hl₀.symm, hs₀, hσ₀⟩ : HaveEqualInvariants e r e₀ r₀) (.trans ?_
    (HaveEqualInvariants.symm (⟨hl₁.symm, hs₁, hσ₁⟩ : HaveEqualInvariants e' r' e₁ r₁)))
  exact key e₀ e₁ r₀ r₁ h₀ h₁ (.trans _ _ _
    (.symm _ _ (reidemeisterEquiv_rowCode hden hd₀ hs₀ hσ₀))
    (.trans _ _ _ (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e hden))) (.trans _ _ _ h
      (.trans _ _ _ (.rel _ _ (Or.inl (isIso_rowCode_montesinosRow e' hden').symm))
        (reidemeisterEquiv_rowCode hden' hd₁ hs₁ hσ₁)))))

end Montesinos
