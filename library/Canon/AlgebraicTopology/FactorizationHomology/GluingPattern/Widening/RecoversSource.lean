import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Sanity

noncomputable section
open CategoryTheory MonoidalCategory unitInterval Real
namespace GluingPatternSanity

/-- Let `H_i`, `H_j` be two distinct handles of a gluing pattern `P`. `handlePosition` is the
source's classification with the sign forgotten. It is `linked`, `nested` or `unlinked` exactly
on the two chains of that name. The first disjunct is the `(+)` chain (`P(i) < P(j)`), the
second the `(−)` chain.

The source takes `i < j`. Here `i ≠ j`, and the chains are read with `i`, `j` as given. At
`i = j` we are outside the definition, and the value is the junk value `linked`
(`handlePosition_self`). `handlePosition` does not record the sign.

This module reads the six chains with `(+)`/`(−)` named by `P(i) < P(j)`. That differs from the
source's closing sentence (`+` if `i < j`), as explained at `GluingPattern.handlePosition`. The
chains and the source's `i < j` are as this module reports them.
See more: Ben-Zvi–Brochier–Jordan, Integrating quantum groups over surfaces, Definition 5.7,
pdf p. 36.
Catalogue: qt-def-linked-nested-and-unlinked-handles. -/
theorem handlePosition_spec {n : ℕ} (P : GluingPattern n) (i j : Fin n) (hij : i ≠ j) :
    (P.handlePosition i j = .linked ↔
      (P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inl j) < P.foot (.inr i) ∧
        P.foot (.inr i) < P.foot (.inr j)) ∨
      (P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inl i) < P.foot (.inr j) ∧
        P.foot (.inr j) < P.foot (.inr i))) ∧
    (P.handlePosition i j = .nested ↔
      (P.foot (.inl i) < P.foot (.inl j) ∧ P.foot (.inl j) < P.foot (.inr j) ∧
        P.foot (.inr j) < P.foot (.inr i)) ∨
      (P.foot (.inl j) < P.foot (.inl i) ∧ P.foot (.inl i) < P.foot (.inr i) ∧
        P.foot (.inr i) < P.foot (.inr j))) ∧
    (P.handlePosition i j = .unlinked ↔
      (P.foot (.inl i) < P.foot (.inr i) ∧ P.foot (.inr i) < P.foot (.inl j) ∧
        P.foot (.inl j) < P.foot (.inr j)) ∨
      (P.foot (.inl j) < P.foot (.inr j) ∧ P.foot (.inr j) < P.foot (.inl i) ∧
        P.foot (.inl i) < P.foot (.inr i))) := by
  have inj : ∀ x y : Fin n ⊕ Fin n, x ≠ y → (P.foot x : ℕ) ≠ P.foot y := fun x y h e =>
    h (P.foot.injective (Fin.ext e))
  have ha : (P.foot (.inl i) : ℕ) < P.foot (.inr i) := P.lt i
  have hb : (P.foot (.inl j) : ℕ) < P.foot (.inr j) := P.lt j
  have h1 := inj (.inl i) (.inl j) (by simpa using hij)
  have h2 := inj (.inl i) (.inr j) (by simp)
  have h3 := inj (.inr i) (.inl j) (by simp)
  have h4 := inj (.inr i) (.inr j) (by simpa using hij)
  simp only [GluingPattern.handlePosition, Fin.lt_def]
  clear inj
  split_ifs <;> simp at * <;> omega

end GluingPatternSanity
end
