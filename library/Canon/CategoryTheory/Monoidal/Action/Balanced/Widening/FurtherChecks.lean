import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

namespace CategoryTheory.BalancedFurtherChecks

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- EGNO's unit axiom holds for Mathlib's unit `𝟙_ C`: the functors `tensorLeft (𝟙_ C)` and
`tensorRight (𝟙_ C)`, tensoring with `𝟙_ C` on the left and on the right, are autoequivalences
of `C` (each is isomorphic to the identity by the unitors).
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.1.1 (unit axiom,
(2.3), (2.4)) and Definition 2.1.2, p. 22.
Catalogue: qt-def-unit-object-of-a-monoidal-category. -/
theorem tensorUnit_isEGNOUnit :
    (tensorLeft (𝟙_ C)).IsEquivalence ∧ (tensorRight (𝟙_ C)).IsEquivalence :=
  ⟨Functor.isEquivalence_of_iso (leftUnitorNatIso C).symm,
    Functor.isEquivalence_of_iso (rightUnitorNatIso C).symm⟩

/-- EGNO's `ι : 1 ⊗ 1 ≅ 1`, rendered by the left unitor at the unit, agrees with the right
unitor there (Mathlib's `unitors_equal`): the two unitors give one and the same `ι`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.1.1 (the isomorphism
`ι : 1 ⊗ 1 → 1`) and Definition 2.1.2, pp. 21–22.
Catalogue: qt-def-unit-object-of-a-monoidal-category. -/
theorem egno_iota_eq : λ_ (𝟙_ C) = ρ_ (𝟙_ C) :=
  Iso.ext unitors_equal

/-- With `ι := λ_ (𝟙_ C)`, Mathlib's left unitor is EGNO's `l_X` of (2.6): `L_1(l_X)` is the
composite `1 ⊗ (1 ⊗ X) → (1 ⊗ 1) ⊗ X → 1 ⊗ X` of `a⁻¹_{1,1,X}` and `ι ⊗ id_X`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.2, (2.5), (2.6), p. 22.
Catalogue: qt-def-unit-object-of-a-monoidal-category. -/
theorem egno_leftUnitor_eq (X : C) :
    (tensorLeft (𝟙_ C)).map (λ_ X).hom =
      (α_ (𝟙_ C) (𝟙_ C) X).inv ≫ (λ_ (𝟙_ C)).hom ▷ X := by
  change 𝟙_ C ◁ (λ_ X).hom = _
  monoidal_coherence

/-- With the same `ι := λ_ (𝟙_ C)`, Mathlib's right unitor is EGNO's `r_X` of (2.7): `R_1(r_X)`
is the composite `(X ⊗ 1) ⊗ 1 → X ⊗ (1 ⊗ 1) → X ⊗ 1` of `a_{X,1,1}` and `id_X ⊗ ι`.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, §2.2, (2.5), (2.7), p. 22.
Catalogue: qt-def-unit-object-of-a-monoidal-category. -/
theorem egno_rightUnitor_eq (X : C) :
    (tensorRight (𝟙_ C)).map (ρ_ X).hom =
      (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom := by
  change (ρ_ X).hom ▷ 𝟙_ C = _
  rw [egno_iota_eq]
  monoidal_coherence

end CategoryTheory.BalancedFurtherChecks
