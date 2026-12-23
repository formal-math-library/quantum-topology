import Canon.AlgebraicTopology.Spectrum.Diagram.AbsoluteStable

open CategoryTheory HomotopicalAlgebra

namespace HomotopyFunctorWidening

/-- The class of arrows of the poset `0 < 1 < 2 < 3` made of the identities and the two arrows
`0 ⟶ 1` and `1 ⟶ 2`; their composite `0 ⟶ 2` is left out. -/
def chainWeq : MorphismProperty (Fin 4) :=
  fun X Y _ => X = Y ∨ (X = 0 ∧ Y = 1) ∨ (X = 1 ∧ Y = 2)

/-- The collapse of the poset `0 < 1 < 2 < 3` onto `0 < 1` sending `i` to `⌊i / 3⌋`: the points
`0, 1, 2` go to `0` and `3` goes to `1`. -/
def collapse : Fin 4 ⥤ Fin 2 :=
  Monotone.functor (f := fun i : Fin 4 => (⟨i.val / 3, by omega⟩ : Fin 2)) fun a b h => by
    simp only [Fin.le_def] at h ⊢
    omega

/-- Fact one: the collapse is a homotopy functor for the weak equivalences `chainWeq`, in the
library's reading `(weakEquivalences C).IsInvertedBy F`.
Catalogue: ht-def-homotopy-functor. -/
theorem collapse_isInvertedBy :
    letI : CategoryWithWeakEquivalences (Fin 4) := ⟨chainWeq⟩
    (weakEquivalences (Fin 4)).IsInvertedBy collapse := by
  show chainWeq.IsInvertedBy collapse
  intro X Y f hf
  refine ⟨⟨homOfLE ?_, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  rcases hf with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact le_rfl
  · decide
  · decide

/-- Fact two, at the same instance: the weak equivalences `chainWeq` fail the 2-out-of-6
property, at `0 ⟶ 1`, `𝟙 1`, `1 ⟶ 2`, whose composite `0 ⟶ 2` is not a weak equivalence.
Catalogue: ht-def-homotopy-functor. -/
theorem not_twoOutOfSix :
    letI : CategoryWithWeakEquivalences (Fin 4) := ⟨chainWeq⟩
    ¬ ∀ {X Y Z T : Fin 4} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T),
      weakEquivalences (Fin 4) (f ≫ g) → weakEquivalences (Fin 4) (g ≫ h) →
        weakEquivalences (Fin 4) f ∧ weakEquivalences (Fin 4) g ∧
          weakEquivalences (Fin 4) h ∧ weakEquivalences (Fin 4) (f ≫ g ≫ h) := by
  intro h
  obtain ⟨-, -, -, h02⟩ := h (homOfLE (show (0 : Fin 4) ≤ 1 by decide))
    (𝟙 (1 : Fin 4)) (homOfLE (show (1 : Fin 4) ≤ 2 by decide))
    (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  simp [weakEquivalences, chainWeq] at h02

/-- Fact two, as the source's whole hypothesis: the poset `0 < 1 < 2 < 3` with the weak
equivalences `chainWeq` is no homotopical category; its weak equivalences are not both a wide
subcategory (identities, composition) and of the 2-out-of-6 property.
Catalogue: ht-def-homotopy-functor. -/
theorem not_homotopical :
    letI : CategoryWithWeakEquivalences (Fin 4) := ⟨chainWeq⟩
    ¬ ((weakEquivalences (Fin 4)).IsMultiplicative ∧
      ∀ {X Y Z T : Fin 4} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ T),
        weakEquivalences (Fin 4) (f ≫ g) → weakEquivalences (Fin 4) (g ≫ h) →
          weakEquivalences (Fin 4) f ∧ weakEquivalences (Fin 4) g ∧
            weakEquivalences (Fin 4) h ∧ weakEquivalences (Fin 4) (f ≫ g ≫ h)) :=
  fun h => not_twoOutOfSix h.2

/-- The weak equivalences `chainWeq` contain every identity: of the source's hypothesis it is the
2-out-of-6 property that fails.
Catalogue: ht-def-homotopy-functor. -/
theorem containsIdentities :
    letI : CategoryWithWeakEquivalences (Fin 4) := ⟨chainWeq⟩
    (weakEquivalences (Fin 4)).ContainsIdentities :=
  ⟨fun _ => Or.inl rfl⟩

/-- The arrow `2 ⟶ 3` of the poset `0 < 1 < 2 < 3`. -/
def arrowTwoThree : (2 : Fin 4) ⟶ 3 :=
  homOfLE (by decide)

/-- The witness is not degenerate: the collapse does not invert the arrow `2 ⟶ 3`.
Catalogue: ht-def-homotopy-functor. -/
theorem collapse_not_isIso_two_three : ¬ IsIso (collapse.map arrowTwoThree) := fun _ =>
  absurd (leOfHom (inv (collapse.map arrowTwoThree))) (by decide)

/-- The class `chainWeq` holds the non-identity arrow `0 ⟶ 1` and misses the arrow `0 ⟶ 2`.
Catalogue: ht-def-homotopy-functor. -/
theorem chainWeq_zero_one_and_not_zero_two :
    chainWeq (homOfLE (Fin.zero_le (1 : Fin 4))) ∧
      ¬ chainWeq (homOfLE (Fin.zero_le (2 : Fin 4))) :=
  ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => by simp [chainWeq] at h⟩

end HomotopyFunctorWidening
