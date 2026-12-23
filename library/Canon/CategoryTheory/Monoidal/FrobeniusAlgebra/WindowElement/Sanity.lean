import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra.WindowElement
import Canon.CategoryTheory.Monoidal.FrobeniusAlgebra.Sanity
import Canon.Lemmas.CategoryTheory.PolyUnitFrobenius

namespace CategoryTheory.FrobeniusAlgebraIn

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The endomorphism `w′ ∘ w` of a Frobenius algebra is left multiplication by the window
element. -/
theorem w_w'_eq_windowElement_whiskerRight (A : FrobeniusAlgebraIn C) :
    A.w ≫ A.w' = (λ_ A.Q).inv ≫ A.windowElement ▷ A.Q ≫ A.w' :=
  calc A.w ≫ A.w' = (λ_ A.Q).inv ≫ (A.v ▷ A.Q ≫ A.w') ≫ A.w ≫ A.w' := by
        rw [A.unit.1, Iso.inv_hom_id_assoc]
    _ = (λ_ A.Q).inv ≫ A.v ▷ A.Q ≫
          (A.w ▷ A.Q ≫ (α_ A.Q A.Q A.Q).hom ≫ A.Q ◁ A.w') ≫ A.w' := by
        rw [← A.frobenius.2]
        simp only [Category.assoc]
    _ = (λ_ A.Q).inv ≫ A.windowElement ▷ A.Q ≫ A.w' := by
        simp only [windowElement, comp_whiskerRight, Category.assoc, A.assoc]

/-- The endomorphism `w′ ∘ w` of a Frobenius algebra is right multiplication by the window
element. -/
theorem w_w'_eq_whiskerLeft_windowElement (A : FrobeniusAlgebraIn C) :
    A.w ≫ A.w' = (ρ_ A.Q).inv ≫ A.Q ◁ A.windowElement ≫ A.w' :=
  calc A.w ≫ A.w' = (ρ_ A.Q).inv ≫ (A.Q ◁ A.v ≫ A.w') ≫ A.w ≫ A.w' := by
        rw [A.unit.2, Iso.inv_hom_id_assoc]
    _ = (ρ_ A.Q).inv ≫ A.Q ◁ A.v ≫
          (A.Q ◁ A.w ≫ (α_ A.Q A.Q A.Q).inv ≫ A.w' ▷ A.Q) ≫ A.w' := by
        rw [A.frobenius.1]
        simp only [Category.assoc]
    _ = (ρ_ A.Q).inv ≫ A.Q ◁ A.windowElement ≫ A.w' := by
        simp only [windowElement, MonoidalCategory.whiskerLeft_comp, Category.assoc, A.assoc,
          Iso.inv_hom_id_assoc]

/-- The window element is central: multiplying by it on the left and on the right gives the
same endomorphism. -/
theorem windowElement_central (A : FrobeniusAlgebraIn C) :
    (λ_ A.Q).inv ≫ A.windowElement ▷ A.Q ≫ A.w' = (ρ_ A.Q).inv ≫ A.Q ◁ A.windowElement ≫ A.w' :=
  (w_w'_eq_windowElement_whiskerRight A).symm.trans (w_w'_eq_whiskerLeft_windowElement A)

/-- The window element is the only element whose left multiplication is `w′ ∘ w`. -/
theorem eq_windowElement_of_whiskerRight (A : FrobeniusAlgebraIn C) (x : 𝟙_ C ⟶ A.Q)
    (h : A.w ≫ A.w' = (λ_ A.Q).inv ≫ x ▷ A.Q ≫ A.w') : x = A.windowElement :=
  calc x = (ρ_ (𝟙_ C)).inv ≫ x ▷ 𝟙_ C ≫ (ρ_ A.Q).hom := by
        rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ x ▷ 𝟙_ C ≫ A.Q ◁ A.v ≫ A.w' := by
        rw [A.unit.2, unitors_inv_equal]
    _ = A.v ≫ (λ_ A.Q).inv ≫ x ▷ A.Q ≫ A.w' := by
        rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
    _ = A.windowElement := by rw [← h, windowElement]

/-- The window element is the only element whose right multiplication is `w′ ∘ w`. -/
theorem eq_windowElement_of_whiskerLeft (A : FrobeniusAlgebraIn C) (x : 𝟙_ C ⟶ A.Q)
    (h : A.w ≫ A.w' = (ρ_ A.Q).inv ≫ A.Q ◁ x ≫ A.w') : x = A.windowElement :=
  calc x = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ x ≫ (λ_ A.Q).hom := by
        rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ x ≫ A.v ▷ A.Q ≫ A.w' := by
        rw [A.unit.1, unitors_inv_equal]
    _ = A.v ≫ (ρ_ A.Q).inv ≫ A.Q ◁ x ≫ A.w' := by
        rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc]
    _ = A.windowElement := by rw [← h, windowElement]

/-- The counit of the window element is the counit of the multiplication applied to the
copairing `w ∘ v`: the composite `v′ ∘ w′ ∘ w ∘ v`. -/
theorem windowElement_v' (A : FrobeniusAlgebraIn C) :
    A.windowElement ≫ A.v' = (A.v ≫ A.w) ≫ A.w' ≫ A.v' := by
  simp only [windowElement, Category.assoc]

/-- The window element of the unit object, with its structure of Frobenius algebra given by
the unitors, is the identity. -/
theorem windowElement_tensorUnit : (tensorUnit C).windowElement = 𝟙 (𝟙_ C) := by
  simp [windowElement, tensorUnit]

section Linear

variable {k : Type*} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The window element of the unit object with counit `a • id` is `a⁻¹ • id`, whereas its unit
is the identity. -/
theorem windowElement_scaledUnit (a : k) (ha : a ≠ 0) :
    (scaledUnit C a ha).windowElement = a⁻¹ • 𝟙 (𝟙_ C) := by
  simp [windowElement, scaledUnit]

end Linear

section Pair

open HalfTracePair

open scoped TensorProduct

/-- The algebra `ℚ × ℚ` with the Frobenius form `(a, b) ↦ (a + b) / 2` is the group algebra of
the group `{1, g}` of order two, `g = (1, -1)`, with the form reading off the coefficient of
`1`: `g² = 1`, every element is `x + y g` for unique `x` and `y`, and the form sends `x + y g`
to `x`. -/
theorem halfTracePair_groupAlgebra :
    ((1, -1) : ℚ × ℚ) * (1, -1) = 1 ∧
    (∀ p : ℚ × ℚ, ∃! xy : ℚ × ℚ, p = xy.1 • (1 : ℚ × ℚ) + xy.2 • ((1, -1) : ℚ × ℚ)) ∧
    ∀ x y : ℚ, halfTracePair.v'.hom (x • (1 : ℚ × ℚ) + y • ((1, -1) : ℚ × ℚ)) = x := by
  refine ⟨by ext <;> simp, fun p ↦ ⟨((p.1 + p.2) / 2, (p.1 - p.2) / 2), ?_, ?_⟩, fun x y ↦ ?_⟩
  · ext <;> simp <;> ring
  · rintro ⟨x, y⟩ rfl
    ext <;> simp
    ring
  · show epsLin _ = x
    simp
    ring

/-- The window element of `ℚ × ℚ` with the Frobenius form `(a, b) ↦ (a + b) / 2` is `(2, 2)`,
twice the unit `(1, 1)`: the order of the group times the unit of the group algebra, the
value the source gives for group algebras with this form. -/
theorem windowElement_halfTracePair : halfTracePair.windowElement.hom (1 : ℚ) = (2, 2) := by
  show (ModuleCat.Hom.hom (MonObj.mul (X := pair))) (deltaLin (etaLin 1)) = (2, 2)
  simp only [etaLin_apply, deltaLin_apply, one_smul, map_add]
  show d₁ * e₁ + d₂ * e₂ = (2, 2)
  ext <;> simp [d₁, d₂, e₁, e₂]

/-- The window element of `ℚ × ℚ` is not the unit. -/
theorem windowElement_halfTracePair_ne_v : halfTracePair.windowElement ≠ halfTracePair.v := by
  intro h
  have h1 := congrArg (fun f : 𝟙_ (ModuleCat.{0} ℚ) ⟶ halfTracePair.Q ↦ (f.hom (1 : ℚ)).1) h
  have h2 : ((2 : ℚ), (2 : ℚ)).1 = (etaLin (1 : ℚ)).1 := by
    rw [← windowElement_halfTracePair]
    exact h1
  norm_num at h2

end Pair

section PolyUnit

open Polynomial

/-- In the one-object monoidal category whose morphisms are the rational polynomials, the
Frobenius algebra with unit `d`, multiplication `d⁻¹`, comultiplication `c` and counit `c⁻¹`
has window element `c`. -/
theorem windowElement_polyUnit (c d : ℚ) (hc : c ≠ 0) (hd : d ≠ 0) :
    (PolyUnit.frobeniusAlgebraIn c d hc hd).windowElement = (Polynomial.C c : ℚ[X]) := by
  show (Polynomial.C d * (Polynomial.C c * Polynomial.C d⁻¹) : ℚ[X]) = Polynomial.C c
  rw [mul_left_comm, ← C_mul, mul_inv_cancel₀ hd, C_1, mul_one]

/-- The window element differs from the unit in general. -/
theorem exists_windowElement_ne_v : ∃ A : FrobeniusAlgebraIn PolyUnit, A.windowElement ≠ A.v := by
  refine ⟨PolyUnit.frobeniusAlgebraIn 2 1 two_ne_zero one_ne_zero, fun h ↦ ?_⟩
  rw [windowElement_polyUnit] at h
  have h1 : (Polynomial.C (2 : ℚ) : ℚ[X]) = Polynomial.C 1 := h
  exact absurd (C_injective h1) (by norm_num)

end PolyUnit

end CategoryTheory.FrobeniusAlgebraIn
