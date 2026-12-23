import Canon.Lemmas.CategoryTheory.PolynomialUnitAction

/-!
# The monoidal category `PolyUnit` acting on the right through scalars

The monoidal category `PolyUnit` (one object, whose endomorphisms are the polynomials over `ℚ`)
acts on the right on every `ℚ`-linear category `D`: the object acts as the identity functor, and
a polynomial `p` acts on an object of `D` as the scalar `p(0)`. This is the mirror image of the
left action `PolyUnit.leftAction`.

The action is bilinear and, for the object of `PolyUnit`, exact in the variable from `D`. It is
not right exact in the variable from `PolyUnit` unless `D` is zero: the variable `X` is an
epimorphism of `PolyUnit` and acts as zero.
-/

open CategoryTheory MonoidalCategory Polynomial

noncomputable section

namespace PolyUnit

section RightAction

variable (D : Type*) [Category D] [Preadditive D] [Linear ℚ D]

open MonoidalRightAction

/-- The right action of `PolyUnit` on a `ℚ`-linear category: the object acts as the identity
functor and a polynomial `p` acts on every object as the scalar `p(0)`. -/
instance rightAction : MonoidalRightAction PolyUnit D where
  actionObj d _ := d
  actionHomRight d _ _ f := (toPoly f).eval 0 • 𝟙 d
  actionHomLeft g _ := g
  actionHom g f := (toPoly f).eval 0 • g
  actionAssocIso d _ _ := Iso.refl d
  actionUnitIso d := Iso.refl d
  actionHom_def g f := by simp [Linear.comp_smul]
  actionHomRight_id _ d := by
    show (1 : ℚ[X]).eval 0 • 𝟙 d = 𝟙 d
    simp
  id_actionHomLeft _ _ := rfl
  actionHom_comp f₁ f₂ g₁ g₂ := by
    show (toPoly g₁ * toPoly g₂).eval 0 • (f₁ ≫ f₂) =
      ((toPoly g₁).eval 0 • f₁) ≫ ((toPoly g₂).eval 0 • f₂)
    rw [eval_mul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  actionAssocIso_hom_naturality f g h := by
    show ((toPoly g * toPoly h).eval 0 • f) ≫ 𝟙 _ =
      𝟙 _ ≫ ((toPoly h).eval 0 • ((toPoly g).eval 0 • f))
    rw [Category.comp_id, Category.id_comp, eval_mul, smul_smul, mul_comm]
  actionUnitIso_hom_naturality f := by simp
  actionHomRight_whiskerRight f _ d := by
    show (toPoly f).eval 0 • 𝟙 d = 𝟙 _ ≫ ((toPoly f).eval 0 • 𝟙 d) ≫ 𝟙 _
    simp
  whiskerRight_actionHomLeft _ _ _ f d := by
    show (toPoly f).eval 0 • 𝟙 d = 𝟙 _ ≫ ((toPoly f).eval 0 • 𝟙 d) ≫ 𝟙 _
    simp
  actionHom_associator _ _ _ d := by
    show ((1 : ℚ[X]).eval 0 • 𝟙 d) ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 d ≫ 𝟙 d
    simp
  actionHom_leftUnitor _ d := by
    show (1 : ℚ[X]).eval 0 • 𝟙 d = 𝟙 d ≫ 𝟙 d
    simp
  actionHom_rightUnitor _ d := by
    show (1 : ℚ[X]).eval 0 • 𝟙 d = 𝟙 d ≫ 𝟙 d
    simp

/-- A polynomial acts on the right on an object as the scalar that is its value at `0`. -/
theorem actionHomRight_eq {a b : PolyUnit} (f : a ⟶ b) (d : D) :
    d ⊴ᵣ f = (toPoly f).eval 0 • 𝟙 d :=
  rfl

/-- The variable `X` acts on the right as zero. -/
theorem actionHomRight_varX (d : D) : d ⊴ᵣ varX = 0 := by
  show (X : ℚ[X]).eval 0 • 𝟙 d = 0
  simp

/-- The right action of `PolyUnit` is bilinear on morphisms. -/
instance isLinearRightAction : IsLinearRightAction ℚ PolyUnit D where
  add_actionHomLeft _ _ _ := rfl
  smul_actionHomLeft _ _ _ _ _ := rfl
  actionHomRight_add d _ _ f g := by
    show (toPoly f + toPoly g).eval 0 • 𝟙 d = (toPoly f).eval 0 • 𝟙 d + (toPoly g).eval 0 • 𝟙 d
    simp [add_smul]
  actionHomRight_smul c d _ _ f := by
    show (c • toPoly f).eval 0 • 𝟙 d = c • ((toPoly f).eval 0 • 𝟙 d)
    simp [mul_smul]

/-- The object of `PolyUnit` acts on the right as the identity functor, which preserves finite
colimits. -/
instance preservesFiniteColimits_actionRight (c : PolyUnit) :
    Limits.PreservesFiniteColimits (actionRight D c) :=
  inferInstanceAs (Limits.PreservesFiniteColimits (𝟭 D))

end RightAction

end PolyUnit
