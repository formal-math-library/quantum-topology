import Canon.CategoryTheory.Monoidal.Rigid.Antisymmetrizer
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

namespace CategoryTheory.DualityDatum

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- An exact pairing is determined by its coevaluation and its evaluation: the two zigzag fields
are propositions. With `exists_exactPairing_iff`, exact pairings of `X` and `Y` are the same as
duality data `(X, Y, c, e)` in the print's sense.
See more: Lurie, *Higher Algebra*, Definition 4.6.1.1.
Catalogue: qt-def-right-dual-object. -/
theorem exactPairing_ext {X Y : C} (P Q : ExactPairing X Y)
    (hη : @ExactPairing.coevaluation _ _ _ X Y P = @ExactPairing.coevaluation _ _ _ X Y Q)
    (hε : @ExactPairing.evaluation _ _ _ X Y P = @ExactPairing.evaluation _ _ _ X Y Q) :
    P = Q := by
  cases P
  cases Q
  congr

/-- Agreement of `ExactPairing` with the printed duality datum: for morphisms
`c : 1 → X ⊗ Y` and `e : Y ⊗ X → 1`, there is an exact pairing of `X` and `Y` with coevaluation
`c` and evaluation `e` if and only if the two zigzag composites,
`X ≅ 1 ⊗ X → (X ⊗ Y) ⊗ X ≅ X ⊗ (Y ⊗ X) → X ⊗ 1 ≅ X` and
`Y ≅ Y ⊗ 1 → Y ⊗ (X ⊗ Y) ≅ (Y ⊗ X) ⊗ Y → 1 ⊗ Y ≅ Y`, are the identities of `X` and `Y`.
See more: Lurie, *Higher Algebra*, Definition 4.6.1.1.
Catalogue: qt-def-right-dual-object. -/
theorem exists_exactPairing_iff {X Y : C} (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C) :
    (∃ _P : ExactPairing X Y, η_ X Y = c ∧ ε_ X Y = e) ↔
      ((λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X ∧
        (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y) := by
  constructor
  · rintro ⟨P, rfl, rfl⟩
    constructor
    · rw [ExactPairing.evaluation_coevaluation_assoc]
      simp
    · rw [ExactPairing.coevaluation_evaluation_assoc]
      simp
  · rintro ⟨h₁, h₂⟩
    refine ⟨{ coevaluation' := c
              evaluation' := e
              coevaluation_evaluation' := ?_
              evaluation_coevaluation' := ?_ }, rfl, rfl⟩
    · rw [← cancel_epi (ρ_ Y).inv, ← cancel_mono (λ_ Y).hom]
      simpa using h₂
    · rw [← cancel_epi (λ_ X).inv, ← cancel_mono (ρ_ X).hom]
      simpa using h₁

/-- Agreement of `HasRightDual` with Lurie's definition of a right dual object:
`X` has a right dual equal to `Y` (Mathlib's `Xᘁ = Y`) exactly when there is a duality
datum `(X, Y, c, e)`, morphisms `c : 1 → X ⊗ Y`, `e : Y ⊗ X → 1` whose zigzag composites
are the identities. Mathlib's class carries the dual as chosen data; being a right dual is
the existence of such a choice.
See more: Lurie, *Higher Algebra*, Definition 4.6.1.1.
Catalogue: qt-def-right-dual-object. -/
theorem exists_hasRightDual_iff (X Y : C) :
    (∃ h : HasRightDual X, h.rightDual = Y) ↔
      ∃ (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
        (λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X ∧
          (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, (exists_exactPairing_iff _ _).1 ⟨h.exact, rfl, rfl⟩⟩
  · rintro ⟨c, e, hce⟩
    obtain ⟨P, -, -⟩ := (exists_exactPairing_iff c e).2 hce
    exact ⟨{ rightDual := Y, exact := P }, rfl⟩

/-- Agreement of `HasLeftDual` with Lurie's definition of a dual object:
`Y` has a left dual equal to `X` (Mathlib's `ᘁY = X`) exactly when there is a duality
datum `(X, Y, c, e)`, morphisms `c : 1 → X ⊗ Y`, `e : Y ⊗ X → 1` whose zigzag composites
are the identities. Mathlib's class carries the dual as chosen data; being a left dual is
the existence of such a choice.
See more: Lurie, *Higher Algebra*, Definition 4.6.1.1.
Catalogue: qt-def-right-dual-object. -/
theorem exists_hasLeftDual_iff (X Y : C) :
    (∃ h : HasLeftDual Y, h.leftDual = X) ↔
      ∃ (c : 𝟙_ C ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ C),
        (λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X ∧
          (ρ_ Y).inv ≫ Y ◁ c ≫ (α_ Y X Y).inv ≫ e ▷ Y ≫ (λ_ Y).hom = 𝟙 Y := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨_, _, (exists_exactPairing_iff _ _).1 ⟨h.exact, rfl, rfl⟩⟩
  · rintro ⟨c, e, hce⟩
    obtain ⟨P, -, -⟩ := (exists_exactPairing_iff c e).2 hce
    exact ⟨{ leftDual := X, exact := P }, rfl⟩

/-- A value of `ExactPairing`: in the discrete monoidal category of the group `Multiplicative ℤ`
(objects the integers, tensor product the addition of exponents, no morphisms but identities),
`X` and `Y` form an exact pairing exactly when `Y` is the inverse of `X`.
The example is the library's own, not printed.
See more: Lurie, *Higher Algebra*, Definition 4.6.1.1.
Catalogue: qt-def-right-dual-object. -/
theorem discrete_nonempty_exactPairing_iff (X Y : Discrete (Multiplicative ℤ)) :
    Nonempty (ExactPairing X Y) ↔ Y.as = X.as⁻¹ := by
  constructor
  · rintro ⟨P⟩
    have h : (1 : Multiplicative ℤ) = X.as * Y.as := Discrete.eq_of_hom (η_ X Y)
    exact eq_inv_of_mul_eq_one_right h.symm
  · intro h
    exact ⟨{ coevaluation' := eqToHom (Discrete.ext (by
                change (1 : Multiplicative ℤ) = X.as * Y.as
                rw [h, mul_inv_cancel]))
             evaluation' := eqToHom (Discrete.ext (by
                change Y.as * X.as = (1 : Multiplicative ℤ)
                rw [h, inv_mul_cancel]))
             coevaluation_evaluation' := Subsingleton.elim _ _
             evaluation_coevaluation' := Subsingleton.elim _ _ }⟩

/-- A value of `HasLeftDual`: in the discrete monoidal category of the group `Multiplicative ℤ`,
a left dual of `X` is the inverse of `X`.
The example is the library's own, not printed.
See more: Lurie, *Higher Algebra*, Definition 4.6.1.1.
Catalogue: qt-def-right-dual-object. -/
theorem discrete_leftDual_as {X : Discrete (Multiplicative ℤ)} [HasLeftDual X] :
    (ᘁX : Discrete (Multiplicative ℤ)).as = X.as⁻¹ := by
  have h : X.as * (ᘁX : Discrete (Multiplicative ℤ)).as = 1 :=
    Discrete.eq_of_hom (ε_ (ᘁX : Discrete (Multiplicative ℤ)) X)
  exact eq_inv_of_mul_eq_one_right h

/-- A value of `HasRightDual` where not every object is dualizable: in the discrete monoidal
category of the monoid `Multiplicative ℕ` (tensor product the addition of natural numbers), an
object has a right dual only if it is the unit.
The example is the library's own, not printed.
See more: Lurie, *Higher Algebra*, Definition 4.6.1.1.
Catalogue: qt-def-right-dual-object. -/
theorem discrete_nat_nonempty_hasRightDual_iff (X : Discrete (Multiplicative ℕ)) :
    Nonempty (HasRightDual X) ↔ X = 𝟙_ (Discrete (Multiplicative ℕ)) := by
  constructor
  · rintro ⟨h⟩
    have e : (1 : Multiplicative ℕ) = X.as * (Xᘁ).as := Discrete.eq_of_hom (η_ X Xᘁ)
    have e' : (0 : ℕ) = X.as.toAdd + (Xᘁ).as.toAdd := congrArg Multiplicative.toAdd e
    ext
    change X.as.toAdd = 0
    omega
  · rintro rfl
    exact ⟨inferInstance⟩

end CategoryTheory.DualityDatum
