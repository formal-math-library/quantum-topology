/-
A group scheme over the integers with a representation that is injective on points and is not
a closed embedding.
-/
import Canon.Lemmas.AlgebraicGroup.GeneralLinear
import Mathlib.RingTheory.AdjoinRoot

/-!
# The square roots of unity that are trivial at the prime two

Over the integers, the solutions `y` of `2y² = y` in a commutative ring `R` form a group under
`y * y' = y + y' - 4yy'`, and `y ↦ 1 - 4y` embeds it in the group of square roots of `1` in `R`.
The group functor so defined is the affine group scheme with coordinate ring `ℤ[Y] / (2Y² - Y)`,
the product of `ℤ` and `ℤ[1/2]`: the group of square roots of unity with the point `-1` removed
over the prime `2`.

Its representation `y ↦ 1 - 4y` on `ℤ` (`AlgebraicGroup.PuncturedMuTwo.scalarHom`) is injective
on the points over every ring (`injective_scalarHom_app`). It is not a closed embedding: the
automorphism `-1` of `ℤ` is in its image over `ℚ` (`scalarHom_app_half`) and not over `ℤ`, whose
only point is the neutral element (`eq_one_of_int`).
-/

open CategoryTheory Polynomial

noncomputable section

namespace AlgebraicGroup.PuncturedMuTwo

section Points

variable (R : Type) [CommRing R]

/-- The points over `R` of the group: the solutions `y` of `2y² = y`. -/
def Points : Type := {y : R // 2 * y * y = y}

variable {R}

/-- The neutral element of the points: the solution `0`. -/
instance : One (Points R) := ⟨⟨0, by ring⟩⟩

/-- The product of the points `y` and `y'`: the solution `y + y' - 4yy'`. -/
instance : Mul (Points R) :=
  ⟨fun a b => ⟨a.1 + b.1 - 4 * a.1 * b.1, by
    linear_combination (1 + 8 * (2 * b.1 * b.1 - b.1)) * a.2 + b.2⟩⟩

/-- The inverse of a point: the point itself. -/
instance : Inv (Points R) := ⟨fun a => a⟩

/-- The neutral element is the solution `0`. -/
theorem val_one : (1 : Points R).1 = 0 := rfl

/-- The product of the solutions `y` and `y'` is `y + y' - 4yy'`. -/
theorem val_mul (a b : Points R) : (a * b).1 = a.1 + b.1 - 4 * a.1 * b.1 := rfl

/-- Every solution is its own inverse. -/
theorem val_inv (a : Points R) : (a⁻¹).1 = a.1 := rfl

/-- The group law `y * y' = y + y' - 4yy'`, with neutral element `0`; every element is its own
inverse. -/
instance : Group (Points R) where
  mul_assoc a b c := Subtype.ext (by simp only [val_mul]; ring)
  one_mul a := Subtype.ext (by simp only [val_mul, val_one]; ring)
  mul_one a := Subtype.ext (by simp only [val_mul, val_one]; ring)
  inv_mul_cancel a := Subtype.ext (by
    simp only [val_mul, val_one, val_inv]
    linear_combination (-2 : R) * a.2)

/-- The unit `1 - 4y` of a point `y`; it is a square root of `1`. -/
def toUnits : Points R →* Rˣ where
  toFun a := ⟨1 - 4 * a.1, 1 - 4 * a.1, by linear_combination (8 : R) * a.2,
    by linear_combination (8 : R) * a.2⟩
  map_one' := Units.ext (by simp [val_one])
  map_mul' a b := Units.ext (by simp only [val_mul, Units.val_mul]; ring)

/-- The unit of the solution `y` is `1 - 4y`. -/
theorem val_toUnits (a : Points R) : ((toUnits a : Rˣ) : R) = 1 - 4 * a.1 := rfl

/-- A point is determined by its unit. -/
theorem toUnits_injective : Function.Injective (toUnits (R := R)) := by
  intro a b h
  have h4 : 4 * a.1 = 4 * b.1 := by
    have := congrArg Units.val h
    rw [val_toUnits, val_toUnits] at this
    linear_combination -this
  have key : ∀ c d : Points R, 4 * c.1 = 4 * d.1 → c.1 = 2 * c.1 * d.1 := by
    intro c d hcd
    have h1 : c.1 = 4 * c.1 * c.1 * c.1 := by linear_combination (-(1 : R) - 2 * c.1) * c.2
    calc c.1 = 4 * c.1 * c.1 * c.1 := h1
      _ = 4 * d.1 * c.1 * c.1 := by rw [hcd]
      _ = 2 * c.1 * d.1 := by linear_combination (2 * d.1) * c.2
  have ha := key a b h4
  have hb := key b a h4.symm
  exact Subtype.ext (by linear_combination ha - hb)

/-- A ring homomorphism acts on the points. -/
def mapHom {S : Type} [CommRing S] (φ : R →+* S) : Points R →* Points S where
  toFun a := ⟨φ a.1, by
    have := congrArg φ a.2
    simpa [map_ofNat] using this⟩
  map_one' := Subtype.ext (map_zero φ)
  map_mul' a b := Subtype.ext (by
    change φ (a.1 + b.1 - 4 * a.1 * b.1) = φ a.1 + φ b.1 - 4 * φ a.1 * φ b.1
    simp [map_ofNat])

/-- The unit of a point is compatible with ring homomorphisms. -/
theorem toUnits_mapHom {S : Type} [CommRing S] (φ : R →+* S) (a : Points R) :
    toUnits (mapHom φ a) = Units.map (φ : R →* S) (toUnits a) :=
  Units.ext (by
    change 1 - 4 * φ a.1 = φ (1 - 4 * a.1)
    simp [map_ofNat])

/-- Over the integers the only point is the neutral element. -/
theorem eq_one_of_int (a : Points ℤ) : a = 1 := by
  refine Subtype.ext ?_
  have h : a.1 * (2 * a.1 - 1) = 0 := by linear_combination a.2
  rcases mul_eq_zero.mp h with h0 | h0
  · exact h0
  · omega

/-- Over the rationals `1 / 2` is a point, with unit `-1`. -/
def half : Points ℚ := ⟨1 / 2, by norm_num⟩

/-- The unit of the point `1 / 2` over the rationals is `-1`. -/
theorem toUnits_half : toUnits half = -1 :=
  Units.ext (by rw [val_toUnits]; norm_num [half])

end Points

/-- The group functor on commutative rings whose points over `R` are the solutions `y` of
`2y² = y`: the square roots of unity `1 - 4y` that equal `1` where `2` is not invertible. -/
def functor : CommAlgCat.{0} ℤ ⥤ GrpCat.{0} where
  obj R := GrpCat.of (Points R)
  map f := GrpCat.ofHom (mapHom f.hom.toRingHom)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coordinate ring `ℤ[Y] / (2Y² - Y)`. -/
abbrev CoordRing : Type := AdjoinRoot (2 * X ^ 2 - X : ℤ[X])

/-- The class of `Y` in `ℤ[Y] / (2Y² - Y)` is a solution of `2y² = y`. -/
theorem two_mul_root_mul_root :
    2 * AdjoinRoot.root (2 * X ^ 2 - X : ℤ[X]) * AdjoinRoot.root (2 * X ^ 2 - X : ℤ[X]) =
      AdjoinRoot.root (2 * X ^ 2 - X : ℤ[X]) := by
  have h := AdjoinRoot.eval₂_root (2 * X ^ 2 - X : ℤ[X])
  simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_ofNat] at h
  linear_combination h

/-- The ring `ℤ[Y] / (2Y² - Y)` corepresents the functor: a ring map out of it is the image of
`Y`. -/
def corep : (functor ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of ℤ CoordRing) where
  homEquiv {S} :=
    { toFun := fun g => (⟨g.hom (AdjoinRoot.root _), by
        have := congrArg g.hom two_mul_root_mul_root
        simpa [map_ofNat] using this⟩ : Points S)
      invFun := fun (a : Points S) => CommAlgCat.ofHom
        (AdjoinRoot.liftAlgHom _ (Algebra.ofId ℤ S) a.1 (by
          simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_X, eval₂_ofNat]
          linear_combination a.2))
      left_inv := fun g => CommAlgCat.hom_ext (AdjoinRoot.algHom_ext (by simp))
      right_inv := fun (a : Points S) => Subtype.ext (by simp) }
  homEquiv_comp _ _ := Subtype.ext rfl

/-- The group functor of the solutions of `2y² = y` is corepresentable. -/
instance : (functor ⋙ forget GrpCat).IsCorepresentable := corep.isCorepresentable

/-- The inclusion in the multiplicative group, `y ↦ 1 - 4y`. -/
def toUnitsHom : functor ⟶ AlgebraicGeometry.AffineGroupScheme.PointsExample.unitsGroup ℤ where
  app _ := GrpCat.ofHom toUnits
  naturality _ _ f := GrpCat.hom_ext (MonoidHom.ext fun a => toUnits_mapHom f.hom.toRingHom a)

/-- The representation on `ℤ` in which the point `y` acts as multiplication by `1 - 4y`. -/
def scalarHom : functor ⟶ Module.generalLinearGroupFunctor ℤ ℤ :=
  toUnitsHom ≫ Module.GeneralLinearBasis.weightHom ℤ ℤ 1

/-- The point `y` acts as the homothety of ratio `1 - 4y`. -/
theorem scalarHom_app (R : CommAlgCat.{0} ℤ) (a : Points R) :
    (scalarHom.app R).hom a = Module.GeneralLinearBasis.homothety ℤ R (toUnits a) := by
  have h : (scalarHom.app R).hom a =
      ((Module.GeneralLinearBasis.weightHom ℤ ℤ 1).app R).hom (toUnits a) := rfl
  rw [h]
  exact congrArg (Module.GeneralLinearBasis.homothety ℤ R) (pow_one _)

/-- The representation `scalarHom` is injective on the points over every ring. -/
theorem injective_scalarHom_app (R : CommAlgCat.{0} ℤ) :
    Function.Injective (scalarHom.app R).hom := by
  intro (a : Points R) (b : Points R) h
  rw [scalarHom_app, scalarHom_app] at h
  exact toUnits_injective (Module.GeneralLinearBasis.homothety_injective R h)

/-- Over `ℚ` the point `1 / 2` acts as the base change of the homothety of ratio `-1` of `ℤ`. -/
theorem scalarHom_app_half :
    (scalarHom.app (CommAlgCat.of ℤ ℚ)).hom half =
      ((Module.generalLinearGroupFunctor ℤ ℤ).map
        (CommAlgCat.ofHom (Algebra.ofId ℤ ℚ) : CommAlgCat.of ℤ ℤ ⟶ CommAlgCat.of ℤ ℚ)).hom
        (Module.GeneralLinearBasis.homothety ℤ ℤ (-1)) := by
  rw [scalarHom_app, toUnits_half]
  change _ = Units.map (Module.End.baseChangeAlgHom (Algebra.ofId ℤ ℚ))
    (Module.GeneralLinearBasis.homothety ℤ ℤ (-1))
  rw [Module.GeneralLinearBasis.map_homothety]
  congr 1

end AlgebraicGroup.PuncturedMuTwo
