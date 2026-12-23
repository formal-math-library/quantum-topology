/-
The affine group of changes of a formal coordinate.
-/
import Canon.AlgebraicGeometry.FormalGroup.Coordinate
import Canon.Lemmas.RingTheory.HopfAlgebra.OfPointGroup
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The affine group of changes of a formal coordinate

The changes of a formal coordinate over a commutative `k`-algebra `R` are the power series
`a₀ t + a₁ t² + ⋯` over `R` with `a₀` a unit, and they form a group under substitution.  This group
functor is corepresented by the ring `k[a₀^{±1}, a₁, a₂, …]`, which is therefore a Hopf algebra.  It
is not of finite type.

## Main definitions

* `ComplementaryLemmas.FormalCoordinate.ChangeRing k`: the ring, with its structure of a Hopf algebra.
* `ComplementaryLemmas.FormalCoordinate.universalPoint k`: the universal change of coordinate.

## Main results

* `ComplementaryLemmas.FormalCoordinate.map_comul_series`: the comultiplication is substitution.
-/

noncomputable section

universe u

open CategoryTheory TensorProduct
open Algebra.TensorProduct (includeLeft includeRight)

namespace ComplementaryLemmas.FormalCoordinate

variable (k : Type u) [CommRing k]

/-- The functions on the group of changes of a formal coordinate: polynomials in the coefficients
`a₀, a₁, …` of the series `a₀ t + a₁ t² + ⋯`, with `a₀` inverted. -/
def ChangeRing : Type u :=
  Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k)

instance : CommRing (ChangeRing k) :=
  inferInstanceAs (CommRing (Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k)))

instance : Algebra k (ChangeRing k) :=
  inferInstanceAs (Algebra k (Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k)))

/-- The coefficient of `t ^ (n + 1)` as a function on the group. -/
def coordinate (n : ℕ) : ChangeRing k :=
  algebraMap (MvPolynomial ℕ k) (Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k))
    (MvPolynomial.X n)

/-- The first coefficient is invertible. -/
theorem isUnit_coordinate_zero : IsUnit (coordinate k 0) :=
  IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (MvPolynomial.X 0)) _

variable {k} {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Two maps out of the ring that agree at the coefficients are equal. -/
@[ext high]
theorem algHom_ext {f g : ChangeRing k →ₐ[k] R}
    (h : ∀ n, f (coordinate k n) = g (coordinate k n)) : f = g := by
  change Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k) →ₐ[k] R at f g
  exact IsLocalization.algHom_ext (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial ℕ k))
    (MvPolynomial.algHom_ext h)

/-- The map with given values at the coefficients, the first of them a unit. -/
def lift (c : ℕ → R) (hc : IsUnit (c 0)) : ChangeRing k →ₐ[k] R :=
  show Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k) →ₐ[k] R from
    IsLocalization.liftAlgHom (M := Submonoid.powers (MvPolynomial.X 0 : MvPolynomial ℕ k))
      (f := MvPolynomial.aeval c) fun y ↦ by
        obtain ⟨_, n, rfl⟩ := y
        simpa using hc.pow n

/-- The map has the given values. -/
@[simp]
theorem lift_coordinate (c : ℕ → R) (hc : IsUnit (c 0)) (n : ℕ) :
    lift (k := k) c hc (coordinate k n) = c n :=
  (IsLocalization.lift_eq (S := Localization.Away (MvPolynomial.X 0 : MvPolynomial ℕ k)) _ _).trans
    (MvPolynomial.aeval_X c n)

/-- The change of coordinate with given coefficients, the first of them a unit. -/
def ofCoefficients (c : ℕ → R) (hc : IsUnit (c 0)) : (PowerSeries.CoordSubstMonoid R)ˣ :=
  have h0 : (PowerSeries.X * PowerSeries.mk c).constantCoeff = 0 := by simp
  have h1 : IsUnit (PowerSeries.coeff 1 (PowerSeries.X * PowerSeries.mk c)) := by
    rwa [← zero_add 1, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
  { val := ⟨PowerSeries.X * PowerSeries.mk c, h0⟩
    inv := ⟨_, PowerSeries.constantCoeff_substInvOfIsUnit _ h1⟩
    val_inv := PowerSeries.CoordSubstMonoid.ext
      (PowerSeries.subst_substInvOfIsUnit_right _ h0 h1)
    inv_val := PowerSeries.CoordSubstMonoid.ext
      (PowerSeries.subst_substInvOfIsUnit_left _ h0 h1) }

/-- Two changes of coordinate with the same coefficients are equal. -/
theorem change_ext {f g : (PowerSeries.CoordSubstMonoid R)ˣ}
    (h : ∀ n, PowerSeries.coeff (n + 1) f.val.toPowerSeries =
      PowerSeries.coeff (n + 1) g.val.toPowerSeries) : f = g := by
  refine Units.ext (PowerSeries.CoordSubstMonoid.ext (PowerSeries.ext fun n ↦ ?_))
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, f.val.constantCoeff_eq_zero,
      g.val.constantCoeff_eq_zero]
  | succ n => exact h n

/-- The first coefficient of a change of coordinate is a unit. -/
theorem isUnit_coeff_one (f : (PowerSeries.CoordSubstMonoid R)ˣ) :
    IsUnit (PowerSeries.coeff 1 f.val.toPowerSeries) := by
  refine IsUnit.of_mul_eq_one (PowerSeries.coeff 1 f.inv.toPowerSeries) ?_
  rw [← PowerSeries.coeff_one_subst_eq_mul _ _ f.inv.constantCoeff_eq_zero]
  exact (congrArg (fun h : PowerSeries.CoordSubstMonoid R ↦ PowerSeries.coeff 1 h.toPowerSeries)
    f.val_inv).trans PowerSeries.coeff_one_X

variable (k) in
/-- The changes of a formal coordinate as a functor on commutative `k`-algebras. -/
def changes : CommAlgCat.{u} k ⥤ GrpCat.{u} :=
  forget₂ (CommAlgCat.{u} k) CommRingCat.{u} ⋙ PowerSeries.coordChangeGroup

variable (k) in
/-- The universal change of coordinate. -/
def universalPoint : CommAlgCat.UniversalPoint (changes k) (ChangeRing k) where
  point := ofCoefficients (coordinate k) (isUnit_coordinate_zero k)
  bijective C := by
    have key : ∀ (f : CommAlgCat.of k (ChangeRing k) ⟶ C) (n : ℕ),
        PowerSeries.coeff (n + 1) ((changes k).map f
          (ofCoefficients (coordinate k) (isUnit_coordinate_zero k))).val.toPowerSeries =
            f.hom (coordinate k n) := fun f n ↦ by
      change PowerSeries.coeff (n + 1) (PowerSeries.map f.hom.toRingHom
        (PowerSeries.X * PowerSeries.mk (coordinate k))) = _
      rw [PowerSeries.coeff_map, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      rfl
    refine ⟨fun f g h ↦ CommAlgCat.hom_ext (algHom_ext fun n ↦ ?_),
      fun g : (PowerSeries.CoordSubstMonoid C)ˣ ↦ ?_⟩
    · rw [← key, ← key]
      exact congrArg (fun x : (PowerSeries.CoordSubstMonoid C)ˣ ↦
        PowerSeries.coeff (n + 1) x.val.toPowerSeries) h
    · let c : ℕ → C := fun n ↦ PowerSeries.coeff (n + 1) g.val.toPowerSeries
      exact ⟨CommAlgCat.ofHom (lift (k := k) c (isUnit_coeff_one g)),
        change_ext fun n ↦ (key _ n).trans (lift_coordinate c (isUnit_coeff_one g) n)⟩

instance instHopfAlgebra : HopfAlgebra k (ChangeRing k) :=
  (universalPoint k).hopfAlgebra

variable (k) in
/-- The universal series `a₀ t + a₁ t² + ⋯`. -/
def series : PowerSeries (ChangeRing k) :=
  PowerSeries.X * PowerSeries.mk (coordinate k)

/-- **The comultiplication is substitution**: it sends the universal series to the first copy of
it with the second copy substituted for the variable. -/
theorem map_comul_series :
    (series k).map (Bialgebra.comulAlgHom k (ChangeRing k)).toRingHom =
      ((series k).map (includeLeft : _ →ₐ[k] ChangeRing k ⊗[k] ChangeRing k).toRingHom).subst
        ((series k).map (includeRight : _ →ₐ[k] ChangeRing k ⊗[k] ChangeRing k).toRingHom) :=
  congrArg (fun x : (PowerSeries.CoordSubstMonoid (ChangeRing k ⊗[k] ChangeRing k))ˣ ↦
    x.val.toPowerSeries) (universalPoint k).value_comul

/-- The counit sends the universal series to the variable. -/
theorem map_counit_series :
    (series k).map (Bialgebra.counitAlgHom k (ChangeRing k)).toRingHom = PowerSeries.X :=
  congrArg (fun x : (PowerSeries.CoordSubstMonoid k)ˣ ↦ x.val.toPowerSeries)
    (universalPoint k).value_counit

end ComplementaryLemmas.FormalCoordinate
