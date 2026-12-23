/-
Elementary two-dimensional cobordisms: the count of circles by a field theory.
-/
import Canon.Bordism.TwoDim.ElementaryCobordism
import Canon.Lemmas.Bordism.CirclePairing
import Canon.Lemmas.Bordism.Circles
import Canon.Lemmas.Bordism.TQFT

/-!
# Elementary cobordisms and the dimensions of the values of a field theory

A topological quantum field theory `Z` with values in vector spaces has values of finite
dimension, the dimension of the value on a disjoint union being the product of the dimensions.
An elementary cobordism removes one circle from its source or adds one circle to it, so the
dimensions of the values of `Z` on its source and on its target differ by the factor
`dim Z(S¹)`.  For a theory with `dim Z(S¹) = 2` this tells apart the elementary cobordisms from
the identities, the permutations and the composites of two pieces.

## Main results

* `BordismB.TQFT.finrank_obj_unit`, `BordismB.TQFT.finrank_obj_tensor`,
  `BordismB.TQFT.finrank_obj_eq_of_iso`: the dimensions of the values of a theory.
* `BordismB.TQFT.finrank_obj_ne_zero`: a two-dimensional theory with a nonzero value on the
  circle has nonzero values.
* `BordismB.TQFT.exists_finrank_obj_circle_eq_two`: a two-dimensional theory over the rational
  numbers whose value on the circle has dimension two.
* `BordismB.Hom.IsElementary.finrank_obj`: the dimensions at the two ends of an elementary
  cobordism.
* `BordismB.Hom.not_isElementary_of_endo`: no morphism from an object to itself is elementary.
-/

open CategoryTheory MonoidalCategory

universe u

namespace BordismB

namespace TQFT

section Dimension

variable {m : ℕ} {K : Type u} [Field K] (Z : TQFT m (ModuleCat.{u} K))

/-- The value of a theory with values in vector spaces on the empty manifold has dimension
one. -/
theorem finrank_obj_unit : Module.finrank K (Z.obj (𝟙_ (ClosedOrientedManifold m))) = 1 :=
  (Functor.Monoidal.εIso Z.toFunctor).symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)

/-- The dimension of the value of a theory with values in vector spaces on a disjoint union is
the product of the dimensions of its values on the two pieces. -/
theorem finrank_obj_tensor (X Y : ClosedOrientedManifold m) :
    Module.finrank K (Z.obj (X ⊗ Y)) =
      Module.finrank K (Z.obj X) * Module.finrank K (Z.obj Y) := by
  have := finite_obj Z X
  have := finite_obj Z Y
  exact (Functor.Monoidal.μIso Z.toFunctor X Y).symm.toLinearEquiv.finrank_eq.trans
    (Module.finrank_tensorProduct ..)

/-- The values of a theory on isomorphic objects have the same dimension. -/
theorem finrank_obj_eq_of_iso {X Y : ClosedOrientedManifold m} (e : X ≅ Y) :
    Module.finrank K (Z.obj X) = Module.finrank K (Z.obj Y) :=
  (Z.toFunctor.mapIso e).toLinearEquiv.finrank_eq

end Dimension

section TwoDim

variable {K : Type u} [Field K] (Z : TQFT 1 (ModuleCat.{u} K))

/-- A two-dimensional theory whose value on the circle is not zero has no zero value: every
closed oriented one-dimensional manifold is a disjoint union of circles. -/
theorem finrank_obj_ne_zero (h : Module.finrank K (Z.obj circle) ≠ 0)
    (X : ClosedOrientedManifold 1) : Module.finrank K (Z.obj X) ≠ 0 := by
  have := connectedSpace_circle
  refine ClosedOrientedManifold.induction_on_circles
    (P := fun X => Module.finrank K (Z.obj X) ≠ 0) circle (fun M N φ hφ hM => ?_) ?_
    (fun N hN => ?_) X
  · rwa [← finrank_obj_eq_of_iso Z (ClosedOrientedManifold.isoOfDiffeo φ hφ)]
  · rw [← ClosedOrientedManifold.tensorUnit_eq, finrank_obj_unit]
    exact one_ne_zero
  · rw [← ClosedOrientedManifold.tensorObj_eq, finrank_obj_tensor]
    exact mul_ne_zero h hN

/-- There is a two-dimensional theory over the rational numbers whose value on the circle has
dimension two: the theory of the algebra of functions on a set with two elements. -/
theorem exists_finrank_obj_circle_eq_two :
    ∃ Z : TQFT 1 (ModuleCat.{0} ℚ), Module.finrank ℚ (Z.obj circle) = 2 := by
  obtain ⟨Z, φ, -⟩ := exists_basis_weighted ℚ (ι := Fin 2) fun _ => 1
  exact ⟨Z, (Module.finrank_eq_card_basis φ).trans (Fintype.card_fin 2)⟩

end TwoDim

end TQFT

namespace Hom

variable {K : Type u} [Field K] {X Y : ClosedOrientedManifold 1}

/-- An elementary cobordism changes the dimension of the value of a two-dimensional theory `Z`
by the factor `dim Z(S¹)`: the disc and the reversed pair of pants add a circle, the cap and
the pair of pants remove one, and the cylinders change nothing. -/
theorem IsElementary.finrank_obj (Z : TQFT 1 (ModuleCat.{u} K)) {f : X ⟶ Y}
    (hf : IsElementary f) :
    Module.finrank K (Z.obj Y) = Module.finrank K (Z.obj circle) * Module.finrank K (Z.obj X) ∨
      Module.finrank K (Z.obj X) =
        Module.finrank K (Z.obj circle) * Module.finrank K (Z.obj Y) := by
  have h1 : Module.finrank K (Z.obj (ClosedOrientedManifold.empty 1)) = 1 :=
    TQFT.finrank_obj_unit Z
  have h2 : Module.finrank K (Z.obj (circle.sum circle)) =
      Module.finrank K (Z.obj circle) * Module.finrank K (Z.obj circle) :=
    TQFT.finrank_obj_tensor Z circle circle
  induction hf with
  | cap => exact Or.inr (by rw [h1, mul_one])
  | disc => exact Or.inl (by rw [h1, mul_one])
  | copants => exact Or.inl h2
  | pants => exact Or.inr h2
  | whiskerLeft P _ ih =>
    rw [TQFT.finrank_obj_tensor, TQFT.finrank_obj_tensor]
    exact ih.imp (fun h => by rw [h, mul_left_comm]) fun h => by rw [h, mul_left_comm]
  | whiskerRight _ Q ih =>
    rw [TQFT.finrank_obj_tensor, TQFT.finrank_obj_tensor]
    exact ih.imp (fun h => by rw [h, mul_assoc]) fun h => by rw [h, mul_assoc]

/-- No morphism from an object to itself is an elementary cobordism: an elementary cobordism
has one circle more or one circle less at its target than at its source. -/
theorem not_isElementary_of_endo (f : X ⟶ X) : ¬ IsElementary f := by
  intro hf
  obtain ⟨Z, hZ⟩ := TQFT.exists_finrank_obj_circle_eq_two
  have hX := TQFT.finrank_obj_ne_zero Z (by rw [hZ]; exact two_ne_zero) X
  have h := hf.finrank_obj Z
  rw [hZ] at h
  omega

end Hom

end BordismB
