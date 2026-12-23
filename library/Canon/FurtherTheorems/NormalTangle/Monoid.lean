/-
The monoid with involution of framed tangles of dimension zero.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Juxtaposition
import Mathlib.Algebra.Star.Basic
import Mathlib.GroupTheory.EckmannHilton

/-!
# The monoid of framed points

The isotopy classes of framed `0`-tangles in `k + 1` dimensions form a monoid with involution: the
product puts two tangles side by side, and the involution, the duality of Baez and Dolan, reflects
the last coordinate.  For `k > 0` the monoid is commutative, and the product does not depend on the
direction in which the tangles stand side by side.

## Main definitions

* `FurtherTheorems.FramedPoints.IsotopyClass k`: the isotopy classes.
* `FurtherTheorems.FramedPoints.IsotopyClass.monoid`, `FurtherTheorems.FramedPoints.IsotopyClass.starMul`:
  their product and their involution.

## Main results

* `FurtherTheorems.FramedPoints.isotopyClass_beside`: juxtaposition in every direction is the product.
* `FurtherTheorems.FramedPoints.IsotopyClass.mul_comm_of_pos`: it is commutative in at least two
  dimensions.
-/

namespace FurtherTheorems.FramedPoints

variable {k : ℕ}

instance setoid (k : ℕ) : Setoid (FramedPoints k) :=
  ⟨IsIsotopic, .refl, .symm, .trans⟩

/-- The isotopy classes of framed `0`-tangles in `k + 1` dimensions. They are those of oriented
`0`-tangles: two framed ones are isotopic exactly if their points correspond with equal orientations
of the bases, and on the line in the same order
(`FurtherTheorems.FramedPoints.isIsotopic_iff_exists_equiv`). With juxtaposition and reflection they
are the free monoid with involution on a point, commutative in at least two dimensions
(`FurtherTheorems.FramedPoints.exists_isFreeStarMonoidOn`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
def IsotopyClass (k : ℕ) : Type :=
  Quotient (setoid k)

/-- The isotopy class of a framed `0`-tangle. -/
def isotopyClass (S : FramedPoints k) : IsotopyClass k :=
  Quotient.mk _ S

theorem isotopyClass_eq_iff {S T : FramedPoints k} :
    S.isotopyClass = T.isotopyClass ↔ S.IsIsotopic T :=
  Quotient.eq

theorem beside_equiv_beside {S S' T T' : FramedPoints k} (i : Fin (k + 1)) (h : S ≈ S')
    (h' : T ≈ T') : S.beside i T ≈ S'.beside i T' :=
  IsIsotopic.beside i h h'

theorem mirror_equiv_mirror {S T : FramedPoints k} (i : Fin (k + 1)) (h : S ≈ T) :
    S.mirror i ≈ T.mirror i :=
  IsIsotopic.mirror i h

namespace IsotopyClass

/-- Juxtaposition of isotopy classes in the direction `i`. -/
noncomputable def beside (i : Fin (k + 1)) : IsotopyClass k → IsotopyClass k → IsotopyClass k :=
  Quotient.map₂ (fun S T => S.beside i T) fun _ _ h _ _ h' => beside_equiv_beside i h h'

theorem beside_assoc (i : Fin (k + 1)) (a b c : IsotopyClass k) :
    beside i (beside i a b) c = beside i a (beside i b c) := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction c using Quotient.ind
  exact Quotient.sound (isIsotopic_beside_assoc _ _ _ _)

theorem isUnital_beside (i : Fin (k + 1)) :
    EckmannHilton.IsUnital (beside i) (empty k).isotopyClass where
  left_id := by
    rintro ⟨S⟩
    exact Quotient.sound (isIsotopic_empty_beside i S)
  right_id := by
    rintro ⟨S⟩
    exact Quotient.sound (isIsotopic_beside_empty i S)

/-- The monoid of isotopy classes of framed `0`-tangles: the product places two tangles side by side
along the last coordinate, and the tangle without points is the unit. Juxtaposition along any other
coordinate gives the same product (`FurtherTheorems.FramedPoints.isotopyClass_beside`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
noncomputable instance monoid : Monoid (IsotopyClass k) where
  mul := beside (Fin.last k)
  mul_assoc := beside_assoc _
  one := (empty _).isotopyClass
  one_mul := (isUnital_beside _).left_id
  mul_one := (isUnital_beside _).right_id

/-- Reflection of isotopy classes in the direction `i`. -/
noncomputable def mirror (i : Fin (k + 1)) : IsotopyClass k → IsotopyClass k :=
  Quotient.map (fun S => S.mirror i) fun _ _ => mirror_equiv_mirror i

theorem mirror_involutive (i : Fin (k + 1)) : Function.Involutive (mirror i) := by
  rintro ⟨S⟩
  exact Quotient.sound (isIsotopic_mirror_mirror _ S)

theorem mirror_beside (i : Fin (k + 1)) (a b : IsotopyClass k) :
    mirror i (beside i a b) = beside i (mirror i b) (mirror i a) := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  exact Quotient.sound (isIsotopic_mirror_beside _ _ _)

/-- The involution of the monoid of framed `0`-tangles, their duality: the last coordinate is
reflected, also in the bases. With it the isotopy classes are the free monoid with involution on a
point, commutative in at least two dimensions
(`FurtherTheorems.FramedPoints.exists_isFreeStarMonoidOn`).

See more: baez-dolan-higher-dimensional-algebra-tqft p.24
See more: baez-dolan-higher-dimensional-algebra-tqft p.25 -/
noncomputable instance starMul : StarMul (IsotopyClass k) where
  star := mirror (Fin.last k)
  star_involutive := mirror_involutive _
  star_mul := mirror_beside _

theorem beside_beside {i j : Fin (k + 1)} (hij : i ≠ j) (a b c d : IsotopyClass k) :
    beside j (beside i a b) (beside i c d) = beside i (beside j a c) (beside j b d) := by
  induction a using Quotient.ind
  induction b using Quotient.ind
  induction c using Quotient.ind
  induction d using Quotient.ind
  exact Quotient.sound (isIsotopic_beside_beside _ _ _ _ _ _ hij)

/-- In at least two dimensions juxtaposition is commutative up to isotopy. -/
theorem mul_comm_of_pos (hk : 0 < k) (a b : IsotopyClass k) : a * b = b * a :=
  have h : (0 : Fin (k + 1)) ≠ Fin.last k := by simpa [Fin.ext_iff] using hk.ne
  (EckmannHilton.mul_comm (isUnital_beside 0) (isUnital_beside (Fin.last k))
    fun _ _ _ _ => beside_beside h.symm _ _ _ _).comm a b

end IsotopyClass

/-- The product of isotopy classes is juxtaposition in any direction. -/
theorem isotopyClass_beside (S T : FramedPoints k) (i : Fin (k + 1)) :
    (S.beside i T).isotopyClass = S.isotopyClass * T.isotopyClass := by
  rcases eq_or_ne i (Fin.last k) with rfl | hi
  · rfl
  · exact congrFun₂ (EckmannHilton.mul (IsotopyClass.isUnital_beside i)
      (IsotopyClass.isUnital_beside (Fin.last k))
      fun _ _ _ _ => IsotopyClass.beside_beside hi.symm _ _ _ _) S.isotopyClass T.isotopyClass

end FurtherTheorems.FramedPoints
