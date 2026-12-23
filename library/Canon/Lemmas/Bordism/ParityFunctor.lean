/-
The parity of the number of points: a monoidal functor from the oriented bordism category of
dimension zero to the super lines which does not preserve the symmetry.
-/
import Canon.Bordism.Monoidal
import Canon.Bordism.PositivePoint
import Canon.Lemmas.Bordism.SignedCountInvariant
import Canon.Lemmas.CategoryTheory.KoszulLine

/-!
# The parity of the number of points

A closed oriented manifold of dimension zero is a finite set of points with signs.  The parity
of its number of points is also the parity of its signed count, which two ends of a bordism
share.  So the parity is a functor from the oriented bordism category of dimension zero to the
groupoid of super lines, with every bordism sent to the sign `1`.  The parity is additive on
disjoint unions, and with the identities as comparison maps this functor is monoidal.

It is not symmetric monoidal.  It takes the positive point to the odd line, and the exchange of
two positive points to the sign `1`, while the symmetry of the odd line with itself is the
sign `-1`.

## Main definitions

* `BordismB.pointParity M`: the parity of the number of points of `M`.
* `BordismB.parityFunctor`: the parity as a functor to the super lines, which is monoidal.

## Main statements

* `BordismB.isEmpty_braided_parityFunctor`: no monoidal structure of the parity functor
  preserves the symmetry.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace BordismB

open ClosedOrientedManifold

open Classical in
/-- The parity of the number of points of a closed oriented manifold of dimension zero: the
class modulo `2` of its signed count, the number of positive points minus the number of negative
points. -/
def pointParity (M : ClosedOrientedManifold 0) : ZMod 2 :=
  ((∑ᶠ x : M.carrier,
    if M.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
    else -1 : ℤ) : ZMod 2)

/-- The two ends of a bordism have the same parity. -/
theorem pointParity_eq_of_bordism {M N : ClosedOrientedManifold 0} (W : BordismB M N) :
    pointParity M = pointParity N :=
  congrArg (Int.cast : ℤ → ZMod 2) (finsum_sign_eq_of_bordism W)

/-- The source and the target of a morphism of the bordism category have the same parity. -/
theorem pointParity_eq_of_hom {M N : ClosedOrientedManifold 0} (f : M ⟶ N) :
    pointParity M = pointParity N := by
  obtain ⟨W, -⟩ := Hom.exists_rep f
  exact pointParity_eq_of_bordism W

/-- The parity is additive on disjoint unions. -/
theorem pointParity_sum (M N : ClosedOrientedManifold 0) :
    pointParity { carrier := M.carrier ⊕ N.carrier
                  orientation := M.orientation.sum N.orientation } =
      pointParity M + pointParity N := by
  have : Finite M.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have : Finite N.carrier := Manifold.finite_of_chartedSpace_euclidean_zero _
  have := Fintype.ofFinite M.carrier
  have := Fintype.ofFinite N.carrier
  unfold pointParity
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    ← Int.cast_add]
  exact congrArg (Int.cast : ℤ → ZMod 2) (Fintype.sum_sum_type _)

/-- The parity of a tensor product in the bordism category is the sum of the parities. -/
theorem pointParity_tensorObj (M N : ClosedOrientedManifold 0) :
    pointParity (M ⊗ N) = pointParity M + pointParity N :=
  pointParity_sum M N

open Classical in
/-- The parity of the unit object, the empty manifold, is even. -/
theorem pointParity_tensorUnit : pointParity (𝟙_ (ClosedOrientedManifold 0)) = 0 := by
  have h : (∑ᶠ x : (empty 0).carrier,
      if (empty 0).orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
      else -1) = 0 := finsum_of_isEmpty _
  exact (congrArg (Int.cast : ℤ → ZMod 2) h).trans Int.cast_zero

open Classical in
/-- The parity of the positive point is odd. -/
theorem pointParity_point : pointParity point = 1 := by
  have h := finsum_eq_single (fun x : EuclideanSpace ℝ (Fin 0) =>
      if point.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
      else -1) 0
    (fun x hx => absurd (Subsingleton.elim x 0) hx)
  have h1 : (∑ᶠ x : point.carrier,
      if point.orientation.toFun x = (Manifold.Orientation.euclidean 0).toFun 0 then (1 : ℤ)
      else -1) = 1 := h.trans (if_pos rfl)
  exact (congrArg (Int.cast : ℤ → ZMod 2) h1).trans Int.cast_one

/-- The parity functor: a closed oriented manifold of dimension zero goes to the super line with
the parity of its number of points, and every class of bordisms to the sign `1`. -/
def parityFunctor : ClosedOrientedManifold 0 ⥤ KoszulLine where
  obj M := ⟨pointParity M⟩
  map f := ⟨congrArg KoszulLine.mk (pointParity_eq_of_hom f), 1⟩
  map_id _ := KoszulLine.hom_ext rfl
  map_comp _ _ := KoszulLine.hom_ext (mul_one 1).symm

/-- The parity functor sends a manifold to the super line of the parity of its number of
points. -/
@[simp]
theorem parityFunctor_obj_parity (M : ClosedOrientedManifold 0) :
    (parityFunctor.obj M).parity = pointParity M :=
  rfl

/-- The parity functor sends every class of bordisms to the sign `1`. -/
@[simp]
theorem parityFunctor_map_sign {M N : ClosedOrientedManifold 0} (f : M ⟶ N) :
    (parityFunctor.map f).sign = 1 :=
  rfl

/-- The monoidal structure of the parity functor: its comparison maps are the sign `1`. -/
instance parityFunctorMonoidal : parityFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := KoszulLine.isoMk (congrArg KoszulLine.mk pointParity_tensorUnit.symm) 1
      μIso := fun M N => KoszulLine.isoMk (congrArg KoszulLine.mk (pointParity_tensorObj M N).symm) 1
      μIso_hom_natural_left := fun _ _ => KoszulLine.hom_ext rfl
      μIso_hom_natural_right := fun _ _ => KoszulLine.hom_ext rfl
      associativity := fun _ _ _ => KoszulLine.hom_ext rfl
      left_unitality := fun _ => KoszulLine.hom_ext rfl
      right_unitality := fun _ => KoszulLine.hom_ext rfl }

/-- No monoidal structure of the parity functor preserves the symmetry: whatever the comparison
maps are, the exchange of two positive points goes to the sign `1`, and the symmetry of the odd
line with itself is the sign `-1`. -/
theorem isEmpty_braided_parityFunctor : IsEmpty parityFunctor.Braided := by
  refine ⟨fun h => ?_⟩
  have h1 := congrArg KoszulLine.Hom.sign (h.braided point point)
  rw [KoszulLine.comp_sign, KoszulLine.comp_sign, parityFunctor_map_sign,
    KoszulLine.braiding_hom_sign, parityFunctor_obj_parity, pointParity_point,
    KoszulLine.koszul_one_one, mul_one] at h1
  have h2 : (1 : ℤˣ) = -1 := mul_right_cancel ((one_mul _).trans h1)
  exact absurd h2 (by decide)

end BordismB
