import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.AffineOpen
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Sheaf
import Canon.Lemmas.DerivedGeometry.VectorFields

/-!
# Vector fields in coordinates

On a smooth scheme in characteristic zero the affine opens with coordinates form a basis. On such
an open the coordinate derivations are vector fields which commute, and every vector field on a
smaller open is their combination with its values on the coordinates as coefficients.

## Main results

* `DerivedGeometry.IsVectorField.eq_sum`: expansion in the coordinate fields.
* `DerivedGeometry.exists_coordinates_le`: coordinate opens form a basis.
-/

universe u

noncomputable section

namespace DerivedGeometry

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

attribute [local instance] sectionsAlgebra

section Ring

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} {U : X.left.Opens}

namespace IsVectorField

variable {v w : differentialOperatorsOn X U}

/-- The sum of vector fields is one. -/
theorem add (hv : IsVectorField v) (hw : IsVectorField w) : IsVectorField (v + w) := fun V a b => by
  change v.1 V (a * b) + w.1 V (a * b) = a * (v.1 V b + w.1 V b) + b * (v.1 V a + w.1 V a)
  rw [hv, hw]
  ring

/-- The difference of vector fields is one. -/
theorem sub (hv : IsVectorField v) (hw : IsVectorField w) : IsVectorField (v - w) := fun V a b => by
  change v.1 V (a * b) - w.1 V (a * b) = a * (v.1 V b - w.1 V b) + b * (v.1 V a - w.1 V a)
  rw [hv, hw]
  ring

variable (U) in
/-- Zero is a vector field. -/
theorem zero : IsVectorField (0 : differentialOperatorsOn X U) := fun V a b => by
  change (0 : Γ(X.left, V.1)) = a * 0 + b * 0
  ring

/-- The commutator of two vector fields is one. -/
theorem commutator (hv : IsVectorField v) (hw : IsVectorField w) :
    IsVectorField (v * w - w * v) := fun V a b => by
  change v.1 V (w.1 V (a * b)) - w.1 V (v.1 V (a * b)) =
    a * (v.1 V (w.1 V b) - w.1 V (v.1 V b)) + b * (v.1 V (w.1 V a) - w.1 V (v.1 V a))
  simp only [hv _, hw _, map_add]
  ring

/-- A vector field kills constants. -/
theorem algebraMap_eq_zero (hv : IsVectorField v) (V : {V : X.left.Opens // V ≤ U}) (c : k) :
    v.1 V (algebraMap k Γ(X.left, V.1) c) = 0 := by
  have h1 : v.1 V 1 = 0 := by simpa using hv V 1 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

/-- A vector field on an open as a derivation of its functions. -/
def derivation (hv : IsVectorField v) (V : {V : X.left.Opens // V ≤ U}) :
    Derivation k Γ(X.left, V.1) Γ(X.left, V.1) :=
  Derivation.mk' (v.1 V) fun a b => hv V a b

@[simp]
theorem derivation_apply (hv : IsVectorField v) (V : {V : X.left.Opens // V ≤ U})
    (a : Γ(X.left, V.1)) : hv.derivation V a = v.1 V a :=
  rfl

end IsVectorField

end Ring

section Field

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {T : X.left.Opens}
  (hT : IsAffineOpen T) {ι : Type} (c : CoordinateSystem k Γ(X.left, T) ι)

/-- The vector field of a coordinate derivation on an affine open with coordinates. -/
def coordinateField (i : ι) : differentialOperatorsOn X T :=
  (exists_extension hT (c.deriv i)).choose

/-- The fields of coordinate derivations are vector fields. -/
theorem isVectorField_coordinateField (i : ι) : IsVectorField (coordinateField hT c i) :=
  (exists_extension hT (c.deriv i)).choose_spec.1

/-- On the whole open the field is the coordinate derivation. -/
theorem coordinateField_apply (i : ι) (a : Γ(X.left, T)) :
    (coordinateField hT c i).1 ⟨T, le_rfl⟩ a = c.deriv i a :=
  (exists_extension hT (c.deriv i)).choose_spec.2 a

include hT in
/-- The fields of coordinate derivations commute. -/
theorem coordinateField_commute (i j : ι) :
    coordinateField hT c i * coordinateField hT c j =
      coordinateField hT c j * coordinateField hT c i :=
  differentialOperatorsOn_ext hT (LinearMap.ext fun a => by
    change (coordinateField hT c i).1 _ ((coordinateField hT c j).1 _ a) =
      (coordinateField hT c j).1 _ ((coordinateField hT c i).1 _ a)
    erw [coordinateField_apply, coordinateField_apply, coordinateField_apply, coordinateField_apply,
      c.deriv_commute i j])

variable {U : X.left.Opens}

include hT in
/-- A vector field inside a coordinate open that kills the coordinates is zero. -/
theorem IsVectorField.eq_zero_of_coord {v : differentialOperatorsOn X U} (hv : IsVectorField v)
    (h : U ≤ T) (h0 : ∀ i, v.1 ⟨U, le_rfl⟩ (restrictSections X h (c.coord i)) = 0) : v = 0 := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => sections_ext_nhds X fun x hx => ?_)
  obtain ⟨g, hg, hxg⟩ := hT.exists_basicOpen_le ⟨x, hx⟩ ((W.2.trans h) hx)
  refine ⟨_, hg, hxg, ?_⟩
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hT.isLocalization_basicOpen g
  have hgU : X.left.basicOpen g ≤ U := hg.trans W.2
  have hD : hv.derivation ⟨_, hgU⟩ = 0 :=
    (c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)).derivation_ext fun i => by
      change v.1 ⟨_, hgU⟩ (restrictSections X (X.left.basicOpen_le g) (c.coord i)) = 0
      rw [← restrictSections_restrictSections X h hgU, ← v.2.1 ⟨U, le_rfl⟩ ⟨_, hgU⟩ hgU, h0,
        map_zero]
  rw [v.2.1 W ⟨_, hgU⟩ hg]
  exact (Derivation.congr_fun hD _).trans (map_zero _).symm

variable [Fintype ι]

include hT in
/-- A vector field inside a coordinate open is the combination of the coordinate fields with its
values on the coordinates. -/
theorem IsVectorField.eq_sum {v : differentialOperatorsOn X U} (hv : IsVectorField v)
    (h : U ≤ T) :
    v = ∑ i, mulOn X U (v.1 ⟨U, le_rfl⟩ (restrictSections X h (c.coord i))) *
      restrictOperators X h (coordinateField hT c i) := by
  classical
  have hs : IsVectorField (∑ i, mulOn X U (v.1 ⟨U, le_rfl⟩ (restrictSections X h (c.coord i))) *
      restrictOperators X h (coordinateField hT c i)) :=
    Finset.sum_induction _ IsVectorField (fun _ _ => IsVectorField.add) (IsVectorField.zero U)
      fun i _ => ((isVectorField_coordinateField hT c i).restrict h).mulOn_mul _
  refine sub_eq_zero.1 ((hv.sub hs).eq_zero_of_coord hT c h fun j => ?_)
  have hterm : ∀ i, (mulOn X U (v.1 ⟨U, le_rfl⟩ (restrictSections X h (c.coord i))) *
      restrictOperators X h (coordinateField hT c i)).1 ⟨U, le_rfl⟩
        (restrictSections X h (c.coord j)) =
      if i = j then v.1 ⟨U, le_rfl⟩ (restrictSections X h (c.coord i)) else 0 := fun i => by
    change restrictSections X le_rfl (v.1 ⟨U, le_rfl⟩ (restrictSections X h (c.coord i))) *
      (coordinateField hT c i).1 ⟨U, h⟩ (restrictSections X h (c.coord j)) = _
    rw [restrictSections_self, ← (coordinateField hT c i).2.1 ⟨T, le_rfl⟩ ⟨U, h⟩ h,
      coordinateField_apply, c.deriv_coord i j]
    split_ifs <;> simp
  change v.1 ⟨U, le_rfl⟩ _ -
    (∑ i, mulOn X U _ * _ : differentialOperatorsOn X U).1 ⟨U, le_rfl⟩ _ = 0
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq', if_pos (Finset.mem_univ j),
    sub_self]

variable (X)

/-- On a smooth scheme in characteristic zero the affine opens with coordinates form a basis. -/
theorem exists_coordinates_le [Smooth X.hom] {W : X.left.Opens} {x : X.left} (hx : x ∈ W) :
    ∃ T ≤ W, x ∈ T ∧ IsAffineOpen T ∧ ∃ n : ℕ,
      Nonempty (CoordinateSystem k Γ(X.left, T) (Fin n)) := by
  obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
  obtain ⟨g, hg, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ hxU
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have := isScalarTower_restriction X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  exact ⟨_, hg, hxg, hU.basicOpen g, n,
    ⟨c.localization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g)⟩⟩

end Field

end DerivedGeometry
