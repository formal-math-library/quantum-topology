import Canon.ClassicalLanglands.VectorFieldAlgebra
import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeDerivation
import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeSections
import Canon.Lemmas.ClassicalLanglands.Fourier.SpencerFrame

/-!
# Vector fields under extension of the ground field

Let `π : Y ⟶ X` be the projection of the extension of the ground field along `k ⟶ K` and `V` an
affine open of `X` with coordinates. The coordinates pull back to coordinates of `π⁻¹ V`. On an
affine `B ≤ V` a vector field `θ` extends to a vector field on `π⁻¹ B` agreeing with `θ` on the
functions pulled back from `B`, compatibly with brackets and restriction.

## Main results

* `ClassicalLanglands.preimageCoordinates`: the coordinates of the preimage of a chart.
* `ClassicalLanglands.fieldExtend`: the extension of vector fields.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of K))} (π : Y.left ⟶ X.left)
  (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

attribute [local instance] sectionsAlgebra

/-- The vector fields on a preimage as a module over the functions on the open. -/
abbrev preimageFieldsModule (B : X.left.Opens) :
    Module Γ(X.left, B) (vectorFields Y (π ⁻¹ᵁ B)) :=
  Module.compHom _ (π.app B).hom

attribute [local instance] preimageFieldsModule

/-- The coordinates of the preimage of an affine open with coordinates. -/
def preimageCoordinates {V : X.left.Opens} (hV : IsAffineOpen V) {ι : Type*}
    (c : CoordinateSystem k Γ(X.left, V) ι) : CoordinateSystem K Γ(Y.left, π ⁻¹ᵁ V) ι :=
  letI := preimageAlgebra π V
  letI := groundAlgebra k Y (π ⁻¹ᵁ V)
  haveI := isScalarTower_ground (k := k) (Y := Y) (π ⁻¹ᵁ V)
  haveI := isScalarTower_preimage π hπ V
  haveI := isPushout_sections π hπ hV
  c.baseChange K Γ(Y.left, π ⁻¹ᵁ V)

@[simp]
theorem preimageCoordinates_coord {V : X.left.Opens} (hV : IsAffineOpen V) {ι : Type*}
    (c : CoordinateSystem k Γ(X.left, V) ι) (i : ι) :
    (preimageCoordinates π hπ hV c).coord i = π.app V (c.coord i) :=
  rfl

variable {V B : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (hB : B ≤ V)

/-- The pulled back coordinates are the coordinates of the preimage. -/
theorem coordinateOn_preimageCoordinates (i : Fin n) :
    coordinateOn (preimageCoordinates π hπ hV c) (π.preimage_mono hB) i =
      π.app B (coordinateOn c hB i) :=
  (app_restrictSections π hB (c.coord i)).symm

variable [CharZero k] [CharZero K]

/-- The extension of vector fields to the preimage, coordinate derivation to coordinate
derivation. -/
def fieldExtend : vectorFields X B →ₗ[Γ(X.left, B)] vectorFields Y (π ⁻¹ᵁ B) :=
  (coordinateFieldBasis hV c hB).constr ℕ
    (coordinateField (isAffineOpen_preimage π hπ hV) (preimageCoordinates π hπ hV c)
      (π.preimage_mono hB))

/-- The extension of a coordinate derivation. -/
theorem fieldExtend_coordinateFieldBasis (i : Fin n) :
    coordinateFieldBasis (isAffineOpen_preimage π hπ hV) (preimageCoordinates π hπ hV c)
        (π.preimage_mono hB) i =
      fieldExtend π hπ hV c hB (coordinateFieldBasis hV c hB i) := by
  exact (congrFun (coe_coordinateFieldBasis _ _ _) i).trans
    ((coordinateFieldBasis hV c hB).constr_basis ℕ _ i).symm

variable (hBa : IsAffineOpen B)

include hBa in
/-- On functions pulled back from an affine open the coordinate derivations of the preimage are
those of the open. -/
theorem vectorFieldApply_coordinateField_app (i : Fin n) (a : Γ(X.left, B)) :
    vectorFieldApply (coordinateField (isAffineOpen_preimage π hπ hV)
        (preimageCoordinates π hπ hV c) (π.preimage_mono hB) i) (π.app B a) =
      π.app B (vectorFieldApply (coordinateField hV c hB i) a) := by
  let := preimageAlgebra π B
  let := groundAlgebra k Y (π ⁻¹ᵁ B)
  have := isScalarTower_ground (k := k) (Y := Y) (π ⁻¹ᵁ B)
  have := isScalarTower_preimage π hπ B
  let := restrictionAlgebra X hB
  have := isScalarTower_restriction X hB
  have : Algebra.Etale Γ(X.left, V) Γ(X.left, B) :=
    RingHom.etale_algebraMap.1 (etale_restrictSections hV hBa hB)
  let D : Derivation K Γ(Y.left, π ⁻¹ᵁ B) Γ(Y.left, π ⁻¹ᵁ B) :=
    Derivation.mk' (vectorFieldApply (coordinateField (isAffineOpen_preimage π hπ hV)
        (preimageCoordinates π hπ hV c) (π.preimage_mono hB) i))
      fun a b => vectorFieldApply_mul _ a b
  let d : Derivation k Γ(X.left, B) Γ(X.left, B) :=
    Derivation.mk' (vectorFieldApply (coordinateField hV c hB i))
      fun a b => vectorFieldApply_mul _ a b
  refine (c.ofFormallyEtale Γ(X.left, B)).algebraMap_eq_of_coord (D := D) (d := d) (fun j => ?_) a
  refine ((congrArg _ (coordinateOn_preimageCoordinates π hπ hV c hB j).symm).trans
    (vectorFieldApply_coordinateField_coordinateOn (isAffineOpen_preimage π hπ hV)
      (preimageCoordinates π hπ hV c) (π.preimage_mono hB) i j)).trans ?_
  refine Eq.trans ?_ (congrArg (π.app B).hom
    (vectorFieldApply_coordinateField_coordinateOn hV c hB i j)).symm
  split_ifs
  · exact (map_one _).symm
  · exact (map_zero _).symm

include hBa in
/-- The extension of a vector field agrees with it on pulled back functions. -/
theorem vectorFieldApply_fieldExtend (θ : vectorFields X B) (a : Γ(X.left, B)) :
    vectorFieldApply (fieldExtend π hπ hV c hB θ) (π.app B a) =
      π.app B (vectorFieldApply θ a) := by
  have hθ : θ ∈ Submodule.span Γ(X.left, B) (Set.range (coordinateFieldBasis hV c hB)) :=
    (coordinateFieldBasis hV c hB).mem_span θ
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have e := (fieldExtend_coordinateFieldBasis π hπ hV c hB i).symm.trans
      (congrFun (coe_coordinateFieldBasis (isAffineOpen_preimage π hπ hV)
        (preimageCoordinates π hπ hV c) (π.preimage_mono hB)) i)
    exact ((congrArg (fun t => vectorFieldApply t (π.app B a)) e).trans
      (vectorFieldApply_coordinateField_app π hπ hV c hB hBa i a)).trans
        (congrArg (fun t => π.app B (vectorFieldApply t a))
          (congrFun (coe_coordinateFieldBasis hV c hB) i).symm)
  | zero =>
    exact (congrArg (fun t => vectorFieldApply t (π.app B a))
      (fieldExtend π hπ hV c hB).map_zero).trans (map_zero (π.app B).hom).symm
  | add x y _ _ hx hy =>
    refine (congrArg (fun t => vectorFieldApply t (π.app B a))
      ((fieldExtend π hπ hV c hB).map_add x y)).trans ?_
    exact (congrArg₂ (· + ·) hx hy).trans (map_add (π.app B).hom _ _).symm
  | smul r x _ hx =>
    refine (congrArg (fun t => vectorFieldApply t (π.app B a))
      ((fieldExtend π hπ hV c hB).map_smul r x)).trans ?_
    refine (vectorFieldApply_smul (π.app B r) _ _).trans ?_
    exact ((congrArg (π.app B r * ·) hx).trans (map_mul (π.app B).hom _ _).symm).trans
      (congrArg (π.app B).hom (vectorFieldApply_smul r x a).symm)

include hBa in
/-- The extension respects brackets. -/
theorem fieldExtend_lie (θ θ' : vectorFields X B) :
    fieldExtend π hπ hV c hB ⁅θ, θ'⁆ =
      ⁅fieldExtend π hπ hV c hB θ, fieldExtend π hπ hV c hB θ'⁆ := by
  refine vectorFields_ext (isAffineOpen_preimage π hπ hV) (preimageCoordinates π hπ hV c)
    (π.preimage_mono hB) fun j => ?_
  have h := vectorFieldApply_fieldExtend π hπ hV c hB hBa
  have ej := coordinateOn_preimageCoordinates π hπ hV c hB j
  refine ((congrArg _ ej).trans (h _ _)).trans (Eq.trans ?_ (congrArg _ ej).symm)
  refine (map_sub (π.app B).hom _ _).trans ?_
  exact congrArg₂ (· - ·) ((h θ _).symm.trans (congrArg _ (h θ' _).symm))
    ((h θ' _).symm.trans (congrArg _ (h θ _).symm))

include hBa in
/-- The extension commutes with restriction. -/
theorem restrictVectorField_fieldExtend {B' : X.left.Opens} (h : B' ≤ B) (hBa' : IsAffineOpen B')
    (θ : vectorFields X B) :
    restrictVectorField (π.preimage_mono h) (fieldExtend π hπ hV c hB θ) =
      fieldExtend π hπ hV c (h.trans hB) (restrictVectorField h θ) := by
  refine vectorFields_ext (isAffineOpen_preimage π hπ hV) (preimageCoordinates π hπ hV c)
    (π.preimage_mono (h.trans hB)) fun j => ?_
  have e := congrArg (π.app B').hom (restrictSections_restrictSections X hB h (c.coord j))
  have ej := coordinateOn_preimageCoordinates π hπ hV c (h.trans hB) j
  refine Eq.trans ?_
    ((congrArg _ ej).trans (vectorFieldApply_fieldExtend π hπ hV c (h.trans hB) hBa' _ _)).symm
  refine (congrArg _ ej).trans ?_
  refine (congrArg _ (e.symm.trans (app_restrictSections π h _))).trans ?_
  refine (vectorFieldApply_restrict (π.preimage_mono h) _ _).trans ?_
  refine (congrArg _ (vectorFieldApply_fieldExtend π hπ hV c hB hBa θ _)).trans ?_
  refine (app_restrictSections π h _).symm.trans (congrArg (π.app B').hom ?_)
  exact (vectorFieldApply_restrict h θ _).symm.trans
    (congrArg _ (restrictSections_restrictSections X hB h (c.coord j)))

end ClassicalLanglands

end
