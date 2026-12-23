import Canon.Lemmas.ClassicalLanglands.DeRham.StructureForms

/-!
# Forms with values in `O_X` under extension of the ground field

Let `π : Y ⟶ X` be the projection of the extension of the ground field along `k ⟶ K` and `B` an
affine open of `X` with coordinates. A form with values in `O_X` on `B` extends to one on `π⁻¹ B`
taking the pulled back values on extended vector fields. The extension does not depend on the
coordinates, identifies the forms on `π⁻¹ B` with the extension of scalars of those on `B` and
commutes with restriction and with the de Rham differential.

## Main results

* `ClassicalLanglands.relativeFormExtend`: the extension.
* `ClassicalLanglands.relativeFormExtend_congr`: it is independent of the coordinates.
* `ClassicalLanglands.isBaseChange_relativeFormExtend`: forms commute with extension of scalars.
* `ClassicalLanglands.relativeFormExtend_restrict`, `ClassicalLanglands.relativeFormExtend_dForm`:
  the compatibilities.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of K))}

attribute [local instance] sectionsAlgebra groundAlgebra

-- on a domain over itself the functions act through the base
attribute [local instance high]
  instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatLeftSchemePresheafOpOpensPullSections

/-- The constants of the ground ring act on forms through the functions. -/
abbrev relativeFormModule (B : X.left.Opens) (i : ℕ) :
    Module k (RelativeForm (𝟙 X) (structureValues X) i B) :=
  Module.compHom _ (algebraMap k Γ(X.left, B))

variable (k Y) in
/-- The constants of the smaller ground ring act on forms through the functions. -/
abbrev relativeFormGroundModule (B : Y.left.Opens) (i : ℕ) :
    Module k (RelativeForm (𝟙 Y) (structureValues Y) i B) :=
  Module.compHom _ ((algebraMap K Γ(Y.left, B)).comp (algebraMap k K))

attribute [local instance] relativeFormModule relativeFormGroundModule preimageAlgebra
  preimageFieldsModule isScalarTower_preimageFields isFlatConnection_functions
  AlternatingMap.isScalarTower

/-- The alternating form is linear over the constants. -/
theorem functionForm_constant_smul {B : X.left.Opens} {j : ℕ} (a : k)
    (η : RelativeForm (𝟙 X) (structureValues X) j B) :
    functionForm (a • η) = a • functionForm η :=
  (functionForm_smul _ η).trans
    (AlternatingMap.ext fun v => algebraMap_smul Γ(X.left, B) a (functionForm η v))

variable [CharZero k]

/-- On an affine open with coordinates forms are alternating forms, linearly over the
constants. -/
def functionFormEquiv {B : X.left.Opens} (hB : IsAffineOpen B) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, B) (Fin n)) (j : ℕ) :
    RelativeForm (𝟙 X) (structureValues X) j B ≃ₗ[k]
      (vectorFields X B [⋀^Fin j]→ₗ[Γ(X.left, B)] Γ(X.left, B)) :=
  (AddEquiv.ofBijective (AddMonoidHom.mk' (functionForm (X := X) (B := B) (j := j))
    (functionForm_add (X := X) (B := B) (j := j)))
    (bijective_functionForm hB c)).toLinearEquiv fun a η => functionForm_constant_smul a η

variable [CharZero K] (π : Y.left ⟶ X.left)
  (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

section Chart

variable {V V' B : X.left.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V') {n n' : ℕ}
  (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (c' : CoordinateSystem k Γ(X.left, V') (Fin n'))
  (hB : B ≤ V) (hB' : B ≤ V') (hBa : IsAffineOpen B)

include hBa in
/-- The extension of vector fields does not depend on the coordinates. -/
theorem fieldExtend_congr (θ : vectorFields X B) :
    fieldExtend π hπ hV c hB θ = fieldExtend π hπ hV' c' hB' θ := by
  refine vectorFields_ext (isAffineOpen_preimage π hπ hV') (preimageCoordinates π hπ hV' c')
    (π.preimage_mono hB') fun j => ?_
  refine (congrArg _ (coordinateOn_preimageCoordinates π hπ hV' c' hB' j)).trans
    (Eq.trans ?_ (congrArg _ (coordinateOn_preimageCoordinates π hπ hV' c' hB' j)).symm)
  exact (vectorFieldApply_fieldExtend π hπ hV c hB hBa θ _).trans
    (vectorFieldApply_fieldExtend π hπ hV' c' hB' hBa θ _).symm

include hBa in
/-- The extension of forms does not depend on the coordinates. -/
theorem formExtend_congr {p : ℕ}
    (θ : vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B)) :
    formExtend π hπ hV c hB θ = formExtend π hπ hV' c' hB' θ := by
  refine DeRhamForm.eq_of_pullForm_eq (fieldExtend π hπ hV c hB) (coordinateFieldBasis hV c hB)
    (coordinateFieldBasis (isAffineOpen_preimage π hπ hV) (preimageCoordinates π hπ hV c)
      (π.preimage_mono hB)) (fieldExtend_coordinateFieldBasis π hπ hV c hB) fun v => ?_
  refine (formExtend_apply π hπ hV c hB θ v).trans ?_
  exact (formExtend_apply π hπ hV' c' hB' θ v).symm.trans (congrArg (formExtend π hπ hV' c' hB' θ)
    (funext fun j => (fieldExtend_congr π hπ hV hV' c c' hB hB' hBa (v j)).symm))

end Chart

variable {B : X.left.Opens} (hB : IsAffineOpen B) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, B) (Fin n)) {j : ℕ}

/-- The extension of forms with values in `O_X` from an affine open with coordinates to its
preimage. -/
def relativeFormExtend :
    RelativeForm (𝟙 X) (structureValues X) j B →ₗ[k]
      RelativeForm (𝟙 Y) (structureValues Y) j (π ⁻¹ᵁ B) where
  toFun η := (functionFormEquiv (isAffineOpen_preimage π hπ hB) (preimageCoordinates π hπ hB c)
    j).symm (formExtend π hπ hB c le_rfl (functionFormEquiv hB c j η))
  map_add' η η' := by simp only [map_add]
  map_smul' a η := by
    have : IsScalarTower k Γ(X.left, B) Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_preimage π hπ B
    have : IsScalarTower k K Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_ground _
    refine (congrArg _ ((congrArg _ ((functionFormEquiv hB c j).map_smul a η)).trans
      (((formExtend π hπ hB c le_rfl).restrictScalars k).map_smul a _))).trans ?_
    refine (congrArg _ (algebraMap_smul K a _).symm).trans ?_
    exact (functionFormEquiv _ _ j).symm.map_smul (algebraMap k K a) _

/-- The alternating form of the extension. -/
theorem functionForm_relativeFormExtend (η : RelativeForm (𝟙 X) (structureValues X) j B) :
    functionForm (relativeFormExtend π hπ hB c η) =
      formExtend π hπ hB c le_rfl (functionForm η) :=
  (functionFormEquiv (isAffineOpen_preimage π hπ hB) (preimageCoordinates π hπ hB c)
    j).apply_symm_apply _

/-- The extension takes the pulled back values on extended vector fields. -/
theorem functionForm_relativeFormExtend_apply (η : RelativeForm (𝟙 X) (structureValues X) j B)
    (v : Fin j → vectorFields X B) :
    functionForm (relativeFormExtend π hπ hB c η)
        (fun i => fieldExtend π hπ hB c le_rfl (v i)) = π.app B (functionForm η v) := by
  exact (DFunLike.congr_fun (functionForm_relativeFormExtend π hπ hB c η) _).trans
    (formExtend_apply π hπ hB c le_rfl _ v)

/-- **The extension does not depend on the coordinates.** -/
theorem relativeFormExtend_congr {n' : ℕ} (c' : CoordinateSystem k Γ(X.left, B) (Fin n')) :
    relativeFormExtend π hπ hB c (j := j) = relativeFormExtend π hπ hB c' :=
  LinearMap.ext fun η =>
    (bijective_functionForm (isAffineOpen_preimage π hπ hB) (preimageCoordinates π hπ hB c)).1 <|
      (functionForm_relativeFormExtend π hπ hB c η).trans
        ((formExtend_congr π hπ hB hB c c' le_rfl le_rfl hB _).trans
          (functionForm_relativeFormExtend π hπ hB c' η).symm)

/-- **Forms with values in `O_X` on an affine open with coordinates commute with extension of the
ground field.** -/
theorem isBaseChange_relativeFormExtend :
    haveI : IsScalarTower k K (RelativeForm (𝟙 Y) (structureValues Y) j (π ⁻¹ᵁ B)) :=
      IsScalarTower.of_algebraMap_smul fun _ _ => rfl
    IsBaseChange K (relativeFormExtend π hπ hB c (j := j)) := by
  have : IsScalarTower k Γ(X.left, B) Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_preimage π hπ B
  have : IsScalarTower k K Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_ground _
  have : IsScalarTower k K (RelativeForm (𝟙 Y) (structureValues Y) j (π ⁻¹ᵁ B)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  refine IsBaseChange.of_equiv
    (LinearEquiv.baseChange k K _ _ (functionFormEquiv hB c j) ≪≫ₗ
      (isBaseChange_formExtend π hπ hB c le_rfl hB).equiv ≪≫ₗ
        (functionFormEquiv (isAffineOpen_preimage π hπ hB) (preimageCoordinates π hπ hB c)
          j).symm) fun η => ?_
  exact congrArg (fun θ => (functionFormEquiv (isAffineOpen_preimage π hπ hB)
      (preimageCoordinates π hπ hB c) j).symm θ)
    (((isBaseChange_formExtend π hπ hB c le_rfl hB).equiv_tmul 1
      (functionFormEquiv hB c j η)).trans (one_smul K _))

/-- **The extension commutes with the de Rham differential.** -/
theorem relativeFormExtend_dForm (η : RelativeForm (𝟙 X) (structureValues X) j B) :
    relativeFormExtend π hπ hB c (dForm (structureModule X) j B η) =
      dForm (structureModule Y) j (π ⁻¹ᵁ B) (relativeFormExtend π hπ hB c η) :=
  (bijective_functionForm (isAffineOpen_preimage π hπ hB) (preimageCoordinates π hπ hB c)).1 <|
    (functionForm_relativeFormExtend π hπ hB c _).trans <|
      (congrArg (formExtend π hπ hB c le_rfl) (functionForm_dForm η)).trans <|
        (formExtend_diff π hπ hB c le_rfl hB (functionForm η)).trans <|
          ((functionForm_dForm (relativeFormExtend π hπ hB c η)).trans
            (congrArg (DeRhamForm.diff j) (functionForm_relativeFormExtend π hπ hB c η))).symm

/-- **The extension commutes with restriction to a smaller affine open.** -/
theorem relativeFormExtend_restrict {B' : X.left.Opens} (hB' : IsAffineOpen B') {n' : ℕ}
    (c' : CoordinateSystem k Γ(X.left, B') (Fin n')) (h : B' ≤ B)
    (η : RelativeForm (𝟙 X) (structureValues X) j B) :
    relativeFormExtend π hπ hB' c' (RelativeForm.restrict h η) =
      RelativeForm.restrict (π.preimage_mono h) (relativeFormExtend π hπ hB c η) := by
  have hBY := isAffineOpen_preimage π hπ hB
  let cY := preimageCoordinates π hπ hB c
  have hh : π ⁻¹ᵁ B' ≤ π ⁻¹ᵁ B := π.preimage_mono h
  refine (bijective_functionForm (isAffineOpen_preimage π hπ hB')
    (preimageCoordinates π hπ hB' c')).1 ?_
  refine ((functionForm_relativeFormExtend π hπ hB' c' _).trans
    (formExtend_congr π hπ hB' hB c' c le_rfl h hB' _)).trans ?_
  refine Module.Basis.ext_alternating (coordinateFieldBasis hBY cY hh) fun v _ => ?_
  have hv : (fun i => coordinateFieldBasis hBY cY hh (v i)) =
      fun i => restrictVectorField hh (coordinateFieldBasis hBY cY le_rfl (v i)) := funext fun i => by
    rw [coe_coordinateFieldBasis, coe_coordinateFieldBasis]
    exact (restrictVectorField_coordinateField hBY cY le_rfl hh _).symm
  refine (congrArg (formExtend π hπ hB c h (functionForm (RelativeForm.restrict h η))) hv).trans ?_
  refine Eq.trans ?_ (congrArg (functionForm (RelativeForm.restrict hh
    (relativeFormExtend π hπ hB c η))) hv).symm
  refine (formExtend_restrict π hπ hB c le_rfl hB h hB' _ _
    (fun w => functionForm_restrict h η w) _).trans ?_
  refine Eq.trans ?_ (functionForm_restrict hh (relativeFormExtend π hπ hB c η) _).symm
  exact congrArg (restrictSections Y hh)
    (DFunLike.congr_fun (functionForm_relativeFormExtend π hπ hB c η).symm _)

end ClassicalLanglands

end
