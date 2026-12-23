import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeFields
import Canon.Lemmas.ClassicalLanglands.DeRham.BaseChangeForms
import Canon.Lemmas.ClassicalLanglands.TopForm.Gluing

/-!
# The de Rham complex of an affine open under extension of the ground field

Let `π : Y ⟶ X` be the projection of the extension of the ground field along `k ⟶ K` and `B` an
affine open inside an affine open with coordinates. The forms on `π⁻¹ B` over `K` are the
extension of scalars of the forms on `B` over `k`, compatibly with the de Rham differentials and
with restriction.

## Main results

* `ClassicalLanglands.formExtend`: the extension of forms.
* `ClassicalLanglands.isBaseChange_formExtend`: forms commute with extension of scalars.
* `ClassicalLanglands.formExtend_diff`: compatibility with the differentials.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {X : Over (Spec (CommRingCat.of k))} {Y : Over (Spec (CommRingCat.of K))} (π : Y.left ⟶ X.left)
  (hπ : IsPullback π Y.hom X.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))

attribute [local instance] sectionsAlgebra preimageAlgebra groundAlgebra preimageFieldsModule

omit [Algebra k K] in
/-- The vector fields on a preimage form a tower over the functions. -/
theorem isScalarTower_preimageFields (B : X.left.Opens) :
    IsScalarTower Γ(X.left, B) Γ(Y.left, π ⁻¹ᵁ B) (vectorFields Y (π ⁻¹ᵁ B)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The functions on an open with the action of its vector fields as a flat connection. -/
theorem isFlatConnection_functions {F : Type u} [CommRing F]
    {Z : Over (Spec (CommRingCat.of F))} (U : Z.left.Opens) :
    IsFlatConnection Γ(Z.left, U) (vectorFields Z U) Γ(Z.left, U) :=
  ⟨fun a x n => LieRinehartRing.lie_smul_eq_mul' a n x,
    fun x a n => (LieRinehartRing.leibniz_mul_right' x a n).trans (add_comm _ _)⟩

attribute [local instance] isScalarTower_preimageFields isFlatConnection_functions
  AlternatingMap.isScalarTower

variable [CharZero k] [CharZero K] {V B : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
  (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (hB : B ≤ V) {p : ℕ}

/-- The extension of forms on an open inside a chart to its preimage. -/
def formExtend :
    (vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B)) →ₗ[Γ(X.left, B)]
      (vectorFields Y (π ⁻¹ᵁ B) [⋀^Fin p]→ₗ[Γ(Y.left, π ⁻¹ᵁ B)] Γ(Y.left, π ⁻¹ᵁ B)) :=
  DeRhamForm.extendForm (Algebra.linearMap Γ(X.left, B) Γ(Y.left, π ⁻¹ᵁ B))
    (coordinateFieldBasis hV c hB)
    (coordinateFieldBasis (isAffineOpen_preimage π hπ hV) (preimageCoordinates π hπ hV c)
      (π.preimage_mono hB))

/-- The extension of a form takes the pulled back values on extended vector fields. -/
theorem formExtend_apply (θ : vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B))
    (v : Fin p → vectorFields X B) :
    formExtend π hπ hV c hB θ (fun j => fieldExtend π hπ hV c hB (v j)) = π.app B (θ v) :=
  DeRhamForm.extendForm_apply (fieldExtend π hπ hV c hB) _ _ _
    (fieldExtend_coordinateFieldBasis π hπ hV c hB) θ v

variable (hBa : IsAffineOpen B)

include hBa in
/-- **Forms on an affine open inside a chart commute with extension of the ground field.** -/
theorem isBaseChange_formExtend :
    haveI : IsScalarTower k Γ(X.left, B) Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_preimage π hπ B
    haveI : IsScalarTower k K Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_ground _
    IsBaseChange K ((formExtend π hπ hV c hB (p := p)).restrictScalars k) := by
  have : IsScalarTower k Γ(X.left, B) Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_preimage π hπ B
  have : IsScalarTower k K Γ(Y.left, π ⁻¹ᵁ B) := isScalarTower_ground _
  refine DeRhamForm.isBaseChange_extendForm _ _ _ k K ?_
  exact (isPushout_sections π hπ hBa).out

include hBa in
/-- **The extension commutes with the de Rham differentials.** -/
theorem formExtend_diff (θ : vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B)) :
    formExtend π hπ hV c hB (DeRhamForm.diff p θ) =
      DeRhamForm.diff p (formExtend π hπ hV c hB θ) :=
  DeRhamForm.extendForm_diff (fieldExtend π hπ hV c hB) _ _ _
    (fieldExtend_coordinateFieldBasis π hπ hV c hB) (fieldExtend_lie π hπ hV c hB hBa)
    (fun x a => (vectorFieldApply_fieldExtend π hπ hV c hB hBa x a).symm) θ

include hBa in
/-- The extension commutes with restriction: if `θ'` on `B' ≤ B` restricts `θ`, so do the
extensions. -/
theorem formExtend_restrict {B' : X.left.Opens} (h : B' ≤ B) (hBa' : IsAffineOpen B')
    (θ : vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B))
    (θ' : vectorFields X B' [⋀^Fin p]→ₗ[Γ(X.left, B')] Γ(X.left, B'))
    (hθ : ∀ v, θ' (fun j => restrictVectorField h (v j)) = restrictSections X h (θ v))
    (v : Fin p → vectorFields Y (π ⁻¹ᵁ B)) :
    formExtend π hπ hV c (h.trans hB) θ'
        (fun j => restrictVectorField (π.preimage_mono h) (v j)) =
      restrictSections Y (π.preimage_mono h) (formExtend π hπ hV c hB θ v) := by
  let := restrictionAlgebra Y (π.preimage_mono h)
  let : Module Γ(Y.left, π ⁻¹ᵁ B) (vectorFields Y (π ⁻¹ᵁ B')) :=
    Module.compHom _ (algebraMap Γ(Y.left, π ⁻¹ᵁ B) Γ(Y.left, π ⁻¹ᵁ B'))
  have : IsScalarTower Γ(Y.left, π ⁻¹ᵁ B) Γ(Y.left, π ⁻¹ᵁ B') (vectorFields Y (π ⁻¹ᵁ B')) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let r : vectorFields Y (π ⁻¹ᵁ B) →ₗ[Γ(Y.left, π ⁻¹ᵁ B)] vectorFields Y (π ⁻¹ᵁ B') :=
    { toFun := restrictVectorField (π.preimage_mono h)
      map_add' := fun _ _ => rfl
      map_smul' := fun a P => restrictVectorField_smul _ a P }
  let b := coordinateFieldBasis hV c hB
  let b' := coordinateFieldBasis (isAffineOpen_preimage π hπ hV) (preimageCoordinates π hπ hV c)
    (π.preimage_mono hB)
  suffices e : ({ (formExtend π hπ hV c (h.trans hB) θ').toMultilinearMap.restrictScalars
          Γ(Y.left, π ⁻¹ᵁ B) with
        map_eq_zero_of_eq' := (formExtend π hπ hV c (h.trans hB) θ').map_eq_zero_of_eq } :
        vectorFields Y (π ⁻¹ᵁ B') [⋀^Fin p]→ₗ[Γ(Y.left, π ⁻¹ᵁ B)]
          Γ(Y.left, π ⁻¹ᵁ B')).compLinearMap r =
      (Algebra.linearMap Γ(Y.left, π ⁻¹ᵁ B) Γ(Y.left, π ⁻¹ᵁ B')).compAlternatingMap
        (formExtend π hπ hV c hB θ) from
    DFunLike.congr_fun e v
  refine DeRhamForm.eq_of_pullForm_eq (fieldExtend π hπ hV c hB) b b'
    (fieldExtend_coordinateFieldBasis π hπ hV c hB) fun w => ?_
  change formExtend π hπ hV c (h.trans hB) θ' _ =
    restrictSections Y (π.preimage_mono h) (formExtend π hπ hV c hB θ _)
  refine Eq.trans (congrArg _ (funext fun j =>
    restrictVectorField_fieldExtend π hπ hV c hB hBa h hBa' (w j))) ?_
  refine (formExtend_apply π hπ hV c (h.trans hB) θ' _).trans ?_
  refine (congrArg (π.app B').hom (hθ w)).trans ((app_restrictSections π h _).trans ?_)
  exact congrArg _ (formExtend_apply π hπ hV c hB θ w).symm

end ClassicalLanglands

end
