import Canon.CategoryTheory.Bicategory.Semistrict.Pivotal
import Canon.Lemmas.Bicategory.ActionDeloopTwist

/-!
# Pivotal structures on the delooping of an action of a group

For a group `Q` and tensor data `D`, the monoidal planar pivotal structure with identity units
on `ActionDeloop.monoidal D` has a pivotal structure for every family `C` of units of `K` with
`C (x * y) = C y * D.twist y (C x)`: the dual object of `x` is `x⁻¹`, the folds are `0`, and
the cusps are `C_x = C x` and `D_x = C x⁻¹`.

## Main definitions

* `ActionDeloop.pivotalOfCusp D C hC`: the pivotal structure with the cusps `C x`.
* `ActionDeloop.onePivotal D`: the pivotal structure with identity cusps.
-/

open CategoryTheory Bicategory

namespace ActionDeloop

open SemistrictMonoidal

variable {Q A K : Type} [AddCommGroup A] [CommMonoid K] [Group Q] (D : TensorData Q A K)
  (C : Q → Kˣ) (hC : ∀ x y, C (x * y) = C y * Units.map (D.twist y) (C x))

include hC in
/-- A family of units with `C (x * y) = C y * D.twist y (C x)` has `C 1 = 1`. -/
theorem cusp_one : C 1 = 1 := by
  have h := hC 1 1
  rw [mul_one, left_eq_mul] at h
  have h' : Units.map (D.twist 1) (C 1) = C 1 := Units.ext (D.twist_one _)
  rw [← h', h]

include hC in
/-- A family of units with `C (x * y) = C y * D.twist y (C x)` has
`C x⁻¹ * D.twist x⁻¹ (C x) = 1`. -/
theorem cusp_inv_mul_twist (x : Q) : (C x⁻¹ : K) * D.twist x⁻¹ (C x) = 1 := by
  have h := congrArg Units.val (hC x x⁻¹)
  rw [mul_inv_cancel, cusp_one D C hC] at h
  simpa using h.symm

include hC in
/-- A family of units with `C (x * y) = C y * D.twist y (C x)` has
`D.twist x (C x⁻¹) * C x = 1`. -/
theorem twist_cusp_inv_mul (x : Q) : D.twist x (C x⁻¹) * (C x : K) = 1 := by
  have h := congrArg Units.val (hC x⁻¹ x)
  rw [inv_mul_cancel, cusp_one D C hC] at h
  simpa [mul_comm] using h.symm

/-- The pivotal structure on `onePlanar D` with the dual object `x⁻¹` of `x`, the folds `0`
and the cusps `C_x = C x` and `D_x = C x⁻¹`, for a family `C` of units with
`C (x * y) = C y * D.twist y (C x)`. -/
def pivotalOfCusp : Pivotal (onePlanar D) where
  dualObj := inv
  coev x := coevHom D x 0
  ev x := evHom D x 0
  cuspC x := cuspCOfUnit D (fun _ => 0) (fun _ => 0) (act_zero_add_zero D) x (C x.as)
  cuspD x := cuspDOfUnit D (fun _ => 0) (fun _ => 0) (act_zero_add_zero D) x (C x.as⁻¹)
  swallowtail_ev x :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp [cusp_inv_mul_twist D C hC])⟩
  swallowtail_coev x :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp [twist_cusp_inv_mul D C hC])⟩
  dualObj_unit := Obj.ext (by simp)
  dualObj_tensorObj x y := Obj.ext (by simp)
  coev_unit := hom_ext (by simp)
  ev_unit := hom_ext (by simp)
  coev_tensorObj x y := hom_ext (by simp)
  ev_tensorObj x y := hom_ext (by simp)
  cuspC_unit := ⟨hom_ext (by simp), elt_injective (by simp [cusp_one D C hC])⟩
  cuspD_unit := ⟨hom_ext (by simp), elt_injective (by simp [cusp_one D C hC])⟩
  cuspC_tensorObj x y :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp [hC])⟩
  cuspD_tensorObj x y :=
    ⟨hom_ext (by simp), hom_ext (by simp), hom_ext (by simp),
      elt_injective (by simp [hC, mul_comm])⟩
  dualObj_dualObj x := Obj.ext (by simp)
  dual_ev x := hom_ext (by simp)
  mate_cuspD x :=
    ⟨hom_ext (by simp), hom_ext (by simp), elt_injective (by simp)⟩
  twist_eq {x y} f := by
    obtain rfl : x = y := eq_of_hom f
    obtain ⟨θ, hθ⟩ := exists_isRightOverTwist D inv (fun x => coevHom D x 0)
      (fun x => evHom D x 0) (fun x => Obj.ext (by simp)) (onePlanar D)
      (fun x => cuspCOfUnit D (fun _ => 0) (fun _ => 0) (act_zero_add_zero D) x (C x.as))
      (fun x => cuspDOfUnit D (fun _ => 0) (fun _ => 0) (act_zero_add_zero D) x (C x.as⁻¹)) f
      (by simp) (by simp)
    obtain ⟨θ', hθ'⟩ := exists_isRightOverTwist D inv (fun x => coevHom D x 0)
      (fun x => evHom D x 0) (fun x => Obj.ext (by simp)) (onePlanar D)
      (fun x => cuspCOfUnit D (fun _ => 0) (fun _ => 0) (act_zero_add_zero D) x (C x.as))
      (fun x => cuspDOfUnit D (fun _ => 0) (fun _ => 0) (act_zero_add_zero D) x (C x.as⁻¹))
      ((onePlanar D).dual f) (by simp) (by simp)
    refine ⟨θ, θ', hom_ext (by simp), hom_ext (by simp), hθ, hθ', elt_injective ?_⟩
    rw [comp_elt, comp_elt, eqToHom_elt, eqToHom_elt, one_mul, mul_one, conjugateEquiv_elt,
      elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ,
      elt_eq_of_isRightOverTwist _ _ _ _ _ _ _ _ _ _ hθ']
    simp

/-- The dual object of `x` in `pivotalOfCusp D C hC` is `x⁻¹`. -/
@[simp]
theorem pivotalOfCusp_dualObj_as (x : Obj Q A K) :
    ((pivotalOfCusp D C hC).dualObj x).as = x.as⁻¹ :=
  rfl

/-- The fold `i_x` of `pivotalOfCusp D C hC` is `0`. -/
@[simp]
theorem pivotalOfCusp_coev_elt (x : Obj Q A K) :
    Hom.elt ((pivotalOfCusp D C hC).coev x) = 0 :=
  rfl

/-- The fold `e_x` of `pivotalOfCusp D C hC` is `0`. -/
@[simp]
theorem pivotalOfCusp_ev_elt (x : Obj Q A K) : Hom.elt ((pivotalOfCusp D C hC).ev x) = 0 :=
  rfl

/-- The cusp `C_x` of `pivotalOfCusp D C hC` is `C x`. -/
@[simp]
theorem pivotalOfCusp_cuspC_hom_elt (x : Obj Q A K) :
    Hom₂.elt ((pivotalOfCusp D C hC).cuspC x).hom = C x.as :=
  rfl

/-- The cusp `D_x` of `pivotalOfCusp D C hC` is `C x⁻¹`. -/
@[simp]
theorem pivotalOfCusp_cuspD_hom_elt (x : Obj Q A K) :
    Hom₂.elt ((pivotalOfCusp D C hC).cuspD x).hom = C x.as⁻¹ :=
  rfl

/-- The constant family of units `1` satisfies `C (x * y) = C y * D.twist y (C x)`. -/
theorem one_cusp (x y : Q) :
    (fun _ : Q => (1 : Kˣ)) (x * y) =
      (fun _ : Q => (1 : Kˣ)) y * Units.map (D.twist y) ((fun _ : Q => (1 : Kˣ)) x) := by
  simp

/-- The pivotal structure on `onePlanar D` with the dual object `x⁻¹` of `x`, the folds `0` and
identity cusps. -/
def onePivotal : Pivotal (onePlanar D) :=
  pivotalOfCusp D (fun _ => 1) (one_cusp D)

/-- A homomorphism from `Q` to the units of `K` satisfies `C (x * y) = C y * D.twist y (C x)`
for the trivial tensor data. -/
theorem trivialData_cusp (C : Q →* Kˣ) (x y : Q) :
    C (x * y) = C y * Units.map ((trivialData Q A K).twist y) (C x) := by
  rw [map_mul, mul_comm]
  exact congrArg (C y * ·) (Units.ext rfl)

end ActionDeloop
