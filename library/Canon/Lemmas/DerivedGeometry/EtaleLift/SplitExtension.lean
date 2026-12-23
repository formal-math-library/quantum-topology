import Canon.DerivedGeometry.DG.DegreeZeroCycles
import Canon.Lemmas.DerivedGeometry.AnimatedDG.MappingInvariance

/-!
# Split square-zero extensions tensored with forms

A map `q : E ⟶ B` of commutative dg algebras with a section `i` splits every element of
`E ⊗ Ω(Δⁿ)` into a part in the kernel of `q ⊗ 1` and a part from `B ⊗ Ω(Δⁿ)`.  If the kernel of `q`
squares to zero, so does that of `q ⊗ 1`, so the degree-zero cycles are again a split square-zero
extension.

## Main results

* `CommDGAlgCat.tensorMap_mul_eq_zero`: the kernel of `q ⊗ 1` squares to zero.
* `CommDGAlgCat.zeroCyclesMap_mul_eq_zero`: so does the kernel on degree-zero cycles.
-/

universe u

open CategoryTheory

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {B E : CommDGAlgCat.{u} k} (i : B ⟶ E) (q : E ⟶ B)

/-- The part of an element of `E ⊗ P` away from `B ⊗ P`. -/
noncomputable def kernelPart (P : CommDGAlgCat.{u} k) :
    TensorCarrier E P →ₗ[k] TensorCarrier E P :=
  LinearMap.id - (tensorMapLinear i (𝟙 P)).comp (tensorMapLinear q (𝟙 P))

theorem kernelPart_tm (P : CommDGAlgCat.{u} k) (a : E.obj.carrier) (b : P.obj.carrier) :
    kernelPart i q P (tm a b) = tm (a - i.hom.toAlgHom (q.hom.toAlgHom a)) b := by
  have h := add_tm (a - i.hom.toAlgHom (q.hom.toAlgHom a)) (i.hom.toAlgHom (q.hom.toAlgHom a)) b
  rw [sub_add_cancel] at h
  rw [kernelPart, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
    tensorMapLinear_tm, tensorMapLinear_tm]
  exact sub_eq_iff_eq_add.2 h

variable {i q}

/-- An element killed by `q ⊗ 1` is its own part away from `B ⊗ P`. -/
theorem kernelPart_eq_self (P : CommDGAlgCat.{u} k) {x : TensorCarrier E P}
    (hx : (tensorMap q (𝟙 P)).hom.toAlgHom x = 0) : kernelPart i q P x = x := by
  have hx' : tensorMapLinear q (𝟙 P) x = 0 := hx
  rw [kernelPart, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hx', map_zero,
    sub_zero]

variable (hiq : i ≫ q = 𝟙 B)
  (hsq : ∀ x y, q.hom.toAlgHom x = 0 → q.hom.toAlgHom y = 0 → x * y = 0)

include hiq in
theorem apply_section (b : B.obj.carrier) : q.hom.toAlgHom (i.hom.toAlgHom b) = b :=
  congrArg (fun f : B ⟶ B => f.hom.toAlgHom b) hiq

include hiq in
theorem apply_sub_section (a : E.obj.carrier) :
    q.hom.toAlgHom (a - i.hom.toAlgHom (q.hom.toAlgHom a)) = 0 := by
  rw [map_sub, apply_section hiq, sub_self]

include hiq hsq in
theorem kernelPart_mul_kernelPart (P : CommDGAlgCat.{u} k) (x y : TensorCarrier E P) :
    kernelPart i q P x * kernelPart i q P y = 0 := by
  induction x using tensor_induction with
  | h0 => rw [map_zero, zero_mul]
  | hadd x x' hx hx' => rw [map_add, add_mul, hx, hx', add_zero]
  | h m n a b _ hb =>
    induction y using tensor_induction with
    | h0 => rw [map_zero, mul_zero]
    | hadd y y' hy hy' => rw [map_add, mul_add, hy, hy', add_zero]
    | h m' n' a' b' ha' _ =>
      rw [kernelPart_tm, kernelPart_tm, tm_mul _ b' hb
        (sub_mem ha' (i.hom.map_mem (q.hom.map_mem ha'))),
        hsq _ _ (apply_sub_section hiq a) (apply_sub_section hiq a'), zero_tm, smul_zero]

include hiq hsq in
/-- If the kernel of a split map squares to zero, so does that of its tensor product with `P`. -/
theorem tensorMap_mul_eq_zero (P : CommDGAlgCat.{u} k) {x y : TensorCarrier E P}
    (hx : (tensorMap q (𝟙 P)).hom.toAlgHom x = 0) (hy : (tensorMap q (𝟙 P)).hom.toAlgHom y = 0) :
    x * y = 0 := by
  rw [← kernelPart_eq_self (i := i) P hx, ← kernelPart_eq_self (i := i) P hy]
  exact kernelPart_mul_kernelPart hiq hsq P x y

include hiq hsq in
/-- The kernel on degree-zero cycles squares to zero. -/
theorem zeroCyclesMap_mul_eq_zero (P : CommDGAlgCat.{u} k) {x y : zeroCycles (tensor E P)}
    (hx : zeroCyclesMap (tensorMap q (𝟙 P)) x = 0) (hy : zeroCyclesMap (tensorMap q (𝟙 P)) y = 0) :
    x * y = 0 :=
  Subtype.ext (tensorMap_mul_eq_zero hiq hsq P (congrArg Subtype.val hx) (congrArg Subtype.val hy))

include hiq in
/-- The degree-zero cycles of the section split those of the projection. -/
theorem zeroCyclesMap_section (P : CommDGAlgCat.{u} k) (x : zeroCycles (tensor B P)) :
    zeroCyclesMap (tensorMap q (𝟙 P)) (zeroCyclesMap (tensorMap i (𝟙 P)) x) = x := by
  have h : tensorMap i (𝟙 P) ≫ tensorMap q (𝟙 P) = 𝟙 (tensor B P) := by
    rw [← tensorMap_comp, hiq, Category.comp_id, tensorMap_id]
  exact Subtype.ext (congrArg (fun f : tensor B P ⟶ tensor B P => f.hom.toAlgHom x.1) h)

end CommDGAlgCat
