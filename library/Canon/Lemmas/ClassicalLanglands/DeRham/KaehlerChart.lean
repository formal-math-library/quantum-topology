import Canon.Lemmas.ClassicalLanglands.DeRham.StructureForms

/-!
# Kähler forms on an affine open with coordinates

On an affine open with coordinates the Kähler forms are the alternating forms on vector fields with
values in functions: `a db₁ ∧ ⋯ ∧ db_p` has the value `a det (vᵢ bⱼ)` on `(v₁, …, v_p)`. The
exterior derivative becomes the differential of the Lie–Rinehart ring of vector fields.

## Main definitions

* `ClassicalLanglands.FieldForm`: alternating forms on vector fields.

## Main results

* `ClassicalLanglands.FieldForm.ofKaehler`, `ClassicalLanglands.FieldForm.ofKaehler_smul_ιMulti`.
* `ClassicalLanglands.FieldForm.differential_smul_ofFunctions`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry
open KaehlerDifferential (D)

namespace ClassicalLanglands

namespace DeRhamForm

section

variable {A L M : Type*} [CommRing A] [LieRing L] [Module A L] [AddCommGroup M] [Module A M] {n : ℕ}
  (b : Module.Basis (Fin n) A M) (e : Module.Basis (Fin n) A L) (p : ℕ)

/-- An exterior power as alternating forms on a module with a basis of the same length. -/
def dualForms : ⋀[A]^p M ≃ₗ[A] (L [⋀^Fin p]→ₗ[A] A) :=
  (b.exteriorPower p).equivFun.trans (formCoords e p).symm

variable {b e p}

/-- The form of a product whose factors are linear forms. -/
theorem dualForms_ιMulti {m : Fin p → M} {f : Fin p → L →ₗ[A] A}
    (h : ∀ i j, f j (e i) = b.repr (m j) i) : dualForms b e p (exteriorPower.ιMulti A p m) =
      Matrix.detRowAlternating.compLinearMap (LinearMap.pi f) := by
  refine (formCoords e p).injective (((formCoords e p).apply_symm_apply _).trans
    (funext fun s => ?_))
  rw [formCoords_apply]
  refine (exteriorPower.basis_repr_apply _ _ b _ s).trans
    ((exteriorPower.ιMultiDual_apply_ιMulti ..).trans ((Matrix.det_transpose _).symm.trans
      (congrArg Matrix.det (Matrix.ext fun i j => ?_))))
  exact (h _ j).symm

end

variable {A L : Type*} [CommRing A] [LieRing L] [Module A L] [LieRingModule L A]
  [LieRinehartRing A L] {n p : ℕ}

/-- The derivative of an element of the base ring, linear in the direction. -/
def derivativeOf (L : Type*) [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    (b : A) : L →ₗ[A] A where
  toFun v := ⁅v, b⁆
  map_add' v w := add_lie v w b
  map_smul' a v := LieRinehartRing.lie_smul_eq_mul' a b v

/-- The form with the values `det ⁅vᵢ, bⱼ⁆`. -/
def determinantForm (L : Type*) [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    (b : Fin p → A) : L [⋀^Fin p]→ₗ[A] A :=
  Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun j => derivativeOf L (b j))

/-- The values of this form. -/
theorem determinantForm_apply (b : Fin p → A) (v : Fin p → L) :
    determinantForm L b v = (Matrix.of fun i j => ⁅v i, b j⁆).det :=
  rfl

variable [IsFlatConnection A L A] {e : Module.Basis (Fin n) A L} (he : ∀ i j, ⁅e i, e j⁆ = 0)
  {x : Fin n → A} (hx : ∀ i j, ⁅e i, x j⁆ = if i = j then 1 else 0)

include he hx in
/-- **The differential of `a dx_{t 1} ∧ ⋯ ∧ dx_{t p}` is `da ∧ dx_{t 1} ∧ ⋯ ∧ dx_{t p}`.** -/
theorem diff_smul_determinantForm (a : A) (t : Fin p → Fin n) :
    diff p (a • determinantForm L fun j => x (t j)) =
      determinantForm L (Fin.cons a fun j => x (t j)) := by
  refine (formCoords e (p + 1)).injective (funext fun s => ?_)
  rw [formCoords_apply, formCoords_apply]
  generalize (Set.powersetCard.ofFinEmbEquiv.symm s : Fin (p + 1) → Fin n) = r
  rw [diff_apply_comp _ he, determinantForm_apply, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  let z : ℤ := (Matrix.of fun i j => if r (m.succAbove i) = t j then (1 : ℤ) else 0).det
  have h : (Matrix.of fun i j => ⁅e (r (m.succAbove i)), x (t j)⁆).det = (z : A) := by
    rw [Int.cast_det]
    exact congrArg Matrix.det (Matrix.ext fun i j => by simp [hx])
  have h' : (a • determinantForm L fun j => x (t j)) (e ∘ r ∘ m.succAbove) = z • a :=
    (congrArg (a * ·) h).trans ((mul_comm _ _).trans (zsmul_eq_mul _ _).symm)
  rw [h', lie_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    mul_comm (z : A), ← mul_assoc]
  exact congrArg ((-1) ^ (m : ℕ) * ⁅e (r m), a⁆ * ·) h.symm

/-- Alternating forms are determined by their values on a set that contains a basis. -/
theorem ext_of_basis {A L L' N ι : Type*} [CommRing A] [AddCommGroup L'] [Module A L']
    [AddCommGroup N] [Module A N] {e' : Module.Basis ι A L'} {ρ : L → L'} {e : ι → L}
    (he : ∀ i, e' i = ρ (e i)) {θ θ' : L' [⋀^Fin p]→ₗ[A] N}
    (H : ∀ v : Fin p → L, θ (fun i => ρ (v i)) = θ' fun i => ρ (v i)) : θ = θ' := by
  refine e'.ext_alternating fun t _ => ?_
  simp only [he]
  exact H (e ∘ t)

end DeRhamForm

open DeRhamForm

attribute [local instance] sectionsAlgebra isFlatConnection_functions

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B B' : X.left.Opens}
  {p n : ℕ}

variable (X) in
/-- The alternating forms of degree `p` on the vector fields over `B` with values in functions. -/
def FieldForm (B : X.left.Opens) (p : ℕ) : Type u :=
  vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B)

namespace FieldForm

instance : AddCommGroup (FieldForm X B p) :=
  inferInstanceAs (AddCommGroup (vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B)))

instance : Module Γ(X.left, B) (FieldForm X B p) :=
  inferInstanceAs (Module Γ(X.left, B)
    (vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B)))

/-- The value on a tuple of vector fields. -/
def eval (v : Fin p → vectorFields X B) : FieldForm X B p →ₗ[Γ(X.left, B)] Γ(X.left, B) where
  toFun θ := (show vectorFields X B [⋀^Fin p]→ₗ[Γ(X.left, B)] Γ(X.left, B) from θ) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential of the Lie–Rinehart ring of vector fields. -/
def differential (p : ℕ) : FieldForm X B p →+ FieldForm X B (p + 1) :=
  diff p

/-- The form with the values `det (vᵢ bⱼ)`. -/
def ofFunctions (b : Fin p → Γ(X.left, B)) : FieldForm X B p :=
  determinantForm (vectorFields X B) b

/-- The values of this form. -/
theorem eval_ofFunctions (b : Fin p → Γ(X.left, B)) (v : Fin p → vectorFields X B) :
    eval v (ofFunctions b) = (Matrix.of fun i j => vectorFieldApply (v i) (b j)).det :=
  rfl

/-- The values on restricted vector fields. -/
theorem eval_ofFunctions_restrict (h : B' ≤ B) (b : Fin p → Γ(X.left, B))
    (v : Fin p → vectorFields X B) :
    eval (fun i => restrictVectorField h (v i)) (ofFunctions fun j => restrictSections X h (b j)) =
      restrictSections X h (eval v (ofFunctions b)) := by
  rw [eval_ofFunctions, eval_ofFunctions]
  refine Eq.trans ?_ ((restrictSections X h).toRingHom.map_det _).symm
  exact congrArg Matrix.det (Matrix.ext fun i j => vectorFieldApply_restrict h (v i) (b j))

/-- A form with values in the structure module as an alternating form. -/
def ofForm : RelativeForm (𝟙 X) (structureValues X) p B →+ FieldForm X B p :=
  AddMonoidHom.mk' functionForm functionForm_add

/-- It is linear over functions. -/
theorem ofForm_smul (a : Γ(X.left, B)) (η : RelativeForm (𝟙 X) (structureValues X) p B) :
    ofForm (a • η) = a • ofForm η :=
  functionForm_smul a η

/-- It commutes with restriction. -/
theorem eval_ofForm_restrict (h : B' ≤ B) (η : RelativeForm (𝟙 X) (structureValues X) p B)
    (v : Fin p → vectorFields X B) :
    eval (fun i => restrictVectorField h (v i)) (ofForm (RelativeForm.restrict h η)) =
      restrictSections X h (eval v (ofForm η)) :=
  functionForm_restrict h η v

/-- It commutes with the differentials. -/
theorem ofForm_dForm (η : RelativeForm (𝟙 X) (structureValues X) p B) :
    ofForm (dForm (structureModule X) p B η) = differential p (ofForm η) :=
  functionForm_dForm η

variable [CharZero k] (hB : IsAffineOpen B) (c : CoordinateSystem k Γ(X.left, B) (Fin n))

include hB c in
/-- On an affine open with coordinates it is bijective. -/
theorem bijective_ofForm : Function.Bijective (ofForm (X := X) (B := B) (p := p)) :=
  bijective_functionForm hB c

include hB c in
/-- A form on an open inside an affine open with coordinates is determined by its values on the
restrictions of vector fields. -/
theorem ext_restrict (h : B' ≤ B) {θ θ' : FieldForm X B' p}
    (H : ∀ v : Fin p → vectorFields X B, eval (fun i => restrictVectorField h (v i)) θ =
      eval (fun i => restrictVectorField h (v i)) θ') : θ = θ' := by
  let b := coordinateFieldBasis (V := B') hB c h
  have hb (i) : b i = restrictVectorField h (coordinateField (V := B) hB c le_rfl i) :=
    (congrFun (coe_coordinateFieldBasis hB c h) i).trans
      (restrictVectorField_coordinateField hB c le_rfl h i).symm
  exact ext_of_basis hb H

/-- A coordinate derivation of a function. -/
theorem coordinateField_lie (i : Fin n) (b : Γ(X.left, B)) :
    ⁅coordinateFieldBasis hB c le_rfl i, b⁆ = c.basis.repr (D k _ b) i := by
  have h := vectorFieldApply_coordinateField hB c le_rfl i b
  rw [restrictSections_self, restrictSections_self, CoordinateSystem.deriv_apply] at h
  rw [coe_coordinateFieldBasis]
  exact h

/-- The Kähler forms as alternating forms on vector fields. -/
def ofKaehler (p : ℕ) : ⋀[Γ(X.left, B)]^p Ω[Γ(X.left, B)⁄k] ≃ₗ[Γ(X.left, B)] FieldForm X B p :=
  dualForms c.basis (coordinateFieldBasis hB c le_rfl) p

/-- **The form of `db₁ ∧ ⋯ ∧ db_p` has the values `det (vᵢ bⱼ)`.** -/
theorem ofKaehler_ιMulti (b : Fin p → Γ(X.left, B)) :
    ofKaehler hB c p (exteriorPower.ιMulti _ p fun j => D k _ (b j)) = ofFunctions b :=
  dualForms_ιMulti fun i j => coordinateField_lie hB c i (b j)

/-- The form of `a db₁ ∧ ⋯ ∧ db_p`. -/
theorem ofKaehler_smul_ιMulti (a : Γ(X.left, B)) (b : Fin p → Γ(X.left, B)) :
    ofKaehler hB c p (a • exteriorPower.ιMulti _ p fun j => D k _ (b j)) = a • ofFunctions b :=
  ((ofKaehler hB c p).map_smul a _).trans (congrArg (a • ·) (ofKaehler_ιMulti hB c b))

include hB in
/-- **The differential of `a dx_{t 1} ∧ ⋯ ∧ dx_{t p}` is `da ∧ dx_{t 1} ∧ ⋯ ∧ dx_{t p}`.** -/
theorem differential_smul_ofFunctions (a : Γ(X.left, B)) (t : Fin p → Fin n) :
    differential p (a • ofFunctions fun j => c.coord (t j)) =
      ofFunctions (Fin.cons a fun j => c.coord (t j)) :=
  diff_smul_determinantForm (e := coordinateFieldBasis hB c le_rfl) (x := c.coord)
    (fun i j => by
      rw [coe_coordinateFieldBasis]
      exact vectorFieldBracket_coordinateField hB c le_rfl i j)
    (fun i j => by
      rw [coordinateField_lie, ← c.basis_apply, Module.Basis.repr_self, Finsupp.single_apply]
      simp only [eq_comm]) a t

end FieldForm

end ClassicalLanglands

end
