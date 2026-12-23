/-
The structure sheaf of a diagram of graded rings.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.Subquotient
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.Totalisation
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# The structure sheaf

Sections of the structure sheaf in weight `k` are the functions of weight `k`, restricted and
multiplied by morphisms.  On every open the sum of the weights is free on the unit.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.unitSection`, `unitValue`
* `AlgebraicGeometry.GradedRingDiagram.totUnitEquiv`
-/

open CategoryTheory DirectSum LaurentCoaction

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

variable (X) in
/-- The structure sheaf. -/
abbrev unitSheaf : X.Modules := (Subquotient.unit X).toModule

/-- A function of the weight of `A` as a section of the structure sheaf. -/
def unitSection (A : X.Site) : X.piece A.pos A.wt →ₗ[ℂ] (unitSheaf X).obj.obj A where
  toFun f := Submodule.Quotient.mk ⟨fun _ => f.1, Submodule.mem_top, fun _ => by
    show f.1 ∈ X.piece A.pos (A.wt - 0)
    rw [sub_zero]
    exact f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The function of a section of the structure sheaf. -/
def unitValue (A : X.Site) : (unitSheaf X).obj.obj A →ₗ[ℂ] X.ring A.pos :=
  Submodule.liftQ _
    (LinearMap.proj (R := ℂ) (φ := fun _ : PUnit => X.ring A.pos) PUnit.unit ∘ₗ
      ((Subquotient.unit X).weightPart A).subtype)
    fun v hv => by
      show v.1 PUnit.unit = 0
      rw [show v.1 = 0 from (Submodule.mem_bot (X.ring A.pos)).1 hv]
      rfl

theorem unitValue_unitSection (A : X.Site) (f : X.piece A.pos A.wt) :
    unitValue A (unitSection A f) = f.1 :=
  rfl

theorem unitValue_mem (A : X.Site) (x : (unitSheaf X).obj.obj A) :
    unitValue A x ∈ X.piece A.pos A.wt := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have h : v.1 PUnit.unit ∈ X.piece A.pos (A.wt - 0) := v.2.2 PUnit.unit
  rwa [sub_zero] at h

theorem unitSection_unitValue (A : X.Site) (x : (unitSheaf X).obj.obj A) :
    unitSection A ⟨unitValue A x, unitValue_mem A x⟩ = x := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rfl

theorem unitValue_injective (A : X.Site) : Function.Injective (unitValue (X := X) A) :=
  fun x y h => by
    rw [← unitSection_unitValue A x, ← unitSection_unitValue A y]
    exact congrArg (unitSection A) (Subtype.ext h)

/-- A morphism restricts the function and multiplies it. -/
theorem unitValue_map {A B : X.Site} (t : A ⟶ B) (h : A.pos ≤ B.pos)
    (x : (unitSheaf X).obj.obj A) :
    unitValue B ((unitSheaf X).obj.map t x) = X.res h (unitValue A x) * t.1 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  show Site.compVal A (v.1 PUnit.unit) t.1 = _
  rw [Site.compVal_eq (fun hn => absurd le_rfl hn) _ h]
  rfl

/-- The unit section. -/
def unitOne (U : P) : (unitSheaf X).obj.obj (⟨U, 0⟩ : X.Site) :=
  unitSection (⟨U, 0⟩ : X.Site) ⟨1, one_mem_piece U⟩

theorem unitValue_unitOne (U : P) : unitValue (⟨U, 0⟩ : X.Site) (unitOne U) = 1 :=
  rfl

variable (U : P)

open scoped Classical in
/-- The function of a sum of sections of all weights. -/
def totUnitValue : Tot (unitSheaf X) U →ₗ[ℂ] X.ring U :=
  DirectSum.toModule ℂ ℤ _ fun d => unitValue (⟨U, d⟩ : X.Site)

theorem totUnitValue_totOf (d : ℤ) (x : (unitSheaf X).obj.obj (⟨U, d⟩ : X.Site)) :
    totUnitValue U (totOf _ U d x) = unitValue (⟨U, d⟩ : X.Site) x :=
  DirectSum.toModule_lof _ _ _

theorem totUnitValue_smul (f : X.ring U) (z : Tot (unitSheaf X) U) :
    totUnitValue U (f • z) = f * totUnitValue U z := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | add z z' hz hz' => rw [smul_add, map_add, map_add, hz, hz', mul_add]
  | of d x =>
    induction f using piece_induction with
    | hadd a b ha hb => rw [add_smul, map_add, ha, hb, add_mul]
    | hpiece i a ha =>
      show totUnitValue U (a • totOf _ U d x) = a * totUnitValue U (totOf _ U d x)
      rw [smul_totOf rfl ha, totUnitValue_totOf, totUnitValue_totOf,
        unitValue_map _ (le_refl U), X.res_self]
      exact mul_comm _ _

theorem totUnitValue_totRes {U V : P} (h : U ≤ V) (z : Tot (unitSheaf X) U) :
    totUnitValue V (totRes (unitSheaf X) h z) = X.res h (totUnitValue U z) := by
  induction z using DirectSum.induction_on with
  | zero =>
    rw [show totRes (unitSheaf X) h (0 : Tot (unitSheaf X) U) = 0 from map_zero _]
    simp
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | of d x =>
    show totUnitValue V (DirectSum.toModule ℂ ℤ (Tot _ V) _ (totOf _ U d x)) =
      X.res h (totUnitValue U (totOf _ U d x))
    rw [DirectSum.toModule_lof]
    refine (totUnitValue_totOf V d _).trans ?_
    rw [totUnitValue_totOf, unitValue_map _ h,
      homComponent_coe h (show (1 : X.ring V) ∈ X.piece V (d - d) by
        rw [sub_self]; exact one_mem_piece V), mul_one]

/-- **On every open the structure sheaf is free on the unit.** -/
def totUnitEquiv : Tot (unitSheaf X) U ≃ₗ[X.ring U] X.ring U where
  toFun := totUnitValue U
  map_add' := map_add _
  map_smul' f z := totUnitValue_smul U f z
  invFun f := f • totOf _ U 0 (unitOne U)
  left_inv z := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | add z z' hz hz' =>
      dsimp only at hz hz' ⊢
      rw [map_add, add_smul, hz, hz']
    | of d x =>
      show totUnitValue U (totOf _ U d x) • totOf _ U 0 (unitOne U) = totOf _ U d x
      rw [totUnitValue_totOf, smul_totOf (zero_add d) (unitValue_mem _ x)]
      refine congrArg (totOf _ U d) (unitValue_injective _ ?_)
      rw [unitValue_map _ (le_refl U), unitValue_unitOne, map_one, one_mul]
      rfl
  right_inv f := by
    rw [totUnitValue_smul, totUnitValue_totOf, unitValue_unitOne, mul_one]

/-- The sum of the weights of the structure sheaf is free. -/
theorem free_tot_unitSheaf : Module.Free (X.ring U) (Tot (unitSheaf X) U) :=
  Module.Free.of_equiv (totUnitEquiv U).symm

end AlgebraicGeometry.GradedRingDiagram

end
