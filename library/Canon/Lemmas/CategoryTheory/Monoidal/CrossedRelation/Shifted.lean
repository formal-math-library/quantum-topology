/-
A second ribbon structure on crossed relations and its end.
-/
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedRelation

/-!
# A second twist on crossed relations

Over a commutative group with an element `z` of order two, crossed relations have a second ribbon
structure with the same braiding: the twist moves a point by its degree and by `z`.  The end of this
structure differs in the ribbon morphism only.

* `CategoryTheory.AbelianCrossedRel.ribbonShift`: the ribbon structure.
* `CategoryTheory.AbelianCrossedRel.shiftedEnd`: its end.
-/

open CategoryTheory MonoidalCategory RibbonCategory

namespace CategoryTheory.AbelianCrossedRel

variable {A : Type} [CommGroup A]

/-- The twist of crossed relations that moves a point by its degree and by `z`, which has square
one. -/
@[reducible]
def ribbonShift (z : A) (hz : z * z = 1) : RibbonCategory (AbelianCrossedRel A) where
  twist X := isoOfEquiv
    { toFun := fun x => (z * X.deg x) • x
      invFun := fun x => (z * X.deg x)⁻¹ • x
      left_inv := fun x => by simp only [X.deg_smul, inv_smul_smul]
      right_inv := fun x => by simp only [X.deg_smul, smul_inv_smul] }
    (fun a x => by
      show (z * X.deg (a • x)) • a • x = a • (z * X.deg x) • x
      rw [X.deg_smul, smul_smul, smul_smul, mul_comm])
    (fun x => X.deg_smul _ _)
  twist_naturality {X Y} f := by
    ext x y
    simp
    constructor
    · rintro ⟨w, h, rfl⟩
      rw [f.deg_eq _ _ h]
      exact f.val.invariant _ trivial _ _ h
    · intro h
      have hd : Y.deg y = X.deg x := (f.deg_eq _ _ h).trans (X.deg_smul _ _)
      refine ⟨(z * Y.deg y)⁻¹ • y, ?_, by simp only [Y.deg_smul, smul_inv_smul]⟩
      rw [← f.val.invariant_iff (g := z * Y.deg y) trivial, smul_inv_smul]
      rwa [hd]
  twist_tensor X Y := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
  twist_rightDual X := by
    ext x y
    have h (t : X.obj.carrier) : (z * X.deg t) * (z * (X.deg t)⁻¹) = 1 := by
      rw [mul_mul_mul_comm, hz, one_mul, mul_inv_cancel]
    simp
    constructor
    · rintro rfl
      rw [X.deg_smul, smul_smul, h, one_smul]
    · rintro rfl
      rw [X.deg_smul, smul_smul, mul_comm, h, one_smul]

/-- The end of the second ribbon structure: the ribbon morphism multiplies the element by the
degree and by `z`. -/
def shiftedEnd (z : A) (hz : z * z = 1) :
    @LyubashenkoEnd (AbelianCrossedRel A) _ _ _ _ (ribbonShift z hz) :=
  @LyubashenkoEnd.mk _ _ _ _ _ (ribbonShift z hz) (fullObj A) degreeGraph (fullEnd A).dinatural
    (fullEnd A).universal (fullEnd A).mul (fullEnd A).mul_π (fullEnd A).one (fullEnd A).one_π
    (fullEnd A).counit (fullEnd A).counit_π (fullEnd A).comul (fullEnd A).comul_π
    (fullEnd A).antipode
    (fun X => by
      have h := (fullEnd A).antipode_π X
      unfold canonicalPivotal at h ⊢
      simp at h ⊢
      exact h)
    (isoOfEquiv
      { toFun := fun p => (p.1, z * p.1 * p.2)
        invFun := fun p => (p.1, (z * p.1)⁻¹ * p.2)
        left_inv := fun p => by simp only [inv_mul_cancel_left]
        right_inv := fun p => by simp only [mul_inv_cancel_left] }
      (fun _ _ => rfl) fun _ => rfl)
    (fun X => by
      ext ⟨d, a⟩ ⟨x, y⟩
      have h : (@BalancedCategory.twist _ _ _ _ (ribbonShift z hz).toBalancedCategory X).hom.val.rel
        (a • y) x ↔ x = (z * X.deg (a • y)) • a • y := Iff.rfl
      simp [mul_smul, h]
      aesop)

end CategoryTheory.AbelianCrossedRel
