import Canon.AlgebraicGeometry.Curve.Pfaffian.Clifford
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Tests for the Pfaffian of two submodules of a quadratic module
-/

namespace ComplementaryLemmas.CliffordPfaffian

open CliffordAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {Q Q' : QuadraticForm R V}

theorem contractLeft_mul_ι {d : Module.Dual R V} {p : V} (hp : d p = 0) (x : CliffordAlgebra Q) :
    contractLeft d (x * ι Q p) = contractLeft d x * ι Q p := by
  induction x using left_induction with
  | algebraMap r => rw [contractLeft_algebraMap_mul, contractLeft_ι, hp, map_zero, mul_zero,
      contractLeft_algebraMap, zero_mul]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | ι_mul x m hx => rw [mul_assoc, contractLeft_ι_mul, hx, contractLeft_ι_mul, sub_mul,
      smul_mul_assoc, mul_assoc]

theorem changeForm_mul_ι {B : LinearMap.BilinForm R V} (h : B.toQuadraticMap = Q' - Q) {p : V}
    (hp : ∀ v, B v p = 0) (x : CliffordAlgebra Q) :
    changeForm h (x * ι Q p) = changeForm h x * ι Q' p := by
  induction x using left_induction with
  | algebraMap r => rw [← Algebra.smul_def, map_smul, changeForm_ι, changeForm_algebraMap,
      Algebra.smul_def]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]
  | ι_mul x m hx => rw [mul_assoc, changeForm_ι_mul, hx, changeForm_ι_mul, sub_mul, mul_assoc,
      contractLeft_mul_ι (hp m)]

variable {Lp Lm : Submodule R V} (hc : IsCompl Lp Lm) (hp : ∀ v ∈ Lp, Q v = 0)
  (hm : ∀ v ∈ Lm, Q v = 0)

/-- The form `(v, w) ↦ -(v₊, w₋)`, for the parts of `v` and `w` in two complements. -/
noncomputable def orderForm (Q : QuadraticForm R V) (hc : IsCompl Lp Lm) :
    LinearMap.BilinForm R V :=
  -(QuadraticMap.polarBilin Q).compl₁₂ (Submodule.projection Lp Lm hc)
    (Submodule.projection Lm Lp hc.symm)

include hp hm in
theorem orderForm_toQuadraticMap : (orderForm Q hc).toQuadraticMap = 0 - Q := by
  ext v
  have hv := Submodule.projection_add_projection_eq_self hc v
  have h : Q v = QuadraticMap.polar Q (Submodule.projection Lp Lm hc v)
      (Submodule.projection Lm Lp hc.symm v) := by
    conv_lhs => rw [← hv]
    rw [QuadraticMap.polar, hp _ (Submodule.projection_apply_mem hc v),
      hm _ (Submodule.projection_apply_mem hc.symm v), sub_zero, sub_zero]
  simp [orderForm, h]

theorem orderForm_left {m : V} (h : m ∈ Lm) : orderForm Q hc m = 0 := by
  ext w
  simp [orderForm, (Submodule.projection_apply_eq_zero_iff hc).2 h]

theorem orderForm_right {p : V} (h : p ∈ Lp) (v : V) : orderForm Q hc v p = 0 := by
  simp [orderForm, (Submodule.projection_apply_eq_zero_iff hc.symm).2 h]

theorem changeForm_ι_mul_of_eq_zero {B : LinearMap.BilinForm R V}
    (h : B.toQuadraticMap = Q' - Q) {m : V} (hm : B m = 0) (x : CliffordAlgebra Q) :
    changeForm h (ι Q m * x) = ι Q' m * changeForm h x := by
  rw [changeForm_ι_mul, hm, map_zero, LinearMap.zero_apply, sub_zero]

/-- For the zero form vectors commute with all elements up to the sign of the grading. -/
theorem ι_zero_mul (p : V) (y : CliffordAlgebra (0 : QuadraticForm R V)) :
    ι 0 p * y = involute y * ι 0 p := by
  induction y using left_induction with
  | algebraMap r => rw [involute.commutes, Algebra.commutes]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_mul]
  | ι_mul x m hx =>
    have h : ι (0 : QuadraticForm R V) p * ι 0 m = -(ι 0 m * ι 0 p) :=
      eq_neg_of_add_eq_zero_left ((ι_mul_ι_add_swap p m).trans (by simp [QuadraticMap.polar]))
    rw [← mul_assoc, h, neg_mul, mul_assoc, hx, map_mul, involute_ι, neg_mul, neg_mul, mul_assoc]

/-- The augmentation of the Clifford algebra of the zero form. -/
def augmentation : CliffordAlgebra (0 : QuadraticForm R V) →ₐ[R] R :=
  lift 0 ⟨0, fun v => by simp⟩

theorem augmentation_ι (v : V) : augmentation (R := R) (ι 0 v) = 0 := by
  simp [augmentation]

/-- **The Pfaffian of two complementary isotropic submodules is free of rank one**: a functional is
determined by its value at `1`, which can be any scalar.
Catalogue: rt-def-pfaffian-line-bundle-2. -/
theorem bijective_eval_one (hc : IsCompl Lp Lm) (hp : ∀ v ∈ Lp, Q v = 0)
    (hm : ∀ v ∈ Lm, Q v = 0) :
    Function.Bijective fun f : cliffordPfaffian Q Lp Lm => f.1 1 := by
  have hB := orderForm_toQuadraticMap hc hp hm
  have hB' := changeForm.neg_proof hB
  constructor
  · rintro ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ (h : f₁ 1 = f₂ 1)
    refine Subtype.ext (sub_eq_zero.1 ?_)
    change f₁ - f₂ = 0
    have hf := (Submodule.mem_dualAnnihilator _).1 (Submodule.sub_mem _ h₁ h₂)
    have h1 : (f₁ - f₂) 1 = 0 := sub_eq_zero.2 h
    generalize f₁ - f₂ = f at hf h1 ⊢
    have key : ∀ y, f (changeForm hB' y) = 0 := fun y => by
      induction y using left_induction with
      | algebraMap r => rw [changeForm_algebraMap, Algebra.algebraMap_eq_smul_one, map_smul, h1,
          smul_zero]
      | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
      | ι_mul x v hx =>
        have hv := Submodule.projection_add_projection_eq_self hc v
        have h₁ := Submodule.projection_apply_mem hc v
        have h₂ := Submodule.projection_apply_mem hc.symm v
        rw [← hv, map_add, add_mul, map_add, map_add, ι_zero_mul,
          changeForm_mul_ι hB' (fun w => by simp [orderForm_right hc h₁]),
          changeForm_ι_mul_of_eq_zero hB' (by simp [orderForm_left hc h₂])]
        rw [hf _ (Submodule.mem_sup_right (Submodule.mul_mem_mul trivial ⟨_, h₁, rfl⟩)),
          hf _ (Submodule.mem_sup_left (Submodule.mul_mem_mul ⟨_, h₂, rfl⟩ trivial)), add_zero]
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := (changeFormEquiv hB).symm.surjective x
    exact key y
  · intro c
    let φ : Module.Dual R (CliffordAlgebra Q) := augmentation.toLinearMap ∘ₗ changeForm hB
    have hφ : cliffordPfaffianRelations Q Lp Lm ≤ LinearMap.ker φ := by
      refine sup_le (Submodule.mul_le.2 ?_) (Submodule.mul_le.2 ?_)
      · rintro _ ⟨m, h, rfl⟩ x -
        change augmentation (changeForm hB (ι Q m * x)) = 0
        rw [changeForm_ι_mul_of_eq_zero hB (orderForm_left hc h), map_mul, augmentation_ι, zero_mul]
      · rintro x - _ ⟨p, h, rfl⟩
        change augmentation (changeForm hB (x * ι Q p)) = 0
        rw [changeForm_mul_ι hB (orderForm_right hc h), map_mul, augmentation_ι, mul_zero]
    refine ⟨⟨c • φ, (Submodule.mem_dualAnnihilator _).2 fun w hw => ?_⟩, ?_⟩
    · rw [LinearMap.smul_apply, show φ w = 0 from hφ hw, smul_zero]
    · change c • augmentation (changeForm hB 1) = c
      rw [changeForm_one, map_one, smul_eq_mul, mul_one]

end ComplementaryLemmas.CliffordPfaffian
