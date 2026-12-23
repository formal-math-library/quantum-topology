/-
The R-matrix of a split reductive datum to first order.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.Braided
import Canon.Lemmas.DefectTQFT.FockRosly.CrossingValue
import Canon.Lemmas.DefectTQFT.FockRosly.StandardRMatrix
import Canon.QuantumGroup.HadicWeightRepDual

/-!
# The R-matrix to first order

Let a split reductive datum with Chevalley vectors `e`, `f` be given and on each weight
representation an action of the Lie algebra on a reduction modulo `ħ` that agrees with `H`, `E`
and `F`.  Then the R-matrix is `1 + ħ r` modulo `ħ²` for the standard r-matrix `r` of the datum
when the form of the quantum group is half the dual form: the difference commutes with the `f i`
and vanishes on the highest weight vectors.  The derivative on a dual representation is minus the
transpose.

## Main results

* `DefectTQFT.FockRosly.isFirstOrderCrossing`
* `DefectTQFT.FockRosly.isDualDerivative`
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct Lie.SplitReductive
open Combinatorics.CiliatedGraph QuantumGroup QuantumGroup.HadicWeightRep

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace DefectTQFT.FockRosly

/-- The power `q ^ c` is one plus the variable times a series with constant term `c`. -/
theorem exists_hadicPow_eq (c : ℂ) :
    ∃ s : ℂ⟦X⟧, (hadicPow c : ℂ⟦X⟧) = 1 + X * s ∧ constantCoeff s = c := by
  obtain ⟨s, hs⟩ : (X : ℂ⟦X⟧) ∣ (hadicPow c : ℂ⟦X⟧) - 1 :=
    X_dvd_iff.2 (by rw [map_sub, map_one, constantCoeff_coe_hadicPow, sub_self])
  refine ⟨s, by rw [← hs]; ring, ?_⟩
  have h := congrArg (coeff 1) hs
  rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_sub, coeff_one] at h
  simp only [one_ne_zero, if_false, sub_zero] at h
  rw [← h]
  change coeff 1 (rescale c (exp ℂ)) = c
  simp [coeff_rescale, coeff_exp]

/-- A multiple of the variable determines its cofactor in a free module. -/
theorem eq_of_X_smul_eq {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] [Module.Free ℂ⟦X⟧ M]
    {a b : M} (h : (X : ℂ⟦X⟧) • a = (X : ℂ⟦X⟧) • b) : a = b :=
  smul_right_injective M (X_ne_zero (R := ℂ)) h

/-- Solving a first-order equation for one of its terms. -/
theorem smul_solve {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M] (a b d₁ d₂ t : M)
    (sa sb : ℂ⟦X⟧)
    (h : a + (1 + X * sa) • b + (X : ℂ⟦X⟧) • (d₁ + (1 + X * sa) • d₂) =
      b + (1 + X * sb) • a + (X : ℂ⟦X⟧) • t) :
    (X : ℂ⟦X⟧) • (d₁ + (1 + X * sa) • d₂) = (X : ℂ⟦X⟧) • (t + sb • a - sa • b) := by
  simp only [add_smul, one_smul, mul_smul, smul_add, smul_sub] at h ⊢
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {H : LieSubalgebra ℂ g}
  {ι : Type*} [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ H)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)} {α : ι → Module.Dual ℂ H} [IsCartanForm B α]
  [Fact (∀ i, α i ∈ Λ)]

/-- An action of the Lie algebra on a reduction modulo `ħ` of a weight representation, agreeing
with the operators `H`, `E` and `F` for the vectors `e`, `f`. -/
structure ReducedAction (e f : ι → g) (W : HadicWeightRep Λ B α) where
  /-- The reduced space. -/
  space : Type
  [addCommGroup : AddCommGroup space]
  [module : Module ℂ space]
  /-- The reduction. -/
  proj : W.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] space
  proj_surjective : Function.Surjective proj
  proj_eq_zero : ∀ w, proj w = 0 → ∃ w', w = (X : ℂ⟦X⟧) • w'
  /-- The action. -/
  act : g →ₗ⁅ℂ⁆ Module.End ℂ space
  act_H : ∀ (x : H) (w : W.M), proj (W.H x w) = act (x : g) (proj w)
  act_E : ∀ i (w : W.M), proj (W.E i w) = act (e i) (proj w)
  act_F : ∀ i (w : W.M), proj (W.F i w) = act (f i) (proj w)

namespace ReducedAction

variable {e f : ι → g} {W : HadicWeightRep Λ B α} (R : ReducedAction e f W)

instance : AddCommGroup R.space := R.addCommGroup

instance : Module ℂ R.space := R.module

/-- A form reduces to a form on the reduced space. -/
theorem exists_form (φ : Module.Dual ℂ⟦X⟧ W.M) :
    ∃ φ₀ : Module.Dual ℂ R.space, ∀ w, φ₀ (R.proj w) = constantCoeff (φ w) := by
  have key : ∀ w w', R.proj w = R.proj w' → constantCoeff (φ w) = constantCoeff (φ w') := by
    intro w w' h
    obtain ⟨u, hu⟩ := R.proj_eq_zero (w - w') (by rw [map_sub, h, sub_self])
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hu, map_smul, smul_eq_mul, map_mul, constantCoeff_X,
      zero_mul]
  have hs := Function.surjInv_eq R.proj_surjective
  refine ⟨{ toFun := fun z => constantCoeff (φ (Function.surjInv R.proj_surjective z))
            map_add' := fun z z' => ?_
            map_smul' := fun c z => ?_ }, fun w => key _ _ (hs _)⟩
  · rw [← map_add, ← map_add]
    exact key _ _ (by rw [map_add, hs, hs, hs])
  · have e₁ : R.proj (C c • Function.surjInv R.proj_surjective z) =
        R.proj (Function.surjInv R.proj_surjective (c • z)) := by
      rw [map_smulₛₗ, constantCoeff_C, hs, hs]
    rw [← key _ _ e₁, map_smul, smul_eq_mul, map_mul, constantCoeff_C]
    rfl

/-- The reduced form. -/
def form (φ : Module.Dual ℂ⟦X⟧ W.M) : Module.Dual ℂ R.space :=
  (R.exists_form φ).choose

/-- The value of a reduced form. -/
theorem form_proj (φ : Module.Dual ℂ⟦X⟧ W.M) (w : W.M) :
    R.form φ (R.proj w) = constantCoeff (φ w) :=
  (R.exists_form φ).choose_spec w

/-- The derivative of the entry of a form and a vector. -/
def deriv (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) : g →ₗ[ℂ] ℂ :=
  (R.form φ).comp ((LinearMap.applyₗ (R.proj v)).comp (R.act : g →ₗ[ℂ] Module.End ℂ R.space))

/-- The value of the derivative. -/
theorem deriv_apply (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) (x : g) :
    R.deriv φ v x = R.form φ (R.act x (R.proj v)) :=
  rfl

/-- The `K μ` are one on the reduction. -/
theorem proj_K (μ : Module.Dual ℂ H) (w : W.M) : R.proj (W.K μ w) = R.proj w := by
  have hw : w ∈ ⨆ l, weightSpace W.H l := by rw [W.iSup_weightSpace]; trivial
  induction hw using Submodule.iSup_induction' with
  | mem l v hv => rw [W.K_apply μ l v hv, map_smulₛₗ, constantCoeff_coe_hadicPow, one_smul]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, ha, hb]

/-- The torus acts on the reduction of a weight vector by its weight. -/
theorem act_of_mem_weightSpace {l : Module.Dual ℂ H} {v : W.M} (hv : v ∈ weightSpace W.H l)
    (x : H) : R.act (x : g) (R.proj v) = l x • R.proj v := by
  rw [← R.act_H, mem_weightSpace.1 hv x, map_smulₛₗ, constantCoeff_C]

/-- A vector killed by the `E i` is killed by the algebra that the `e i` generate. -/
theorem act_eq_zero {v : W.M} (hv : ∀ i, W.E i v = 0) {x : g}
    (hx : x ∈ LieSubalgebra.lieSpan ℂ g (Set.range e)) : R.act x (R.proj v) = 0 := by
  let K : LieSubalgebra ℂ g :=
    { carrier := {y | R.act y (R.proj v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, LinearMap.add_apply] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c y hy => by
        simp only [Set.mem_ofPred_eq, map_smul, LinearMap.smul_apply] at hy ⊢
        rw [hy, smul_zero]
      lie_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [LieHom.map_lie, Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply, ha, hb, map_zero, map_zero, sub_zero] }
  exact (LieSubalgebra.lieSpan_le (K := K)).2 (by
    rintro y ⟨i, rfl⟩
    change R.act (e i) (R.proj v) = 0
    rw [← R.act_E, hv i, map_zero]) hx

end ReducedAction

variable {e f : ι → g}

/-- The derivatives given by reduced actions. -/
def derivOf (red : ∀ W : HadicWeightRep Λ B α, ReducedAction e f W)
    (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M) : g →ₗ[ℂ] ℂ :=
  (red W).deriv φ v

section Tensor

variable {M₀ N₀ : Type*} [AddCommGroup M₀] [Module ℂ M₀] [AddCommGroup N₀] [Module ℂ N₀]

/-- A tensor acting on a product, the second factor first. -/
def tensorAct (ρ : g →ₗ[ℂ] Module.End ℂ N₀) (σ : g →ₗ[ℂ] Module.End ℂ M₀) :
    g ⊗[ℂ] g →ₗ[ℂ] Module.End ℂ (N₀ ⊗[ℂ] M₀) :=
  TensorProduct.lift (((TensorProduct.mapBilinear (RingHom.id ℂ) N₀ M₀ N₀ M₀).compl₁₂ ρ σ).flip)

/-- The action of a pure tensor. -/
theorem tensorAct_tmul (ρ : g →ₗ[ℂ] Module.End ℂ N₀) (σ : g →ₗ[ℂ] Module.End ℂ M₀) (x y : g)
    (a : N₀) (b : M₀) : tensorAct ρ σ (x ⊗ₜ y) (a ⊗ₜ[ℂ] b) = ρ y a ⊗ₜ[ℂ] σ x b := by
  simp [tensorAct]

/-- The action of a bracket is a commutator. -/
theorem tensorAct_lie (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ N₀) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ M₀) (y : g)
    (u : g ⊗[ℂ] g) :
    tensorAct (ρ : g →ₗ[ℂ] _) (σ : g →ₗ[ℂ] _) ⁅y, u⁆ =
      (TensorProduct.map (ρ y) LinearMap.id + TensorProduct.map LinearMap.id (σ y)) *
          tensorAct (ρ : g →ₗ[ℂ] _) (σ : g →ₗ[ℂ] _) u -
        tensorAct (ρ : g →ₗ[ℂ] _) (σ : g →ₗ[ℂ] _) u *
          (TensorProduct.map (ρ y) LinearMap.id + TensorProduct.map LinearMap.id (σ y)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x z =>
    refine TensorProduct.ext' fun a b => ?_
    simp only [TensorProduct.LieModule.lie_tmul_right, map_add, LinearMap.add_apply,
      LinearMap.sub_apply, Module.End.mul_apply, tensorAct_tmul, TensorProduct.map_tmul,
      LieHom.coe_toLinearMap, LieHom.map_lie, Ring.lie_def, LinearMap.id_apply,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel
  | add u u' h h' => simp only [lie_add, map_add, h, h', mul_add, add_mul]; abel

/-- A tensor of the torus acts on weight vectors by a scalar. -/
theorem tensorAct_torus (ρ : g →ₗ[ℂ] Module.End ℂ N₀) (σ : g →ₗ[ℂ] Module.End ℂ M₀) {a : N₀}
    {b : M₀} {l m : Module.Dual ℂ H} (ha : ∀ x : H, ρ (x : g) a = m x • a)
    (hb : ∀ x : H, σ (x : g) b = l x • b) (u : H ⊗[ℂ] H) :
    tensorAct ρ σ (TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) u) (a ⊗ₜ[ℂ] b) =
      contraction l m u • (a ⊗ₜ[ℂ] b) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul x z =>
    rw [TensorProduct.map_tmul, tensorAct_tmul]
    change ρ (z : g) a ⊗ₜ[ℂ] σ (x : g) b = _
    rw [ha, hb, TensorProduct.smul_tmul_smul]
    simp [contraction, mul_comm]
  | add u u' h h' => simp only [map_add, LinearMap.add_apply, h, h', add_smul]

end Tensor

variable [Fintype ι] [Module.Finite ℂ g] {κ : LinearMap.BilinForm ℂ g} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V} (S : IsDatum H κ ρ)
  (red : ∀ W : HadicWeightRep Λ B α, ReducedAction e f W) {r : g ⊗[ℂ] g}

include S in
/-- The half of the dual form is the value of the torus part of the standard r-matrix. -/
theorem contraction_casimirTensor_restrict (l m : Module.Dual ℂ H) :
    haveI : FiniteDimensional ℂ H := inferInstanceAs (Module.Finite ℂ H.toSubmodule)
    contraction l m (LieAlgebra.casimirTensor
      (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g))) = H.dualForm κ m l := by
  have : FiniteDimensional ℂ H := inferInstanceAs (Module.Finite ℂ H.toSubmodule)
  rw [contraction, contraction_eq_tensorOperator (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g)
      (H.incl : H →ₗ[ℂ] g)) l m (S.dualVec l)
      (fun x => ((S.symm _ _).trans (S.apply_dualVec l x)).symm),
    tensorOperator_casimirTensor S.bijective_restrict, LinearMap.id_apply, ← S.dualForm_eq]

/-- **The R-matrix to first order on reductions.**  The first-order part of a braiding read on the
reductions is the action of `r₂₁`. -/
theorem proj_firstOrder [BraidedCategory (HadicWeightRep Λ B α)]
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
    (hB : ∀ l m, B l m = (2 : ℂ)⁻¹ * H.dualForm κ l m)
    (hr : H.IsStandardRMatrix κ α r)
    (hrf : ∀ i, ⁅f i, r⁆ = (2 : ℂ)⁻¹ •
      (f i ⊗ₜ[ℂ] representing κ S (α i) - representing κ S (α i) ⊗ₜ[ℂ] f i))
    (hgen : H.positiveRootSpan α ≤ (LieSubalgebra.lieSpan ℂ g (Set.range e)).toSubmodule)
    {M N : HadicWeightRep Λ B α} {D : Module.End ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M)}
    (hD : ∀ z, crossingOp M N z = z + (X : ℂ⟦X⟧) • D z) (z : N.M ⊗[ℂ⟦X⟧] M.M) :
    TensorProduct.map (red N).proj (red M).proj (D z) =
      tensorAct ((red N).act : g →ₗ[ℂ] Module.End ℂ (red N).space)
        ((red M).act : g →ₗ[ℂ] Module.End ℂ (red M).space) r
        (TensorProduct.map (red N).proj (red M).proj z) := by
  classical
  set P := TensorProduct.map (red N).proj (red M).proj
  set A := tensorAct ((red N).act : g →ₗ[ℂ] Module.End ℂ (red N).space)
    ((red M).act : g →ₗ[ℂ] Module.End ℂ (red M).space) r
  let Δ := P.comp D - A.comp P
  suffices h : Δ = 0 from sub_eq_zero.1 (LinearMap.congr_fun h z)
  have hc : ∀ y : M.M ⊗[ℂ⟦X⟧] N.M, (β_ M N).hom.hom y =
      TensorProduct.comm ℂ⟦X⟧ M.M N.M y +
        (X : ℂ⟦X⟧) • D (TensorProduct.comm ℂ⟦X⟧ M.M N.M y) := fun y => by
    refine Eq.trans ?_ (hD _)
    exact congrArg (β_ M N).hom.hom
      ((TensorProduct.comm ℂ⟦X⟧ M.M N.M).symm_apply_apply y).symm
  have hsymm : ∀ a b : Module.Dual ℂ H, pairing B a b = B a b := fun a b => by
    rw [pairing, (IsCartanForm.isSymm (B := B) (α := α)).eq b a]
    simp
  -- the coproduct of `F j` on the reductions
  have hPF : ∀ (j : ι) y, P (tensorF N M j y) =
      ((TensorProduct.map ((red N).act (f j)) LinearMap.id +
        TensorProduct.map LinearMap.id ((red M).act (f j))) :
          (red N).space ⊗[ℂ] (red M).space →ₗ[ℂ] _ ⊗[ℂ] _) (P y) := fun j y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [P, tensorF, ReducedAction.act_F, ReducedAction.proj_K]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hsp := induction_singular (M := M) Set.univ
    (p := fun _ u => ∀ w : N.M, Δ (w ⊗ₜ[ℂ⟦X⟧] u) = 0) ?_ ?_
  · refine LinearMap.ext fun y => ?_
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul w u =>
      have hu : u ∈ Submodule.span ℂ⟦X⟧
          {u | ∃ l, u ∈ weightSpace M.H l ∧ ∀ w : N.M, Δ (w ⊗ₜ[ℂ⟦X⟧] u) = 0} := by
        rw [hsp]; trivial
      induction hu using Submodule.span_induction with
      | mem u hu => exact hu.choose_spec.2 w
      | zero => simp
      | add a b _ _ ha hb => simp_all [TensorProduct.tmul_add]
      | smul c a _ ha => simp_all [TensorProduct.tmul_smul]
    | add a b ha hb => simp_all
  · -- on the vectors killed by the `E i`
    intro l v hv hs w
    have hwmem : w ∈ ⨆ m, weightSpace N.H m := by rw [N.iSup_weightSpace]; trivial
    induction hwmem using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => simp [TensorProduct.add_tmul, ha, hb]
    | mem m w hw =>
      obtain ⟨s, hqs, hs1⟩ := exists_hadicPow_eq (pairing B l m)
      have h1 := (hβ M N).1 l m v w hv (fun i => hs i trivial) hw
      rw [hc, TensorProduct.comm_tmul, hqs, add_smul, one_smul, ← smul_smul] at h1
      have hDz : D (w ⊗ₜ[ℂ⟦X⟧] v) = s • (w ⊗ₜ[ℂ⟦X⟧] v) :=
        eq_of_X_smul_eq (add_left_cancel h1)
      obtain ⟨hr₁, Z, hZ⟩ := hr
      have hAZ : ∀ Z, tensorAct ((red N).act : g →ₗ[ℂ] Module.End ℂ (red N).space)
          ((red M).act : g →ₗ[ℂ] Module.End ℂ (red M).space)
          (TensorProduct.map (H.positiveRootSpan α).subtype (H.positiveRootSpan (-α)).subtype Z)
            (P (w ⊗ₜ[ℂ⟦X⟧] v)) = 0 := by
        intro Z
        induction Z using TensorProduct.induction_on with
        | zero => simp
        | tmul x y =>
          rw [TensorProduct.map_tmul, TensorProduct.map_tmul, tensorAct_tmul,
            LieHom.coe_toLinearMap, LieHom.coe_toLinearMap]
          change _ ⊗ₜ[ℂ] (red M).act (x : g) ((red M).proj v) = 0
          rw [(red M).act_eq_zero (fun i => hs i trivial) (hgen x.2), TensorProduct.tmul_zero]
        | add Z Z' h h' => simp only [map_add, LinearMap.add_apply, h, h', add_zero]
      change P (D (w ⊗ₜ[ℂ⟦X⟧] v)) - A (P (w ⊗ₜ[ℂ⟦X⟧] v)) = 0
      rw [hDz, map_smulₛₗ, hs1, sub_eq_zero]
      simp only [A]
      rw [← sub_add_cancel r, ← hZ, map_add, LinearMap.add_apply, hAZ, zero_add, map_smul,
        LinearMap.smul_apply]
      refine Eq.symm ((congrArg ((2 : ℂ)⁻¹ • ·) (tensorAct_torus (H := H) _ _
        ((red N).act_of_mem_weightSpace hw) ((red M).act_of_mem_weightSpace hv) _)).trans ?_)
      rw [contraction_casimirTensor_restrict S, smul_smul, hsymm, hB, S.dualForm_comm m l]
      rfl
  · -- from a vector to its image under `F j`
    intro j _ l v hv hp w
    have hwmem : w ∈ ⨆ m, weightSpace N.H m := by rw [N.iSup_weightSpace]; trivial
    induction hwmem using Submodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb => simp [TensorProduct.add_tmul, ha, hb]
    | mem m w hw =>
      have hcF := LinearMap.congr_fun ((β_ M N).hom.comm_F j) (v ⊗ₜ[ℂ⟦X⟧] w)
      change (β_ M N).hom.hom (tensorF M N j (v ⊗ₜ[ℂ⟦X⟧] w)) =
        tensorF N M j ((β_ M N).hom.hom (v ⊗ₜ[ℂ⟦X⟧] w)) at hcF
      obtain ⟨sa, hqa, hsa⟩ := exists_hadicPow_eq (pairing B l (-α j))
      obtain ⟨sb, hqb, hsb⟩ := exists_hadicPow_eq (pairing B m (-α j))
      rw [hc, hc, map_add, map_smul, TensorProduct.comm_tmul, tensorF_tmul j hv,
        tensorF_tmul j hw, map_add, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
        map_add, map_smul, hqa, hqb] at hcF
      have hsolve : D (w ⊗ₜ[ℂ⟦X⟧] M.F j v) + (1 + X * sa : ℂ⟦X⟧) • D (N.F j w ⊗ₜ[ℂ⟦X⟧] v) =
          tensorF N M j (D (w ⊗ₜ[ℂ⟦X⟧] v)) + sb • (w ⊗ₜ[ℂ⟦X⟧] M.F j v) -
            sa • (N.F j w ⊗ₜ[ℂ⟦X⟧] v) := by
        apply eq_of_X_smul_eq
        exact smul_solve _ _ _ _ _ sa sb hcF
      have h2 := congrArg P hsolve
      have hp₁ : P (D (N.F j w ⊗ₜ[ℂ⟦X⟧] v)) = A (P (N.F j w ⊗ₜ[ℂ⟦X⟧] v)) :=
        sub_eq_zero.1 (hp (N.F j w))
      have hp₂ : P (D (w ⊗ₜ[ℂ⟦X⟧] v)) = A (P (w ⊗ₜ[ℂ⟦X⟧] v)) := sub_eq_zero.1 (hp w)
      simp only [map_add, map_sub, map_smulₛₗ, hPF, hp₁, hp₂, hsa, hsb, map_mul, constantCoeff_X,
        zero_mul, add_zero, map_one, one_smul] at h2
      change P (D (w ⊗ₜ[ℂ⟦X⟧] M.F j v)) - A (P (w ⊗ₜ[ℂ⟦X⟧] M.F j v)) = 0
      rw [eq_sub_of_add_eq h2]
      -- the bracket of `f j` with `r`
      have hl : ∀ x : Module.Dual ℂ H, x (S.dualVec (α j)) = H.dualForm κ x (α j) := fun x =>
        (S.dualForm_eq x (α j)).symm
      have hN := (red N).act_of_mem_weightSpace hw (S.dualVec (α j))
      have hM := (red M).act_of_mem_weightSpace hv (S.dualVec (α j))
      have hbr := LinearMap.congr_fun (tensorAct_lie (red N).act (red M).act (f j) r)
        (P (w ⊗ₜ[ℂ⟦X⟧] v))
      rw [hrf j, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at hbr
      simp only [P, A, TensorProduct.map_tmul, map_smul, map_sub, LinearMap.smul_apply,
        LinearMap.sub_apply, tensorAct_tmul, LieHom.coe_toLinearMap, representing, hN, hM, hl,
        LinearMap.add_apply, LinearMap.id_apply, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul,
        ← ReducedAction.act_F, hsymm, map_neg, hB, map_add] at hbr ⊢
      linear_combination (norm := module) -hbr

/-- **The R-matrix is `1 + ħ r` modulo `ħ²`.** -/
theorem isFirstOrderCrossing [BraidedCategory (HadicWeightRep Λ B α)]
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
    (hB : ∀ l m, B l m = (2 : ℂ)⁻¹ * H.dualForm κ l m)
    (hr : H.IsStandardRMatrix κ α r)
    (hrf : ∀ i, ⁅f i, r⁆ = (2 : ℂ)⁻¹ •
      (f i ⊗ₜ[ℂ] representing κ S (α i) - representing κ S (α i) ⊗ₜ[ℂ] f i))
    (hgen : H.positiveRootSpan α ≤ (LieSubalgebra.lieSpan ℂ g (Set.range e)).toSubmodule) :
    IsFirstOrderCrossing r (derivOf red) := by
  intro M N
  have hmem : ∀ z, crossingOp M N z - z ∈
      LinearMap.range (LinearMap.lsmul ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M) (X : ℂ⟦X⟧)) := fun z => by
    have h := (isPartialBraiding_of_isRMatrixBraiding (hβ M N)).sub_comm_mem
      (TensorProduct.comm ℂ⟦X⟧ N.M M.M z)
    rw [show TensorProduct.comm ℂ⟦X⟧ M.M N.M (TensorProduct.comm ℂ⟦X⟧ N.M M.M z) = z from
      (TensorProduct.comm ℂ⟦X⟧ N.M M.M).symm_apply_apply z] at h
    exact h
  let e' := LinearEquiv.ofInjective (LinearMap.lsmul ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M) (X : ℂ⟦X⟧))
    fun a b h => eq_of_X_smul_eq h
  let D : Module.End ℂ⟦X⟧ (N.M ⊗[ℂ⟦X⟧] M.M) := e'.symm.toLinearMap ∘ₗ
    (crossingOp M N - LinearMap.id).codRestrict _ hmem
  have hD : ∀ z, crossingOp M N z = z + (X : ℂ⟦X⟧) • D z := fun z => by
    have h := congrArg Subtype.val
      (e'.apply_symm_apply ((crossingOp M N - LinearMap.id).codRestrict _ hmem z))
    change (X : ℂ⟦X⟧) • D z = crossingOp M N z - z at h
    rw [h]
    abel
  refine ⟨D, hD, fun φY φX y x => ?_⟩
  have hval : ∀ u, constantCoeff
      (TensorProduct.dualDistrib ℂ⟦X⟧ N.M M.M (φY ⊗ₜ[ℂ⟦X⟧] φX) u) =
      TensorProduct.dualDistrib ℂ _ _ ((red N).form φY ⊗ₜ[ℂ] (red M).form φX)
        (TensorProduct.map (red N).proj (red M).proj u) := fun u => by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [ReducedAction.form_proj]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [hval, proj_firstOrder S red hβ hB hr hrf hgen hD, TensorProduct.map_tmul]
  clear hr hrf hD
  induction r using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp [tensorAct_tmul, contraction, derivOf, ReducedAction.deriv_apply, mul_comm]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]

omit [Module.Finite ℂ g] [Fintype ι] in
/-- **The derivative on a dual representation is minus the transpose**, as the torus and the
vectors `e i`, `f i` generate. -/
theorem isDualDerivative
    (hgen : LieSubalgebra.lieSpan ℂ g ((H : Set g) ∪ (Set.range e ∪ Set.range f)) = ⊤) :
    IsDualDerivative (derivOf red) := by
  intro W φ v
  refine LinearMap.ext fun x => ?_
  let K : LieSubalgebra ℂ g :=
    { carrier := {y | ∀ (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
        derivOf red (dual W) (Module.Dual.eval ℂ⟦X⟧ W.M v) φ y = -derivOf red W φ v y}
      add_mem' := fun {a b} ha hb φ v => by rw [map_add, map_add, ha, hb, neg_add]
      zero_mem' := fun φ v => by simp
      smul_mem' := fun c y hy φ v => by rw [map_smul, map_smul, hy, smul_neg]
      lie_mem' := fun {a b} ha hb φ v => by
        have key : ∀ (p q : g), (∀ φ v, derivOf red (dual W) (Module.Dual.eval ℂ⟦X⟧ W.M v) φ p =
            -derivOf red W φ v p) → (∀ φ v, derivOf red (dual W)
            (Module.Dual.eval ℂ⟦X⟧ W.M v) φ q = -derivOf red W φ v q) →
            (red (dual W)).form (Module.Dual.eval ℂ⟦X⟧ W.M v)
                ((red (dual W)).act p ((red (dual W)).act q ((red (dual W)).proj φ))) =
              (red W).form φ ((red W).act q ((red W).act p ((red W).proj v))) := by
          intro p q hp hq
          obtain ⟨ψ, hψ⟩ := (red (dual W)).proj_surjective
            ((red (dual W)).act q ((red (dual W)).proj φ))
          obtain ⟨v₁, hv₁⟩ := (red W).proj_surjective ((red W).act p ((red W).proj v))
          have h2 : derivOf red W ψ v p = constantCoeff (Module.Dual.eval ℂ⟦X⟧ W.M v₁ ψ) := by
            change (red W).form ψ ((red W).act p ((red W).proj v)) = _
            rw [← hv₁]
            exact (red W).form_proj _ _
          have h3 : (red (dual W)).form (Module.Dual.eval ℂ⟦X⟧ W.M v₁) ((red (dual W)).proj ψ) =
              constantCoeff (Module.Dual.eval ℂ⟦X⟧ W.M v₁ ψ) := (red (dual W)).form_proj _ _
          rw [← hψ, ← hv₁]
          refine (hp ψ v).trans ?_
          exact (congrArg Neg.neg (h2.trans (h3.symm.trans ((congrArg _ hψ).trans
            (hq φ v₁))))).trans (neg_neg _)
        change (red (dual W)).form _ ((red (dual W)).act ⁅a, b⁆ _) =
          -((red W).form φ ((red W).act ⁅a, b⁆ _))
        rw [LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def, LinearMap.sub_apply,
          LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
          Module.End.mul_apply, map_sub, map_sub, neg_sub]
        exact congrArg₂ (· - ·) (key a b ha hb) (key b a hb ha) }
  suffices hK : ∀ y ∈ (H : Set g) ∪ (Set.range e ∪ Set.range f), y ∈ K from
    (LieSubalgebra.lieSpan_le.2 hK) (hgen ▸ LieSubalgebra.mem_top x) φ v
  rintro y (hy | ⟨i, rfl⟩ | ⟨i, rfl⟩) φ v
  · change (red (dual W)).form _ ((red (dual W)).act ((⟨y, hy⟩ : H) : g)
        ((red (dual W)).proj φ)) = -((red W).form φ ((red W).act ((⟨y, hy⟩ : H) : g) _))
    rw [← (red W).act_H, (red W).form_proj]
    refine (congrArg _ ((red (dual W)).act_H ⟨y, hy⟩ φ).symm).trans
      (((red (dual W)).form_proj _ _).trans ?_)
    exact (congrArg constantCoeff (dualH_apply W ⟨y, hy⟩ φ v)).trans (map_neg _ _)
  · change (red (dual W)).form _ ((red (dual W)).act (e i) ((red (dual W)).proj φ)) =
      -((red W).form φ ((red W).act (e i) _))
    refine (congrArg _ ((red (dual W)).act_E i φ).symm).trans
      (((red (dual W)).form_proj _ _).trans ?_)
    refine (map_neg constantCoeff (φ (W.E i (W.K (-α i) v)))).trans ?_
    rw [← (red W).form_proj φ, (red W).act_E, (red W).proj_K]
  · change (red (dual W)).form _ ((red (dual W)).act (f i) ((red (dual W)).proj φ)) =
      -((red W).form φ ((red W).act (f i) _))
    refine (congrArg _ ((red (dual W)).act_F i φ).symm).trans
      (((red (dual W)).form_proj _ _).trans ?_)
    refine (map_neg constantCoeff (φ (W.K (α i) (W.F i v)))).trans ?_
    rw [← (red W).form_proj φ, (red W).proj_K, (red W).act_F]

end DefectTQFT.FockRosly

end
