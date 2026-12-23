/-
Circles around a strand of the unrolled quantum group of `sl(2)` and their Kirby-coloured sums.
-/
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.QuantumGroup.UnrolledPairing

/-!
# Circles around a strand coloured by a typical module

A circle coloured by any weight module around a strand coloured `V_α` is the sum of the
`q ^ (α ν)` over the weights `ν` of the module.  A circle coloured `V_0`, one coloured `σ ^ t` and
one coloured `V_0` with the other linking multiply `d(α)` to `r ^ 2 q ^ (2 r t α) / d(α)` at the odd
levels, so that the sum over a Kirby colour is `r ^ 3 q ^ (2 r t α)`.

## Main results

* `CGP.rightPartialTrace_monodromy_of_weightBasis`: the circle of any module.
* `CGP.rightPartialTrace_monodromy_typicalModule_zero`,
  `CGP.rightPartialTrace_monodromy_sigmaModule`: the circles coloured `V_0` and `σ ^ t`.
* `CGP.sum_weightSet_keychain`: the sum over the Kirby colour.
-/

open CategoryTheory MonoidalCategory
open QuantumGroup QuantumGroup.UnrolledSl2 QuantumGroup.UnrolledSl2.WeightModuleB
open scoped TensorProduct

noncomputable section

namespace RibbonDiagramB

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The open Hopf link with negative linking: the expression `RibbonDiagramB.openHopf` with the
two crossings replaced by their inverses, so that the closed ribbon coloured `W` runs the other
way around the strand coloured `V`. -/
def openHopfInv (V W : C) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, true))).inv).comp
    (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor (RibbonDiagramB.cup W)).comp
      ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (W, true)) (FreeMonoidalCategory.of (W, false))).inv).comp
        ((((RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (W, true))
              (FreeMonoidalCategory.of (V, true))).comp
            (RibbonDiagramB.crossingInv (FreeMonoidalCategory.of (V, true))
              (FreeMonoidalCategory.of (W, true)))).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false)))).comp
          ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, true))
              (FreeMonoidalCategory.of (W, true)) (FreeMonoidalCategory.of (W, false))).hom).comp
            (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor
                (((RibbonDiagramB.twist (FreeMonoidalCategory.of (W, true))).tensor
                    (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false)))).comp
                  ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (W, true))
                      (FreeMonoidalCategory.of (W, false))).comp (RibbonDiagramB.cap W)))).comp
              (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, true))).hom))))))

variable [BraidedCategory C]

/-- The image of the negative open Hopf link under the Reshetikhin–Turaev functor is the right
partial trace of the inverse of the double braiding. -/
theorem eval_openHopfInv (θ : 𝟭 C ≅ 𝟭 C) (V W : C) :
    eval θ (openHopfInv V W) =
      ModifiedTrace.rightPartialTrace θ W ((β_ W V).inv ≫ (β_ V W).inv) := by
  simp only [openHopfInv, eval_comp, eval_tensor, eval_struct, eval_id, eval_cup, eval_cap,
    eval_crossing, eval_crossingInv, eval_twist, ModifiedTrace.rightPartialTrace,
    ModifiedTrace.twistedEvaluation, project_map_associator_hom, project_map_associator_inv,
    project_map_rightUnitor_hom, project_map_rightUnitor_inv, id_tensorHom, tensorHom_id]
  erw [id_tensorHom]
  rfl

end RibbonDiagramB

namespace CGP

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
/-- In a basis of weight vectors the coordinate of a weight vector of another weight is zero. -/
theorem coord_eq_zero_of_weight_ne (W : WeightModuleB r) {ι : Type*}
    (b : Module.Basis ι ℂ W.obj.V) (ν : ι → ℂ) (hb : ∀ i, W.obj.ρ UnrolledSl2.H (b i) = ν i • b i)
    {μ : ℂ} {x : W.obj.V} (hx : W.obj.ρ UnrolledSl2.H x = μ • x) (i : ι) (h : μ ≠ ν i) :
    b.coord i x = 0 := by
  have e : b.coord i ∘ₗ W.obj.ρ UnrolledSl2.H = ν i • b.coord i := by
    refine b.ext fun k => ?_
    simp only [LinearMap.comp_apply, hb k, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Module.Basis.coord_apply, Module.Basis.repr_self]
    rcases eq_or_ne k i with hk | hk
    · rw [hk]
    · simp [hk]
  have e1 := LinearMap.congr_fun e x
  rw [LinearMap.comp_apply, hx, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at e1
  have e2 : (μ - ν i) * b.coord i x = 0 := by rw [sub_mul, e1, sub_self]
  exact (mul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 h)

/-- A circle coloured by a weight module with a basis of weights `ν i` around a strand coloured
`V_α`, for the twist of the category, is the scalar `∑ᵢ q ^ (α ν i)`. -/
theorem rightPartialTrace_monodromy_of_weightBasis (α : ℂ) (W : WeightModuleB r) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℂ W.obj.V) (ν : ι → ℂ)
    (hb : ∀ i, W.obj.ρ UnrolledSl2.H (b i) = ν i • b i) :
    ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W
        ((β_ (typicalModule r α) W).hom ≫ (β_ W (typicalModule r α)).hom) =
      (∑ i, qPow r (α * ν i)) • 𝟙 (typicalModule r α) := by
  have hr : 0 < r := NeZero.pos r
  have hc := hwCoeff_cast_self r (α + r - 1)
  have hv : (typicalModule r α).obj.ρ UnrolledSl2.H (Pi.single ⟨0, hr⟩ 1) =
      (α + r - 1) • (Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) := by
    simpa using highestWeightRep_H_single hc (⟨0, hr⟩ : Fin r)
  have hE : (typicalModule r α).obj.ρ UnrolledSl2.E (Pi.single ⟨0, hr⟩ 1) = 0 :=
    highestWeightRep_E_single_zero hc hr
  rw [typicalModule_end_eq_smul_id hr α (ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W
    ((β_ (typicalModule r α) W).hom ≫ (β_ W (typicalModule r α)).hom))]
  congr 1
  rw [rightPartialTrace_hom_val_apply_of_ribbonSum _ ribbonSum_twist W b, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ((β_ (typicalModule r α) W).hom ≫ (β_ W (typicalModule r α)).hom).hom.1
        ((Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] b i) =
      (β_ W (typicalModule r α)).hom.hom.1
        ((β_ (typicalModule r α) W).hom.hom.1
          ((Pi.single ⟨0, hr⟩ 1 : Fin r → ℂ) ⊗ₜ[ℂ] b i)) := rfl
  rw [h1, braiding_apply_tmul_of_E_apply_eq_zero hv (hb i) hE, map_smul,
    braiding_apply_tmul (hb i) hv, map_smul, map_smul, map_sum, map_sum, Pi.smul_apply,
    Finset.sum_apply, Finset.sum_eq_single 0]
  · rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      LinearMap.comp_apply, pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply,
      Kinv_pow_apply (hb i), map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, rCoeff_zero, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same]
    simp only [smul_eq_mul, one_mul, mul_one]
    rw [← QPow.add, ← QPow.add]
    apply QPow.congr
    have h2 : ((r - 1 : ℕ) : ℂ) = r - 1 := by
      rw [Nat.cast_sub hr]
      simp
    rw [h2]
    push_cast
    ring
  · intro n _ hn
    have hne : ν i + 2 * (n : ℂ) ≠ ν i := fun h => hn (by
      have h3 : (n : ℂ) = 0 := by linear_combination h / 2
      exact_mod_cast h3)
    rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.rid_tmul, LinearMap.id_apply,
      LinearMap.comp_apply, Kinv_pow_apply (H_apply_E_pow (hb i) n), map_smul,
      coord_eq_zero_of_weight_ne W b ν hb (H_apply_E_pow (hb i) n) i hne, smul_zero, zero_smul,
      smul_zero]
    rfl
  · intro h
    exact absurd (Finset.mem_range.2 hr) h

/-- A circle coloured `σ ^ t` around a strand coloured `V_α` is `q ^ (α ω_t)`, with `ω_t` the
weight of `σ ^ t`. -/
theorem rightPartialTrace_monodromy_sigmaModule (α : ℂ) (t : ℤ) :
    ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) (sigmaModule r t)
        ((β_ (typicalModule r α) (sigmaModule r t)).hom ≫
          (β_ (sigmaModule r t) (typicalModule r α)).hom) =
      qPow r (α * (((if Even r then t else 2 * t : ℤ) : ℂ) * r)) • 𝟙 (typicalModule r α) := by
  rw [rightPartialTrace_monodromy_of_weightBasis α (sigmaModule r t) (Pi.basisFun ℂ (Fin 1))
    (fun _ => ((if Even r then t else 2 * t : ℤ) : ℂ) * r) (fun i => oneDimModule_H_apply _ _)]
  simp

/-- A circle coloured `V_0` around a strand coloured `V_α`, times `d(α)`, is `(-1) ^ (r - 1) r`. -/
theorem modifiedDim_mul_sum_qPow_weights {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) :
    modifiedDim r α * ∑ j : Fin r, qPow r (α * ((r : ℂ) - 1 - 2 * (j : ℕ))) =
      (-1) ^ (r - 1) * r := by
  have h := modifiedDim_mul_sum_qPow (r := r) hα 0
  simp only [zero_add, mul_zero, QPow.zero, mul_one] at h
  exact h

/-- A circle coloured `V_0` around a strand coloured `V_α` is `∑ⱼ q ^ (α (r - 1 - 2 j))`. -/
theorem rightPartialTrace_monodromy_typicalModule_zero (α : ℂ) :
    ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) (typicalModule r 0)
        ((β_ (typicalModule r α) (typicalModule r 0)).hom ≫
          (β_ (typicalModule r 0) (typicalModule r α)).hom) =
      (∑ j : Fin r, qPow r (α * ((r : ℂ) - 1 - 2 * (j : ℕ)))) • 𝟙 (typicalModule r α) := by
  simpa only [zero_add] using
    rightPartialTrace_monodromy_typicalModule _ ribbonSum_twist α (0 : ℂ)

/-- The functional "coordinate on the lowest vector of `V_α`, times a coordinate of `W`" sees only
the factor `q ^ (μ ν / 2)` in the inverse of the braiding. -/
theorem coord_braiding_inv_apply (α : ℂ) (W : WeightModuleB r) {ι : Type*}
    (b : Module.Basis ι ℂ W.obj.V) (ν : ι → ℂ)
    (hb : ∀ i, W.obj.ρ UnrolledSl2.H (b i) = ν i • b i) (i : ι)
    (y : W.obj.V ⊗[ℂ] (Fin r → ℂ)) :
    TensorProduct.lid ℂ ℂ (TensorProduct.map
        (LinearMap.proj ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩) (b.coord i)
        ((β_ (typicalModule r α) W).inv.hom.1 y)) =
      qPow r (-((α - r + 1) * ν i / 2)) *
        TensorProduct.lid ℂ ℂ (TensorProduct.map (b.coord i)
          (LinearMap.proj ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩) y) := by
  have hr : 0 < r := NeZero.pos r
  set l : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩ with hl
  have hc := hwCoeff_cast_self r (α + r - 1)
  have hl' : ((l : ℕ) : ℂ) = r - 1 := by
    rw [hl]
    push_cast [Nat.cast_sub (show 1 ≤ r from hr)]
    ring
  let L : (Fin r → ℂ) ⊗[ℂ] W.obj.V →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map (LinearMap.proj l) (b.coord i)
  let L' : W.obj.V ⊗[ℂ] (Fin r → ℂ) →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap ∘ₗ TensorProduct.map (b.coord i) (LinearMap.proj l)
  have key : L' ∘ₗ (β_ (typicalModule r α) W).hom.hom.1 =
      qPow r ((α - r + 1) * ν i / 2) • L := by
    refine ((Pi.basisFun ℂ (Fin r)).tensorProduct b).ext fun ⟨j, k⟩ => ?_
    have hv : (typicalModule r α).obj.ρ UnrolledSl2.H (Pi.single j 1) =
        (α + r - 1 - 2 * (j : ℕ)) • (Pi.single j 1 : Fin r → ℂ) := highestWeightRep_H_single hc j
    rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, LinearMap.comp_apply,
      braiding_apply_tmul hv (hb k), map_sum, LinearMap.smul_apply]
    simp only [map_smul, L, L', LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, LinearMap.proj_apply]
    have hzero : ∀ n : ℕ, ¬ (j = l ∧ n = 0) →
        (((typicalModule r α).obj.ρ UnrolledSl2.E ^ n) (Pi.single j 1)) l = 0 := by
      intro n hn
      have h := coord_eq_zero_of_weight_ne (typicalModule r α) (Pi.basisFun ℂ (Fin r))
        (fun m : Fin r => α + r - 1 - 2 * (m : ℕ))
        (fun m => by rw [Pi.basisFun_apply]; exact highestWeightRep_H_single hc m)
        (H_apply_E_pow hv n) l fun e => hn ?_
      · rwa [Module.Basis.coord_apply, Pi.basisFun_repr] at h
      · have e1 : (n : ℂ) + (r - 1 : ℂ) = (j : ℕ) := by linear_combination e / 2 - hl'
        have e2 : ((n + (r - 1) : ℕ) : ℂ) = ((j : ℕ) : ℂ) := by
          push_cast [Nat.cast_sub (show 1 ≤ r from hr)]
          exact e1
        have e3 : n + (r - 1) = (j : ℕ) := by exact_mod_cast e2
        exact ⟨Fin.ext (by simp only [hl]; omega), by omega⟩
    rw [Finset.sum_eq_single 0 (fun n _ hn => by rw [hzero n fun e => hn e.2]; ring)
      fun h => absurd (Finset.mem_range.2 hr) h, pow_zero, pow_zero, Module.End.one_apply,
      Module.End.one_apply, rCoeff_zero]
    by_cases hj : j = l
    · subst hj
      by_cases hk : k = i
      · subst hk
        rw [show (α + r - 1 - 2 * ((l : ℕ) : ℂ) + 2 * ((0 : ℕ) : ℂ)) *
              (ν k - 2 * ((0 : ℕ) : ℂ)) / 2 = (α - r + 1) * ν k / 2 by
            rw [hl']; push_cast; ring]
        simp
      · simp [hk]
    · simp [Pi.single_eq_of_ne' hj]
  have h : qPow r ((α - r + 1) * ν i / 2) * L ((β_ (typicalModule r α) W).inv.hom.1 y) = L' y := by
    have h1 := LinearMap.congr_fun key ((β_ (typicalModule r α) W).inv.hom.1 y)
    have e : (β_ (typicalModule r α) W).hom.hom.1 ((β_ (typicalModule r α) W).inv.hom.1 y) = y :=
      LinearMap.congr_fun (congrArg (fun f => f.hom.1) (β_ (typicalModule r α) W).inv_hom_id) y
    rw [LinearMap.comp_apply, e, LinearMap.smul_apply, smul_eq_mul] at h1
    exact h1.symm
  show L _ = qPow r (-((α - r + 1) * ν i / 2)) * L' y
  rw [← h, ← mul_assoc, ← QPow.add, neg_add_cancel, QPow.zero, one_mul]

/-- A circle coloured by a weight module with a basis of weights `ν i` linking a strand coloured
`V_α` negatively is the scalar `∑ᵢ q ^ (-α ν i)`. -/
theorem rightPartialTrace_monodromy_inv_of_weightBasis (α : ℂ) (W : WeightModuleB r) {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℂ W.obj.V) (ν : ι → ℂ)
    (hb : ∀ i, W.obj.ρ UnrolledSl2.H (b i) = ν i • b i) :
    ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W
        ((β_ W (typicalModule r α)).inv ≫ (β_ (typicalModule r α) W).inv) =
      (∑ i, qPow r (-(α * ν i))) • 𝟙 (typicalModule r α) := by
  have hr : 0 < r := NeZero.pos r
  set l : Fin r := ⟨r - 1, Nat.sub_lt (NeZero.pos r) one_pos⟩ with hl
  have hc := hwCoeff_cast_self r (α + r - 1)
  set f := ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) W
    ((β_ W (typicalModule r α)).inv ≫ (β_ (typicalModule r α) W).inv) with hf
  have hscal := typicalModule_end_eq_smul_id hr α f
  suffices h : (f.hom.1 (Pi.single l 1 : Fin r → ℂ)) l = ∑ i, qPow r (-(α * ν i)) by
    rw [hscal] at h
    have e : (((f.hom.1 (Pi.single ⟨0, hr⟩ 1)) ⟨0, hr⟩ • 𝟙 (typicalModule r α) :
        typicalModule r α ⟶ typicalModule r α).hom.1 (Pi.single l 1 : Fin r → ℂ)) l =
        (f.hom.1 (Pi.single ⟨0, hr⟩ 1)) ⟨0, hr⟩ * (Pi.single l 1 : Fin r → ℂ) l := rfl
    rw [e, Pi.single_eq_same, mul_one] at h
    rw [hscal, h]
  have hv : (typicalModule r α).obj.ρ UnrolledSl2.H (Pi.single l 1) =
      (α - r + 1) • (Pi.single l 1 : Fin r → ℂ) := by
    rw [highestWeightRep_H_single hc l, hl]
    congr 1
    push_cast [Nat.cast_sub (show 1 ≤ r from hr)]
    ring
  have hF : (typicalModule r α).obj.ρ UnrolledSl2.F (Pi.single l 1) = 0 := by
    funext j
    rw [highestWeightRep_F_apply, Pi.zero_apply]
    split_ifs with hj
    · refine Pi.single_eq_of_ne (fun e => ?_) 1
      have e1 := congrArg Fin.val e
      simp only [hl] at e1
      omega
    · rfl
  rw [hf, rightPartialTrace_hom_val_apply_of_ribbonSum _ ribbonSum_twist W b, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfst : (β_ W (typicalModule r α)).inv.hom.1 ((Pi.single l 1 : Fin r → ℂ) ⊗ₜ[ℂ] b i) =
      qPow r (-(ν i * (α - r + 1) / 2)) • (b i ⊗ₜ[ℂ] (Pi.single l 1 : Fin r → ℂ)) := by
    have h1 := congrArg (fun y => (β_ W (typicalModule r α)).inv.hom.1 y)
      (braiding_apply_tmul_of_F_apply_eq_zero (V := W) (W := typicalModule r α) (hb i) hv hF)
    have e : (β_ W (typicalModule r α)).inv.hom.1 ((β_ W (typicalModule r α)).hom.hom.1
        (b i ⊗ₜ[ℂ] (Pi.single l 1 : Fin r → ℂ))) = b i ⊗ₜ[ℂ] (Pi.single l 1 : Fin r → ℂ) :=
      LinearMap.congr_fun (congrArg (fun f => f.hom.1) (β_ W (typicalModule r α)).hom_inv_id) _
    simp only [e, map_smul] at h1
    rw [h1, smul_smul, ← QPow.add, neg_add_cancel, QPow.zero, one_smul]
  have hcoord : b.coord i ∘ₗ (W.obj.ρ UnrolledSl2.Kinv ^ (r - 1)) =
      qPow r (-(ν i * ((r : ℂ) - 1))) • b.coord i := by
    refine b.ext fun k => ?_
    rw [LinearMap.comp_apply, Kinv_pow_apply (hb k), map_smul, LinearMap.smul_apply,
      Nat.cast_sub (show 1 ≤ r from hr), Nat.cast_one, Module.Basis.coord_apply,
      Module.Basis.repr_self]
    rcases eq_or_ne k i with hk | hk
    · rw [hk]
    · simp [hk]
  have hcomp : ((β_ W (typicalModule r α)).inv ≫ (β_ (typicalModule r α) W).inv).hom.1
        ((Pi.single l 1 : Fin r → ℂ) ⊗ₜ[ℂ] b i) =
      (β_ (typicalModule r α) W).inv.hom.1
        ((β_ W (typicalModule r α)).inv.hom.1 ((Pi.single l 1 : Fin r → ℂ) ⊗ₜ[ℂ] b i)) := rfl
  rw [hcomp, hfst, map_smul, hcoord]
  have hrid : ∀ (c : ℂ) (y : (Fin r → ℂ) ⊗[ℂ] W.obj.V),
      (TensorProduct.rid ℂ (Fin r → ℂ) (TensorProduct.map LinearMap.id (c • b.coord i) y)) l =
        c * TensorProduct.lid ℂ ℂ (TensorProduct.map (LinearMap.proj l) (b.coord i) y) := by
    intro c y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp [hu, hv, mul_add]
    | tmul u v =>
      simp
      ring
  refine (hrid _ _).trans ?_
  rw [map_smul, map_smul, coord_braiding_inv_apply α W b ν hb i]
  simp only [TensorProduct.map_tmul, TensorProduct.lid_tmul, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same, LinearMap.proj_apply, Pi.single_eq_same,
    smul_eq_mul, mul_one, hl]
  rw [← QPow.add, ← QPow.add]
  apply QPow.congr
  ring

/-- A circle coloured `V_0` linking a strand coloured `V_α` negatively has the same scalar as one
linking it positively: the weights of `V_0` are symmetric. -/
theorem rightPartialTrace_monodromy_inv_typicalModule_zero (α : ℂ) :
    ModifiedTrace.rightPartialTrace (WeightModuleB.twist r) (typicalModule r 0)
        ((β_ (typicalModule r 0) (typicalModule r α)).inv ≫
          (β_ (typicalModule r α) (typicalModule r 0)).inv) =
      (∑ j : Fin r, qPow r (α * ((r : ℂ) - 1 - 2 * (j : ℕ)))) • 𝟙 (typicalModule r α) := by
  rw [rightPartialTrace_monodromy_inv_of_weightBasis α (typicalModule r 0) (Pi.basisFun ℂ (Fin r))
    (fun j => 0 + r - 1 - 2 * (j : ℕ)) fun j => ?_]
  · congr 1
    refine Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_
    apply QPow.congr
    have hj : (j : ℕ) + 1 ≤ r := j.2
    rw [Fin.revPerm_apply, Fin.val_rev, Nat.cast_sub hj]
    push_cast
    ring
  · rw [Pi.basisFun_apply]
    exact highestWeightRep_H_single (hwCoeff_cast_self r (0 + r - 1)) j

/-- The sum over the Kirby colour `Ω_α` of the values of a strand with three circles coloured
`V_0`, `σ ^ t` and the dual of `V_0` is `r ^ 3 q ^ (2 r t α)` at the odd levels. -/
theorem sum_weightSet_keychain (hr : Odd r) {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (t : ℤ) :
    ∑ k ∈ weightSet r, modifiedDim r (α + k) *
        (modifiedDim r (α + k) *
          ((∑ j : Fin r, qPow r ((α + k) * ((r : ℂ) - 1 - 2 * (j : ℕ)))) *
            qPow r ((α + k) * (2 * t * r)) *
            ∑ j : Fin r, qPow r ((α + k) * ((r : ℂ) - 1 - 2 * (j : ℕ))))) =
      (r : ℂ) ^ 3 * qPow r (2 * r * t * α) := by
  have hsign : ((-1 : ℂ)) ^ (r - 1) = 1 := by
    obtain ⟨m, rfl⟩ := hr
    simp [pow_mul]
  have hterm : ∀ k ∈ weightSet r, modifiedDim r (α + k) *
        (modifiedDim r (α + k) *
          ((∑ j : Fin r, qPow r ((α + k) * ((r : ℂ) - 1 - 2 * (j : ℕ)))) *
            qPow r ((α + k) * (2 * t * r)) *
            ∑ j : Fin r, qPow r ((α + k) * ((r : ℂ) - 1 - 2 * (j : ℕ))))) =
      (r : ℂ) ^ 2 * qPow r (2 * r * t * α) := by
    intro k _
    have hαk : ∀ n : ℤ, α + k ≠ n := fun n e => hα (n - k) (by push_cast; linear_combination e)
    have h := modifiedDim_mul_sum_qPow_weights (r := r) hαk
    rw [hsign, one_mul] at h
    have hq : qPow r ((α + k) * (2 * t * r)) = qPow r (2 * r * t * α) := by
      rw [show (α + k) * (2 * t * r) = 2 * r * t * α + ((2 * (t * k) : ℤ) : ℂ) * r by
          push_cast; ring, QPow.add, qPow_intCast_mul_cast_self (NeZero.ne r),
        Even.neg_one_zpow (even_two_mul _), mul_one]
    rw [hq]
    linear_combination (modifiedDim r (α + k) *
      (∑ j : Fin r, qPow r ((α + k) * ((r : ℂ) - 1 - 2 * (j : ℕ)))) + r) *
        qPow r (2 * r * t * α) * h
  have hcard : (weightSet r).card = r := by
    rw [weightSet, Finset.card_image_of_injective _ fun a b h => by simpa using h,
      Finset.card_range]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  ring

end CGP

end
