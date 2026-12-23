import Canon.Bridge.Proofs.QuantumGroup.Hadic.Parameter
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.FormalAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.DrinfeldCategory.LieAction
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.KRatio
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Lemmas.QuantumGroup.HadicWeightRep
import Canon.QuantumGroup.HadicWeightRep

/-!
# The symbols of the formal quantum group on a weight representation

A weight representation of the h-adic quantum group of a symmetric form `B` and simple roots `α`
is a module of the formal quantum group `U_ħ` of the Cartan datum
`a i j = 2 (α i, α j) / (α i, α i)`
at the scalings `d i = (α i, α i)`, whatever complex numbers these are: `H i` acts by the value of
the weights on the coroot.

## Main definitions

* `Bridge.FockRosly.coroot`: the coroot of a simple root for the form.
* `Bridge.FockRosly.scaling`: the scalings `(α i, α i)`.
* `Bridge.FockRosly.symbolAction`: the action of the symbols.

## Main results

* `Bridge.FockRosly.adicEval_symbolAction_rel`: the relators act as zero.
* `Bridge.FockRosly.symbolAction_natural`: morphisms intertwine the actions.
-/

noncomputable section

open PowerSeries

namespace Bridge.FockRosly

open QuantumGroup (HadicWeightRep hadicPow IsCartanForm)
open QuantumGroup.HadicWeightRep (pairing weightSpace mem_weightSpace)
open Canon (adicEval adicEval_C)
open Canon.FormalQuantumGroup

attribute [local instance] Canon.WeightRepresentation.endAlgebra
  Canon.WeightRepresentation.endAlgebra_isScalarTower

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*}
  (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : ι → Module.Dual ℂ 𝔥) [IsCartanForm B α]

/-- The coroot of a simple root for the form. -/
def coroot (i : ι) : 𝔥 :=
  (IsCartanForm.exists_coroot (B := B) (α := α) i).choose

/-- A simple root pairs with a linear form by half its square length times the value on the
coroot. -/
theorem form_root_eq (i : ι) (γ : Module.Dual ℂ 𝔥) :
    B (α i) γ = B (α i) (α i) / 2 * γ (coroot B α i) :=
  (IsCartanForm.exists_coroot (B := B) (α := α) i).choose_spec γ

/-- The pairing of a linear form with a simple root. -/
theorem pairing_root_eq (i : ι) (γ : Module.Dual ℂ 𝔥) :
    pairing B γ (α i) = B (α i) (α i) / 2 * γ (coroot B α i) := by
  rw [pairing, (IsCartanForm.isSymm (B := B) (α := α)).eq γ (α i), add_self_div_two,
    form_root_eq B α i γ]

/-- The scalings of the formal quantum group: the square lengths of the simple roots. -/
def scaling (i : ι) : ℂˣ :=
  Units.mk0 (B (α i) (α i)) (IsCartanForm.root_self_ne_zero (B := B) (α := α) i)

/-- The parameter of the formal quantum group is `q ^ ((α i, α i) / 2)`. -/
theorem q_scaling (i : ι) : q (scaling B α) i = hadicPow (B (α i) (α i) / 2) := by
  rw [Bridge.HadicWeight.hadicPow_eq, q, half]
  congr 1
  simp [scaling]
  ring

variable {B α} {D : Canon.CartanDatum ι}
  (hA : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ))

include hA in
/-- The value of a simple root on a coroot is the Cartan number. -/
theorem root_apply_coroot (i j : ι) : α j (coroot B α i) = (D.a i j : ℂ) := by
  have h := hA i j
  rw [form_root_eq B α i (α j)] at h
  refine mul_left_cancel₀ (IsCartanForm.root_self_ne_zero (B := B) (α := α) i) ?_
  linear_combination h

include hA in
/-- The scalings symmetrise the Cartan matrix. -/
theorem scaling_mul_cartan (i j : ι) :
    (scaling B α i : ℂ) * (D.a i j : ℂ) = scaling B α j * (D.a j i : ℂ) := by
  simp only [scaling, Units.val_mk0]
  rw [← hA, ← hA, (IsCartanForm.isSymm (B := B) (α := α)).eq]

variable [DecidableEq ι] {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} [Fact (∀ i, α i ∈ Λ)]

/-- The action of the symbols of the formal quantum group on a weight representation: `H i` acts
as the coroot of `α i`. -/
def symbolAction (M : HadicWeightRep Λ B α) : Free ι ℂ →ₐ[ℂ] Module.End ℂ⟦X⟧ M.M :=
  FreeAlgebra.lift ℂ (Sum.elim (fun i => M.H (coroot B α i)) (Sum.elim M.E M.F))

variable (M : HadicWeightRep Λ B α)

/-- The value at the symbol `H i`. -/
@[simp]
theorem symbolAction_H (i : ι) : symbolAction M (freeH i) = M.H (coroot B α i) := by
  simp [symbolAction, freeH]

/-- The value at the symbol `E i`. -/
@[simp]
theorem symbolAction_E (i : ι) : symbolAction M (freeE i) = M.E i := by
  simp [symbolAction, freeE]

/-- The value at the symbol `F i`. -/
@[simp]
theorem symbolAction_F (i : ι) : symbolAction M (freeF i) = M.F i := by
  simp [symbolAction, freeF]

/-- On a weight vector the series `K i` is the operator `K (α i)`. -/
theorem adicEval_kSeries (i : ι) :
    adicEval (symbolAction M) (kSeries (k := ℂ) (scaling B α) i (freeH i)) = M.K (α i) := by
  refine QuantumGroup.HadicWeightRep.ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
  have hH : symbolAction M (freeH i) v = C (l (coroot B α i)) • v := by
    rw [symbolAction_H]
    exact mem_weightSpace.1 hv _
  have e := Canon.WeightRepresentation.adicEval_map_apply_eigenvector _ hH
    (expSeries (k := ℂ) (half (scaling B α) i • (Polynomial.X : Polynomial ℂ)))
  rw [mapAlgHom_expSeries_apply, mapAlgHom_expSeries_apply, map_smul, map_smul,
    Polynomial.aeval_X, Polynomial.aeval_X] at e
  rw [kSeries, e, M.K_apply (α i) l v hv]
  congr 1
  rw [pairing_root_eq B α i l]
  ext m
  simp only [expSeries, coeff_mk, smul_eq_mul, hadicPow, half, scaling, Units.val_mk0,
    coeff_rescale, coeff_exp, map_inv₀, map_natCast, eq_ratCast]
  push_cast
  ring

/-- On a weight vector the series `K i⁻¹` is the operator `K (-α i)`. -/
theorem adicEval_kSeries_neg (i : ι) :
    adicEval (symbolAction M) (kSeries (k := ℂ) (scaling B α) i (-freeH i)) = M.K (-α i) := by
  have h1 : adicEval (symbolAction M) (kSeries (k := ℂ) (scaling B α) i (-freeH i)) *
      M.K (α i) = 1 := by
    rw [← adicEval_kSeries M i, ← map_mul, kSeries, kSeries, smul_neg, expSeries_neg_mul, map_one]
  have h2 : M.K (α i) * M.K (-α i) = 1 := by
    rw [← QuantumGroup.HadicWeightRep.K_add, add_neg_cancel, QuantumGroup.HadicWeightRep.K_zero]
  rw [← mul_one (adicEval _ _), ← h2, ← mul_assoc, h1, one_mul]

include hA in
/-- The relators of the formal quantum group act as zero. -/
theorem adicEval_symbolAction_rel {r : PowerSeries (Free ι ℂ)}
    (h : Rel (scaling B α) D.a r) : adicEval (symbolAction M) r = 0 := by
  have hα : ∀ i j, (C (α j (coroot B α i)) : ℂ⟦X⟧) = C ((D.a i j : ℤ) : ℂ) := fun i j => by
    rw [root_apply_coroot hA i j]
  cases h with
  | H_H i j =>
    rw [adicEval_C, map_sub, map_mul, map_mul, symbolAction_H, symbolAction_H, sub_eq_zero]
    refine QuantumGroup.HadicWeightRep.ext_of_iSup_weightSpace M.iSup_weightSpace fun l v hv => ?_
    simp only [Module.End.mul_apply, mem_weightSpace.1 hv _, map_smul, smul_smul, mul_comm]
  | H_E i j =>
    rw [adicEval_C, map_sub, map_sub, map_smul, map_mul, map_mul, symbolAction_H, symbolAction_E,
      M.lie_H_E, Canon.WeightRepresentation.endAlgebra_smul, hα, sub_self]
  | H_F i j =>
    rw [adicEval_C, map_add, map_sub, map_smul, map_mul, map_mul, symbolAction_H, symbolAction_F,
      M.lie_H_F, Canon.WeightRepresentation.endAlgebra_smul, hα, neg_add_cancel]
  | E_F i j =>
    have hq : ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
        (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) = qDiff (scaling B α) i := by
      rw [qDiff, q_scaling, QuantumGroup.hadicPow_neg]
    have hne : qDiff (scaling B α) i ≠ (0 : ℂ⟦X⟧) := by
      rw [← hq]
      exact Bridge.HadicWeight.hadicPow_sub_neg_ne_zero
        (div_ne_zero (IsCartanForm.root_self_ne_zero (B := B) (α := α) i) two_ne_zero)
    have h := M.lie_E_F i j
    rw [hq] at h
    rw [map_sub, adicEval_C, map_sub, map_mul, map_mul, symbolAction_E, symbolAction_F,
      sub_eq_zero]
    refine smul_right_injective _ hne ?_
    simp only
    rw [h]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl]
      have e := congrArg (adicEval (symbolAction M))
        (qDiff_mul_kRatio (A := Free ι ℂ) (scaling B α) i (freeH i))
      rw [map_mul, Canon.adicEval_scalarSeries, map_sub, adicEval_kSeries,
        adicEval_kSeries_neg, smul_mul_assoc, one_mul] at e
      exact e.symm
    · rw [if_neg hij, if_neg hij, map_zero, smul_zero]
  | serre_E i j hij =>
    have e := M.serre_E i j hij (1 - D.a i j).toNat (serreExponent_eq hA hij)
    rw [← q_scaling] at e
    rw [serre, map_sum, ← e, QuantumGroup.qSerre]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul (adicEval (symbolAction M)), map_pow (adicEval (symbolAction M)),
      Canon.adicEval_scalarSeries, adicEval_C, symbolAction_E, smul_mul_assoc,
      one_mul, QuantumGroup.otherQBinom_eq]
  | serre_F i j hij =>
    have e := M.serre_F i j hij (1 - D.a i j).toNat (serreExponent_eq hA hij)
    rw [← q_scaling] at e
    rw [serre, map_sum, ← e, QuantumGroup.qSerre]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [map_mul (adicEval (symbolAction M)), map_pow (adicEval (symbolAction M)),
      Canon.adicEval_scalarSeries, adicEval_C, symbolAction_F, smul_mul_assoc,
      one_mul, QuantumGroup.otherQBinom_eq]
where
  /-- The exponent of the Serre relation is that of the datum. -/
  serreExponent_eq {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)} [IsCartanForm B α]
      (hA : ∀ i j, 2 * B (α i) (α j) = B (α i) (α i) * (D.a i j : ℂ)) {i j : ι} (hij : i ≠ j) :
      (((1 - D.a i j).toNat : ℕ) : ℂ) =
        1 - 2 * pairing B (α i) (α j) / B (α i) (α i) := by
    have ha := D.a_nonpos hij
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega), pairing,
      (IsCartanForm.isSymm (B := B) (α := α)).eq (α j) (α i), add_self_div_two, hA,
      mul_div_cancel_left₀ _ (IsCartanForm.root_self_ne_zero (B := B) (α := α) i)]
    push_cast
    ring

/-- A weight space is complemented by the others. -/
theorem isCompl_weightSpace (ν : Module.Dual ℂ 𝔥) :
    IsCompl (weightSpace M.H ν) (⨆ μ ≠ ν, weightSpace M.H μ) :=
  ⟨QuantumGroup.HadicWeightRep.iSupIndep_weightSpace M.H ν, codisjoint_iff.2 (by
    rw [← iSup_split_single (fun μ => weightSpace M.H μ) ν, M.iSup_weightSpace])⟩

/-- An element of `𝔥` killed by the simple roots commutes with the symbols. -/
theorem H_comp_symbolAction {x : 𝔥} (hx : ∀ i, α i x = 0) (a : Free ι ℂ) :
    M.H x ∘ₗ symbolAction M a = symbolAction M a ∘ₗ M.H x := by
  have hle : Set.range (FreeAlgebra.ι ℂ) ⊆
      (Canon.WeightRepresentation.intertwiner (M.H x) (symbolAction M) (symbolAction M) :
        Set (Free ι ℂ)) := by
    rintro _ ⟨i | i | i, rfl⟩
    · change M.H x ∘ₗ symbolAction M (freeH i) = symbolAction M (freeH i) ∘ₗ M.H x
      rw [symbolAction_H]
      refine QuantumGroup.HadicWeightRep.ext_of_iSup_weightSpace M.iSup_weightSpace
        fun l v hv => ?_
      simp only [LinearMap.comp_apply, mem_weightSpace.1 hv _, map_smul, smul_smul, mul_comm]
    · change M.H x ∘ₗ symbolAction M (freeE i) = symbolAction M (freeE i) ∘ₗ M.H x
      rw [symbolAction_E, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← sub_eq_zero,
        M.lie_H_E, hx, map_zero, zero_smul]
    · change M.H x ∘ₗ symbolAction M (freeF i) = symbolAction M (freeF i) ∘ₗ M.H x
      rw [symbolAction_F, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← sub_eq_zero,
        M.lie_H_F, hx, map_zero, zero_smul, neg_zero]
  exact Algebra.adjoin_le hle ((FreeAlgebra.adjoin_range_ι ℂ (ι ⊕ ι ⊕ ι)).symm ▸ Algebra.mem_top)

omit M in
include hA in
omit [DecidableEq ι] in
/-- An element of `𝔥` is a combination of coroots up to an element killed by the simple roots. -/
theorem exists_coroot_combination [Fintype ι] (hD : D.IsFiniteType) (x : 𝔥) :
    ∃ c : ι → ℂ, ∀ j, α j (x - ∑ i, c i • coroot B α i) = 0 := by
  obtain ⟨c, hc⟩ := Canon.SerreAlgebra.exists_vecMul_cartan (K := ℂ) hD fun j => α j x
  refine ⟨c, fun j => ?_⟩
  rw [map_sub, map_sum, sub_eq_zero, ← hc j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, root_apply_coroot hA, smul_eq_mul]

omit M in
/-- A morphism of weight representations intertwines the actions of the symbols. -/
theorem symbolAction_natural {M N : HadicWeightRep Λ B α} (f : M ⟶ N) (x : Free ι ℂ) :
    f.hom ∘ₗ symbolAction M x = symbolAction N x ∘ₗ f.hom := by
  have h : Set.range (FreeAlgebra.ι ℂ) ⊆
      (Canon.WeightRepresentation.intertwiner f.hom (symbolAction M) (symbolAction N) :
        Set (Free ι ℂ)) := by
    rintro _ ⟨i | i | i, rfl⟩
    · change f.hom ∘ₗ symbolAction M (freeH i) = symbolAction N (freeH i) ∘ₗ f.hom
      rw [symbolAction_H, symbolAction_H]
      exact f.comm_H _
    · change f.hom ∘ₗ symbolAction M (freeE i) = symbolAction N (freeE i) ∘ₗ f.hom
      rw [symbolAction_E, symbolAction_E]
      exact f.comm_E i
    · change f.hom ∘ₗ symbolAction M (freeF i) = symbolAction N (freeF i) ∘ₗ f.hom
      rw [symbolAction_F, symbolAction_F]
      exact f.comm_F i
  exact Algebra.adjoin_le h ((FreeAlgebra.adjoin_range_ι ℂ (ι ⊕ ι ⊕ ι)).symm ▸ Algebra.mem_top)

end Bridge.FockRosly

end
