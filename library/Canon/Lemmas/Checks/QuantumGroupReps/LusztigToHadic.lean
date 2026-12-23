/-
The representations of Lusztig's integral form over formal power series as weight representations
of the h-adic quantum group.
-/
import Canon.Lemmas.Checks.QuantumGroupReps.HadicToLusztig
import Canon.Lemmas.QuantumGroup.LusztigRep.PivotalElement

/-!
# From Lusztig's integral form to the h-adic quantum group

For a connected reductive group `G`, an object of the category `Rep_q(G)` over `ℂ⟦ħ⟧` at
`q = exp ħ`, free of finite rank, is a weight representation of the h-adic quantum group: the Lie
algebra of the torus acts through the grading, and `E i`, `F i` act as `E_i^(1)`, `F_i^(1)`.

* `Checks.QuantumGroupReps.ofLusztig B V`: the weight representation.
* `Checks.QuantumGroupReps.weightSpace_weightForm`: its weight spaces are the graded pieces.
* `Checks.QuantumGroupReps.action_ofLusztig`: the integral form acts on it as before.
-/

open PowerSeries TensorProduct QuantumGroup QuantumGroup.HadicWeightRep

noncomputable section

namespace Checks.QuantumGroupReps

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]

/-- Submodules that span a module and consist of weight vectors are the weight spaces. -/
theorem weightSpace_eq_of_le {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    {H : (Λ →+ ℂ) → Module.End ℂ⟦X⟧ M} {p : Λ → Submodule ℂ⟦X⟧ M} (hp : ⨆ x, p x = ⊤)
    (hle : ∀ x, p x ≤ weightSpace H (weightForm x)) (x : Λ) :
    weightSpace H (weightForm x) = p x := by
  refine (eq_of_le_of_inf_le_of_sup_le (z := ⨆ (y) (_ : y ≠ x), p y) (hle x) ?_ ?_).symm
  · refine le_trans (disjoint_iff_inf_le.mp ?_) bot_le
    refine (iSupIndep_weightSpace H (weightForm x)).mono_right (iSup₂_le fun y hy => ?_)
    exact le_iSup₂_of_le (weightForm y) (fun h => hy (weightForm_injective h)) (hle y)
  · rw [← iSup_split_single p x, hp]
    exact le_top

variable [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} (V : LusztigRep G ℂ⟦X⟧ formalParameter)

/-- The Lie algebra of the torus acts on an object of `Rep_q(G)` through the grading. -/
def gradingAction : (Λ →+ ℂ) →ₛₗ[(C : ℂ →+* ℂ⟦X⟧)] Module.End ℂ⟦X⟧ V.V where
  toFun h := V.scale fun x => C (h x)
  map_add' h h' := V.linearMap_ext fun x v hv => by
    rw [LinearMap.add_apply, V.scale_apply_of_mem _ hv, V.scale_apply_of_mem _ hv,
      V.scale_apply_of_mem _ hv, AddMonoidHom.add_apply, map_add, add_smul]
  map_smul' c h := V.linearMap_ext fun x v hv => by
    rw [LinearMap.smul_apply, V.scale_apply_of_mem _ hv, V.scale_apply_of_mem _ hv, smul_smul,
      ← map_mul]
    rfl

variable {V} in
/-- An element `h` of the Lie algebra of the torus multiplies a vector of weight `x` by `h x`. -/
theorem gradingAction_apply (h : Λ →+ ℂ) {x : Λ} {v : V.V} (hv : v ∈ V.weight x) :
    gradingAction V h v = (C (h x) : ℂ⟦X⟧) • v :=
  V.scale_apply_of_mem _ hv

/-- The graded piece of `x` lies in the weight space of `x` for the Lie algebra of the torus. -/
theorem weight_le_weightSpace (x : Λ) :
    V.weight x ≤ weightSpace (gradingAction V) (weightForm x) := fun _ hv =>
  mem_weightSpace.mpr fun h => gradingAction_apply h hv

/-- The weight spaces of the Lie algebra of the torus are the graded pieces. -/
theorem weightSpace_weightForm (x : Λ) :
    weightSpace (gradingAction V) (weightForm x) = V.weight x :=
  weightSpace_eq_of_le V.iSup_weight (weight_le_weightSpace V) x

/-- The weights of the Lie algebra of the torus are in the weight lattice. -/
theorem mem_range_of_weightSpace_ne_bot (l : Module.Dual ℂ (Λ →+ ℂ))
    (hl : weightSpace (gradingAction V) l ≠ ⊥) : l ∈ (weightForm (Λ := Λ)).range := by
  by_contra hne
  refine hl (disjoint_self.mp ?_)
  refine (iSupIndep_weightSpace (gradingAction V) l).mono_right (le_top.trans ?_)
  rw [← V.iSup_weight]
  exact iSup_le fun x => le_iSup₂_of_le (weightForm x) (fun h => hne ⟨x, h⟩)
    (weight_le_weightSpace V x)

variable (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (Λ →+ ℂ))) [IsRootForm G B]

/-- `K (α_i)` acts as `K_(d_i α_i^∨)`. -/
theorem scale_simpleRoot (i : I) :
    (V.scale fun x => (hadicPow (pairing B (weightForm x) (simpleRoot G i)) : ℂ⟦X⟧)) =
      V.ρ (RestrictedUq.K _ _ _ (G.latticeDatum.root i)) := by
  rw [V.rho_K_eq_scale]
  refine congrArg V.scale (funext fun x => ?_)
  rw [pairing_simpleRoot, hadicPow_intCast]
  rfl

/-- `K (-α_i)` acts as `K_(-d_i α_i^∨)`. -/
theorem scale_neg_simpleRoot (i : I) :
    (V.scale fun x => (hadicPow (pairing B (weightForm x) (-simpleRoot G i)) : ℂ⟦X⟧)) =
      V.ρ (RestrictedUq.K _ _ _ (-G.latticeDatum.root i)) := by
  rw [V.rho_K_eq_scale]
  refine congrArg V.scale (funext fun x => ?_)
  rw [pairing_neg_right, pairing_simpleRoot, ← Int.cast_neg, hadicPow_intCast]
  rfl

/-- A number equal to `1 - 2 (α_i, α_j) / (α_i, α_i)` is the exponent of the quantum Serre
relation. -/
theorem eq_serreExp {i j : I} (hij : i ≠ j) {n : ℕ} (hn : (n : ℂ) =
    1 - 2 * pairing B (simpleRoot G i) (simpleRoot G j) /
      B (simpleRoot G i) (simpleRoot G i)) : n = G.cartan.serreExp i j :=
  Nat.cast_injective (hn.trans (natCast_serreExp hij).symm)

variable [DecidableEq I] [Module.Free ℂ⟦X⟧ V.V] [Module.Finite ℂ⟦X⟧ V.V]

/-- **An object of `Rep_q(G)` as a weight representation of the h-adic quantum group.** -/
def ofLusztig : HadicWeightRep (weightForm (Λ := Λ)).range B (simpleRoot G) where
  M := V.V
  H := gradingAction V
  E i := V.ρ (RestrictedUq.E _ _ _ i 1)
  F i := V.ρ (RestrictedUq.F _ _ _ i 1)
  K μ := V.scale fun x => hadicPow (pairing B (weightForm x) μ)
  iSup_weightSpace := by
    refine le_antisymm le_top (V.iSup_weight.symm.le.trans (iSup_le fun x => ?_))
    exact le_iSup_of_le (weightForm x) (weight_le_weightSpace V x)
  mem_of_weightSpace_ne_bot := mem_range_of_weightSpace_ne_bot V
  K_apply μ l v hv := by
    by_cases hl : weightSpace (gradingAction V) l = ⊥
    · rw [hl, Submodule.mem_bot] at hv
      rw [hv, map_zero, smul_zero]
    · obtain ⟨x, rfl⟩ := mem_range_of_weightSpace_ne_bot V l hl
      rw [weightSpace_weightForm] at hv
      exact V.scale_apply_of_mem _ hv
  lie_H_E h i := V.linearMap_ext fun x v hv => by
    have hE := V.E_mem i 1 x v hv
    rw [one_smul] at hE
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, gradingAction_apply h hE,
      gradingAction_apply h hv, map_smul, ← sub_smul, map_add, map_add, add_sub_cancel_left]
    rfl
  lie_H_F h i := V.linearMap_ext fun x v hv => by
    have hF := V.F_mem i 1 x v hv
    rw [one_smul] at hF
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, gradingAction_apply h hF,
      gradingAction_apply h hv, map_smul, ← sub_smul, map_sub, map_sub, sub_sub_cancel_left,
      neg_smul]
    rfl
  lie_E_F i j := by
    by_cases hij : i = j
    · subst hij
      have h := congrArg V.ρ
        ((satisfiesRelations_restrictedUq G.latticeDatum formalParameter).E_F i)
      rw [map_smul, map_sub, map_sub, map_mul, map_mul] at h
      rw [if_pos rfl, scale_simpleRoot, scale_neg_simpleRoot, hadicPow_neg,
        hadicPow_half_simpleRoot]
      exact h
    · rw [if_neg hij, ← map_mul, ← map_mul, RestrictedUq.E_mul_F_comm _ _ _ hij, sub_self,
        smul_zero]
  serre_E i j hij n hn := by
    rw [eq_serreExp B hij hn, hadicPow_half_simpleRoot, ← map_qSerre,
      RestrictedUq.qSerre_E _ _ _ hij, map_zero]
  serre_F i j hij n hn := by
    rw [eq_serreExp B hij hn, hadicPow_half_simpleRoot, ← map_qSerre,
      RestrictedUq.qSerre_F _ _ _ hij, map_zero]

/-- Lusztig's integral form acts on the weight representation as on the object of `Rep_q(G)`. -/
theorem action_ofLusztig : action (ofLusztig V B) = V.ρ := by
  refine (existsUnique_action (ofLusztig V B)).unique
    (existsUnique_action (ofLusztig V B)).choose_spec.1 ⟨fun _ => rfl, fun _ => rfl, fun μ => ?_⟩
  refine ext_weightForm (ofLusztig V B) fun x v hv => ?_
  rw [torus_apply _ hv]
  refine (V.K_apply μ x v ((weightSpace_weightForm V x).le hv)).trans ?_
  rw [← hadicPow_intCast]
  rfl

end Checks.QuantumGroupReps

end
