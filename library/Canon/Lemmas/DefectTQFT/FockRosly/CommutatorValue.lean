/-
The first-order value of the commutator of two entries of a graph algebra.
-/
import Canon.Lemmas.DefectTQFT.FockRosly.CrossingValue

/-!
# Commutators of entries to first order

In a deformation quantisation on the completed graph algebra the commutator of two entries,
divided by `ħ` and evaluated at a character of the reduction, is the sum over the ends of their
edges of the coupling tensor contracted with the derivatives of the two entries.  For one edge
the part of the coupling that the crossings do not give comes from the braiding, through the
naturality of the entries.

## Main results

* `DefectTQFT.FockRosly.evalAt_commutator`: the value of the commutator.
* `DefectTQFT.FockRosly.character_bracket_entry`: the value of an induced bracket on entries.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct Combinatorics
open Combinatorics.CiliatedGraph QuantumGroup QuantumGroup.HadicWeightRep LinearAlgebraicGroup

noncomputable section

namespace DefectTQFT.FockRosly

section Braided

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H)
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] (S : Set H)
  {A₀ : Type*} [CommRing A₀] [Algebra ℂ A₀]
  (Q : DeformationQuantization ℂ A₀ (completedAlgebra (Λ := Λ) (B := B) (α := α) Γ S))
  (χ : A₀ →ₐ[ℂ] ℂ)
  {L : Type*} [AddCommGroup L] [Module ℂ L] {r : L ⊗[ℂ] L}
  {δ : ∀ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M → W.M → (L →ₗ[ℂ] ℂ)}

/-- The entry in a tensor product at two forms and two vectors has as value the product of the
values of the two entries, as reordering is the identity modulo `ħ`. -/
theorem evalEntry_tensor (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ) (e : S)
    (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    evalEntry Γ S Q χ e (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) =
      evalEntry Γ S Q χ e W (φ ⊗ₜ[ℂ⟦X⟧] v) * evalEntry Γ S Q χ e W' (ψ ⊗ₜ[ℂ⟦X⟧] w) := by
  obtain ⟨D, hD, -⟩ := exists_reorder_value Γ S Q χ hR hδ e.1 e.1 W W'
  refine (congrArg (evalAt Γ S Q χ) (entryProd_fusion Γ S e W W' φ v ψ w)).symm.trans ?_
  rw [hD, map_add, map_smul, map_add, map_X_smul, add_zero]
  exact evalProd_tmul Γ S Q χ e e W W' _ _

/-- The entry of a product of two vectors at any form of a tensor product has as value the form
at the shifted vectors. -/
theorem evalEntry_tensor_vector (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ) (e : S)
    {W W' : HadicWeightRep Λ B α} {v v' : W.M} {w w' : W'.M}
    (hv : IsShift Γ S Q χ e v v') (hw : IsShift Γ S Q χ e w w')
    (Φ : Module.Dual ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M)) :
    evalEntry Γ S Q χ e (W ⊗ W') (Φ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) =
      constantCoeff (Φ (v' ⊗ₜ[ℂ⟦X⟧] w')) := by
  obtain ⟨t, rfl⟩ := (TensorProduct.dualDistribEquiv ℂ⟦X⟧ W.M W'.M).surjective Φ
  change evalEntry Γ S Q χ e (W ⊗ W')
      (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M t ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) =
    constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M t (v' ⊗ₜ[ℂ⟦X⟧] w'))
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero]; erw [TensorProduct.zero_tmul, map_zero]
  | tmul φ ψ =>
    refine (evalEntry_tensor Γ S Q χ hR hδ e W W' φ v ψ w).trans ?_
    rw [TensorProduct.dualDistrib_apply, map_mul, hv φ, hw ψ]
  | add t t' ht ht' =>
    rw [map_add, LinearMap.add_apply, map_add]
    erw [TensorProduct.add_tmul, map_add, ht, ht']

/-- The entry of any vector of a tensor product at a product of two forms has as value the
shifted forms at the vector. -/
theorem evalEntry_tensor_form (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ) (e : S)
    {W W' : HadicWeightRep Λ B α} {φ φ' : Module.Dual ℂ⟦X⟧ W.M}
    {ψ ψ' : Module.Dual ℂ⟦X⟧ W'.M} (hφ : IsCoshift Γ S Q χ e φ φ')
    (hψ : IsCoshift Γ S Q χ e ψ ψ') (y : W.M ⊗[ℂ⟦X⟧] W'.M) :
    evalEntry Γ S Q χ e (W ⊗ W')
        (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] y) =
      constantCoeff (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ' ⊗ₜ[ℂ⟦X⟧] ψ') y) := by
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; erw [TensorProduct.tmul_zero, map_zero]
  | tmul v w =>
    refine (evalEntry_tensor Γ S Q χ hR hδ e W W' φ v ψ w).trans ?_
    rw [TensorProduct.dualDistrib_apply, map_mul, hφ v, hψ w]
  | add y y' hy hy' =>
    rw [map_add, map_add]
    erw [TensorProduct.tmul_add, map_add, hy, hy']

/-- The two entries of one edge in `W ⊗ W'` and in `W' ⊗ W` differ, to first order, by `r` at the
two source legs less `r` at the two target legs. -/
theorem exists_natural_value (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ) (e : S)
    {W W' : HadicWeightRep Λ B α} {φ φ' : Module.Dual ℂ⟦X⟧ W.M} {v v' : W.M}
    {ψ ψ' : Module.Dual ℂ⟦X⟧ W'.M} {w w' : W'.M} (h1 : IsShift Γ S Q χ e v v')
    (h2 : IsCoshift Γ S Q χ e φ φ') (h3 : IsShift Γ S Q χ e w w')
    (h4 : IsCoshift Γ S Q χ e ψ ψ') :
    ∃ N, entryMap Γ S e (W ⊗ W')
          (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)) -
        entryMap Γ S e (W' ⊗ W)
          (TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ) ⊗ₜ[ℂ⟦X⟧] (w ⊗ₜ[ℂ⟦X⟧] v)) =
          (PowerSeries.X : ℂ⟦X⟧) • N ∧
      evalAt Γ S Q χ N =
        contraction (endPart δ W φ φ' v v' false) (endPart δ W' ψ ψ' w w' false) r -
          contraction (endPart δ W φ φ' v v' true) (endPart δ W' ψ ψ' w w' true) r := by
  obtain ⟨D, hD, hval⟩ := hR W W'
  let Φ := TensorProduct.dualDistrib ℂ⟦X⟧ W'.M W.M (ψ ⊗ₜ[ℂ⟦X⟧] φ)
  let Ξ : Module.Dual ℂ⟦X⟧ (W.M ⊗[ℂ⟦X⟧] W'.M) :=
    Φ ∘ₗ D ∘ₗ (TensorProduct.comm ℂ⟦X⟧ W.M W'.M).toLinearMap
  have hc : ∀ y : W.M ⊗[ℂ⟦X⟧] W'.M, (β_ W W').hom.hom y =
      TensorProduct.comm ℂ⟦X⟧ W.M W'.M y +
        (PowerSeries.X : ℂ⟦X⟧) • D (TensorProduct.comm ℂ⟦X⟧ W.M W'.M y) := fun y => by
    refine Eq.trans ?_ (hD _)
    exact congrArg (β_ W W').hom.hom
      ((TensorProduct.comm ℂ⟦X⟧ W.M W'.M).symm_apply_apply y).symm
  have hdual : LinearMap.dualMap (β_ W W').hom.hom Φ =
      TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) + (PowerSeries.X : ℂ⟦X⟧) • Ξ := by
    refine TensorProduct.ext' fun v₁ w₁ => ?_
    refine (congrArg Φ (hc (v₁ ⊗ₜ[ℂ⟦X⟧] w₁))).trans ?_
    rw [map_add, map_smul]
    simp [Φ, Ξ, mul_comm]
  have hnat := entryMap_natural Γ S e (β_ W W').hom Φ (v ⊗ₜ[ℂ⟦X⟧] w)
  rw [hdual] at hnat
  erw [TensorProduct.add_tmul, hc, TensorProduct.tmul_add, map_add, map_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul,
    TensorProduct.comm_tmul] at hnat
  refine ⟨entryMap Γ S e (W' ⊗ W) (Φ ⊗ₜ[ℂ⟦X⟧] D (w ⊗ₜ[ℂ⟦X⟧] v)) -
    entryMap Γ S e (W ⊗ W') (Ξ ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] w)), ?_, ?_⟩
  · rw [smul_sub, sub_eq_sub_iff_add_eq_add]
    exact hnat.trans (add_comm _ _)
  · rw [map_sub]
    refine congrArg₂ (· - ·) ((evalEntry_tensor_form Γ S Q χ hR hδ e h4 h2 _).trans ?_)
      ((evalEntry_tensor_vector Γ S Q χ hR hδ e h1 h3 _).trans ?_)
    · exact hval ψ' φ' w v
    · exact (hval ψ φ w' v').trans (contraction_neg_neg _ _ _).symm

variable {n : Type*} [Fintype n] [DecidableEq n]

section Group

variable (G : Subgroup (GL n ℂ))

/-- At two different half-edges the coupling is `r` or `-r₂₁` according to their order. -/
theorem contraction_coupling_of_ne (r : lieAlgebra G ⊗[ℂ] lieAlgebra G)
    (f g : lieAlgebra G →ₗ[ℂ] ℂ) {h h' : H} (hne : h ≠ h') :
    open Classical in
    contraction f g (coupling Γ G r h h') =
      (if Γ.Before h h' then contraction f g r else 0) -
        if Γ.Before h' h then contraction f g (TensorProduct.comm ℂ _ _ r) else 0 := by
  rw [coupling, if_neg hne]
  by_cases hb : Γ.Before h h'
  · rw [if_pos hb, if_pos hb, if_neg (before_asymm Γ hb), sub_zero]
  · rw [if_neg hb, if_neg hb, zero_sub]
    split_ifs <;> simp

/-- **The commutator of two entries to first order.** -/
theorem evalAt_commutator {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {δ : ∀ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M → W.M → (lieAlgebra G →ₗ[ℂ] ℂ)}
    (hS : Γ.IsOrientation S) (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ) (e f : S)
    {W W' : HadicWeightRep Λ B α} {φ φ' : Module.Dual ℂ⟦X⟧ W.M} {v v' : W.M}
    {ψ ψ' : Module.Dual ℂ⟦X⟧ W'.M} {w w' : W'.M} (h1 : IsShift Γ S Q χ e v v')
    (h2 : IsCoshift Γ S Q χ e φ φ') (h3 : IsShift Γ S Q χ f w w')
    (h4 : IsCoshift Γ S Q χ f ψ ψ') :
    ∃ c, entryMap Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) * entryMap Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w) -
        entryMap Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w) * entryMap Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v) =
          (PowerSeries.X : ℂ⟦X⟧) • c ∧
      evalAt Γ S Q χ c = ∑ a : Bool, ∑ b : Bool,
        contraction (endPart δ W φ φ' v v' a) (endPart δ W' ψ ψ' w w' b)
          (coupling Γ G r (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b)) := by
  classical
  obtain ⟨D, hD, hDv⟩ := exists_reorder_value Γ S Q χ hR hδ e.1 f.1 W W'
  obtain ⟨D', hD', hDv'⟩ := exists_reorder_value Γ S Q χ hR hδ f.1 e.1 W' W
  set z := (φ ⊗ₜ[ℂ⟦X⟧] v : EntrySpace W)
  set z' := (ψ ⊗ₜ[ℂ⟦X⟧] w : EntrySpace W')
  have e₁ : entryProd Γ S e f W W' (Γ.reorder e.1 f.1 W W' (z ⊗ₜ[ℂ⟦X⟧] z')) =
      entryMap Γ S e W z * entryMap Γ S f W' z' +
        (PowerSeries.X : ℂ⟦X⟧) • entryProd Γ S e f W W' (D (z ⊗ₜ[ℂ⟦X⟧] z')) := by
    rw [hD, map_add, map_smul, entryProd_tmul]
  have e₂ : entryProd Γ S f e W' W (Γ.reorder f.1 e.1 W' W (z' ⊗ₜ[ℂ⟦X⟧] z)) =
      entryMap Γ S f W' z' * entryMap Γ S e W z +
        (PowerSeries.X : ℂ⟦X⟧) • entryProd Γ S f e W' W (D' (z' ⊗ₜ[ℂ⟦X⟧] z)) := by
    rw [hD', map_add, map_smul, entryProd_tmul]
  have v₁ := (hDv e f φ φ' v v' ψ ψ' w w' h1 h2 h3 h4).trans (crossingList_sum Γ e.1 f.1 _)
  have v₂ := (hDv' f e ψ ψ' w w' φ φ' v v' h3 h4 h1 h2).trans (crossingList_sum Γ f.1 e.1 _)
  simp only [Fintype.sum_bool, contraction_comm] at v₁ v₂
  by_cases hef : e = f
  · subst hef
    obtain ⟨N, hN, hNv⟩ := exists_natural_value Γ S Q χ hR hδ e h1 h2 h3 h4
    obtain ⟨N', hN', hNv'⟩ := exists_natural_value Γ S Q χ hR hδ e h3 h4 h1 h2
    have hanti : evalAt Γ S Q χ N + evalAt Γ S Q χ N' = 0 := by
      have h0 : (PowerSeries.X : ℂ⟦X⟧) • (N + N') = 0 := by
        rw [smul_add, ← hN, ← hN', sub_add_sub_cancel, sub_self]
      rw [← map_add, Q.eq_zero_of_X_smul_eq_zero h0, map_zero]
    rw [← entryProd_fusion, ← entryProd_fusion, e₁, e₂] at hN
    refine ⟨N - entryProd Γ S e e W W' (D (z ⊗ₜ[ℂ⟦X⟧] z')) +
      entryProd Γ S e e W' W (D' (z' ⊗ₜ[ℂ⟦X⟧] z)), ?_, ?_⟩
    · rw [smul_add, smul_sub, ← hN]
      abel
    · rw [map_add, map_sub]
      change evalAt Γ S Q χ N - evalProd Γ S Q χ e e W W' (D (z ⊗ₜ[ℂ⟦X⟧] z')) +
        evalProd Γ S Q χ e e W' W (D' (z' ⊗ₜ[ℂ⟦X⟧] z)) = _
      have hne : ∀ {a b : Bool}, a ≠ b → Γ.edgeEnd e.1 a ≠ Γ.edgeEnd e.1 b := fun hab h =>
        hab (edgeEnd_injective Γ hS h).2
      have hself : ∀ a : Bool, coupling Γ G r (Γ.edgeEnd e.1 a) (Γ.edgeEnd e.1 a) =
          (2 : ℂ)⁻¹ • (r - TensorProduct.comm ℂ _ _ r) := fun a => by rw [coupling, if_pos rfl]
      have hirr : ∀ a : Bool, ¬Γ.Before (Γ.edgeEnd e.1 a) (Γ.edgeEnd e.1 a) := fun a h =>
        before_ne Γ h rfl
      simp only [Fintype.sum_bool, contraction_coupling_of_ne Γ G r _ _ (hne Bool.true_eq_false.mp),
        contraction_coupling_of_ne Γ G r _ _ (hne Bool.false_eq_true.mp), hself, map_smul, map_sub,
        smul_eq_mul, contraction_comm]
      rw [hNv, hNv'] at hanti
      rw [v₁, v₂, hNv]
      simp only [hirr, hne Bool.true_eq_false.mp, hne Bool.false_eq_true.mp, and_false, or_false,
        false_or, and_true, Bool.false_eq_true, if_false, if_true]
      linear_combination (2 : ℂ)⁻¹ * hanti
  · have hex := entryProd_exchange Γ S hef W W' z z'
    rw [e₁, e₂] at hex
    refine ⟨entryProd Γ S f e W' W (D' (z' ⊗ₜ[ℂ⟦X⟧] z)) -
      entryProd Γ S e f W W' (D (z ⊗ₜ[ℂ⟦X⟧] z')), ?_, ?_⟩
    · rw [smul_sub, sub_eq_sub_iff_add_eq_add, hex, add_comm]
    · rw [map_sub]
      change evalProd Γ S Q χ f e W' W (D' (z' ⊗ₜ[ℂ⟦X⟧] z)) -
        evalProd Γ S Q χ e f W W' (D (z ⊗ₜ[ℂ⟦X⟧] z')) = _
      have hne : ∀ a b, Γ.edgeEnd e.1 a ≠ Γ.edgeEnd f.1 b := fun a b h =>
        hef (edgeEnd_injective Γ hS h).1
      simp only [Fintype.sum_bool, contraction_coupling_of_ne Γ G r _ _ (hne _ _), contraction_comm]
      rw [v₁, v₂]
      simp only [hne, Ne.symm (hne _ _), and_false, or_false]
      ring

/-- **An induced bracket on entries.**  A bracket induced by the quantisation has, at the
character, the Fock–Rosly value on two entries. -/
theorem character_bracket_entry {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    {δ : ∀ W : HadicWeightRep Λ B α, Module.Dual ℂ⟦X⟧ W.M → W.M → (lieAlgebra G →ₗ[ℂ] ℂ)}
    {P : PoissonAlgebra ℂ A₀} (hP : Q.InducesBracket P) (hS : Γ.IsOrientation S)
    (hR : IsFirstOrderCrossing r δ) (hδ : IsDualDerivative δ) (e f : S)
    {W W' : HadicWeightRep Λ B α} {φ φ' : Module.Dual ℂ⟦X⟧ W.M} {v v' : W.M}
    {ψ ψ' : Module.Dual ℂ⟦X⟧ W'.M} {w w' : W'.M} (h1 : IsShift Γ S Q χ e v v')
    (h2 : IsCoshift Γ S Q χ e φ φ') (h3 : IsShift Γ S Q χ f w w')
    (h4 : IsCoshift Γ S Q χ f ψ ψ') :
    χ (P.bracket (Q.reduction (completedEntry Γ S e W φ v))
        (Q.reduction (completedEntry Γ S f W' ψ w))) =
      ∑ a : Bool, ∑ b : Bool,
        contraction (endPart δ W φ φ' v v' a) (endPart δ W' ψ ψ' w w' b)
          (coupling Γ G r (Γ.edgeEnd e.1 a) (Γ.edgeEnd f.1 b)) := by
  obtain ⟨c, hc, hv⟩ := evalAt_commutator Γ S Q χ G hS hR hδ e f h1 h2 h3 h4
  exact (congrArg χ (hP _ _ c hc)).trans hv

end Group

end Braided

end DefectTQFT.FockRosly

end
