/-
The decomposition of tensor products of simple modules of a simple Lie algebra.
-/
import Canon.Lemmas.FurtherNotions.FusionRing.TensorWeights
import Canon.Lemmas.RootSystem.WeylMultiplicityCount
import Mathlib.Algebra.Lie.DirectSum

/-!
# Multiplicities in tensor products

For dominant weights `x` and `y` of a complex simple Lie algebra the tensor product of the
irreducible modules `V_x` and `V_y` is a direct sum of irreducible modules `V_z`.  The library gives
the number of summands `V_z` by Racah's formula, as `C.tensorMultiplicity x y z`.  Here it is proved
that this is the number of summands.

## Main results

* `Checks.TensorMultiplicity.exists_equiv_directSum`: every finite-dimensional module is a direct
  sum of irreducible modules with highest weights.
* `Checks.TensorMultiplicity.card_eq_tensorMultiplicity`: the number of summands `V_z` is the same
  in every such decomposition of `V_x ⊗ V_y`, and it is `C.tensorMultiplicity x y z`.
* `Checks.TensorMultiplicity.exists_equiv_tensor`: the decomposition of `V_x ⊗ V_y`.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open DirectSum LieAlgebra LieAlgebra.IsKilling Module QuantumGroup
open scoped TensorProduct

namespace Checks.TensorMultiplicity

universe u

variable {ι : Type*} [Fintype ι] {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {H : LieSubalgebra ℂ g} (b : LieAlgebra.Basis ι H)

/-- `V` is the irreducible module of highest weight `x`: the values of the weight at the simple
coroots are the numbers `x i`. -/
structure IsSimpleOfWeight (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] (x : ι → ℕ) : Prop where
  irreducible : LieModule.IsIrreducible ℂ g V
  exists_highest : ∃ v : V, v ≠ 0 ∧ (∀ i, ⁅b.e i, v⁆ = 0) ∧ ∀ i, ⁅b.h i, v⁆ = (x i : ℂ) • v

variable {b}

/-- A stable subspace of an irreducible module is zero or the whole module. -/
theorem IsSimpleOfWeight.eq_bot_or_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] {x : ι → ℕ} (h : IsSimpleOfWeight b V x)
    (S : Submodule ℂ V) (hS : ∀ a, ∀ u ∈ S, LieModule.toEnd ℂ g V a u ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  have := h.irreducible
  refine (IsSimpleOrder.eq_bot_or_eq_top
    ({ S with lie_mem := fun {a u} hu => hS a u hu } : LieSubmodule ℂ g V)).imp ?_ ?_ <;>
  exact fun h => congrArg LieSubmodule.toSubmodule h

variable [IsSimple ℂ g] [FiniteDimensional ℂ g]
  {M : (ι → ℕ) → Type u} [∀ x, AddCommGroup (M x)] [∀ x, Module ℂ (M x)]
  [∀ x, LieRingModule g (M x)] [∀ x, LieModule ℂ g (M x)] [∀ x, FiniteDimensional ℂ (M x)]
  (hM : ∀ x, IsSimpleOfWeight b (M x) x)
include hM

omit [∀ x, FiniteDimensional ℂ (M x)] in
/-- A finite-dimensional module is a direct sum of irreducible ones. -/
theorem exists_equiv_directSum (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] :
    ∃ (n : ℕ) (x : Fin n → ι → ℕ), Nonempty (V ≃ₗ⁅ℂ, g⁆ ⨁ j, M (x j)) := by
  classical
  let R := LieModule.toEnd ℂ g V
  let _ : Module (UniversalEnvelopingAlgebra ℂ g) V :=
    Module.compHom _ (UniversalEnvelopingAlgebra.lift ℂ R).toRingHom
  have : IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ g) V :=
    ⟨fun c u w => LinearMap.congr_fun (map_smul (UniversalEnvelopingAlgebra.lift ℂ R) c u) w⟩
  have hact (a : g) (w : V) : UniversalEnvelopingAlgebra.ι ℂ a • w = ⁅a, w⁆ :=
    LinearMap.congr_fun (UniversalEnvelopingAlgebra.lift_ι_apply ℂ R a) w
  have : Module.Finite (UniversalEnvelopingAlgebra ℂ g) V :=
    Module.Finite.of_restrictScalars_finite ℂ _ V
  have : IsSemisimpleModule (UniversalEnvelopingAlgebra ℂ g) V := by
    refine (isSemisimpleModule_iff _ _).2 ⟨fun U => ?_⟩
    obtain ⟨U', hU, hst⟩ := R.exists_isCompl_stable (U := U.restrictScalars ℂ) fun a w hw => by
      change ⁅a, w⁆ ∈ U
      rw [← hact]
      exact U.smul_mem _ hw
    obtain ⟨T, rfl⟩ := FurtherNotions.FusionRing.exists_restrictScalars_eq (T := U') fun a w hw => by
      rw [hact]
      exact hst a w hw
    refine ⟨T,
      Submodule.disjoint_def.2 fun w hw hw' => Submodule.disjoint_def.1 hU.disjoint w hw hw',
      codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
    obtain ⟨u, hu, u', hu', rfl⟩ :=
      Submodule.mem_sup.1 (hU.sup_eq_top.ge (Submodule.mem_top (x := w)))
    exact Submodule.add_mem_sup hu hu'
  obtain ⟨n, S, e, hS⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp
    (UniversalEnvelopingAlgebra ℂ g) V
  let A (j : Fin n) : g →ₗ⁅ℂ⁆ Module.End ℂ (S j) := envelopingAction ℂ g (S j)
  have hfin (j : Fin n) : FiniteDimensional ℂ (S j) :=
    inferInstanceAs (FiniteDimensional ℂ ((S j).restrictScalars ℂ))
  have hirr (j : Fin n) (T : Submodule ℂ (S j)) (hT : ∀ a, ∀ u ∈ T, A j a u ∈ T) :
      T = ⊥ ∨ T = ⊤ := by
    obtain ⟨T, rfl⟩ := FurtherNotions.FusionRing.exists_restrictScalars_eq hT
    refine (IsSimpleOrder.eq_bot_or_eq_top T).imp ?_ ?_ <;> rintro rfl <;> rfl
  have hnt (j : Fin n) : Nontrivial (S j) :=
    IsSimpleModule.nontrivial (UniversalEnvelopingAlgebra ℂ g) _
  choose v x hv he hw using fun j => FurtherNotions.FusionRing.exists_highest b (A j)
  choose v' hv' he' hw' using fun x => (hM x).exists_highest
  choose T hT using fun j => b.exists_equiv_of_highest (hirr j) (hM (x j)).eq_bot_or_eq_top (hv j)
    (hv' (x j)) (he j) (he' (x j)) (x := fun i => x j i)
    (fun i => by simpa using Basis.mem_weightVectors.1 (hw j) i) (hw' (x j))
  refine ⟨n, x, ⟨{ (e.restrictScalars ℂ).trans (DFinsupp.mapRange.linearEquiv T) with
    map_lie' := fun {a u} => DFinsupp.ext fun j => ?_ }⟩⟩
  rw [DirectSum.lie_module_bracket_apply]
  change T j (e ⁅a, u⁆ j) = ⁅a, T j (e u j)⁆
  rw [← hact, map_smul]
  exact hT j a (e u j)

variable {C : CartanDatum ι} (hA : ∀ i j, b.A i j = C.cartan j i)
include hA

/-- The dimensions of the weight spaces of a direct sum of irreducible modules. -/
theorem finrank_weightVectors_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule g V] [LieModule ℂ g V] {n : ℕ} {z : Fin n → ι → ℕ}
    (f : V ≃ₗ⁅ℂ, g⁆ ⨁ j, M (z j)) (μ : ι → ℤ) :
    (finrank ℂ (b.weightVectors (LieModule.toEnd ℂ g V) μ) : ℤ) =
      ∑ j, (C.weylCharacter fun i => z j i).coeff μ := by
  classical
  let E : V ≃ₗ[ℂ] ∀ j, M (z j) := f.toLinearEquiv.trans DFinsupp.linearEquivFunOnFintype
  have hE (a : g) (u : V) (j : Fin n) : E ⁅a, u⁆ j = ⁅a, E u j⁆ :=
    (DFunLike.congr_fun (f.map_lie a u) j).trans (DirectSum.lie_module_bracket_apply a (f u) j)
  have h1 (u : V) : u ∈ b.weightVectors (LieModule.toEnd ℂ g V) μ ↔
      ∀ j, E u j ∈ b.weightVectors (LieModule.toEnd ℂ g (M (z j))) μ := by
    simp only [Basis.mem_weightVectors, LieModule.toEnd_apply_apply]
    rw [forall_comm]
    refine forall_congr' fun i => ?_
    rw [← E.injective.eq_iff, funext_iff]
    simp only [hE, map_smul, Pi.smul_apply]
  let F : b.weightVectors (LieModule.toEnd ℂ g V) μ ≃ₗ[ℂ]
      ∀ j, b.weightVectors (LieModule.toEnd ℂ g (M (z j))) μ :=
    { toFun := fun u j => ⟨E u j, (h1 u).1 u.2 j⟩
      invFun := fun w => ⟨E.symm fun j => w j, (h1 _).2 fun j => by
        rw [E.apply_symm_apply]
        exact (w j).2⟩
      left_inv := fun u => Subtype.ext (E.symm_apply_apply u.1)
      right_inv := fun w => funext fun j => Subtype.ext (congrFun (E.apply_symm_apply _) j)
      map_add' := fun u w => funext fun j => Subtype.ext (congrFun (map_add E u.1 w.1) j)
      map_smul' := fun c u => funext fun j => Subtype.ext (congrFun (map_smul E c u.1) j) }
  rw [F.finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨v, hv, he, hw⟩ := (hM (z j)).exists_highest
  exact b.finrank_weightVectors hA (hM (z j)).eq_bot_or_eq_top hv
    (fun i => Int.natCast_nonneg _) he (Basis.mem_weightVectors.2 fun i => by simpa using hw i) μ

/-- An irreducible module has a basis of vectors with weights, and these give its character. -/
theorem exists_weightBasis (x : ι → ℕ) :
    ∃ (n : ℕ) (B : Module.Basis (Fin n) ℂ (M x)) (wt : Fin n → ι → ℤ),
      (∀ i, B i ∈ b.weightVectors (LieModule.toEnd ℂ g (M x)) (wt i)) ∧
      C.weylCharacter (fun i => x i) = ∑ i, AddMonoidAlgebra.single (wt i) 1 := by
  obtain ⟨v, hv, he, hw⟩ := (hM x).exists_highest
  have hw' : v ∈ b.weightVectors (LieModule.toEnd ℂ g (M x)) fun i => x i :=
    Basis.mem_weightVectors.2 fun i => by simpa using hw i
  obtain ⟨n, B, wt, hB⟩ := FurtherNotions.FusionRing.exists_weightBasis
    (Basis.iSup_weightVectors_eq_top (hM x).eq_bot_or_eq_top hv hw')
  exact ⟨n, B, wt, hB, FurtherNotions.FusionRing.eq_sum_single B hB fun μ =>
    b.finrank_weightVectors hA (hM x).eq_bot_or_eq_top hv (fun i => Int.natCast_nonneg _) he hw' μ⟩

/-- The number of summands of highest weight `κ` in a decomposition of the tensor product of the
irreducible modules of highest weights `x` and `y`. -/
theorem card_eq_tensorMultiplicity (hC : C.IsFiniteType) {x y : ι → ℕ} {n : ℕ} {z : Fin n → ι → ℕ}
    (f : M x ⊗[ℂ] M y ≃ₗ⁅ℂ, g⁆ ⨁ j, M (z j)) (κ : ι → ℕ) :
    (Nat.card {j // z j = κ} : ℤ) =
      C.tensorMultiplicity (fun i => x i) (fun i => y i) fun i => κ i := by
  classical
  obtain ⟨p, B, wt, hB, hx⟩ := exists_weightBasis hM hA x
  obtain ⟨q, B', wt', hB', hy⟩ := exists_weightBasis hM hA y
  have hdom (z : ι → ℕ) : C.IsDominant fun i => (z i : ℤ) := fun i => Int.natCast_nonneg _
  have h := FurtherNotions.FusionRing.eq_sum_single (B.tensorProduct B')
    (wt := fun i => wt i.1 + wt' i.2) (b := b) (R := LieModule.toEnd ℂ g (M x ⊗[ℂ] M y))
    (fun i => Basis.mem_weightVectors.2 fun j => ?_) (E := ∑ j, C.weylCharacter fun i => z j i)
    fun μ => by rw [finrank_weightVectors_eq_sum hM hA f, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
  · have h1 : ∑ j, C.weylCharacter (fun i => (z j i : ℤ)) =
        C.weylCharacter (fun i => x i) * C.weylCharacter fun i => y i := by
      rw [h, hx, hy, Finset.sum_mul_sum, ← Finset.sum_product']
      exact Finset.sum_congr rfl fun i _ => by rw [AddMonoidAlgebra.single_mul_single, one_mul]
    rw [← C.weylMultiplicity_weylCharacter_mul hC (hdom x) (hdom y), ← h1,
      C.weylMultiplicity_sum_weylCharacter hC _ fun j => hdom (z j), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    congr 2
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff, Nat.cast_inj]
  · rw [Module.Basis.tensorProduct_apply, LieModule.toEnd_apply_apply,
      TensorProduct.LieModule.lie_tmul_right]
    have h1 := Basis.mem_weightVectors.1 (hB i.1) j
    have h2 := Basis.mem_weightVectors.1 (hB' i.2) j
    rw [LieModule.toEnd_apply_apply] at h1 h2
    rw [h1, h2, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← add_smul, Pi.add_apply,
      Int.cast_add]

/-- **The multiplicities in a tensor product.** For dominant weights `x` and `y` the tensor product
of the irreducible modules of highest weights `x` and `y` is the direct sum of those of highest
weights `z`, taken as often as the number `C.tensorMultiplicity x y z` says. -/
theorem exists_equiv_tensor (hC : C.IsFiniteType) (x y : ι → ℕ) :
    ∃ N : (ι → ℕ) → ℕ,
      (∀ z, (N z : ℤ) = C.tensorMultiplicity (fun i => x i) (fun i => y i) fun i => z i) ∧
      Nonempty (M x ⊗[ℂ] M y ≃ₗ⁅ℂ, g⁆ ⨁ p : Σ z, Fin (N z), M p.1) := by
  obtain ⟨n, z, ⟨f⟩⟩ := exists_equiv_directSum hM (M x ⊗[ℂ] M y)
  refine ⟨fun κ => Nat.card {j // z j = κ}, card_eq_tensorMultiplicity hM hA hC f, ⟨f.trans ?_⟩⟩
  let e : (Σ κ, Fin (Nat.card {j // z j = κ})) ≃ Fin n :=
    (Equiv.sigmaCongrRight fun κ => (Finite.equivFin {j // z j = κ}).symm).trans
      (Equiv.sigmaFiberEquiv z)
  let E := lequivCongrLeft ℂ (M := fun p : Σ κ, Fin (Nat.card {j // z j = κ}) => M p.1) e
  exact LieModuleEquiv.symm { E with
    map_lie' := fun {a u} => DFinsupp.ext fun j => by
      refine Eq.trans ?_ (DirectSum.lie_module_bracket_apply a (E u) j).symm
      exact (lequivCongrLeft_apply ℂ e _ j).trans ((DirectSum.lie_module_bracket_apply a u _).trans
        (congrArg (⁅a, ·⁆) (lequivCongrLeft_apply ℂ e u j).symm)) }

end Checks.TensorMultiplicity
