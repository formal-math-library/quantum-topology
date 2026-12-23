/-
The matrix of the boundary is invariant under the quantum group.
-/
import Canon.Lemmas.ChainFactorization.CharacterVariety.Braiding
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.InvariantMatrix

/-!
# Invariance of the matrix of the boundary

* `ChainFactorization.isInvariantMatrix_momentMatrix`: the matrix of the boundary is invariant.
* `ChainFactorization.act_entriesOf_momentMatrix_sub_one`: the quantum group acts on the entries
  of `M - 1` by the coadjoint action.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra

noncomputable section

namespace ChainFactorization

section Generic

variable {k H V A : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [AddCommGroup V] [Module k V]
  [Ring A] [Algebra k A] {ρ : H →ₐ[k] Module.End k V} {act : Bialgebra.ModuleAlgebra k H A}

/-- A constant matrix that commutes with the representation is invariant. -/
theorem isInvariantMatrix_const {e : Module.End k V} (he : ∀ h, e * ρ h = ρ h * e) :
    IsInvariantMatrix ρ act (e ⊗ₜ[k] 1) := fun h => by
  have h1 : conjMap ρ h e = Coalgebra.counit (R := k) h • e := by
    rw [conjMap_apply ρ _ _ _ (ℛ k h).eq]
    simp only [mul_assoc, he]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum,
      HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit, Algebra.algebraMap_eq_smul_one]
    rw [map_smul, map_one, smul_mul_assoc, one_mul]
  rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, act.act_one, h1, TensorProduct.tmul_smul,
    TensorProduct.smul_tmul']

/-- An entry of an invariant matrix moves with the coadjoint action. -/
theorem IsInvariantMatrix.act_entriesOf_eq [Module.Finite k V] [Module.Free k V]
    {X : Module.End k V ⊗[k] A} (hX : IsInvariantMatrix ρ act X)
    (ξ : Module.Dual k (Module.End k V)) (h : H) :
    act.act h (entriesOf X ξ) = entriesOf X (ξ ∘ₗ conjMap ρ h) := by
  have e1 : ∀ t : Module.End k V ⊗[k] A,
      entriesOf ((act.act h).lTensor _ t) ξ = act.act h (entriesOf t ξ) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht => simp [hs, ht]
  have e2 : ∀ t : Module.End k V ⊗[k] A, entriesOf ((conjMap ρ h).rTensor A t) ξ =
      entriesOf t (ξ ∘ₗ conjMap ρ h) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul]
    | add s t hs ht => simp [hs, ht]
  rw [← e1, hX, e2]

end Generic

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (g : ℕ)
  (V : FreeLusztigRep G ℂ q)

/-- **The matrix of the boundary is invariant.** -/
theorem isInvariantMatrix_momentMatrix :
    IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D g) (momentMatrix D g V) := by
  obtain ⟨f, hf⟩ := exists_endo_twistSqInv D V
  have hθ : IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D g)
      (twistSqInv D V ⊗ₜ[ℂ] (1 : moduliAlgebra D g)) :=
    isInvariantMatrix_const fun h => hf ▸ f.hom.2.1 h
  refine List.prod_induction (IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D g))
    (fun _ _ hX hY => hX.mul _ _ hY) (isInvariantMatrix_one _ _) fun X hX => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
  exact (((hθ.mul _ _ (isInvariantMatrix_loopMatrix _ _)).mul _ _
    (isInvariantMatrix_loopMatrix _ _)).mul _ _ (isInvariantMatrix_loopMatrix _ _)).mul _ _
      (isInvariantMatrix_loopMatrix _ _)

/-- The quantum group acts on the entries of `M - 1` by the coadjoint action. -/
theorem act_entriesOf_momentMatrix_sub_one (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V))
    (h : RestrictedUq G.latticeDatum ℂ q) :
    (moduliAlgebra.action D g).act h (entriesOf (momentMatrix D g V - 1) ξ) =
      entriesOf (momentMatrix D g V - 1) (ξ ∘ₗ conjMap V.obj.ρ h) := by
  have : Module.Finite ℂ V.obj.V := V.property.1
  have : Module.Free ℂ V.obj.V := V.property.2
  have hsub : IsInvariantMatrix V.obj.ρ (moduliAlgebra.action D g) (momentMatrix D g V - 1) :=
    fun h => by
      rw [map_sub, map_sub, isInvariantMatrix_momentMatrix D g V h,
        isInvariantMatrix_one V.obj.ρ (moduliAlgebra.action D g) h]
  exact hsub.act_entriesOf_eq ξ h

end ChainFactorization

end
