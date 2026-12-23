/-
The weight decomposition of a comodule along a map to a monoid algebra.
-/
import Canon.ClassicalLanglands.Representation.Weight
import Canon.Lemmas.Comodule.FunctionalAction
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Weight decomposition

A comodule over `A` is the direct sum of its weight spaces for a bialgebra map `φ : A → k[X]`:
every diagonalisable group acts semisimply. The projection to the weight `χ` is the action of the
functional `a ↦ (coefficient of χ in φ a)`.

## Main results

* `FDComod.exists_finsupp_weight`: every vector is a sum of weight vectors.
* `FDComod.iSupIndep_weightSpace`: weight spaces of distinct characters are independent.
* `FDComod.iSup_weightSpace`: weight spaces span.
* `FDComod.finite_setOf_weightSpace_ne_bot`: there are finitely many weights.
-/

open scoped TensorProduct

open Coalgebra

attribute [local instance] Classical.propDecidable

universe u v w

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {A : Type v} [CommRing A] [Bialgebra k A] {X : Type w}
  [AddCommMonoid X]

variable (φ : A →ₐc[k] AddMonoidAlgebra k X) (M : FDComod k A)

/-- The coefficient of the character `χ` after restriction along `φ`. -/
def weightFunctional (χ : X) : A →ₗ[k] k :=
  (Finsupp.lapply χ ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap) ∘ₗ
    φ.toCoalgHom.toLinearMap

/-- Elements of `V ⊗ k[X]` as finitely supported families in `V`. -/
def monoidAlgebraCoeffs (V : Type*) [AddCommGroup V] [Module k V] :
    V ⊗[k] AddMonoidAlgebra k X ≃ₗ[k] X →₀ V :=
  TensorProduct.congr (LinearEquiv.refl k V) (AddMonoidAlgebra.coeffLinearEquiv k) ≪≫ₗ
    TensorProduct.finsuppScalarRight k k V X

omit [AddCommMonoid X] in
/-- The value of `monoidAlgebraCoeffs` on a pure tensor with a character. -/
theorem monoidAlgebraCoeffs_tmul_single {V : Type*} [AddCommGroup V] [Module k V] (v : V)
    (χ : X) :
    monoidAlgebraCoeffs V (v ⊗ₜ[k] AddMonoidAlgebra.single χ (1 : k)) = Finsupp.single χ v := by
  simp [monoidAlgebraCoeffs, TensorProduct.finsuppScalarRight_apply_tmul]

/-- The coefficient at `χ` of the restricted coaction is the action of the functional of `χ`. -/
theorem monoidAlgebraCoeffs_coact (v : M) (χ : X) :
    monoidAlgebraCoeffs M (φ.toCoalgHom.toLinearMap.lTensor M (M.coact v)) χ =
      act (weightFunctional φ χ) M v := by
  rw [act_apply]
  generalize M.coact v = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m a => simp [monoidAlgebraCoeffs, weightFunctional]
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

/-- A vector has weight `χ` exactly when its coefficients are concentrated at `χ`. -/
theorem mem_weightSpace_iff_coeffs {χ : X} {v : M} :
    v ∈ weightSpace φ M χ ↔
      monoidAlgebraCoeffs M (φ.toCoalgHom.toLinearMap.lTensor M (M.coact v)) =
        Finsupp.single χ v := by
  rw [mem_weightSpace, ← monoidAlgebraCoeffs_tmul_single (k := k) v χ]
  exact (LinearEquiv.injective _).eq_iff.symm

/-- Convolution of the functionals of two characters. -/
theorem mul'_map_weightFunctional [DecidableEq X] (χ ψ : X) :
    LinearMap.mul' k k ∘ₗ TensorProduct.map (weightFunctional φ χ) (weightFunctional φ ψ) ∘ₗ
        comul = if χ = ψ then weightFunctional φ χ else 0 := by
  let c : X → AddMonoidAlgebra k X →ₗ[k] k := fun ω =>
    Finsupp.lapply ω ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  have h : LinearMap.mul' k k ∘ₗ TensorProduct.map (c χ) (c ψ) ∘ₗ comul =
      if χ = ψ then c χ else 0 := by
    refine AddMonoidAlgebra.lhom_ext' fun ω => LinearMap.ext_ring ?_
    by_cases hχ : χ = ω
    · subst hχ
      by_cases hψ : χ = ψ
      · subst hψ; simp [c]
      · simp [c, hψ]
    · by_cases hψ : χ = ψ
      · subst hψ; simp [c, hχ]
      · simp [c, hψ, hχ]
  have hΔ : TensorProduct.map φ.toCoalgHom.toLinearMap
      φ.toCoalgHom.toLinearMap ∘ₗ comul =
      comul ∘ₗ φ.toCoalgHom.toLinearMap := LinearMap.ext fun a =>
    CoalgHomClass.map_comp_comul_apply φ a
  calc LinearMap.mul' k k ∘ₗ TensorProduct.map (weightFunctional φ χ) (weightFunctional φ ψ) ∘ₗ
        comul
      = LinearMap.mul' k k ∘ₗ TensorProduct.map (c χ) (c ψ) ∘ₗ
          (TensorProduct.map φ.toCoalgHom.toLinearMap
            φ.toCoalgHom.toLinearMap ∘ₗ comul) := by
        simp only [weightFunctional, c, TensorProduct.map_comp, LinearMap.comp_assoc]
    _ = (LinearMap.mul' k k ∘ₗ TensorProduct.map (c χ) (c ψ) ∘ₗ comul) ∘ₗ
          φ.toCoalgHom.toLinearMap := by rw [hΔ]; rfl
    _ = if χ = ψ then weightFunctional φ χ else 0 := by
        rw [h]; split_ifs <;> simp [weightFunctional, c]

/-- The projection to the weight `χ` has image in the weight space. -/
theorem act_weightFunctional_mem (χ : X) (v : M) :
    act (weightFunctional φ χ) M v ∈ weightSpace φ M χ := by
  classical
  rw [mem_weightSpace_iff_coeffs]
  ext ψ
  rw [monoidAlgebraCoeffs_coact, ← LinearMap.comp_apply, act_comp_act,
    mul'_map_weightFunctional, Finsupp.single_apply]
  by_cases h : ψ = χ
  · subst h; simp
  · simp [h, Ne.symm h, act_zero]

/-- On a weight space the projection of a character is the identity or zero. -/
theorem act_weightFunctional_eq [DecidableEq X] {χ : X} {v : M} (hv : v ∈ weightSpace φ M χ)
    (ψ : X) : act (weightFunctional φ ψ) M v = if χ = ψ then v else 0 := by
  rw [← monoidAlgebraCoeffs_coact, (mem_weightSpace_iff_coeffs φ M).1 hv, Finsupp.single_apply]

/-- Every vector is the sum of its projections to weight spaces. -/
theorem exists_finsupp_weight (v : M) :
    ∃ f : X →₀ M, (∀ χ, f χ ∈ weightSpace φ M χ) ∧ (f.sum fun _ m => m) = v := by
  refine ⟨monoidAlgebraCoeffs M (φ.toCoalgHom.toLinearMap.lTensor M (M.coact v)),
    fun χ => by rw [monoidAlgebraCoeffs_coact]; exact act_weightFunctional_mem φ M χ v, ?_⟩
  have key : ∀ t : M ⊗[k] A,
      ((monoidAlgebraCoeffs M (φ.toCoalgHom.toLinearMap.lTensor M t)).sum
        fun _ m => m) = TensorProduct.rid k M ((counit (R := k) (A := A)).lTensor M t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hx, hy]
    | tmul m a =>
      have hε : counit (R := k) (φ a) = counit (R := k) a :=
        CoalgHomClass.counit_comp_apply φ a
      simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ← hε]
      show _ = counit (R := k) (φ.toCoalgHom.toLinearMap a) • m
      generalize φ.toCoalgHom.toLinearMap a = x
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add y z hy hz =>
        simp only [TensorProduct.tmul_add, map_add, add_smul]
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hy, hz]
      | single χ c =>
        simp [monoidAlgebraCoeffs, TensorProduct.finsuppScalarRight_apply_tmul]
  rw [key, counit_apply, TensorProduct.rid_tmul, one_smul]

/-- A representation is spanned by its weight spaces. -/
theorem iSup_weightSpace : ⨆ χ, weightSpace φ M χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨f, hf, rfl⟩ := exists_finsupp_weight φ M v
  exact Submodule.sum_mem _ fun χ _ => Submodule.mem_iSup_of_mem χ (hf χ)

/-- Weight spaces of distinct characters are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace φ M) := by
  classical
  intro χ
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hkill : (⨆ (ψ : X) (_ : ψ ≠ χ), weightSpace φ M ψ) ≤
      LinearMap.ker (act (weightFunctional φ χ) M) :=
    iSup₂_le fun ψ hψ w hw => by
      rw [LinearMap.mem_ker, act_weightFunctional_eq φ M hw, if_neg hψ]
  have := hkill hv'
  rwa [LinearMap.mem_ker, act_weightFunctional_eq φ M hv, if_pos rfl] at this

/-- A representation has finitely many weights. -/
theorem finite_setOf_weightSpace_ne_bot : {χ | weightSpace φ M χ ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace φ M)

end FDComod
