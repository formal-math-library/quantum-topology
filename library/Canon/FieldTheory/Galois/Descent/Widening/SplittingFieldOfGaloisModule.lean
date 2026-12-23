import Canon.FieldTheory.Galois.Descent
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.SetTheory.Cardinal.Rat

namespace IntermediateField.splittingFieldOfGaloisModule.WideningProbe

/-- An automorphism lies in the kernel of the action map `G → Aut(M)` exactly when it acts
trivially on `M`. -/
theorem mem_ker_toAddAut_iff {G M : Type*} [Group G] [AddMonoid M] [DistribMulAction G M]
    (g : G) : g ∈ (DistribMulAction.toAddAut G M).ker ↔ ∀ m : M, g • m = m := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro h m
    exact congrArg (fun e : Multiplicative (AddAut M) => (Multiplicative.toAdd e) m) h
  · intro h
    apply Multiplicative.toAdd.injective
    exact AddEquiv.ext h

/-- Under the source's hypotheses (`K^s` a separable closure of `K`, `M` a discrete
`G_K`-module with continuous action) `K(M)` is the printed field: `x ∈ K(M)` exactly when every
`σ ∈ G_K` acting trivially on `M` fixes `x`; and `K(M)` is the smallest splitting field of `M`:
`K(M) ⊆ F` exactly when every `σ ∈ G_K` fixing `F` pointwise acts trivially on `M`. -/
theorem splittingFieldOfGaloisModule_iff_printed (K Ks M : Type*) [Field K] [Field Ks]
    [Algebra K Ks] [IsSepClosure K Ks] [AddCommGroup M] [DistribMulAction (Ks ≃ₐ[K] Ks) M]
    [TopologicalSpace M] [DiscreteTopology M] [ContinuousSMul (Ks ≃ₐ[K] Ks) M] :
    (∀ x : Ks, x ∈ splittingFieldOfGaloisModule K Ks M ↔
        ∀ σ : Ks ≃ₐ[K] Ks, (∀ m : M, σ • m = m) → σ x = x) ∧
    ∀ F : IntermediateField K Ks, splittingFieldOfGaloisModule K Ks M ≤ F ↔
      ∀ σ ∈ F.fixingSubgroup, ∀ m : M, σ • m = m := by
  have hclosed : IsClosed
      ((DistribMulAction.toAddAut (Ks ≃ₐ[K] Ks) M).ker : Set (Ks ≃ₐ[K] Ks)) := by
    have hset : ((DistribMulAction.toAddAut (Ks ≃ₐ[K] Ks) M).ker : Set (Ks ≃ₐ[K] Ks)) =
        ⋂ m : M, (MulAction.stabilizer (Ks ≃ₐ[K] Ks) m : Set (Ks ≃ₐ[K] Ks)) := by
      ext σ
      rw [Set.mem_iInter, SetLike.mem_coe, mem_ker_toAddAut_iff]
      exact forall_congr' fun m => (MulAction.mem_stabilizer_iff).symm
    rw [hset]
    refine isClosed_iInter fun m => Subgroup.isClosed_of_isOpen _ ?_
    exact (isOpen_discrete {m}).preimage (continuous_id.smul continuous_const)
  have hfix : (splittingFieldOfGaloisModule K Ks M).fixingSubgroup =
      (DistribMulAction.toAddAut (Ks ≃ₐ[K] Ks) M).ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨_, hclosed⟩
  refine ⟨fun x => ?_, fun F => ⟨fun h σ hσ => ?_, fun h => ?_⟩⟩
  · rw [mem_splittingFieldOfGaloisModule_iff]
    exact forall_congr' fun σ => imp_congr_left (mem_ker_toAddAut_iff σ)
  · rw [← mem_ker_toAddAut_iff, ← hfix, IntermediateField.mem_fixingSubgroup_iff]
    exact fun x hx => (IntermediateField.mem_fixingSubgroup_iff F σ).mp hσ x (h hx)
  · rw [← InfiniteGalois.fixedField_fixingSubgroup F]
    intro x hx
    exact (mem_fixedField_iff _ x).mpr fun σ hσ =>
      (mem_splittingFieldOfGaloisModule_iff K Ks M x).mp hx σ
        ((mem_ker_toAddAut_iff σ).mpr (h σ hσ))

/-- For any field extension `E/K`, the `Gal(E/K)`-module `E`, on which the action is faithful,
has splitting field `K(E) = E`. -/
theorem splittingFieldOfGaloisModule_self_eq_top (K E : Type*) [Field K] [Field E]
    [Algebra K E] : splittingFieldOfGaloisModule K E E = ⊤ := by
  have hker : (DistribMulAction.toAddAut (E ≃ₐ[K] E) E).ker = ⊥ := by
    refine eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr ?_
    exact AlgEquiv.ext ((mem_ker_toAddAut_iff g).mp hg)
  rw [splittingFieldOfGaloisModule, hker, IntermediateField.fixedField_bot]

/-- At the printed case: `ℂ` is a separable closure of `ℝ`, and the `Gal(ℂ/ℝ)`-module `ℂ` has
splitting field `ℝ(ℂ) = ℂ`. -/
theorem splittingFieldOfGaloisModule_complex_real :
    IsSepClosure ℝ ℂ ∧ splittingFieldOfGaloisModule ℝ ℂ ℂ = ⊤ := by
  have : IsAlgClosure ℝ ℂ := ⟨Complex.isAlgClosed, inferInstance⟩
  exact ⟨inferInstance, splittingFieldOfGaloisModule_self_eq_top ℝ ℂ⟩

/-- Off the printed case: `ℂ` is not algebraic over `ℚ`, so it is not a separable closure of `ℚ`;
`Gal(ℂ/ℚ)` acts faithfully on the `Gal(ℂ/ℚ)`-module `ℂ`, whose splitting field is all of `ℂ`. -/
theorem splittingFieldOfGaloisModule_complex_rat :
    ¬ IsSepClosure ℚ ℂ ∧ splittingFieldOfGaloisModule ℚ ℂ ℂ = ⊤ := by
  refine ⟨fun h => ?_, splittingFieldOfGaloisModule_self_eq_top ℚ ℂ⟩
  have halg : Algebra.IsAlgebraic ℚ ℂ := h.separable.isAlgebraic
  have hle := Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℂ
  rw [Cardinal.mk_complex, Cardinal.mkRat, max_self] at hle
  exact absurd hle (not_le.mpr Cardinal.aleph0_lt_continuum)

end IntermediateField.splittingFieldOfGaloisModule.WideningProbe
