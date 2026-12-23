import Canon.Lemmas.Subfactor.BridgeTransfer
import Canon.Lemmas.Subfactor.TraceExpectation
import Canon.Other.Proofs.Lemmas.Subfactor.Index

/-!
# Bridge: finite index in the two parts of the library

For a trace-preserving copy of an inclusion of factors `N ⊆ M` with finite Jones index, the
subfactor of the other part of the library has finite index: a quasi-basis of the trace-preserving
expectation is a frame.
-/

namespace Subfactor

universe u v

open Canon.FiniteVonNeumannAlgebra (tr)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A trace-preserving copy of an inclusion of factors of finite Jones index has finite index in
the sense of the other part of the library. -/
theorem hasFiniteIndex_other_of_starAlgEquiv {N M : VonNeumannAlgebra H}
    {τ : (H →L[ℂ] H) → ℂ} (hM : M.IsFactorB) (hNM : N ≤ M) (hτ : M.IsTrace τ)
    (hfin : VonNeumannAlgebra.jonesIndex N M ≠ ⊤) {M' : Type v} [CStarAlgebra M']
    [Canon.FiniteVonNeumannAlgebra M'] [Canon.IIOneFactor M']
    (θ : M' ≃⋆ₐ[ℂ] M.toStarSubalgebra) (hθ : ∀ x, tr x = τ (θ x)) (P : Canon.Subfactor M')
    (hP : ∀ x, (θ x : H →L[ℂ] H) ∈ N ↔ x ∈ P) : P.HasFiniteIndex := by
  obtain ⟨n, b, hbM, hb⟩ :=
    VonNeumannAlgebra.exists_isQuasiBasis_of_jonesIndex_ne_top hM hNM hτ hfin
  let c : Fin n → M' := fun i => θ.symm ⟨b i, hbM i⟩
  have hc : ∀ i, (θ (c i) : H →L[ℂ] H) = b i := fun i =>
    congrArg Subtype.val (θ.apply_symm_apply ⟨b i, hbM i⟩)
  have hE : ∀ y, (θ (P.condExp y : M') : H →L[ℂ] H) =
      VonNeumannAlgebra.traceExpectation N τ (θ y) := fun y => by
    have hm := hτ.traceExpectation_mem hNM (θ y).2
    let a : M.toStarSubalgebra := ⟨_, hNM hm⟩
    have ha : θ.symm a ∈ P := (hP _).1 (by rw [θ.apply_symm_apply]; exact hm)
    have heq : P.condExp y = ⟨θ.symm a, ha⟩ := by
      refine P.condExp_eq_of_trace_mul fun z => ?_
      rw [Canon.FiniteVonNeumannAlgebra.tr_mul_comm (z : M'),
        Canon.FiniteVonNeumannAlgebra.tr_mul_comm (z : M'), hθ, hθ, map_mul, map_mul,
        θ.apply_symm_apply]
      exact hτ.traceExpectation_mul hNM (θ y).2 ((hP _).2 z.2)
    rw [heq]
    exact congrArg Subtype.val (θ.apply_symm_apply a)
  have key : ∀ y, ∑ i, c i * (P.condExp (star (c i) * y) : M') = y := fun y => by
    refine θ.injective (Subtype.ext ?_)
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hb _ (θ y).2)
    show (θ (c i * (P.condExp (star (c i) * y) : M')) : H →L[ℂ] H) = _
    rw [map_mul, MulMemClass.coe_mul, hE, hc, map_mul, map_star, MulMemClass.coe_mul,
      StarMemClass.coe_star, hc]
    rfl
  rw [Canon.Subfactor.HasFiniteIndex, P.index_eq_tsum_of_frame (fun i => star (c i)) fun y => ?_]
  · rw [tsum_fintype]
    exact (ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top).ne
  · have h2 : ∑ i, (P.condExp (y * c i) : M') * star (c i) = y := by
      have := congrArg star (key (star y))
      simpa [← StarMemClass.coe_star, ← Canon.Subfactor.condExp_star] using this
    simp only [star_star]
    have h3 := congrArg (Canon.FiniteVonNeumannAlgebra.toL2 (M := M')) h2
    rw [map_sum] at h3
    exact h3 ▸ hasSum_fintype _

end Subfactor
