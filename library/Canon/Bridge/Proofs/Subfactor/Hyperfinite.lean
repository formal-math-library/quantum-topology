import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Lemmas.VonNeumann.UltrastrongDensity
import Canon.Lemmas.VonNeumann.WeakClosure
import Canon.VonNeumann.Hyperfinite
import Canon.Other.Proofs.Lemmas.Subfactor.DoubleCommutant
import Canon.Other.Proofs.Lemmas.Subfactor.StandardForm
import Canon.Other.Proofs.Subfactor.Hyperfinite

/-!
# Bridge: hyperfinite algebras in the two parts of the library

A finite von Neumann algebra of the other part of the library that is isomorphic, traces included, to a
hyperfinite von Neumann algebra with a trace is hyperfinite in that library: the finite
dimensional algebras are dense in the norm of the trace, because the trace is a sum of vector
functionals and a `*`-algebra is ultrastrongly dense in its bicommutant.
-/

namespace VonNeumannAlgebra

universe u v

open Canon.FiniteVonNeumannAlgebra (leftMul twoNorm tr)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A trace-preserving copy of a hyperfinite von Neumann algebra is hyperfinite in the sense of
the other part of the library. -/
theorem isHyperfinite_other_of_starAlgEquiv {R : VonNeumannAlgebra H}
    {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ) (hR : R.IsHyperfiniteB) {M : Type v} [CStarAlgebra M]
    [Canon.FiniteVonNeumannAlgebra M] [Canon.IIOneFactor M] (θ : M ≃⋆ₐ[ℂ] R.toStarSubalgebra)
    (hθ : ∀ x, tr x = τ (θ x)) : Canon.IsHyperfinite M := by
  obtain ⟨A, hA, hAfin, hclos⟩ := hR
  have hbi : (R : Set (H →L[ℂ] H)) = Set.centralizer (Set.centralizer (⋃ n, (A n : Set _))) := by
    refine Set.image_injective.2 ?_ (hclos.trans (WeakClosure.closure_image_iUnion A hA))
    exact ContinuousLinearMapWOT.ofCLM_injective
  have hle : ∀ n, A n ≤ R.toStarSubalgebra := fun n x hx => by
    show x ∈ (R : Set (H →L[ℂ] H))
    rw [hbi]
    exact Set.subset_centralizer_centralizer (Set.mem_iUnion.2 ⟨n, hx⟩)
  let f : ∀ n, A n →⋆ₐ[ℂ] M := fun n =>
    θ.symm.toStarAlgHom.comp (StarSubalgebra.inclusion (hle n))
  have hdense : ∀ x : M, ∀ ε > (0 : ℝ), ∃ a ∈ ⋃ n, Set.range (f n), twoNorm (x - a) < ε := by
    intro x ε hε
    obtain ⟨Ξ, hΞ, -⟩ := hτ.exists_vecSum
    have hx : (θ x : H →L[ℂ] H) ∈ Set.centralizer (Set.centralizer
        (WeakClosure.chainUnion A hA : Set (H →L[ℂ] H))) := by
      rw [WeakClosure.coe_chainUnion, ← hbi]
      exact (θ x).2
    obtain ⟨a, ha, hlt⟩ := Bicommutant.exists_norm_ampApply_sub_lt _ hx Ξ hε
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 ha
    refine ⟨f n ⟨a, hn⟩, Set.mem_iUnion.2 ⟨n, ⟨a, hn⟩, rfl⟩, ?_⟩
    have hd : (θ (x - f n ⟨a, hn⟩) : H →L[ℂ] H) = θ x - a := by
      rw [map_sub]
      show (θ x : H →L[ℂ] H) - (θ (θ.symm ⟨a, hle n hn⟩) : H →L[ℂ] H) = _
      rw [θ.apply_symm_apply]
    set d := x - f n ⟨a, hn⟩
    have h : twoNorm d = ‖ampApply Ξ (θ d : H →L[ℂ] H)‖ := by
      rw [twoNorm, hθ, map_mul, map_star]
      show Real.sqrt (τ (star (θ d : H →L[ℂ] H) * (θ d : H →L[ℂ] H))).re = _
      rw [hΞ _ (mul_mem (star_mem (θ d).2) (θ d).2), vecSum_star_mul_self, Complex.ofReal_re,
        Real.sqrt_sq (norm_nonneg _)]
    rw [h, hd]
    exact hlt
  refine ⟨fun n => ((leftMul (M := M)).comp (f n)).range, monotone_nat_of_le_succ fun n => ?_,
    fun n => ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨⟨a, hA (Nat.le_succ n) a.2⟩, rfl⟩
  · have := hAfin n
    exact Module.Finite.of_surjective
      (((leftMul (M := M)).comp (f n)).toAlgHom.rangeRestrict.toLinearMap)
      (((leftMul (M := M)).comp (f n)).toAlgHom.rangeRestrict_surjective)
  · refine Set.Subset.antisymm (fun T hT => ?_) ?_
    · refine Canon.FiniteVonNeumannAlgebra.exists_leftMul_eq fun a => hT
        (Canon.FiniteVonNeumannAlgebra.rightMul a) ?_ |>.symm
      rintro _ ⟨-, ⟨n, rfl⟩, b, rfl⟩
      exact Canon.FiniteVonNeumannAlgebra.leftMul_comp_rightMul _ a
    · rintro _ ⟨x, rfl⟩
      refine Set.centralizer_subset (Set.centralizer_subset ?_)
        (Canon.FiniteVonNeumannAlgebra.leftMul_mem_centralizer_centralizer hdense x)
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨n, b, rfl⟩ := Set.mem_iUnion.1 ha
      exact Set.mem_iUnion.2 ⟨n, b, rfl⟩

end VonNeumannAlgebra
