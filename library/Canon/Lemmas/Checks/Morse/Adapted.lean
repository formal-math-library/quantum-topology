/-
Morse functions adapted to a cobordism, in the form of Moore and Segal.
-/
import Canon.Bordism.Morse
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.Checks.Morse.Hessian

/-!
# Morse functions on a cobordism

Moore and Segal, pp. 67 and 68, take on a cobordism from `S₀` to `S₁` a smooth function with values
in `[0, 1]` and level sets `S₀` at `0` and `S₁` at `1`, whose gradient vanishes at finitely many
points only, with non-degenerate Hessians and with distinct critical values different from `0` and
`1`.  These are the adapted Morse functions of the library, in every dimension.

## Main results

* `Checks.Morse.exists_adaptedMorseFunction_iff`.
-/

open Set BordismB
open scoped Manifold ContDiff

namespace Checks.Morse

variable {m : ℕ} {M N : ClosedOrientedManifold m} {W : BordismB M N} {f : W.carrier → ℝ}

/-- **Morse functions on a cobordism**, as the source defines them: the level sets at `0` and `1`
are the two ends, the differential vanishes at finitely many points, the Hessian is non-degenerate
there, and the critical values are distinct and different from `0` and `1`. -/
theorem exists_adaptedMorseFunction_iff (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) :
    (∃ F : AdaptedMorseFunction W, F.toFun = f) ↔
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ f ⁻¹' {0} = W.inCollar '' {p | p.1.1 0 = 0} ∧
      f ⁻¹' {1} = W.outCollar '' {p | p.1.1 0 = 0} ∧
      {x | mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = 0}.Finite ∧
      (∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = 0 →
        ∃ Q, IsHessian (𝓡∂ (m + 1)) f x Q ∧ Q.Nondegenerate) ∧
      InjOn f {x | mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = 0} ∧
      ∀ x, mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = 0 → f x ≠ 0 ∧ f x ≠ 1 := by
  have hcrit (x) : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ↔
      mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x = 0 := and_iff_right (hf.mdifferentiable (by simp) x)
  have hf2 (x) : ContMDiffAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) 2 f x := (hf x).of_le ENat.LEInfty.out
  simp only [← hcrit]
  constructor
  · rintro ⟨F, rfl⟩
    have h1 (x) (hx : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) :
        x ∉ (𝓡∂ (m + 1)).boundary W.carrier :=
      fun h => (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint x).1 h
        (F.isInteriorPoint x hx)
    refine ⟨F.mem_Icc, F.preimage_zero, F.preimage_one,
      BordismPresentation.finite_setOf_isCriticalPoint hf F.nondegenerate, fun x hx => ?_, F.injOn,
      fun x hx => ⟨fun h => h1 x hx ?_, fun h => h1 x hx ?_⟩⟩
    · obtain ⟨Q, hQ, -⟩ := existsUnique_isHessian (F.isInteriorPoint x hx) (hf2 x) hx
      exact ⟨Q, hQ, (isNondegenerateCriticalPointB_iff_nondegenerate (F.isInteriorPoint x hx)
        (hf2 x) hx hQ).1 (F.nondegenerate x hx)⟩
    · rw [W.boundary_eq]
      exact Or.inl (F.preimage_zero.le h)
    · rw [W.boundary_eq]
      exact Or.inr (F.preimage_one.le h)
  · rintro ⟨h1, h2, h3, -, h4, h5, h6⟩
    have h7 (x) (hx : Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x) :
        (𝓡∂ (m + 1)).IsInteriorPoint x := by
      refine ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint x).resolve_right fun h => ?_
      replace h : x ∈ (𝓡∂ (m + 1)).boundary W.carrier := h
      rw [W.boundary_eq, ← h2, ← h3] at h
      exact h.elim (h6 x hx).1 (h6 x hx).2
    refine ⟨⟨f, hf, h2, h3, h1, fun x hx => ?_, h7, h5⟩, rfl⟩
    obtain ⟨Q, hQ, hQ'⟩ := h4 x hx
    exact (isNondegenerateCriticalPointB_iff_nondegenerate (h7 x hx) (hf2 x) hx hQ).2 hQ'

end Checks.Morse
