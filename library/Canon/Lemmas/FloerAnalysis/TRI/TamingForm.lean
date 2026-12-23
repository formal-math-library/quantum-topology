/-
The form on the tangent space of the symmetric product by which taming is read off the diagonal.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath

/-!
# The taming form at a tuple of distinct points

At a tuple `p` of distinct points the quotient map of the symmetric product has a bijective
complex linear derivative, which carries the sum of the Hermitian metrics at the entries to a
symmetric positive form `B` on the tangent space, invariant under `i`.  An endomorphism is tamed
by the product form at `p` exactly when `B (i v, A v)` is positive.  As `B` depends on the metric
alone, several structures are compared by one form.

## Main results

* `FloerAnalysis.exists_tamingForm`: the form and the equivalence.
-/

open scoped Manifold ContDiff Topology
open HeegaardFloer

namespace FloerAnalysis

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- At a tuple of distinct points one form, independent of any structure, expresses taming. -/
theorem exists_tamingForm
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {p : Fin d → S} (hp : Function.Injective p) :
    ∃ B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ a b, B a b = B b a) ∧
      (∀ a b, B (Complex.I • a) (Complex.I • b) = B a b) ∧ (∀ a, a ≠ 0 → 0 < B a a) ∧
      ∀ A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ), (∀ a, a ≠ 0 → 0 < B (Complex.I • a) (A a)) ↔
        ∀ v w : Fin d → ℂ, v ≠ 0 →
          mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p w =
            A (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
              (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v) →
          0 < ∑ k, g.inner (p k) (Complex.I * v k) (w k) := by
  let D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p
  have hr : ∀ u : Fin d → ℂ,
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p u = D u :=
    ComplexStructurePath.mfderiv_mk_real p
  let e : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ) :=
    LinearEquiv.ofBijective (D : _ →ₗ[ℂ] _) (SymmetricProductSpace.bijective_mfderiv_mk hp)
  let R : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := e.symm.toLinearMap.toContinuousLinearMap
  have hDR : ∀ a, D (R a) = a := e.apply_symm_apply
  have hRD : ∀ a, R (D a) = a := e.symm_apply_apply
  let P : Fin d → ((Fin d → ℂ) →L[ℝ] ℂ) := fun k =>
    ((ContinuousLinearMap.proj k).comp R).restrictScalars ℝ
  let G : Fin d → (ℂ →L[ℝ] ℂ →L[ℝ] ℝ) := fun k => g.inner (p k)
  refine ⟨∑ k, (G k).bilinearComp (P k) (P k), ?_⟩
  have hB : ∀ a b, (∑ k, (G k).bilinearComp (P k) (P k)) a b =
      ∑ k, g.inner (p k) (R a k) (R b k) := fun a b => by
    simp [P, G]
    rfl
  have hRI : ∀ (a : Fin d → ℂ) k, R (Complex.I • a) k = Complex.I * R a k := fun a k => by
    rw [map_smul]; rfl
  refine ⟨fun a b => ?_, fun a b => ?_, fun a ha => ?_, fun A => ?_⟩
  · rw [hB, hB]
    exact Finset.sum_congr rfl fun k _ => g.symm (p k) _ _
  · rw [hB, hB]
    exact Finset.sum_congr rfl fun k _ => by rw [hRI, hRI, hg]
  · rw [hB]
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 fun h : R a = 0 => ha (by rw [← hDR a, h, map_zero])
    refine Finset.sum_pos' (fun k _ => ?_) ⟨k₀, Finset.mem_univ _, g.pos (p k₀) _ hk₀⟩
    rcases eq_or_ne (R a k) 0 with h | h
    · rw [h]; exact le_of_eq (map_zero (g.inner (p k) (0 : ℂ))).symm
    · exact (g.pos (p k) _ h).le
  constructor
  · intro hA v w hv hw
    rw [hr, hr] at hw
    have h := hA (D v) fun h => hv (by rw [← hRD v, h, map_zero])
    rw [hB, ← hw] at h
    exact lt_of_lt_of_eq h (Finset.sum_congr rfl fun k _ => by rw [hRI, hRD, hRD])
  · intro hA a ha
    rw [hB]
    refine lt_of_lt_of_eq (hA (R a) (R (A a)) (fun h => ha (by rw [← hDR a, h, map_zero])) ?_)
      (Finset.sum_congr rfl fun k _ => by rw [hRI])
    rw [hr, hr]
    exact (hDR (A a)).trans (congrArg A (hDR a).symm)

end FloerAnalysis
