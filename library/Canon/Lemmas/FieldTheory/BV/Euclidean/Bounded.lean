/-
Forms bounded by finitely many derivatives are functionals with compact support.
-/
import Canon.Lemmas.Analysis.JetBoundedForm
import Canon.Lemmas.FieldTheory.BV.Euclidean.Smooth
import Canon.Lemmas.FieldTheory.BV.Localisation

/-!
# Recognition of functionals of finite order

On a power of Euclidean space a linear form on smooth arrays which sees only the projection and
is bounded by derivatives on a compact set is a functional with support in this set.

## Main results

* `BVTheory.isDistribution_of_bounded`: the recognition.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))} {H : Functional E k}
  {L : Set (Fin k → EuclideanSpace ℝ (Fin n))} {N : ℕ} {K : ℝ}

/-- A linear form bounded by the derivatives up to order `N` on a compact set is a functional
with support in that set. -/
theorem isDistribution_of_bounded (hL : IsCompact L) (hK : 0 ≤ K)
    (hadd : ∀ s t, IsSmoothKernel s → IsSmoothKernel t → H (s + t) = H s + H t)
    (hsmul : ∀ (c : ℝ) s, IsSmoothKernel s → H (c • s) = c * H s)
    (hoff : ∀ s, ¬IsSmoothKernel s → H s = 0)
    (hbd : ∀ s : Kernel E k, IsSmoothKernel s → ∀ c : ℝ, 0 ≤ c →
      (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i s x‖ ≤ c) → |H s| ≤ K * c)
    (hproj : ∀ s, IsSmoothKernel s → H (E.projectKernel s) = H s) :
    IsDistribution H ∧ distSupport H ⊆ L := by
  refine isDistribution_of_localised hL hadd hsmul hoff (fun φ hφ h1 s hs => ?_) hproj
    fun m σ hσ => ?_
  · have hd : IsSmoothKernel (φ • s + (-1 : ℝ) • s : Kernel E k) :=
      (hs.mul_fun hφ).add (hs.const_smul _)
    have h0 := hbd _ hd 0 le_rfl fun i _ x hx => by
      have he : (φ • s + (-1 : ℝ) • s : Kernel E k) =ᶠ[𝓝 x] fun _ => 0 :=
        (h1 x hx).mono fun y hy => by
          show φ y • s y + (-1 : ℝ) • s y = 0
          rw [hy]; simp
      rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    rw [mul_zero, abs_nonpos_iff, hadd _ _ (hs.mul_fun hφ) (hs.const_smul _), hsmul _ _ hs] at h0
    linarith
  · exact JetBoundedForm.contDiff_apply_family
      (H := fun g : (Fin k → EuclideanSpace ℝ (Fin n)) → (Fin k → Fin E.size) → ℝ => H g) hL hK
      (fun g g' hg hg' => hadd g g' (isSmoothKernel_iff_contDiff.2 hg)
        (isSmoothKernel_iff_contDiff.2 hg'))
      (fun c g hg => hsmul c g (isSmoothKernel_iff_contDiff.2 hg))
      (fun g hg => hbd g (isSmoothKernel_iff_contDiff.2 hg))
      (contMDiff_family_iff_contDiff.1 hσ)

end BVTheory
