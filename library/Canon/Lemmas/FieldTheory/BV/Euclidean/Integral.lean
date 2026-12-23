/-
Integrals of weakly continuous families of functionals with compact support.
-/
import Canon.Lemmas.Analysis.UniformJetBound
import Canon.Lemmas.FieldTheory.BV.Euclidean.Bounded
import Canon.Lemmas.FieldTheory.BV.Euclidean.Estimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals of families of functionals

On a power of Euclidean space a family of functionals with supports in one compact set, bounded
on each test kernel, has a common order, and if it is weakly continuous in a real parameter its
integral is a functional with support in the same set.

## Main results

* `BVTheory.exists_common_bound`: the common order.
* `BVTheory.exists_isDistribution_integral`: the integral.
-/

open scoped Manifold ContDiff Topology
open Set MeasureTheory

noncomputable section

namespace BVTheory

variable {n k : ℕ} {E : FieldBundle n (EuclideanSpace ℝ (Fin n))}
  {C : Set (Fin k → EuclideanSpace ℝ (Fin n))}

/-- Functionals with supports in one compact set which are bounded on each test kernel have a
common order. -/
theorem exists_common_bound {ι : Type*} {G : ι → Functional E k}
    (hG : ∀ τ, IsDistribution (G τ)) (hC : IsCompact C) (hGC : ∀ τ, distSupport (G τ) ⊆ C)
    (hpt : ∀ s, IsTestKernel s → ∃ B : ℝ, ∀ τ, |G τ s| ≤ B)
    {W : Set (Fin k → EuclideanSpace ℝ (Fin n))} (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ L, IsCompact L ∧ L ⊆ W ∧ ∃ (N : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ τ, ∀ s : Kernel E k,
      IsSmoothKernel s → ∀ c : ℝ, 0 ≤ c → (∀ i ≤ N, ∀ x ∈ L, ‖iteratedFDeriv ℝ i s x‖ ≤ c) →
        |G τ s| ≤ K * c := by
  obtain ⟨χ, hχ, hχc, hχW, h1⟩ := exists_pow_cutoff (n := n) hC hW hCW
  have hGc : ∀ τ, IsCompact (distSupport (G τ)) :=
    fun τ => hC.of_isClosed_subset (isClosed_distSupport _) (hGC τ)
  have hloc : ∀ τ s, IsSmoothKernel s → G τ (χ • s) = G τ s := fun τ s hs =>
    (hG τ).apply_mul_fun (hGc τ) hχ (fun x hx => h1 x (hGC τ hx)) hs
  have hS : ∀ {g : (Fin k → EuclideanSpace ℝ (Fin n)) → (Fin k → Fin E.size) → ℝ},
      ContDiff ℝ ∞ g → IsSmoothKernel (E := E) g := fun hg => isSmoothKernel_iff_contDiff.2 hg
  obtain ⟨N, K, hK, hb⟩ := JetBoundedForm.exists_uniform_bound
    (H := fun τ (g : (Fin k → EuclideanSpace ℝ (Fin n)) → (Fin k → Fin E.size) → ℝ) => G τ g)
    (contMDiff_pow_iff_contDiff.1 hχ) hχc
    (fun τ g g' hg hg' => (hG τ).map_add g g' ((isAdmissible_iff (hGc τ)).2 (hS hg))
      ((isAdmissible_iff (hGc τ)).2 (hS hg')))
    (fun τ a g hg => (hG τ).map_smul a g ((isAdmissible_iff (hGc τ)).2 (hS hg)))
    (fun τ g hg => hloc τ g (hS hg))
    (fun τ => by
      obtain ⟨L, -, -, N, K, hK, hb⟩ := (hG τ).exists_bound (hGc τ) isOpen_univ (subset_univ _)
      exact ⟨N, K, hK, fun g hg c hc hgb => hb g (hS hg) c hc fun i hi x _ => hgb i hi x⟩)
    fun g hg => by
      obtain ⟨B, hB⟩ := hpt _ ((hS hg).isTestKernel_mul_fun hχ hχc)
      exact ⟨B, fun τ => hloc τ g (hS hg) ▸ hB τ⟩
  exact ⟨tsupport χ, hχc, hχW, N, K, hK, fun τ s hs => hb τ s (isSmoothKernel_iff_contDiff.1 hs)⟩

/-- **The integral of a weakly continuous family** of functionals with supports in one compact set
is a functional with support in that set. -/
theorem exists_isDistribution_integral {G : ℝ → Functional E k} {a b : ℝ}
    (hG : ∀ r ∈ uIcc a b, IsDistribution (G r)) (hC : IsCompact C)
    (hGC : ∀ r ∈ uIcc a b, distSupport (G r) ⊆ C)
    (hcont : ∀ s, IsTestKernel s → ContinuousOn (fun r => G r s) (uIcc a b)) :
    ∃ H : Functional E k, IsDistribution H ∧ distSupport H ⊆ C ∧
      ∀ s, IsSmoothKernel s → H s = ∫ r in a..b, G r s := by
  classical
  let H : Functional E k := fun s => if IsSmoothKernel s then ∫ r in a..b, G r s else 0
  have hGc : ∀ r ∈ uIcc a b, IsCompact (distSupport (G r)) :=
    fun r hr => hC.of_isClosed_subset (isClosed_distSupport _) (hGC r hr)
  obtain ⟨L, hL, -, N, K, hK, hb⟩ := exists_common_bound (G := fun r : uIcc a b => G r)
    (fun r => hG r r.2) hC (fun r => hGC r r.2)
    (fun s hs => by
      obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hcont s hs)
      exact ⟨B, fun r => Real.norm_eq_abs (G r s) ▸ hB r r.2⟩) isOpen_univ (subset_univ _)
  obtain ⟨χ, hχ, hχc, -, h1⟩ := exists_pow_cutoff (n := n) hC isOpen_univ (subset_univ _)
  have hint : ∀ s, IsSmoothKernel s → IntervalIntegrable (fun r => G r s) volume a b :=
    fun s hs => ((hcont _ (hs.isTestKernel_mul_fun hχ hχc)).congr fun r hr =>
      ((hG r hr).apply_mul_fun (hGc r hr) hχ (fun x hx => h1 x (hGC r hr hx)) hs).symm
      ).intervalIntegrable
  have hadm : ∀ r ∈ uIcc a b, ∀ s, IsSmoothKernel s → IsAdmissible (G r) s :=
    fun r hr s hs => (isAdmissible_iff (hGc r hr)).2 hs
  obtain ⟨hHd, -⟩ := isDistribution_of_bounded (H := H) hL (mul_nonneg hK (abs_nonneg (b - a)))
    (fun s t hs ht => by
      simp only [H, if_pos (hs.add ht), if_pos hs, if_pos ht,
        ← intervalIntegral.integral_add (hint s hs) (hint t ht)]
      exact intervalIntegral.integral_congr fun r hr =>
        (hG r hr).map_add s t (hadm r hr s hs) (hadm r hr t ht))
    (fun c s hs => by
      simp only [H, if_pos (hs.const_smul c), if_pos hs, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun r hr => (hG r hr).map_smul c s (hadm r hr s hs))
    (fun s hs => if_neg hs)
    (fun s hs c hc hsb => by
      simp only [H, if_pos hs]
      rw [mul_right_comm, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
        hb ⟨r, uIoc_subset_uIcc hr⟩ s hs c hc hsb)
    (fun s hs => by
      simp only [H, if_pos hs.projectKernel, if_pos hs]
      exact intervalIntegral.integral_congr fun r hr =>
        (hG r hr).apply_projectKernel s (hadm r hr s hs))
  refine ⟨H, hHd, fun x hx => by_contra fun hxC => ?_, fun s hs => if_pos hs⟩
  refine notMem_distSupport hC.isClosed.isOpen_compl hxC (fun t ht hts => ?_) hx
  simp only [H, if_pos ht.1]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr =>
    (hG r hr).apply_of_disjoint t (hadm r hr t ht.1)
      (disjoint_left.2 fun y hy hyG => hts hy (hGC r hr hyG))]
  simp

end BVTheory
