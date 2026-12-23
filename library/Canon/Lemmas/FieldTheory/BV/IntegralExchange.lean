/-
Functionals commute with integrals of smooth families of arrays.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.SmoothingSlot
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible

/-!
# Functionals and integrals

A functional on the sections of a bundle is also one on the maps to the trivial bundle around it.
There the exchange with integrals over smooth families that see only the projection in an index
becomes one without indices: a functional of any support commutes with the integral of a smooth
family of arrays with supports in one compact set.

## Main definitions and results

* `BVTheory.FieldBundle.ambient`: the trivial bundle around a bundle of fields.
* `BVTheory.IsDistribution.apply_integral_family`: the exchange.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {m : ℕ} {F : Functional E m}

/-- The trivial bundle that contains a bundle of fields. -/
abbrev FieldBundle.ambient (E : FieldBundle n M) : FieldBundle n M where
  size := E.size
  degree := E.degree
  proj _ := 1
  contMDiff_proj _ _ := contMDiff_const
  proj_mul_proj _ := one_mul 1
  proj_transpose _ := Matrix.transpose_one
  proj_eq_zero _ _ _ h := Matrix.one_apply_ne fun e => h (congrArg E.degree e)

/-- In the trivial bundle arrays are their own projections. -/
theorem projectKernel_ambient (s : Kernel E m) : E.ambient.projectKernel s = s := by
  have h (g : (Fin m → Fin E.size) → ℝ) (α : Fin m → Fin E.size) :
      ∑ β : Fin m → Fin E.size, (∏ i, (1 : Matrix (Fin E.size) (Fin E.size) ℝ) (α i) (β i)) * g β
        = g α := by
    rw [Fintype.sum_eq_single α fun β hβ => ?_]
    · simp
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hβ
      exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
        (Matrix.one_apply_ne (i := α i) (j := β i) hi.symm)) _
  exact funext fun x => funext fun α => h (s x) α

/-- A functional on the fields is one on the maps to the trivial bundle. -/
theorem IsDistribution.ambient (hF : IsDistribution F) : IsDistribution (E := E.ambient) F where
  map_add := hF.map_add
  map_smul := hF.map_smul
  apply_of_not_isAdmissible := hF.apply_of_not_isAdmissible
  apply_of_disjoint := hF.apply_of_disjoint
  apply_projectKernel s _ := congrArg F (projectKernel_ambient s)
  contDiff_family := hF.contDiff_family

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}

/-- **A functional commutes with the integral of a smooth family** of arrays with supports in one
compact set. -/
theorem IsDistribution.apply_integral_family (hF : IsDistribution F)
    (hμ : IsSmoothPositiveDensity n μ) (c : Fin E.size) {H : M → Kernel E m}
    (hH : ContMDiff ((𝓡 n).prod (powModel n m)) 𝓘(ℝ, (Fin m → Fin E.size) → ℝ) ∞
      fun q : M × (Fin m → M) => H q.1 q.2)
    {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    {D : Set (Fin m → M)} (hD : IsCompact D) (hHD : ∀ x ∈ tsupport f, tsupport (H x) ⊆ D) :
    (F fun y α => ∫ x, f x * H x y α ∂μ) = ∫ x, f x * F (H x) ∂μ := by
  obtain ⟨χ, hχ, hχc, -, hχ1⟩ := exists_pow_cutoff (n := n) hD isOpen_univ (subset_univ _)
  obtain ⟨hG, hGs⟩ := hF.cutoff_spec hχ hχc
  have h := hG.ambient.apply_integral (hχc.of_isClosed_subset (isClosed_distSupport _)
    (hGs.trans inter_subset_right)) hμ (fun x _ => H x) (fun _ => hH) (fun x (b : Fin E.size) => by
      show ∑ b' : Fin E.size, (1 : Matrix (Fin E.size) (Fin E.size) ℝ) b b' • H x = H x
      rw [← Finset.sum_smul]
      simp [Matrix.one_apply]) hf hfc c
  have hχs : ∀ {s : Kernel E m}, tsupport s ⊆ D → mulFunctional χ F s = F s := fun {s} hs => by
    by_cases hsm : IsSmoothKernel s
    · rw [mulFunctional_apply hsm, show χ • s = s from funext fun y => ?_]
      by_cases hy : y ∈ tsupport s
      · simp [(hχ1 y (hs hy)).self_of_nhds]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · rw [mulFunctional, if_neg hsm, hF.apply_of_not_isAdmissible s fun h => hsm h.1]
  rw [← hχs (closure_minimal (fun y hy => by_contra fun hyD => hy (funext fun α => ?_))
    hD.isClosed)]
  · refine h.trans (integral_congr_ae (.of_forall fun x => ?_))
    by_cases hx : x ∈ tsupport f
    · simp only [hχs (hHD x hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  · refine (integral_congr_ae (.of_forall fun x => ?_)).trans (integral_zero _ _)
    by_cases hx : x ∈ tsupport f
    · simp [image_eq_zero_of_notMem_tsupport fun h => hyD (hHD x hx h)]
    · simp [image_eq_zero_of_notMem_tsupport hx]

end BVTheory
