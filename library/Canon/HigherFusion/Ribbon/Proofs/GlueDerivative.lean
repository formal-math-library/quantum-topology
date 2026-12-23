import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition

/-!
# The derivative of a glued map where the pieces agree

Where all the pieces glued by a partition of unity take one value, the derivatives of the weights
cancel, so the derivative along the fibre of the glued map is a combination of those of the
pieces.

## Main results

* `HigherBord.IsSmoothPartition.fibreDeriv_glue_mem_convex`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

variable {E F V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type} {M : Set (E × V)}
  {U : ι → Set (E × V)} {ρ : ι → E × V → ℝ}

/-- Where the pieces take one value the derivative along the fibre of the glued map lies in every
convex set that contains those of the pieces. -/
theorem IsSmoothPartition.fibreDeriv_glue_mem_convex (hρ : IsSmoothPartition M U ρ)
    {g : ι → E × V → F} (hg : ∀ i, IsSmoothAlongFibres (g i) (U i)) {q : E × V} (hq : q ∈ M)
    {y : F} (hy : ∀ i, q ∈ U i → g i q = y) {C : Set (E →L[ℝ] F)} (hC : Convex ℝ C)
    (hgC : ∀ i, q ∈ U i → fibreDeriv (g i) q ∈ C) :
    fibreDeriv (fun x ↦ ∑ᶠ i, ρ i x • g i x) q ∈ C := by
  obtain ⟨t, N, hN, hqN, hNM, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum g hq
  have hρN : ∀ i, IsSmoothAlongFibres (ρ i) N := fun i ↦
    isSmoothAlongFibres_of_contDiffOn hN ((hρ.contDiffOn i).mono hNM)
  have hd : HasFDerivAt (fun e ↦ ∑ i ∈ t, ρ i (e, q.2) • g i (e, q.2))
      (∑ i ∈ t, (ρ i q • fibreDeriv (g i) q + (fibreDeriv (ρ i) q).smulRight (g i q))) q.1 :=
    HasFDerivAt.fun_sum fun i hi ↦
      ((hρN i).hasFDerivAt hqN).smul (((hg i).mono (hNU i hi)).hasFDerivAt hqN)
  have hone : ∑ i ∈ t, fibreDeriv (ρ i) q = 0 := by
    have h₁ : HasFDerivAt (fun e ↦ ∑ i ∈ t, ρ i (e, q.2)) (∑ i ∈ t, fibreDeriv (ρ i) q) q.1 :=
      HasFDerivAt.fun_sum fun i _ ↦ (hρN i).hasFDerivAt hqN
    exact h₁.unique ((hasFDerivAt_const (1 : ℝ) q.1).congr_of_eventuallyEq
      ((eventuallyEq_slice_of_eqOn (f := fun x ↦ ∑ i ∈ t, ρ i x) hN hsum hqN)))
  rw [show fibreDeriv (fun x ↦ ∑ᶠ i, ρ i x • g i x) q =
      ∑ i ∈ t, ρ i q • fibreDeriv (g i) q from ?_]
  · exact hC.sum_mem (fun i _ ↦ hρ.nonneg i q) (hsum q hqN) fun i hi ↦ hgC i (hNU i hi hqN)
  refine (eventuallyEq_slice_of_eqOn hN heq hqN).fderiv_eq.trans (hd.fderiv.trans ?_)
  rw [Finset.sum_add_distrib, add_eq_left]
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [hy i (hNU i hi hqN)], ← Finset.sum_smul]
  have := DFunLike.congr_fun hone v
  simp only [FunLike.coe_sum, Finset.sum_apply] at this
  simp [this]

end HigherBord
