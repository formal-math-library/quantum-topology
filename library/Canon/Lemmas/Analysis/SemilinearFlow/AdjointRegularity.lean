/-
Solutions of the adjoint of a linear flow equation are smooth.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.AllOrders
import Canon.Lemmas.Analysis.SemilinearFlow.OrderZero
import Canon.Lemmas.Analysis.SemilinearFlow.Weak

/-!
# The regularity of solutions of the adjoint equation

In the adjoint `g' - D g - B(t)* g = 0` of a linear flow equation over the scale of a solvable
operator, let the term `B(t)*` be bounded in the high orders with all derivatives in the time.  Then
the bounded solutions are paths of smooth vectors.

## Main result

* `SemilinearFlow.exists_isBddFieldPath_of_adjoint`: solutions of the adjoint equation are smooth.
-/

open UniformSpace
open FarTopology.InstantonClosed.Cylinder
open FurtherProofs.InstantonKnot (HasSmoothCore isBddSmooth_zero)
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SemilinearFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : Module.End ℝ S}
  {hT : SolvableOperator T} {ι : Type*} {b : HilbertBasis ι ℝ (Completion S)} {lam : ι → ℝ}

/-- **Bounded solutions of the adjoint equation are smooth**, if the adjoint of the term of order
zero is bounded in the high orders with all derivatives in the time. -/
theorem exists_isBddFieldPath_of_adjoint (hc : HasSmoothCore hT)
    (hb : ∀ k, ∃ v : S, b k = v ∧ T v = -lam k • v)
    (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {m : ℕ}
    (hA : ∀ n, m ≤ n → ∃ A : ℝ → Completion S →L[ℝ] Completion S, (∀ j, IsBddSmooth j A) ∧
      ∀ t x, (hT.inclusion ^ n) (A t x) =
        ContinuousLinearMap.adjoint (B t) ((hT.inclusion ^ n) x))
    {g : ℝ →ᵇ Completion S}
    (hg : IsSolution b (-lam) (fun t => ContinuousLinearMap.adjoint (B t) (g t)) g) :
    ∃ p : ℝ → S, IsBddFieldPath hT p ∧ ∀ t, (p t : Completion S) = g t := by
  choose! A hA hAB using hA
  obtain ⟨ρ, hρ⟩ := exists_inner_inclusion_pow (hT := hT) hb 1
  simp only [pow_one] at hρ
  let B' : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    .ofNormedAddCommGroup (fun t => -ContinuousLinearMap.adjoint (B t))
      (ContinuousLinearMap.adjoint.continuous.comp B.continuous).neg ‖B‖ fun t => by
        rw [norm_neg, LinearIsometryEquiv.norm_map]
        exact B.norm_coe_le_norm t
  have h1 : IsWeak (Finsupp.linearCombination ℝ b)
      (Finsupp.linearCombination ℝ fun k => (-lam) k • b k) B' (0 : ℝ →ᵇ Completion S) g :=
    isWeak_iff_isSolution.2 (by simpa [B'] using hg)
  have h2 (y : Completion S) (φ : ι →₀ ℝ) : ⟪hT.baseMap y, Finsupp.linearCombination ℝ b φ⟫ =
      ⟪hT.inclusion y, Finsupp.linearCombination ℝ (fun k => (-lam) k • b k) φ⟫ := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    rw [SolvableOperator.baseMap_eq, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      inner_add_left, real_inner_smul_left, real_inner_comm,
      ← inner_inclusion_basis (hT := hT) hb k y, real_inner_comm (b k)]
    simp only [Pi.neg_apply]
    ring
  have h3 : DenseRange (Finsupp.linearCombination ℝ b) := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination]
    exact Submodule.dense_iff_topologicalClosure_eq_top.2 b.dense_span
  choose u hu hub using exists_smooth_lift (e := fun k => Finsupp.single k 1) (lam := -lam)
    (by simp) (by simp) (fun r => by simpa using hfin r) h3 (R := hT.inclusion) (M := hT.baseMap)
    (by simpa using hT.injective_inclusion_pow 1) hρ
    (fun x => by simp [SolvableOperator.baseMap_eq]) h2 (k₀ := m) (Bs := fun n t => -A n t)
    (fun n hn j => (hA n hn j).map (-ContinuousLinearMap.id ℝ _))
    (fun n hn t x => (map_neg _ _).trans (congrArg _ (hAB n hn t x))) (f := 0) (fs := 0)
    (fun n j => isBddSmooth_zero j) (fun n t => map_zero _) h1
  choose p hp using fun t => hc (g t) fun n => ⟨u n t, hu n t⟩
  refine ⟨p, fun n j => ?_, hp⟩
  rw [← show u n = fun t => hT.embed n (p t) from funext fun t => hT.injective_inclusion_pow n
    (((hu n t).trans (hp t).symm).trans (inclusion_pow_embed_self hT n (p t)).symm)]
  exact hub n j

end SemilinearFlow
