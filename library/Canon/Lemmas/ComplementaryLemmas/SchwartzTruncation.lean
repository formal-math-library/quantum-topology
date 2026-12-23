import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-!
# Compactly supported functions are dense in the Schwartz space

Every Schwartz function `f` on a finite-dimensional space is the limit, in the Schwartz space, of
compactly supported Schwartz functions whose supports lie in the support of `f`.
-/

open Filter
open scoped SchwartzMap Topology ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cut-off function equal to one on the ball of radius `j + 1`, and zero outside the ball of
twice that radius. -/
def cutoff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (j : ℕ)
    (x : E) : ℝ :=
  (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : E)) ((j + 1 : ℝ)⁻¹ • x)

/-- The cut-off functions are smooth. -/
theorem contDiff_cutoff (j : ℕ) : ContDiff ℝ ∞ (cutoff E j) :=
  (ContDiffBump.contDiff _).comp (contDiff_const_smul _)

/-- The cut-off functions have compact support. -/
theorem hasCompactSupport_cutoff (j : ℕ) : HasCompactSupport (cutoff E j) :=
  (ContDiffBump.hasCompactSupport _).comp_smul (by positivity)

/-- The derivatives of the cut-off functions are bounded uniformly in the radius. -/
theorem exists_norm_iteratedFDeriv_cutoff_le (i : ℕ) :
    ∃ C : ℝ, ∀ (j : ℕ) (x : E), ‖iteratedFDeriv ℝ i (cutoff E j) x‖ ≤ C := by
  set b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := ((b.contDiff (n := ⊤)).continuous_iteratedFDeriv (m := i)
    (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (b.hasCompactSupport.iteratedFDeriv (𝕜 := ℝ) i)
  refine ⟨C, fun j x => ?_⟩
  set g : E →L[ℝ] E := (j + 1 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E
  have h₁ : iteratedFDeriv ℝ i (cutoff E j) x =
      (iteratedFDeriv ℝ i b (g x)).compContinuousLinearMap fun _ => g :=
    g.iteratedFDeriv_comp_right (b.contDiff (n := ⊤)) x (by exact_mod_cast le_top)
  have hg : ‖g‖ ≤ 1 := by
    refine (norm_smul_le (j + 1 : ℝ)⁻¹ (ContinuousLinearMap.id ℝ E)).trans
      (mul_le_one₀ ?_ (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.norm_of_nonneg (by positivity)]
    linarith [j.cast_nonneg (α := ℝ)]
  rw [h₁]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC _))
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hg

/-- The cut-off functions are one on large balls. -/
theorem cutoff_eventuallyEq_one {j : ℕ} {x : E} (hx : ‖x‖ < j + 1) : cutoff E j =ᶠ[𝓝 x] 1 := by
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact (show ‖y‖ < j + 1 from hy).le

/-- The Schwartz function `f` cut off outside the ball of radius `2 (j + 1)`. -/
def truncate (f : 𝓢(E, F)) (j : ℕ) : 𝓢(E, F) := SchwartzMap.smulLeftCLM F (cutoff E j) f

/-- The truncated function is the product with the cut-off function. -/
theorem truncate_apply (f : 𝓢(E, F)) (j : ℕ) (x : E) : truncate f j x = cutoff E j x • f x :=
  SchwartzMap.smulLeftCLM_apply_apply
    ((hasCompactSupport_cutoff j).hasTemperateGrowth (contDiff_cutoff j)) f x

/-- Truncated functions have compact support. -/
theorem hasCompactSupport_truncate (f : 𝓢(E, F)) (j : ℕ) : HasCompactSupport (truncate f j) := by
  rw [show (truncate f j : E → F) = fun x => cutoff E j x • f x from funext (truncate_apply f j)]
  exact (hasCompactSupport_cutoff j).smul_right

/-- Truncation does not enlarge the support. -/
theorem tsupport_truncate_subset (f : 𝓢(E, F)) (j : ℕ) : tsupport (truncate f j) ⊆ tsupport f := by
  rw [show (truncate f j : E → F) = fun x => cutoff E j x • f x from funext (truncate_apply f j)]
  exact tsupport_smul_subset_right _ _

/-- The truncations of a Schwartz function converge to it in the Schwartz space. -/
theorem tendsto_truncate (f : 𝓢(E, F)) : Tendsto (truncate f) atTop (𝓝 f) := by
  refine ((schwartz_withSeminorms ℝ E F).tendsto_nhds_atTop _ _).2 fun ⟨k, l⟩ ε hε => ?_
  choose C hC using exists_norm_iteratedFDeriv_cutoff_le (E := E)
  set M : ℝ := ∑ i ∈ Finset.range (l + 1), l.choose i * C i *
      SchwartzMap.seminorm ℝ (k + 1) (l - i) f + SchwartzMap.seminorm ℝ (k + 1) l f with hM
  have hC₀ (i : ℕ) : 0 ≤ C i := (norm_nonneg _).trans (hC i 0 0)
  have hM₀ : 0 ≤ M := add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hC₀ i)) (apply_nonneg _ _)) (apply_nonneg _ _)
  have h (j : ℕ) : SchwartzMap.seminorm ℝ k l (truncate f j - f) ≤ M / (j + 1) := by
    refine SchwartzMap.seminorm_le_bound ℝ k l _ (by positivity) fun x => ?_
    have hfun : (truncate f j - f : E → F) = fun x => cutoff E j x • f x - f x :=
      funext fun x => by rw [Pi.sub_apply, truncate_apply]
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (truncate f j - f : E → F) x‖ ≤ _
    rcases lt_or_ge ‖x‖ (j + 1) with hx | hx
    · have h₁ : (truncate f j - f : E → F) =ᶠ[𝓝 x] 0 := by
        rw [hfun]
        filter_upwards [cutoff_eventuallyEq_one hx] with y hy
        rw [hy, Pi.one_apply, one_smul, sub_self, Pi.zero_apply]
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h₁ l).eq_of_nhds, Pi.zero_def,
        iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      positivity
    · have h₁ : iteratedFDeriv ℝ l (truncate f j - f : E → F) x =
          iteratedFDeriv ℝ l (truncate f j) x - iteratedFDeriv ℝ l f x :=
        iteratedFDeriv_sub_apply ((truncate f j).contDiffAt l) (f.contDiffAt l)
      have h₂ : ‖iteratedFDeriv ℝ l (truncate f j) x‖ ≤ ∑ i ∈ Finset.range (l + 1),
          l.choose i * C i * ‖iteratedFDeriv ℝ (l - i) f x‖ := by
        rw [show (truncate f j : E → F) = fun x => cutoff E j x • f x from
          funext (truncate_apply f j)]
        refine (norm_iteratedFDeriv_smul_le (contDiff_cutoff j) (f.smooth ⊤) x
          (by exact_mod_cast le_top)).trans (Finset.sum_le_sum fun i _ => ?_)
        gcongr
        exact hC i j x
      have h₃ (i : ℕ) : ‖x‖ ^ k * ‖iteratedFDeriv ℝ i f x‖ ≤
          SchwartzMap.seminorm ℝ (k + 1) i f / (j + 1) := by
        rw [le_div_iff₀ (by positivity)]
        refine le_trans ?_ (SchwartzMap.le_seminorm ℝ (k + 1) i f x)
        rw [pow_succ]
        calc _ = ‖x‖ ^ k * (j + 1) * ‖iteratedFDeriv ℝ i f x‖ := by ring
          _ ≤ _ := by gcongr
      rw [h₁]
      calc _ ≤ ‖x‖ ^ k * (∑ i ∈ Finset.range (l + 1),
            l.choose i * C i * ‖iteratedFDeriv ℝ (l - i) f x‖ + ‖iteratedFDeriv ℝ l f x‖) := by
            gcongr
            exact (norm_sub_le _ _).trans (by gcongr)
        _ = ∑ i ∈ Finset.range (l + 1), l.choose i * C i *
              (‖x‖ ^ k * ‖iteratedFDeriv ℝ (l - i) f x‖) + ‖x‖ ^ k * ‖iteratedFDeriv ℝ l f x‖ := by
            rw [mul_add, Finset.mul_sum]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (l + 1), l.choose i * C i *
              (SchwartzMap.seminorm ℝ (k + 1) (l - i) f / (j + 1)) +
              SchwartzMap.seminorm ℝ (k + 1) l f / (j + 1) := by
            refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (h₃ l)
            exact mul_le_mul_of_nonneg_left (h₃ _) (mul_nonneg (Nat.cast_nonneg _) (hC₀ i))
        _ = M / (j + 1) := by
            rw [hM, add_div, Finset.sum_div]
            congr 1
            exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (M / ε)
  refine ⟨j₀, fun j hj => (h j).trans_lt ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hj₀
  have : (j₀ : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith

end ComplementaryLemmas
