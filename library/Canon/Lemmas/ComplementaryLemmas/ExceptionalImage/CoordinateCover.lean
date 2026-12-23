import Canon.Lemmas.KTheory.Banach.ZeroAtInftyMaps
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Closed embeddings into vector spaces

A Hausdorff space with a finite open cover by closed subspaces of complex vector spaces is a closed
subspace of a vector space. The coordinates of the pieces are multiplied by functions that vanish at
infinity and are extended by zero; a further coordinate tends to infinity where all of these vanish.

## Main results

* `ComplementaryLemmas.exists_isClosedEmbedding_of_cover`
-/

open Filter Function Set Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty

noncomputable section

namespace ComplementaryLemmas

/-- A function without zeros on `ℂⁿ` that vanishes at infinity, with its products with the
coordinates. -/
theorem exists_zeroAtInfty_coordinates (n : ℕ) : ∃ (b : C₀(Fin n → ℂ, ℂ))
    (a : Fin n → C₀(Fin n → ℂ, ℂ)), (∀ v, b v ≠ 0) ∧ ∀ v j, a j v = b v * v j := by
  let ρ (v : Fin n → ℂ) : ℂ := ((1 + ‖v‖ ^ 2 : ℝ) : ℂ)⁻¹
  have hp (v : Fin n → ℂ) : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have h₀ (v : Fin n → ℂ) : ((1 + ‖v‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hp v).ne'
  have hρ : Continuous ρ := Continuous.inv₀ (by fun_prop) h₀
  have hn (v : Fin n → ℂ) {z : ℂ} (hz : ‖z‖ ≤ 1 + ‖v‖) : ‖ρ v * z‖ ≤ 2 / (1 + ‖v‖) := by
    have := norm_nonneg v
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hp v).le, inv_mul_eq_div,
      div_le_div_iff₀ (hp v) (by positivity)]
    nlinarith [sq_nonneg (‖v‖ - 1)]
  have ht : Tendsto (fun v : Fin n → ℂ ↦ 2 / (1 + ‖v‖)) (cocompact _) (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_atTop_add_const_left _ _ tendsto_norm_cocompact_atTop) _
  exact ⟨⟨⟨ρ, hρ⟩, squeeze_zero_norm (fun v ↦ by simpa using hn v (z := 1) (by simp)) ht⟩,
    fun j ↦ ⟨⟨fun v ↦ ρ v * v j, by fun_prop⟩, squeeze_zero_norm
      (fun v ↦ hn v ((norm_le_pi_norm v j).trans (by simp))) ht⟩,
    fun v ↦ inv_ne_zero (h₀ v), fun v j ↦ rfl⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {k : ℕ} {n : Fin k → ℕ} {U : Fin k → Set X}

/-- A Hausdorff space with a finite open cover by closed subspaces of vector spaces is a closed
subspace of a vector space. -/
theorem exists_isClosedEmbedding_of_cover (hU : ∀ i, IsOpen (U i)) (h : ⋃ i, U i = univ)
    {c : ∀ i, U i → Fin (n i) → ℂ} (hc : ∀ i, IsClosedEmbedding (c i)) :
    ∃ f : X → (∀ i, Fin (n i) → ℂ) × (Fin k → ℂ) × ℝ, IsClosedEmbedding f := by
  choose b a hb ha using fun i ↦ exists_zeroAtInfty_coordinates (n i)
  have he i : IsOpenEmbedding (Subtype.val : U i → X) := (hU i).isOpenEmbedding_subtypeVal
  let r i (φ : C₀(Fin (n i) → ℂ, ℂ)) : C₀(U i, ℂ) :=
    φ.comp ⟨⟨c i, (hc i).continuous⟩, (hc i).tendsto_cocompact⟩
  let A (x : X) i j : ℂ := extend Subtype.val (r i (a i j)) 0 x
  let B (x : X) i : ℂ := extend Subtype.val (r i (b i)) 0 x
  have hA : Continuous A := continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_extend (he i) _
  have hB : Continuous B := continuous_pi fun i ↦ continuous_extend (he i) _
  have hA' i (x : U i) j : A x i j = b i (c i x) * c i x j :=
    ((he i).injective.extend_apply _ _ x).trans (ha i _ j)
  have hB' i (x : U i) : B x i = b i (c i x) := (he i).injective.extend_apply _ _ x
  have hx (x : X) : ∃ i, x ∈ U i := mem_iUnion.1 (h ▸ mem_univ x)
  have hB₀ (x : X) : B x ≠ 0 := fun h ↦ by
    obtain ⟨i, hi⟩ := hx x
    exact hb i _ ((hB' i ⟨x, hi⟩).symm.trans (congrFun h i))
  have hB₁ : Tendsto (fun x ↦ ‖B x‖⁻¹) (cocompact X) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2
      ⟨?_, .of_forall fun x ↦ norm_pos_iff.2 (hB₀ x)⟩)
    exact tendsto_zero_iff_norm_tendsto_zero.1
      (tendsto_pi_nhds.2 fun i ↦ tendsto_extend_cocompact (he i) _)
  have hf : Continuous fun x ↦ (A x, B x, ‖B x‖⁻¹) :=
    hA.prodMk (hB.prodMk (hB.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 (hB₀ x)))
  refine ⟨fun x ↦ (A x, B x, ‖B x‖⁻¹), .of_continuous_injective_isClosedMap hf ?_
    (isProperMap_iff_tendsto_cocompact.2 ⟨hf, ?_⟩).isClosedMap⟩
  · intro x y hxy
    obtain ⟨i, hi⟩ := hx x
    have h₁ : A x = A y := congrArg Prod.fst hxy
    have h₂ : B x = B y := congrArg (fun p ↦ p.2.1) hxy
    have hy : y ∈ U i := by
      by_contra hy
      exact hb i (c i ⟨x, hi⟩) ((hB' i ⟨x, hi⟩).symm.trans ((congrFun h₂ i).trans
        (extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2))))
    have h₃ : b i (c i ⟨x, hi⟩) = b i (c i ⟨y, hy⟩) :=
      (hB' i ⟨x, hi⟩).symm.trans ((congrFun h₂ i).trans (hB' i ⟨y, hy⟩))
    refine congrArg Subtype.val ((hc i).injective (funext fun j ↦ ?_) : (⟨x, hi⟩ : U i) = ⟨y, hy⟩)
    refine mul_left_cancel₀ (hb i (c i ⟨x, hi⟩)) ?_
    rw [← hA' i ⟨x, hi⟩, h₃, ← hA' i ⟨y, hy⟩]
    exact congrFun (congrFun h₁ i) j
  · rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop]
    exact tendsto_comap_iff.2 (tendsto_atTop_mono (fun x ↦ (le_abs_self _).trans
      ((norm_snd_le (B x, ‖B x‖⁻¹)).trans (norm_snd_le (A x, B x, ‖B x‖⁻¹)))) hB₁)

end ComplementaryLemmas
