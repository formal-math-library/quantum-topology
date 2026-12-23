/-
Composites in the categroid of temperate distributions are unique.
-/
import Canon.Lemmas.Analysis.TemperateDistribution.Composite

/-!
# Uniqueness of composites

The local formula determines the product of two distributions on test functions, by a partition of
unity, and the continuity determines its extension to functions that do not decay.

## Main results

* `TemperateDistribution.IsComposite.unique`
-/

open Filter MeasureTheory OscillatoryIntegral Topology
open scoped ContDiff SchwartzMap

namespace TemperateDistribution

section

variable {ι : Type*} [Fintype ι]

/-- A linear functional that vanishes near every point on squares of test functions vanishes on all
test functions. -/
theorem eq_zero_of_forall_sq {D : ((ι → ℝ) → ℂ) →ₗ[ℂ] ℂ}
    (hD : ∀ x, ∃ U ∈ 𝓝 x, ∀ φ : 𝓢(ι → ℝ, ℂ), HasCompactSupport φ → tsupport φ ⊆ U →
      D (fun x => φ x ^ 2) = 0) {ψ : (ι → ℝ) → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : D ψ = 0 := by
  choose U hU hUD using hD
  -- products of two test functions with small support
  have hmul : ∀ x (f g : (ι → ℝ) → ℂ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → HasCompactSupport f →
      tsupport f ⊆ U x → HasCompactSupport g → tsupport g ⊆ U x → D (fun y => f y * g y) = 0 := by
    intro x f g hf hg hfc hfU hgc hgU
    let φ := hfc.toSchwartzMap hf
    let χ := hgc.toSchwartzMap hg
    have h1 := hUD x φ hfc hfU
    have h2 := hUD x χ hgc hgU
    have h3 := hUD x (φ + χ) (hfc.add hgc) ((tsupport_add f g).trans (Set.union_subset hfU hgU))
    have h4 : (fun y => (φ + χ) y ^ 2) =
        (fun y => φ y ^ 2) + (fun y => χ y ^ 2) + (2 : ℂ) • fun y => f y * g y := funext fun y => by
      change (f y + g y) ^ 2 = f y ^ 2 + g y ^ 2 + 2 * (f y * g y)
      ring
    rw [h4, map_add, map_add, h1, h2, map_smul, zero_add, zero_add, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_left two_ne_zero
  -- cut-offs near the points of the support
  have hb : ∀ x, ∃ b : (ι → ℝ) → ℝ, tsupport b ⊆ U x ∧ HasCompactSupport b ∧ ContDiff ℝ ∞ b ∧
      b x ≠ 0 := fun x => by
    obtain ⟨f, h1, h2, h3, -, h5⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hU x)
    exact ⟨f, h1, h2, h3, by rw [h5]; exact one_ne_zero⟩
  choose b hbU hbc hb hbx using hb
  obtain ⟨t, -, ht⟩ := hc.isCompact.elim_nhds_subcover (fun x => {y | b x y ≠ 0}) fun x _ =>
    (hb x).continuous.continuousAt.eventually_ne (hbx x)
  set s : (ι → ℝ) → ℝ := fun y => ∑ x ∈ t, b x y ^ 2 with hs
  have hsc : ContDiff ℝ ∞ s := ContDiff.sum fun x _ => (hb x).pow 2
  have hs0 : ∀ y ∈ tsupport ψ, s y ≠ 0 := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.1 (ht hy)
    exact (Finset.sum_pos' (fun x _ => sq_nonneg (b x y)) ⟨x, hx, by
      have : b x y ≠ 0 := hxy
      positivity⟩).ne'
  have hq : ContDiff ℝ ∞ fun y => ψ y * ((s y)⁻¹ : ℝ) := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ tsupport ψ
    · exact hψ.contDiffAt.mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp y (hsc.contDiffAt.inv (hs0 y hy)))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hy] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  have hbC : ∀ x, ContDiff ℝ ∞ fun y => (b x y : ℂ) := fun x =>
    Complex.ofRealCLM.contDiff.comp (hb x)
  have hbcC : ∀ x, HasCompactSupport fun y => (b x y : ℂ) := fun x =>
    (hbc x).comp_left (g := Complex.ofReal) rfl
  have hbUC : ∀ x, tsupport (fun y => (b x y : ℂ)) ⊆ U x := fun x =>
    (closure_mono (Function.support_comp_subset Complex.ofReal_zero (b x))).trans (hbU x)
  have h1 : ψ = ∑ x ∈ t, fun y => (b x y : ℂ) * (b x y * (ψ y * ((s y)⁻¹ : ℝ))) :=
      funext fun y => by
    rw [Finset.sum_apply]
    by_cases hy : y ∈ tsupport ψ
    · have h2 : ∑ x ∈ t, (b x y : ℂ) * (b x y * (ψ y * ((s y)⁻¹ : ℝ))) =
          ψ y * ((s y * (s y)⁻¹ : ℝ) : ℂ) := by
        have h3 : (s y : ℂ) = ∑ x ∈ t, (b x y : ℂ) ^ 2 := by
          simp only [hs, Complex.ofReal_sum, Complex.ofReal_pow]
        rw [Complex.ofReal_mul, h3, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [h2, mul_inv_cancel₀ (hs0 y hy), Complex.ofReal_one, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  rw [h1, map_sum]
  refine Finset.sum_eq_zero fun x _ => hmul x _ _ (hbC x) ((hbC x).mul hq) (hbcC x) (hbUC x)
    (hbcC x).mul_right ?_
  exact (tsupport_mul_subset_left (f := fun y => (b x y : ℂ))).trans (hbUC x)

end

variable {n m l : Type} [Fintype n] [Fintype m] [Fintype l] {A : 𝓢(n ⊕ m → ℝ, ℂ) →L[ℂ] ℂ}
  {B : 𝓢(m ⊕ l → ℝ, ℂ) →L[ℂ] ℂ} {C C' : 𝓢(n ⊕ l → ℝ, ℂ) →L[ℂ] ℂ}

/-- **Composites are unique.** -/
theorem IsComposite.unique (h : IsComposite A B C) (h' : IsComposite A B C') : C = C' := by
  obtain ⟨W, hW, hWc, hWC⟩ := h.exists_pushforward
  obtain ⟨W', hW', hWc', hWC'⟩ := h'.exists_pushforward
  ext φ
  rw [hWC, hWC']
  have hD : ∀ {ψ : (n ⊕ m ⊕ l → ℝ) → ℂ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → W ψ = W' ψ :=
    fun hψ hc => sub_eq_zero.1 <| eq_zero_of_forall_sq (D := W - W') (fun x => by
      obtain ⟨U, hU, h1⟩ := hW x
      obtain ⟨U', hU', h1'⟩ := hW' x
      refine ⟨U ∩ U', inter_mem hU hU', fun χ hχ hχU => ?_⟩
      have h2 := (h1 χ hχ (hχU.trans Set.inter_subset_left) 0).2
      have h3 := (h1' χ hχ (hχU.trans Set.inter_subset_right) 0).2
      simp only [wave_zero, mul_one] at h2 h3
      rw [LinearMap.sub_apply, ← h2, ← h3, sub_self]) hψ hc
  -- cut-offs
  let P : (n ⊕ m ⊕ l → ℝ) →L[ℝ] n ⊕ l → ℝ := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ⊕ m ⊕ l => ℝ) (Sum.map id Sum.inr i)
  obtain ⟨f, -, hf, hf', -, hf0⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (x := (0 : n ⊕ m ⊕ l → ℝ)) univ_mem
  have hfc : HasCompactSupport fun x => (f x : ℂ) := hf.comp_left (g := Complex.ofReal) rfl
  let χ : 𝓢(n ⊕ m ⊕ l → ℝ, ℂ) := hfc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf')
  have hχ0 : χ 0 = 1 := by
    change ((f 0 : ℝ) : ℂ) = 1
    rw [hf0, Complex.ofReal_one]
  have hc := fun {T : ((n ⊕ m ⊕ l → ℝ) → ℂ) → ℂ}
    (hT : IsBoundedlyContinuous (fun (x : n ⊕ m ⊕ l → ℝ) i => x (Sum.map id Sum.inr i)) T) =>
      hT.tendsto_cutoff φ P (fun _ => le_rfl) hχ0 (ContinuousLinearMap.id ℝ _)
  refine tendsto_nhds_unique (hc hWc) ((hc hWc').congr fun j => (hD ?_ ?_).symm)
  · exact ((φ.smooth ⊤).comp P.contDiff).mul ((χ.smooth ⊤).comp (contDiff_const_smul _))
  · exact (hfc.comp_isClosedEmbedding (Homeomorph.smulOfNeZero (1 / ((j : ℝ) + 1))
      (by positivity)).isClosedEmbedding).mul_left

end TemperateDistribution
