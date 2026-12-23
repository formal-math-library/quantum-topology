/-
Regularity of the square integrable weak solutions of systems of Dirac type.
-/
import Canon.Lemmas.Analysis.DiracSystem.Friedrichs
import Canon.Lemmas.Analysis.DiracSystem.OpenSet

/-!
# Regularity of weak solutions

A system `∑ i, a i (∂ᵢ w) = f` is of Dirac type where `aᵢᵀ aⱼ + aⱼᵀ aᵢ = 2 Gᵢⱼ` with a positive
definite `G`.  If its right hand side has `k` square integrable weak derivatives and `w` has
compact support, `w` has `k + 1` of them.  On an open set the same holds after multiplication
with cutoff functions, so that a square integrable weak solution of a homogeneous system has
weak derivatives of every order there.

## Main results

* `DiracSystem.IsWeakImage.memSobolevOn_succ`: the induction step for compact support.
* `DiracSystem.exists_memSobolevOn_cutoff`: weak derivatives of every order on an open set.
-/

open MeasureTheory Filter Metric
open scoped RealInnerProductSpace ContDiff Topology

noncomputable section

namespace DiracSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι] {v : ι → E} {K K' : Set E}

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ F]
  [Fintype ι] in
/-- The classes grow with the set. -/
theorem MemSobolevOn.mono (hK : K ⊆ K') {k : ℕ} {w : E → F} (h : MemSobolevOn μ v K k w) :
    MemSobolevOn μ v K' k w := by
  induction k generalizing w with
  | zero => exact ⟨h.1, fun x hx => h.2 x fun hxK => hx (hK hxK)⟩
  | succ k ih =>
    exact ⟨⟨h.1.1, fun x hx => h.1.2 x fun hxK => hx (hK hxK)⟩,
      fun i => (h.2 i).imp fun g hg => ⟨hg.1, ih hg.2⟩⟩

variable {a : ι → E → F →L[ℝ] F} {B : ι → ι → E → F →L[ℝ] F} {G : ι → ι → E → ℝ}

/-- The induction step of regularity: if the image of `w` has `k` weak derivatives, `w` has
`k + 1`. -/
theorem IsWeakImage.memSobolevOn_succ (hK : IsCompact K) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c)
    (ha : ∀ i, ContDiff ℝ ∞ (a i)) (hab : ∀ i j x p q, ⟪a i x p, a j x q⟫ = ⟪p, B i j x q⟫)
    (hB : ∀ i j, ContDiff ℝ 1 (B i j)) (hG : ∀ i j, ContDiff ℝ 1 (G i j))
    (hBG : ∀ i j x, B i j x + B j i x = (2 * G i j x) • ContinuousLinearMap.id ℝ F)
    (hpos : ∀ x ∈ cthickening δ K, ∀ p : ι → F,
      c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫) {k : ℕ} {w f : E → F}
    (h : IsWeakImage μ v a w f) (hw : MemLp w 2 μ) (hw0 : ∀ x ∉ K, w x = 0)
    (hf : MemSobolevOn μ v K k f) : MemSobolevOn μ v K (k + 1) w := by
  induction k generalizing w f with
  | zero => exact h.memSobolevOn_one hK hδ hc ha hab hB hG hBG hpos hw hw0 hf.1
  | succ k ih =>
    have h1 := ih h hw hw0 hf.of_succ
    refine ⟨h1.1, fun l => ?_⟩
    choose g hg hgk using h1.2
    obtain ⟨f', hf', hfk⟩ := hf.2 l
    refine ⟨g l, hg l, ih (h.deriv hK ha hg (fun i => (hgk i).memLp_and_eq_zero.1)
      (fun i => (hgk i).memLp_and_eq_zero.2) l hf' hfk.memLp_and_eq_zero.1)
      (hgk l).memLp_and_eq_zero.1 (hgk l).memLp_and_eq_zero.2 ?_⟩
    have hs : MemSobolevOn μ v K k fun x => f' x +
        ∑ i, (-fderiv ℝ (a i) x (v l)) (g i x) :=
      hfk.add (MemSobolevOn.sum _ fun i _ =>
        (hgk i).clm_apply hK (contDiff_fderiv_apply (ha i) (v l)).neg)
    simpa [sub_eq_add_neg] using hs

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A form that is positive definite at every point of a compact set is uniformly so. -/
theorem exists_pos_forall_le_sum {U : Set E} (hG : ∀ i j, ContinuousOn (G i j) U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, ∀ p : ι → F,
      c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫ := by
  set Q : E × (ι → F) → ℝ := fun z => ∑ i, ∑ j, G i j z.1 * ⟪z.2 i, z.2 j⟫ with hQ
  obtain ⟨m, hm, hm'⟩ : ∃ m > (0 : ℝ), ∀ z ∈ K ×ˢ sphere (0 : ι → F) 1, m ≤ Q z := by
    rcases (K ×ˢ sphere (0 : ι → F) 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    have hQc : ContinuousOn Q (K ×ˢ sphere (0 : ι → F) 1) :=
      continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        ((hG i j).comp continuousOn_fst fun z hz => hKU hz.1).mul
          (((continuous_apply i).comp continuous_snd).inner
            ((continuous_apply j).comp continuous_snd)).continuousOn
    obtain ⟨z, hz, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn h hQc
    exact ⟨Q z, hpos z.1 (hKU hz.1) z.2 fun h0 => by simp [h0] at hz, fun y hy => hmin hy⟩
  refine ⟨m / (Fintype.card ι + 1), by positivity, fun x hx p => ?_⟩
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have h1 := hm' (x, ‖p‖⁻¹ • p) ⟨hx, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hp)⟩
  have h2 : Q (x, ‖p‖⁻¹ • p) = (‖p‖ ^ 2)⁻¹ * Q (x, p) := by
    simp only [hQ, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h2, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  refine le_trans ?_ h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hm.le
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_le_pi_norm p i) 2).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  nlinarith [sq_nonneg ‖p‖]

/-- A square integrable weak solution of a homogeneous system of Dirac type on an open set has,
after multiplication with a cutoff function, weak derivatives of every order. -/
theorem exists_memSobolevOn_cutoff {U : Set E} (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hsym : ∀ i j, ∀ x ∈ U, ∀ p q : F,
      ⟪a i x p, a j x q⟫ + ⟪a j x p, a i x q⟫ = 2 * G i j x * ⟪p, q⟫)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (G i j) U)
    (hpos : ∀ x ∈ U, ∀ p : ι → F, p ≠ 0 → 0 < ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {b : E → F →L[ℝ] F} (hb : ContDiffOn ℝ ∞ b U) {w : E → F} (hw : MemLp w 2 μ)
    (h : ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      (∑ i, ∫ x, ⟪fderiv ℝ ψ x (v i), a i x (w x)⟫ ∂μ) + ∫ x, ⟪ψ x, b x (w x)⟫ ∂μ = 0) :
    ∀ k : ℕ, ∀ χ : E → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∃ K, IsCompact K ∧ K ⊆ U ∧ tsupport χ ⊆ K ∧ MemSobolevOn μ v K k fun x => χ x • w x := by
  intro k
  induction k with
  | zero =>
    exact fun χ hχ hχs hχU => ⟨tsupport χ, hχs, hχU, subset_rfl,
      ⟨(hw.smul (hχ.continuous.memLp_top_of_hasCompactSupport hχs μ) (r := 2)),
        fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]⟩⟩
  | succ k ih =>
    intro χ hχ hχs hχU
    obtain ⟨χ₁, hχ₁, hχ₁s, hχ₁U, -, W₁, -, hW₁, hone₁⟩ := exists_cutoff hχs.isCompact hU hχU
    obtain ⟨K, hK, hKU, hsub, hk⟩ := ih χ₁ hχ₁ hχ₁s hχ₁U
    obtain ⟨η, hη, hηs, hηU, -, W, hW, hKW, hW1⟩ := exists_cutoff hK hU hKU
    obtain ⟨δ, hδ, hδW⟩ := hK.exists_cthickening_subset_open hW hKW
    have hone : ∀ x ∈ cthickening δ K, η x = 1 := fun x hx => hW1 x (hδW hx)
    have hηK : ∀ x ∈ K, η x = 1 := fun x hx => hone x (self_subset_cthickening _ hx)
    have hχK : tsupport χ ⊆ K := fun x hx => hsub (subset_tsupport _ (by
      simp [hone₁ x (hW₁ hx)]))
    set a' : ι → E → F →L[ℝ] F := fun i x => η x • a i x
    have ha' : ∀ i, ContDiff ℝ ∞ (a' i) := fun i =>
      contDiff_smul_of_contDiffOn hU hη hηU (ha i)
    set B' : ι → ι → E → F →L[ℝ] F := fun i j x => (adjointMap F (a' i x)).comp (a' j x)
    set G' : ι → ι → E → ℝ := fun i j x => η x • (η x • G i j x)
    have hab : ∀ i j x p q, ⟪a' i x p, a' j x q⟫ = ⟪p, B' i j x q⟫ := fun i j x p q => by
      exact (inner_adjointMap_comp _ _ p q).symm
    have hBG : ∀ i j x, B' i j x + B' j i x = (2 * G' i j x) • ContinuousLinearMap.id ℝ F := by
      intro i j x
      ext q
      refine ext_inner_left ℝ fun p => ?_
      simp only [add_apply, inner_add_right, ← hab, smul_apply, ContinuousLinearMap.id_apply,
        inner_smul_right, inner_smul_left, a', G', smul_eq_mul, conj_trivial]
      by_cases hx : x ∈ U
      · linear_combination η x * η x * hsym i j x hx p q
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hηU h)]
    have hG' : ∀ i j, ContDiff ℝ ∞ (G' i j) := fun i j =>
      hη.smul (contDiff_smul_of_contDiffOn hU hη hηU (hG i j))
    obtain ⟨c, hc, hcpos⟩ := exists_pos_forall_le_sum (fun i j => (hG i j).continuousOn)
      (hK.cthickening (r := δ) |>.inter_right (isClosed_tsupport η))
      (Set.inter_subset_right.trans hηU) hpos
    set d : E → F →L[ℝ] F := fun x => χ x • b x +
      ∑ i, (fderiv ℝ χ x (v i) • a' i x - χ x • fderiv ℝ (a' i) x (v i))
    have hd : ContDiff ℝ ∞ d := (contDiff_smul_of_contDiffOn hU hχ hχU hb).add
      (ContDiff.sum fun i _ => ((contDiff_fderiv_apply hχ _).smul (ha' i)).sub
        (hχ.smul (contDiff_fderiv_apply (ha' i) _)))
    have hd0 : ∀ x ∉ tsupport χ, d x = 0 := fun x hx => by
      simp [d, image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
    have hdw : ∀ x, d x (χ₁ x • w x) = d x (w x) := fun x => by
      by_cases hx : x ∈ tsupport χ
      · rw [hone₁ x (hW₁ hx), one_smul]
      · simp [hd0 x hx]
    have hf : MemSobolevOn μ v K k fun x => d x (w x) := by
      simpa only [hdw] using hk.clm_apply hK hd
    have hχw : MemLp (fun x => χ x • w x) 2 μ :=
      hw.smul (hχ.continuous.memLp_top_of_hasCompactSupport hχs μ) (r := 2)
    have hw0 : ∀ x ∉ K, χ x • w x = 0 := fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hx (hχK hm)]
    refine ⟨K, hK, hKU, hχK, IsWeakImage.memSobolevOn_succ (a := a') (B := B') (G := G') hK hδ hc
      ha' hab (fun i j => (((adjointMap F).contDiff.comp ((ha' i).of_le (by simp))).clm_comp
        ((ha' j).of_le (by simp)))) (fun i j => (hG' i j).of_le (by simp)) hBG
      (fun x hx p => ?_) ?_ hχw hw0 hf⟩
    · have h1 := hone x hx
      have hxt : x ∈ tsupport η := subset_tsupport _ (by simp [h1])
      simpa [G', h1] using hcpos x ⟨hx, hxt⟩ p
    intro ψ hψ hψs
    have hψ' : ContDiff ℝ ∞ fun x => χ x • ψ x := hχ.smul hψ
    have h0 := h _ hψ' hχs.smul_right ((tsupport_smul_subset_left _ _).trans hχU)
    have hbd : Integrable (fun x => ⟪ψ x, d x (w x)⟫) μ :=
      integrable_inner_test hψ.continuous hψs hf.memLp_and_eq_zero.1
    have hq : ∀ i, Integrable (fun x => ⟪fderiv ℝ ψ x (v i), a' i x (χ x • w x)⟫ +
        ⟪ψ x, fderiv ℝ (a' i) x (v i) (χ x • w x)⟫) μ := fun i =>
      (integrable_inner_test (contDiff_fderiv_apply hψ _).continuous (hψs.fderiv_apply ℝ _)
        (memLp_clm_apply hK (ha' i).continuous hχw hw0)).add
      (integrable_inner_test hψ.continuous hψs
        (memLp_clm_apply hK (contDiff_fderiv_apply (ha' i) _).continuous hχw hw0))
    have hr : ∀ i, Integrable (fun x => ⟪fderiv ℝ (fun y => χ y • ψ y) x (v i), a i x (w x)⟫) μ :=
      by
      intro i
      refine (integrable_inner_test (contDiff_fderiv_apply hψ' (v i)).continuous
        (hχs.smul_right.fderiv_apply ℝ _) (memLp_clm_apply hK (ha' i).continuous
          hk.memLp_and_eq_zero.1 hk.memLp_and_eq_zero.2)).congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ tsupport χ
      · simp [a', hηK x (hχK hx), hone₁ x (hW₁ hx)]
      · beta_reduce
        rw [fderiv_of_notMem_tsupport ℝ (f := fun y => χ y • ψ y)
          fun hm => hx (tsupport_smul_subset_left χ ψ hm)]
        simp
    have hpt : ∀ x, ⟪ψ x, d x (w x)⟫ =
        ((∑ i, ⟪fderiv ℝ (fun y => χ y • ψ y) x (v i), a i x (w x)⟫) +
          ⟪χ x • ψ x, b x (w x)⟫) -
        ∑ i, (⟪fderiv ℝ ψ x (v i), a' i x (χ x • w x)⟫ +
          ⟪ψ x, fderiv ℝ (a' i) x (v i) (χ x • w x)⟫) := by
      intro x
      by_cases hx : x ∈ tsupport χ
      · rw [fderiv_fun_smul (hχ.differentiable (by simp) x) (hψ.differentiable (by simp) x)]
        simp [d, a', hηK x (hχK hx), inner_add_right, inner_add_left, inner_smul_left,
          inner_smul_right, inner_sum, inner_sub_right, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        ring
      · have hc0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
        rw [fderiv_of_notMem_tsupport ℝ (f := fun y => χ y • ψ y)
          fun hm => hx (tsupport_smul_subset_left χ ψ hm), hd0 x hx]
        simp [hc0]
    have hbi : Integrable (fun x => ⟪χ x • ψ x, b x (w x)⟫) μ := by
      refine ((hbd.add (integrable_finsetSum Finset.univ fun i _ => hq i)).sub
        (integrable_finsetSum Finset.univ fun i _ => hr i)).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, Pi.sub_apply, hpt x]
      ring
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_sub ((integrable_finsetSum Finset.univ fun i _ => hr i).fun_add hbi)
        (integrable_finsetSum Finset.univ fun i _ => hq i),
      integral_add (integrable_finsetSum Finset.univ fun i _ => hr i) hbi,
      integral_finsetSum Finset.univ fun i _ => hr i,
      integral_finsetSum Finset.univ fun i _ => hq i, h0, zero_sub]

end DiracSystem
