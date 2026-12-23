/-
The zero sets of a smooth family of functions with regular zeros are isotopic.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Evolution
import Mathlib.Analysis.ODE.Gronwall

/-!
# Isotopies of zero sets

If the functions of a smooth family have regular zeros and change only in a compact set, then the
zero set of the first function is carried to the zero set of the last one by an isotopy that is the
identity off a compact set.

## Main results

* `ZeroSetIsotopy.exists_isotopy`: the isotopy.
* `ZeroSetIsotopy.exists_homeomorph_image_eq`: two sets that are such zero sets in an open set and
  agree off it.
* `ZeroSetIsotopy.exists_homeomorph_image_eq_of_segment`: the same for a segment of functions.
-/

open Function Set Topology
open scoped ContDiff

noncomputable section

namespace ZeroSetIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The gradient of a linear form in the coordinates of a basis. -/
def gradient (L : E →L[ℝ] ℝ) : E :=
  ∑ i, L (Module.finBasis ℝ E i) • Module.finBasis ℝ E i

theorem apply_gradient (L : E →L[ℝ] ℝ) :
    L (gradient L) = ∑ i, L (Module.finBasis ℝ E i) ^ 2 := by
  simp only [gradient, map_sum, map_smul, smul_eq_mul, sq]

theorem apply_gradient_pos {L : E →L[ℝ] ℝ} (hL : L ≠ 0) : 0 < L (gradient L) := by
  rw [apply_gradient]
  refine (Finset.sum_nonneg fun i _ => sq_nonneg _).lt_of_ne fun h => hL ?_
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h.symm
  refine ContinuousLinearMap.coe_injective ((Module.finBasis ℝ E).ext fun i => ?_)
  simpa using h0 i (Finset.mem_univ i)

theorem apply_gradient_nonneg (L : E →L[ℝ] ℝ) : 0 ≤ L (gradient L) := by
  rw [apply_gradient]
  positivity

theorem contDiffOn_gradient {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {L : P → E →L[ℝ] ℝ} {V : Set P} (hL : ContDiffOn ℝ ∞ L V) :
    ContDiffOn ℝ ∞ (fun x => gradient (L x)) V :=
  ContDiffOn.sum fun _ _ => (hL.clm_apply contDiffOn_const).smul contDiffOn_const

/-- A function whose derivative is bounded by a multiple of it has a zero at the time `0` exactly if
it has one at each later time up to `1`. -/
theorem eq_zero_iff {u u' : ℝ → ℝ} (hu : ∀ r, HasDerivAt u (u' r) r) {M : ℝ}
    (hM : ∀ r ∈ Icc (0 : ℝ) 1, ‖u' r‖ ≤ M * ‖u r‖) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    u s = 0 ↔ u 0 = 0 := by
  constructor <;> intro h
  · have h1 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f := fun r => u (s - r))
      (f' := fun r => -u' (s - r)) (K := M) (a := 0) (b := s)
      (fun r _ => ((hu (s - r)).comp_const_sub s r).continuousAt.continuousWithinAt)
      (fun r _ => ((hu (s - r)).comp_const_sub s r).hasDerivWithinAt) (by simpa using h)
      (fun r hr => by
        rw [norm_neg]
        exact hM (s - r) ⟨by linarith [hr.2], by linarith [hr.1, hs.2]⟩) s ⟨hs.1, le_rfl⟩
    simpa using h1
  · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := M) (a := 0) (b := s)
      (fun r _ => (hu r).continuousAt.continuousWithinAt) (fun r _ => (hu r).hasDerivWithinAt) h
      (fun r hr => hM r ⟨hr.1, hr.2.le.trans hs.2⟩) s ⟨hs.1, le_rfl⟩

/-- **Isotopies of zero sets.**  If the functions of a smooth family on an open set have regular
zeros and change only in a compact set, then an isotopy with compact support in the open set carries
the zeros of the first function to those of each other one. -/
theorem exists_isotopy {F : ℝ × E → ℝ} {K U : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (s, p) = 0 → fderiv ℝ (fun q => F (s, q)) p ≠ 0)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, p ∉ K → F (s, p) = F (0, p)) :
    ∃ (H G : ℝ → E → E) (C : Set E), ContDiff ℝ ∞ (uncurry H) ∧ ContDiff ℝ ∞ (uncurry G) ∧
      IsCompact C ∧ C ⊆ U ∧ (∀ s, ∀ p ∉ C, H s p = p) ∧
      (∀ s p, G s (H s p) = p ∧ H s (G s p) = p) ∧ (∀ p, H 0 p = p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, F (s, H s p) = 0 ↔ F (0, p) = 0 := by
  have hV : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hDF : ContDiffOn ℝ ∞ (fderiv ℝ F) (univ ×ˢ U) := hF.fderiv_of_isOpen hV (by simp)
  let T : ℝ × E → ℝ := fun x => fderiv ℝ F x (1, 0)
  let D : ℝ × E → E →L[ℝ] ℝ := fun x => (fderiv ℝ F x).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hT : ContDiffOn ℝ ∞ T (univ ×ˢ U) := hDF.clm_apply contDiffOn_const
  have hD : ContDiffOn ℝ ∞ D (univ ×ˢ U) := hDF.clm_comp contDiffOn_const
  let N : ℝ × E → ℝ := fun x => D x (gradient (D x)) + F x ^ 2
  have hN : ContDiffOn ℝ ∞ N (univ ×ˢ U) :=
    (hD.clm_apply (contDiffOn_gradient hD)).add (hF.pow 2)
  have hFd : ∀ s, ∀ p ∈ U, HasFDerivAt F (fderiv ℝ F (s, p)) (s, p) := fun s p hp =>
    ((hF.contDiffAt (hV.mem_nhds ⟨mem_univ s, hp⟩)).differentiableAt (by simp)).hasFDerivAt
  have hDp : ∀ s, ∀ p ∈ U, fderiv ℝ (fun q => F (s, q)) p = D (s, p) := fun s p hp =>
    ((hFd s p hp).comp p (hasFDerivAt_prodMk_right s p)).fderiv
  have hNpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, 0 < N (s, p) := fun s hs p hp => by
    by_cases h0 : F (s, p) = 0
    · have h := hreg s hs p hp h0
      rw [hDp s p (hKU hp)] at h
      simpa [N, h0] using apply_gradient_pos h
    · exact add_pos_of_nonneg_of_pos (apply_gradient_nonneg _) (by positivity)
  let W : Set (ℝ × E) := (univ ×ˢ U) ∩ N ⁻¹' {0}ᶜ
  have hW : IsOpen W := hN.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have hKW : Icc (0 : ℝ) 1 ×ˢ K ⊆ W := fun x hx =>
    ⟨⟨mem_univ _, hKU hx.2⟩, (hNpos x.1 hx.1 x.2 hx.2).ne'⟩
  obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := SeidelSmith.exists_cutoff hW (isCompact_Icc.prod hK) hKW
  let Y : ℝ × E → E := fun x => -(T x / N x) • gradient (D x)
  have hY : ContDiffOn ℝ ∞ Y W := ((hT.mono inter_subset_left).div (hN.mono inter_subset_left)
    fun x hx => hx.2).neg.smul (contDiffOn_gradient (hD.mono inter_subset_left))
  have hX := SeidelSmith.contDiff_smul_of_tsupport_subset hW hχ hχW hY
  have hC : IsCompact (Prod.snd '' tsupport χ) := hχc.isCompact.image continuous_snd
  have hX0 : ∀ s, ∀ p ∉ Prod.snd '' tsupport χ, χ (s, p) • Y (s, p) = 0 := fun s p hp => by
    rw [image_eq_zero_of_notMem_tsupport fun h => hp ⟨_, h, rfl⟩, zero_smul]
  obtain ⟨Θ, hΘ, hΘs, hΘd, hΘa⟩ := SeidelSmith.exists_evolution hX hC hX0
  have hCU : Prod.snd '' tsupport χ ⊆ U := image_subset_iff.2 fun x hx => (hχW hx).1.2
  obtain ⟨c, hc⟩ := (hX.of_le (by simp)).lipschitzWith_of_hasCompactSupport hχc.smul_right
    one_ne_zero
  have hfix' : ∀ s, ∀ p ∉ Prod.snd '' tsupport χ, Θ 0 s p = p := fun s p hp => by
    refine congrFun (ODE_solution_unique_univ (v := fun t y => χ (t, y) • Y (t, y)) (K := c)
      (s := fun _ => univ) (f := fun t => Θ 0 t p) (g := fun _ => p) (t₀ := 0) (fun t => ?_)
      (fun t => ⟨hΘd 0 t p, mem_univ _⟩) (fun t => ⟨?_, mem_univ _⟩) (hΘs 0 p)) s
    · have h := hc.comp (LipschitzWith.prodMk_left t)
      rw [mul_one] at h
      exact h.lipschitzOnWith
    · rw [hX0 t p hp]
      exact hasDerivAt_const t p
  have hinj : ∀ s p, Θ s 0 (Θ 0 s p) = p := fun s p => by rw [hΘa, hΘs]
  have hinj' : ∀ s p, Θ 0 s (Θ s 0 p) = p := fun s p => by rw [hΘa, hΘs]
  have hU' : ∀ s, ∀ p ∈ U, Θ 0 s p ∈ U := fun s p hp => by
    by_contra h
    have h1 := hfix' s (Θ 0 s p) fun h' => h (hCU h')
    have h2 := congrArg (Θ s 0) h1
    rw [hinj, hinj] at h2
    exact h (h2.symm ▸ hp)
  refine ⟨fun s => Θ 0 s, fun s => Θ s 0, _, ?_, ?_, hC, hCU, hfix', fun s p => ⟨hinj s p,
    hinj' s p⟩, hΘs 0, fun s hs p hp => ?_⟩
  · exact hΘ.comp (contDiff_const.prodMk contDiff_id)
  · exact hΘ.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  let γ : ℝ → E := fun r => Θ 0 r p
  have hγ : ∀ r, HasDerivAt (fun r => F (r, γ r))
      (T (r, γ r) + D (r, γ r) (χ (r, γ r) • Y (r, γ r))) r := fun r => by
    have h := (hFd r (γ r) (hU' r p hp)).comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hΘd 0 r p))
    refine h.congr_deriv ?_
    rw [show ((1 : ℝ), χ (r, γ r) • Y (r, γ r)) = (1, 0) + (0, χ (r, γ r) • Y (r, γ r)) by simp,
      map_add]
    rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    (f := fun x : ℝ × E => T x * F x / N x) (((hT.continuousOn.mono
      (prod_mono (subset_univ _) hKU)).mul (hF.continuousOn.mono
      (prod_mono (subset_univ _) hKU))).div (hN.continuousOn.mono
      (prod_mono (subset_univ _) hKU)) fun x hx => (hNpos x.1 hx.1 x.2 hx.2).ne')
  refine (eq_zero_iff hγ (M := |M|) (fun r hr => ?_) hs).trans (by simp [γ, hΘs])
  by_cases hrK : γ r ∈ K
  · have h1 := hχ1.self_of_nhdsSet (r, γ r) ⟨hr, hrK⟩
    have h2 := (hNpos r hr _ hrK).ne'
    have h3 : T (r, γ r) + D (r, γ r) (χ (r, γ r) • Y (r, γ r)) =
        T (r, γ r) * F (r, γ r) / N (r, γ r) * F (r, γ r) := by
      rw [h1, one_smul, map_smul, smul_eq_mul]
      field_simp
      simp only [N]
      ring
    rw [h3, norm_mul]
    exact mul_le_mul_of_nonneg_right ((hM (r, γ r) ⟨hr, hrK⟩).trans (le_abs_self M))
      (norm_nonneg _)
  · have h1 : T (r, γ r) = 0 := by
      have h2 : HasDerivAt (fun t => F (t, γ r)) (T (r, γ r)) r :=
        (hFd r (γ r) (hU' r p hp)).comp_hasDerivAt r
          ((hasDerivAt_id r).prodMk (hasDerivAt_const r (γ r)))
      exact (uniqueDiffOn_Icc zero_lt_one r hr).eq_deriv _ h2.hasDerivWithinAt
        ((hasDerivWithinAt_const r _ (F (0, γ r))).congr_of_mem
          (fun t ht => hfix t ht _ (hU' r p hp) hrK) hr)
    simp only [Y, h1, zero_div, neg_zero, zero_smul, smul_zero, map_zero, add_zero, norm_zero]
    positivity

/-- Two sets that agree off an open set `U`, and are in `U` the zero sets of the functions `F (0, ·)`
and `F (1, ·)` of a smooth family with regular zeros that changes only in a compact set, are carried
to each other by a homeomorphism that is the identity off a compact subset of `U`. -/
theorem exists_homeomorph_image_eq {F : ℝ × E → ℝ} {K U : Set E} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (s, p) = 0 → fderiv ℝ (fun q => F (s, q)) p ≠ 0)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ U, p ∉ K → F (s, p) = F (0, p)) {X Y : Set E}
    (hX : ∀ p ∈ U, p ∈ X ↔ F (0, p) = 0) (hY : ∀ p ∈ U, p ∈ Y ↔ F (1, p) = 0)
    (hXY : ∀ p ∉ U, p ∈ X ↔ p ∈ Y) :
    ∃ (h : E ≃ₜ E) (C : Set E), IsCompact C ∧ C ⊆ U ∧ (∀ p ∉ C, h p = p) ∧ h '' X = Y := by
  obtain ⟨H, G, C, hH, hG, hC, hCU, hHC, hHG, -, hHF⟩ := exists_isotopy hU hK hKU hF hreg hfix
  let h : E ≃ₜ E :=
    { toFun := H 1
      invFun := G 1
      left_inv := fun p => (hHG 1 p).1
      right_inv := fun p => (hHG 1 p).2
      continuous_toFun := (hH.comp (contDiff_prodMk_right 1)).continuous
      continuous_invFun := (hG.comp (contDiff_prodMk_right 1)).continuous }
  have hU' : ∀ p, h p ∈ U ↔ p ∈ U := fun p => by
    by_cases hp : p ∈ C
    · refine iff_of_true (by_contra fun h' => ?_) (hCU hp)
      have h1 : h (h p) = h p := hHC 1 (h p) fun h'' => h' (hCU h'')
      exact h' ((h.injective h1).symm ▸ hCU hp)
    · rw [show h p = p from hHC 1 p hp]
  have key : ∀ p, h p ∈ Y ↔ p ∈ X := fun p => by
    by_cases hp : p ∈ U
    · rw [hY _ ((hU' p).2 hp), hX p hp]
      exact hHF 1 ⟨zero_le_one, le_rfl⟩ p hp
    · rw [show h p = p from hHC 1 p fun h' => hp (hCU h'), hXY p hp]
  refine ⟨h, C, hC, hCU, hHC 1, ?_⟩
  ext p
  rw [← h.apply_symm_apply p, key, h.injective.mem_set_image]

/-- Two sets that agree off an open set `U`, and are in `U` the zero sets of smooth functions `f` and
`g` that agree off a compact set, are carried to each other by a homeomorphism that is the identity
off a compact subset of `U`, if the functions between `f` and `g` have regular zeros. -/
theorem exists_homeomorph_image_eq_of_segment {f g : E → ℝ} {K U : Set E} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, (1 - s) * f p + s * g p = 0 →
      (1 - s) • fderiv ℝ f p + s • fderiv ℝ g p ≠ 0)
    (hfix : ∀ p ∈ U, p ∉ K → f p = g p) {X Y : Set E} (hX : ∀ p ∈ U, p ∈ X ↔ f p = 0)
    (hY : ∀ p ∈ U, p ∈ Y ↔ g p = 0) (hXY : ∀ p ∉ U, p ∈ X ↔ p ∈ Y) :
    ∃ (h : E ≃ₜ E) (C : Set E), IsCompact C ∧ C ⊆ U ∧ (∀ p ∉ C, h p = p) ∧ h '' X = Y := by
  have hd : ∀ {u : E → ℝ}, ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ (fun x : ℝ × E => u x.2) (univ ×ˢ U) :=
    fun hu => hu.comp contDiff_snd.contDiffOn fun x hx => hx.2
  refine exists_homeomorph_image_eq (F := fun x => (1 - x.1) * f x.2 + x.1 * g x.2) hU hK hKU
    (((contDiff_const.sub contDiff_fst).contDiffOn.mul (hd hf)).add
      (contDiff_fst.contDiffOn.mul (hd hg))) (fun s hs p hp h0 => ?_) (fun s _ p hp hpK => ?_)
    (fun p hp => by simp [hX p hp]) (fun p hp => by simp [hY p hp]) hXY
  · have h1 : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ g p :=
      (hg.contDiffAt (hU.mem_nhds (hKU hp))).differentiableAt (by simp)
    exact (((h1.hasFDerivAt.const_mul (1 - s)).add (h2.hasFDerivAt.const_mul s)).fderiv).symm ▸
      hreg s hs p hp h0
  · simp only [hfix p hp hpK]
    ring

end ZeroSetIsotopy
