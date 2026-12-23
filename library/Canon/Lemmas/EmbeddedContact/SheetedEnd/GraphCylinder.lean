/-
Complex graphs over half-cylinders are holomorphic half-cylinders.
-/
import Canon.Lemmas.EmbeddedContact.Ends.AngleLimit
import Canon.Lemmas.EmbeddedContact.SheetedEnd.BaseStructure
import Canon.Lemmas.EmbeddedContact.SheetedEnd.CylinderCoordinate

/-!
# Graphs over half-cylinders

A function on a half-cylinder whose graph is complex and which tends to zero is a sheet of a
holomorphic half-cylinder: far out the base has a holomorphic coordinate for the structure of the
graph, and the angle in this coordinate converges.

## Main result

* `EmbeddedContact.Ends.exists_isHalfCylinder_of_slope`: the half-cylinder.
-/

open Complex Filter Function Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {s₀ : ℝ}

/-- On a complex slope the structure is that of the base. -/
theorem IsFibredTube.apply_of_isComplexSlope (hK : IsFibredTube K) {p : ℝ × ℂ} {L : ℝ × ℝ →L[ℝ] ℂ}
    (hL : IsComplexSlope K p L) (a : ℂ) : K p (a.re, a.im, L (a.re, a.im)) =
      ((baseStructure K p a).re, (baseStructure K p a).im,
        L ((baseStructure K p a).re, (baseStructure K p a).im)) := by
  obtain ⟨w, hw⟩ := hL (a.re, a.im)
  have h1 := hK.base_eq p (a.re, a.im, L (a.re, a.im))
  rw [hw, re_add_im] at h1
  rw [hw, ← h1]
  simp

/-- The structure of the base is near the standard one. -/
theorem IsFibredTube.exists_norm_baseStructure_sub_le (hK : IsFibredTube K) : ∃ ε > 0, ∃ C, 0 ≤ C ∧
    ∀ (θ : ℝ) (z v : ℂ), ‖z‖ ≤ ε → ‖baseStructure K (θ, z) v - I * v‖ ≤ C * ‖z‖ * ‖v‖ := by
  obtain ⟨ε, hε, C, hC, h⟩ := hK.exists_norm_sub_le_mul
  refine ⟨ε, hε, 2 * C, by positivity, fun θ z v hz => ?_⟩
  have h1 : baseStructure K (θ, z) v - I * v = ((K (θ, z) - K (θ, 0)) (v.re, v.im, 0)).1 +
      ((K (θ, z) - K (θ, 0)) (v.re, v.im, 0)).2.1 * I := by
    rw [baseStructure_apply, sub_apply, hK.apply_zero]
    apply Complex.ext <;> simp
  set q := (K (θ, z) - K (θ, 0)) (v.re, v.im, 0)
  have h2 : ‖((v.re, v.im, 0) : ℝ × ℝ × ℂ)‖ ≤ ‖v‖ := by
    simp [Prod.norm_def, abs_re_le_norm, abs_im_le_norm]
  have h3 : ‖q‖ ≤ C * ‖z‖ * ‖v‖ := ContinuousLinearMap.le_of_opNorm_le_of_le _ (h θ z hz) h2
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real]
  linarith [norm_fst_le q, (norm_fst_le q.2).trans (norm_snd_le q)]

private theorem exists_of_eventually {X : Type*} {φ : X → ℝ} {P : X → Prop}
    (h : ∀ᶠ w in comap φ atTop, P w) : ∃ s, ∀ w, s < φ w → P w := by
  obtain ⟨s, hs⟩ := eventually_atTop.1 (eventually_comap.1 h)
  exact ⟨s, fun w hw => hs _ hw.le w rfl⟩

private theorem tendsto_equivRealProd :
    Tendsto equivRealProdCLM (comap re atTop) (comap Prod.fst atTop) :=
  tendsto_comap_iff.2 tendsto_comap

/-- A function on a half-cylinder that tends to zero agrees far out with one on the cylinder. -/
private theorem exists_extension {f : ℝ × ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f {x | s₀ < x.1})
    (hp : ∀ s t, s₀ < s → f (s, t + 1) = f (s, t)) (h0 : Tendsto f (comap Prod.fst atTop) (𝓝 0))
    {b : ℝ} (hb : 0 < b) : ∃ S, s₀ < S ∧ ∃ F : ℂ → ℂ, ContDiff ℝ ∞ F ∧
      (∀ w, F (w + I) = F w) ∧ (∀ w, ‖F w‖ ≤ b) ∧ Tendsto F (comap re atTop) (𝓝 0) ∧
      ∀ w, S < w.re → F w = f (equivRealProdCLM w) := by
  obtain ⟨S, hS⟩ := exists_of_eventually
    ((tendsto_zero_iff_norm_tendsto_zero.1 h0).eventually (ge_mem_nhds hb))
  obtain ⟨S', hS', hSs⟩ : ∃ S', S ≤ S' ∧ s₀ < S' := ⟨max S (s₀ + 1), le_max_left _ _,
    (lt_add_one s₀).trans_le (le_max_right _ _)⟩
  set F : ℂ → ℂ := fun w => Real.smoothTransition (w.re - S') • f (equivRealProdCLM w) with hF
  have hF0 (w : ℂ) (h : w.re ≤ S') : F w = 0 := by
    rw [hF]
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h), zero_smul]
  have hle (w : ℂ) : ‖F w‖ ≤ ‖f (equivRealProdCLM w)‖ := by
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  refine ⟨S' + 1, by linarith, F, contDiff_iff_contDiffAt.2 fun w => ?_, fun w => ?_, fun w => ?_,
    squeeze_zero_norm hle (tendsto_zero_iff_norm_tendsto_zero.1 (h0.comp tendsto_equivRealProd)),
    fun w hw => ?_⟩
  · rcases lt_or_ge s₀ w.re with h | h
    · exact ((Real.smoothTransition.contDiff.comp
        (reCLM.contDiff.sub contDiff_const)).contDiffAt).smul ((hf.contDiffAt ((isOpen_lt
          continuous_const continuous_fst).mem_nhds h)).comp w equivRealProdCLM.contDiff.contDiffAt)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds (h.trans_lt hSs)]
        with y hy
      exact hF0 y (le_of_lt hy)
  · rcases lt_or_ge s₀ w.re with h | h
    · simpa [hF] using Or.inl (hp w.re w.im h)
    · rw [hF0 w (h.trans hSs.le), hF0 _ (by simpa using h.trans hSs.le)]
  · rcases le_or_gt w.re S' with h | h
    · rw [hF0 w h, norm_zero]
      exact hb.le
    · exact (hle w).trans (hS _ (hS'.trans_lt h))
  · rw [hF]
    dsimp only
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]

/-- **Graphs over half-cylinders** are holomorphic half-cylinders. -/
theorem exists_isHalfCylinder_of_slope (hK : IsFibredTube K)
    (hn : Injective (loopOperator hK.isSymmetricLoop)) {f : ℝ × ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f {x | s₀ < x.1}) (hp : ∀ s t, s₀ < s → f (s, t + 1) = f (s, t))
    (h0 : Tendsto f (comap Prod.fst atTop) (𝓝 0))
    (hL : ∀ x : ℝ × ℝ, s₀ < x.1 → IsComplexSlope K (x.2, f x) (fderiv ℝ f x)) :
    ∃ s₁ u, IsHalfCylinder K s₁ u ∧ IsSheet u f ∧ InjOn u {z | s₁ < z.1} := by
  let E : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  obtain ⟨η, hη, C, hC, hKC⟩ := hK.exists_norm_baseStructure_sub_le
  obtain ⟨b, hb, hbη, hbC⟩ : ∃ b > 0, b ≤ η ∧ C * b ≤ 1 / 2 := by
    refine ⟨min η (1 / (2 * (C + 1))), by positivity, min_le_left _ _,
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hC).trans ?_⟩
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  obtain ⟨S, hS, F, hF, hFp, hFn, hF0, hFf⟩ := exists_extension hf hp h0 hb
  obtain ⟨g, hg, hgb, hga, hgJ, hgt, hgn⟩ := exists_cylinder_coordinate
    (c := fun w => baseStructure K (w.im, F w))
    (hK.contDiff_baseStructure.comp (imCLM.contDiff.prodMk hF)) (fun w => by
      ext v
      simp [baseStructure_apply, hFp, hK.periodic]) (fun w => hK.baseStructure_apply_apply _)
    (fun w v => by
      refine (hKC _ _ _ ((hFn w).trans hbη)).trans ?_
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (hFn w) hC).trans hbC)
        (norm_nonneg v)) (fun ε hε => by
      have h1 := (tendsto_zero_iff_norm_tendsto_zero.1 hF0).const_mul C
      rw [mul_zero] at h1
      filter_upwards [h1.eventually (ge_mem_nhds hε)] with w hw v
      exact (hKC _ _ _ ((hFn w).trans hbη)).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg v)))
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, ∀ w, s₁ < w.re → S < (g w).re := exists_of_eventually
    (hgt ▸ preimage_mem_comap (Ioi_mem_atTop S))
  set u : ℝ × ℝ → ℝ × ℝ × ℂ := fun z =>
    ((g (E.symm z)).re, (g (E.symm z)).im, f (E (g (E.symm z)))) with hu
  have hEs (z : ℝ × ℝ) : E.symm z = z.1 + z.2 * I := equivRealProdCLM_symm_apply z
  have hre (z : ℝ × ℝ) (hz : s₁ < z.1) : S < (E (g (E.symm z))).1 := hs₁ _ (by simpa [hEs] using hz)
  have hfat (z : ℝ × ℝ) (hz : s₁ < z.1) : ContDiffAt ℝ ∞ f (E (g (E.symm z))) :=
    hf.contDiffAt ((isOpen_lt continuous_const continuous_fst).mem_nhds (hS.trans (hre z hz)))
  have hgE : ContDiff ℝ ∞ fun z => g (E.symm z) := hg.comp E.symm.contDiff
  have hcd : ContDiffOn ℝ ∞ u {z | s₁ < z.1} := fun z hz =>
    ((reCLM.contDiff.comp hgE).contDiffAt.prodMk ((imCLM.contDiff.comp hgE).contDiffAt.prodMk
      ((hfat z hz).comp z (E.contDiff.comp hgE).contDiffAt))).contDiffWithinAt
  have hol (z : ℝ × ℝ) (hz : s₁ < z.1) :
      fderiv ℝ u z (1, 0) + K (u z).2 (fderiv ℝ u z (0, 1)) = 0 := by
    have h1 := (hg.differentiable (by simp) (E.symm z)).hasFDerivAt.comp z E.symm.hasFDerivAt
    have h2 : HasFDerivAt (fun z => f (E (g (E.symm z)))) _ z :=
      ((hfat z hz).differentiableAt (by simp)).hasFDerivAt.comp z (E.hasFDerivAt.comp z h1)
    have h3 (v : ℝ × ℝ) : fderiv ℝ u z v = ((fderiv ℝ g (E.symm z) (E.symm v)).re,
        (fderiv ℝ g (E.symm z) (E.symm v)).im, fderiv ℝ f (E (g (E.symm z)))
          (E (fderiv ℝ g (E.symm z) (E.symm v)))) :=
      DFunLike.congr_fun ((reCLM.hasFDerivAt.comp z h1).prodMk
        ((imCLM.hasFDerivAt.comp z h1).prodMk h2)).fderiv v
    have h4 : E.symm (1, 0) = 1 := by simp [hEs]
    have h5 : E.symm (0, 1) = I := by simp [hEs]
    have h6 := hK.apply_of_isComplexSlope (hL _ (hS.trans (hre z hz))) (fderiv ℝ g (E.symm z) I)
    have h7 := hgJ (E.symm z) 1
    rw [mul_one, hFf _ (hre z hz)] at h7
    have h8 : baseStructure K ((E (g (E.symm z))).2, f (E (g (E.symm z))))
        (fderiv ℝ g (E.symm z) I) = -fderiv ℝ g (E.symm z) 1 := by
      rw [h7]
      exact hK.baseStructure_apply_apply _ _
    rw [h8] at h6
    rw [h3, h3, h4, h5]
    refine (congrArg _ h6).trans ?_
    rw [show (((-fderiv ℝ g (E.symm z) 1).re, (-fderiv ℝ g (E.symm z) 1).im) : ℝ × ℝ) =
      -E (fderiv ℝ g (E.symm z) 1) from rfl, map_neg]
    simp
  have hadd (s t : ℝ) (hs : s₁ < s) : u (s, t + 1) = u (s, t) + (0, 1, 0) := by
    have h1 : E.symm (s, t + 1) = E.symm (s, t) + (1 : ℤ) * I := by
      simp [hEs]
      ring
    have h2 := hp _ (E (g (E.symm (s, t)))).2 (hS.trans (hre (s, t) hs))
    have h3 : E (g (E.symm (s, t)) + (1 : ℤ) * I) =
        ((E (g (E.symm (s, t)))).1, (E (g (E.symm (s, t)))).2 + 1) := by
      simp [E]
    simp only [hu, h1, hga, h3, h2]
    simp
  have hEt : Tendsto E.symm (comap Prod.fst atTop) (comap re atTop) :=
    tendsto_comap_iff.2 (by simpa [hEs, Function.comp_def] using tendsto_comap)
  have ht0 : Tendsto (fun z => (u z).2.2) (comap Prod.fst atTop) (𝓝 0) :=
    h0.comp (tendsto_comap_iff.2 ((hgt ▸ tendsto_comap).comp hEt))
  obtain ⟨θ, hθ⟩ := hK.exists_tendsto_angle hn hcd hol hadd ht0 (fun L ε hε => by
    obtain ⟨s₂, hs₂⟩ := exists_of_eventually (hgn (L + 1) ε hε)
    filter_upwards [eventually_ge_atTop s₂] with S' hS' z z' hz hz' hzz
    have h1 := hs₂ (E.symm z) (by simpa [hEs] using hS'.trans_lt hz)
      (↑(z'.1 - z.1) + ↑(Int.fract (z'.2 - z.2)) * I) (by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rwa [norm_real, Real.norm_eq_abs, abs_sub_comm]
        · rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le)
    have h2 : E.symm z' = E.symm z + (↑(z'.1 - z.1) + ↑(Int.fract (z'.2 - z.2)) * I) +
        (⌊z'.2 - z.2⌋ : ℤ) * I := by
      rw [hEs, hEs, Int.fract]
      push_cast
      ring
    rw [abs_sub_comm]
    refine (le_of_eq_of_le (congrArg _ ?_) (abs_im_le_norm _)).trans h1
    simp only [hu, h2, hga]
    simp
    linarith [Int.fract_add_floor (z'.2 - z.2)])
  have hsh : Tendsto (· + ((0, -θ) : ℝ × ℝ)) (comap Prod.fst atTop) (comap Prod.fst atTop) :=
    tendsto_comap_iff.2 (by simpa [Function.comp_def] using tendsto_comap)
  refine ⟨s₁, fun z => u (z + (0, -θ)), ⟨?_, ?_, ?_, ?_⟩, ⟨⟨s₀, hp⟩, .of_forall fun _ => rfl, ?_⟩,
    ?_⟩
  · exact hcd.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz => by
      simpa using hz
  · intro z hz
    rw [fderiv_comp_add_right]
    exact hol _ (by simpa using hz)
  · intro s t hs
    rw [← hadd _ _ (by simpa using hs)]
    congr 2
    simp
    ring
  · have h1 := (hθ.comp hsh).sub_const θ
    rw [sub_self] at h1
    refine (h1.congr fun z => ?_).prodMk_nhds (ht0.comp hsh)
    simp
    ring
  · intro s₂
    obtain ⟨s₃, hs₃⟩ : ∃ s₃, ∀ w, s₃ < (g w).re → s₂ < w.re := exists_of_eventually
      (hgt ▸ preimage_mem_comap (Ioi_mem_atTop s₂))
    filter_upwards [preimage_mem_comap (Ioi_mem_atTop s₃)] with y hy
    obtain ⟨w, hw⟩ := hgb.surjective (E.symm y)
    refine ⟨E w - (0, -θ), ?_, ?_⟩
    · have h1 := hs₃ w (by simpa [hw, hEs] using hy)
      simpa [E] using h1
    · simp only [hu, sub_add_cancel, E.symm_apply_apply, hw, E.apply_symm_apply]
      simp [hEs]
  · intro z _ z' _ h
    have h1 : g (E.symm (z + (0, -θ))) = g (E.symm (z' + (0, -θ))) :=
      Complex.ext (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
    exact add_right_cancel (E.symm.injective (hgb.injective h1))

end EmbeddedContact.Ends
