/-
Straightening a curve of space where it passes through the horizontal plane.
-/
import Canon.Lemmas.IsotopyExtension.Ambient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Straightening a curve at the horizontal plane

A curve of space passes from below the horizontal plane to above it. If its height has positive
derivative a small horizontal shear, which fixes the plane pointwise, makes it vertical. If it is
tangent to the plane a small smooth push of the heights makes it transverse; the push moves the
plane, but on the curve it agrees with a homeomorphism which moves along the verticals, fixes the
plane and keeps both half spaces.

## Main results

* `FloerAnalysis.MOV.exists_shear_straight`: the shear.
* `FloerAnalysis.MOV.exists_push_transverse`: the push and the homeomorphism.
-/

noncomputable section

open Set Function Metric Filter Topology
open scoped ContDiff

namespace FloerAnalysis.MOV

/-- Space of Euclidean coordinates. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The vertical unit vector. -/
private def up : E3 := EuclideanSpace.single 2 1

/-- The height. -/
private def ht : E3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

/-- The projection onto the plane. -/
private def flat : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - ht.smulRight up

private theorem flat_eq (q : E3) : flat q = q - q 2 • up := rfl

private theorem up_two : up 2 = 1 := by simp [up]

private theorem flat_two (q : E3) : flat q 2 = 0 := by simp [flat_eq, up]

private theorem norm_flat_le (q : E3) : ‖flat q‖ ≤ ‖q‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  fin_cases i <;> simp [flat_eq, up, sq_nonneg]

private theorem norm_le_flat_add (q : E3) : ‖q‖ ≤ ‖flat q‖ + |q 2| := by
  calc ‖q‖ = ‖flat q + q 2 • up‖ := by rw [flat_eq, sub_add_cancel]
    _ ≤ ‖flat q‖ + ‖q 2 • up‖ := norm_add_le _ _
    _ = _ := by simp [norm_smul, up]

private theorem abs_two_le (q : E3) : |q 2| ≤ ‖q‖ :=
  (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le q 2)

/-- A function with positive derivative at a zero has an inverse near it. -/
private theorem exists_inverse {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContDiffOn ℝ ∞ f (Ioo (-δ) δ)) (h0 : f 0 = 0) (hd : 0 < deriv f 0) :
    ∃ (δ' ε : ℝ) (k : ℝ → ℝ), 0 < δ' ∧ δ' ≤ δ ∧ 0 < ε ∧ ContDiffOn ℝ ∞ k (Ioo (-ε) ε) ∧
      StrictMonoOn f (Ioo (-δ') δ') ∧ ∀ a ∈ Ioo (-ε) ε, k a ∈ Ioo (-δ') δ' ∧ f (k a) = a := by
  have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hopen : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  have hdc : ContinuousAt (deriv f) 0 :=
    ((hf.deriv_of_isOpen hopen (m := 0) (by simp)).continuousOn).continuousAt
      (hopen.mem_nhds h0mem)
  obtain ⟨d, hd0, hdpos⟩ := Metric.eventually_nhds_iff.1 (hdc.eventually (eventually_gt_nhds hd))
  set δ' := min d δ with hδ'
  have hδ'0 : 0 < δ' := lt_min hd0 hδ
  have hsub : Ioo (-δ') δ' ⊆ Ioo (-δ) δ :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  have hpos : ∀ t ∈ Ioo (-δ') δ', 0 < deriv f t := fun t ht => hdpos (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_lt.2 ht).trans_le (min_le_left _ _))
  have hmono : StrictMonoOn f (Ioo (-δ') δ') :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) (hf.continuousOn.mono hsub)
      (by rw [interior_Ioo]; exact hpos)
  set ε := min (f (δ' / 2)) (-f (-(δ' / 2))) with hε
  have hm1 : δ' / 2 ∈ Ioo (-δ') δ' := ⟨by linarith, by linarith⟩
  have hm2 : -(δ' / 2) ∈ Ioo (-δ') δ' := ⟨by linarith, by linarith⟩
  have hm0 : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨by linarith, hδ'0⟩
  have h1 : 0 < f (δ' / 2) := h0 ▸ hmono hm0 hm1 (by linarith)
  have h2 : f (-(δ' / 2)) < 0 := h0 ▸ hmono hm2 hm0 (by linarith)
  have hex : ∀ a ∈ Ioo (-ε) ε, ∃ t ∈ Ioo (-δ') δ', f t = a := fun a ha => by
    obtain ⟨t, ht, hfa⟩ := intermediate_value_Icc (a := -(δ' / 2)) (b := δ' / 2) (by linarith)
      (hf.continuousOn.mono ((Icc_subset_Ioo (by linarith) (by linarith)).trans hsub))
      (show a ∈ Icc (f (-(δ' / 2))) (f (δ' / 2)) from
        ⟨by linarith [ha.1, min_le_right (f (δ' / 2)) (-f (-(δ' / 2)))],
          by linarith [ha.2, min_le_left (f (δ' / 2)) (-f (-(δ' / 2)))]⟩)
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, hfa⟩
  choose! k hk hfk using hex
  refine ⟨δ', ε, k, hδ'0, min_le_right _ _, lt_min h1 (by linarith), fun a ha => ?_, hmono,
    fun a ha => ⟨hk a ha, hfk a ha⟩⟩
  refine ContDiffAt.contDiffWithinAt ?_
  have hat : ContDiffAt ℝ ∞ f (k a) := hf.contDiffAt (hopen.mem_nhds (hsub (hk a ha)))
  have hder := (hat.hasStrictDerivAt (by simp)).hasDerivAt
  let F' : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (deriv f (k a)) (hpos _ (hk a ha)).ne')
  have hF : HasFDerivAt f (F' : ℝ →L[ℝ] ℝ) (k a) := by
    refine (hasDerivAt_iff_hasFDerivAt.1 hder).congr_fderiv ?_
    ext; simp [F']
  have hinv := hat.to_localInverse hF (by simp)
  rw [hfk a ha] at hinv
  refine hinv.congr_of_eventuallyEq ?_
  have hli : hat.localInverse hF (by simp) a = k a := by
    exact (congrArg _ (hfk a ha).symm).trans (hat.localInverse_apply_image hF (by simp))
  have hright : ∀ᶠ b in 𝓝 a, f (hat.localInverse hF (by simp) b) = b := by
    have := hat.hasStrictFDerivAt' hF (by simp) |>.eventually_right_inverse
    rw [hfk a ha] at this
    exact this
  have hmem : ∀ᶠ b in 𝓝 a, hat.localInverse hF (by simp) b ∈ Ioo (-δ') δ' :=
    hinv.continuousAt.eventually (isOpen_Ioo.mem_nhds (by rw [hli]; exact hk a ha))
  filter_upwards [hright, hmem, isOpen_Ioo.mem_nhds ha] with b hb hb' hbε
  exact hmono.injOn (hk b hbε) hb' ((hfk b hbε).trans hb.symm)

/-- A horizontal displacement whose horizontal derivative is small has, added to the identity, a
smooth inverse. -/
private theorem exists_inverse_shear {g : E3 → E3} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (h2 : ∀ q, g q 2 = 0)
    (hsmall : ∀ q v, ‖fderiv ℝ g q (flat v)‖ ≤ 1 / 4 * ‖v‖) :
    ∃ k : E3 → E3, ContDiff ℝ ∞ k ∧ LeftInverse k (fun q => q + g q) ∧
      RightInverse k (fun q => q + g q) := by
  obtain ⟨B, hB⟩ := (hs.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  set L : ℝ := 4 * max B 0 + 1 with hL
  have hLpos : 0 < L := by positivity
  let S : E3 →L[ℝ] E3 := flat + L • ht.smulRight up
  let S' : E3 →L[ℝ] E3 := flat + L⁻¹ • ht.smulRight up
  have hS : ∀ (c : ℝ) q, (flat + c • ht.smulRight up : E3 →L[ℝ] E3) q = flat q + (c * q 2) • up :=
    fun c q => by simp [ht, smul_smul]
  have hflat : ∀ (c : ℝ) q, flat (flat q + c • up) = flat q ∧ (flat q + c • up) 2 = c := fun c q =>
    ⟨by ext i; fin_cases i <;> simp [flat_eq, up], by simp [flat_two, up]⟩
  have hSS' : ∀ q, S (S' q) = q := fun q => by
    simp only [S, S', hS, (hflat _ q).1, (hflat _ q).2]
    rw [← mul_assoc, mul_inv_cancel₀ hLpos.ne', one_mul, flat_eq, sub_add_cancel]
  have hS'S : ∀ q, S' (S q) = q := fun q => by
    simp only [S, S', hS, (hflat _ q).1, (hflat _ q).2]
    rw [← mul_assoc, inv_mul_cancel₀ hLpos.ne', one_mul, flat_eq, sub_add_cancel]
  have hgflat : ∀ q, flat (g q) = g q := fun q => by rw [flat_eq, h2, zero_smul, sub_zero]
  obtain ⟨K, hK, hKl, hKr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
    (g := fun q => g (S' q)) (hg.comp S'.contDiff) (c := 1 / 2) (by norm_num) fun q => by
      rw [← NNReal.coe_le_coe, coe_nnnorm]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      change ‖fderiv ℝ (g ∘ S') q v‖ ≤ _
      rw [fderiv_comp q (hg.differentiable (by simp) _) S'.differentiableAt, S'.fderiv]
      have e : (fderiv ℝ g (S' q)).comp S' v =
          fderiv ℝ g (S' q) (flat v) + (L⁻¹ * v 2) • fderiv ℝ g (S' q) up := by
        rw [ContinuousLinearMap.comp_apply, ← map_smul, ← map_add]
        exact congrArg _ (hS _ v)
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖fderiv ℝ g (S' q) up‖ ≤ max B 0 := by
        refine ((fderiv ℝ g (S' q)).le_opNorm up).trans ?_
        simp [up, (hB _).trans (le_max_left _ _)]
      have h3 : ‖(L⁻¹ * v 2) • fderiv ℝ g (S' q) up‖ ≤ 1 / 4 * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hLpos)]
        calc L⁻¹ * |v 2| * ‖fderiv ℝ g (S' q) up‖ ≤ L⁻¹ * ‖v‖ * max B 0 := by
              gcongr
              exact abs_two_le v
          _ ≤ 1 / 4 * ‖v‖ := by
              rw [mul_comm L⁻¹, mul_assoc, mul_comm (1 / 4)]
              gcongr
              rw [inv_mul_le_iff₀ hLpos, hL]
              linarith
      have := hsmall (S' q) v
      norm_num at this h3 ⊢
      linarith
  refine ⟨fun q => S' (K (S q)), S'.contDiff.comp (hK.comp S.contDiff), fun q => ?_, fun q => ?_⟩
  · have hgS : S (g q) = g q := by
      simp only [S, hS, hgflat, h2, mul_zero, zero_smul, add_zero]
    have e : S (q + g q) = S q + g (S' (S q)) := by rw [map_add, hgS, hS'S]
    show S' (K (S (q + g q))) = q
    rw [e, hKl (S q), hS'S]
  · show S' (K (S q)) + g (S' (K (S q))) = q
    have hgS' : ∀ p, S' (g p) = g p := fun p => by
      simp only [S', hS, hgflat, h2, mul_zero, zero_smul, add_zero]
    rw [← hgS' (S' (K (S q))), ← map_add]
    exact (congrArg S' (hKr (S q))).trans (hS'S q)

/-- **The shear.** A curve through the origin whose height has positive derivative there becomes
vertical near the origin by a horizontal shear which fixes the plane and moves only a small
ball. -/
theorem exists_shear_straight {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ)
    (hγ : ContDiffOn ℝ ∞ γ (Ioo (-δ) δ)) (h0 : γ 0 = 0)
    (hd : 0 < deriv (fun t => γ t 2) 0) :
    ∃ (δ' R₀ : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ 0 < R₀ ∧ ∀ R ∈ Ioc 0 R₀,
      ∃ (h : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        0 < r ∧ ContDiff ℝ ∞ h ∧
        (∀ s, ∃ k, ContDiff ℝ ∞ k ∧ LeftInverse k (fun q => h (s, q)) ∧
          RightInverse k (fun q => h (s, q))) ∧
        (∀ q, h (0, q) = q) ∧ (∀ s, ∀ q ∉ closedBall 0 R, h (s, q) = q) ∧
        (∀ q, h (1, q) 2 = q 2) ∧ (∀ q, q 2 = 0 → h (1, q) = q) ∧
        (∀ t ∈ Ioo (-δ') δ', ‖h (1, γ t)‖ < r →
          h (1, γ t) = γ t 2 • EuclideanSpace.single 2 1) ∧
        ∀ z : ℝ, |z| < r →
          ∃ t ∈ Ioo (-δ') δ', h (1, γ t) = z • EuclideanSpace.single 2 1 := by
  have hf : ContDiffOn ℝ ∞ (fun t => γ t 2) (Ioo (-δ) δ) := ht.contDiff.comp_contDiffOn hγ
  obtain ⟨δ', ε, k, hδ', hδδ, hε, hk, hmono, hfk⟩ := exists_inverse hδ hf (by simp [h0]) hd
  set V : ℝ → E3 := fun z => γ (k z) - z • up with hVdef
  have hV : ContDiffOn ℝ ∞ V (Ioo (-ε) ε) :=
    (hγ.comp hk fun z hz =>
      Ioo_subset_Ioo (neg_le_neg hδδ) hδδ (hfk z hz).1).sub (contDiffOn_id.smul contDiffOn_const)
  have hV2 : ∀ z ∈ Ioo (-ε) ε, V z 2 = 0 := fun z hz => by
    simp [hVdef, (hfk z hz).2, up]
  have hk0 : k 0 = 0 := hmono.injOn (hfk 0 ⟨by linarith, hε⟩).1 ⟨by linarith, hδ'⟩
    (by rw [(hfk 0 ⟨by linarith, hε⟩).2]; simp [h0])
  have hV0 : V 0 = 0 := by simp [hVdef, hk0, h0]
  obtain ⟨L, hLset, hL⟩ := (hV.contDiffAt (isOpen_Ioo.mem_nhds
    (⟨by linarith, hε⟩ : (0 : ℝ) ∈ Ioo (-ε) ε))).of_le (m := 1) (by simp) |>.exists_lipschitzOnWith
  obtain ⟨e₁, he₁, he₁L⟩ := Metric.mem_nhds_iff.1 hL.1
  refine ⟨δ', min e₁ ε, hδ', hδδ, lt_min he₁ hε, fun R hR => ?_⟩
  have hLbd : ∀ z, |z| < e₁ → ‖V z‖ ≤ (L : ℝ) * |z| := fun z hz => by
    have := hL.2.dist_le_mul z (he₁L (by simpa using hz)) 0 (he₁L (mem_ball_self he₁))
    simpa [hV0, Real.dist_eq, dist_eq_norm] using this
  let ρ : ContDiffBump (0 : E3) := ⟨R / 4, R / 2, by linarith [hR.1], by linarith [hR.1]⟩
  obtain ⟨C, hC⟩ := ((ρ.hasCompactSupport).fderiv ℝ).exists_bound_of_continuous
    ((ρ.contDiff (n := ⊤)).continuous_fderiv (by simp))
  set η : ℝ := min (R / 2) (1 / (4 * (max C 0 + 1) * ((L : ℝ) + 1))) with hη
  have hη0 : 0 < η := lt_min (half_pos hR.1) (by positivity)
  have hηR : η ≤ R / 2 := min_le_left _ _
  have hηe : η < e₁ ∧ η < ε := by
    constructor <;> linarith [hR.1, hR.2.trans (min_le_left e₁ ε), hR.2.trans (min_le_right e₁ ε)]
  let β : ContDiffBump (0 : ℝ) := ⟨η / 2, η, by linarith, by linarith⟩
  set B : ℝ → E3 := fun z => β z • V z with hBdef
  have hB : ContDiff ℝ ∞ B := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : |z| ≤ η
    · exact β.contDiff.contDiffAt.smul (hV.contDiffAt (isOpen_Ioo.mem_nhds
        (abs_lt.1 (hz.trans_lt hηe.2))))
    · refine (contDiffAt_const (c := (0 : E3))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds (not_le.1 hz)]
        with b (hb : η < |b|)
      simp [hBdef, β.zero_of_le_dist (x := b) (by simpa using hb.le)]
  have hBbd : ∀ z, ‖B z‖ ≤ L * η ∧ B z 2 = 0 := fun z => by
    by_cases hz : |z| ≤ η
    · refine ⟨?_, ?_⟩
      · rw [hBdef, norm_smul, Real.norm_of_nonneg β.nonneg]
        calc β z * ‖V z‖ ≤ 1 * (L * η) := mul_le_mul β.le_one
              ((hLbd z (hz.trans_lt hηe.1)).trans (by gcongr)) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
      · simp [hBdef, hV2 z (abs_lt.1 (hz.trans_lt hηe.2))]
    · have : B z = 0 := by
        simp [hBdef, β.zero_of_le_dist (x := z) (by simpa using (not_le.1 hz).le)]
      rw [this]
      exact ⟨by simpa using mul_nonneg L.coe_nonneg hη0.le, rfl⟩
  set g₀ : E3 → E3 := fun q => -(ρ (flat q) • B (q 2)) with hg₀
  set τ : ℝ → ℝ := fun s => Real.smoothTransition s with hτ
  have hτb : ∀ s, 0 ≤ τ s ∧ τ s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hg₀s : ContDiff ℝ ∞ g₀ :=
    ((ρ.contDiff.comp flat.contDiff).smul (hB.comp ht.contDiff)).neg
  have hsupp : ∀ q, q ∉ closedBall (0 : E3) R → g₀ q = 0 := fun q hq => by
    rw [mem_closedBall_zero_iff, not_le] at hq
    by_cases h1 : R / 2 ≤ ‖flat q‖
    · simp [hg₀, ρ.zero_of_le_dist (x := flat q) (by simpa using h1)]
    · have : η ≤ |q 2| := by linarith [norm_le_flat_add q]
      simp [hg₀, hBdef, β.zero_of_le_dist (x := q 2) (by simpa using this)]
  have hg2 : ∀ q, g₀ q 2 = 0 := fun q => by simp [hg₀, (hBbd _).2]
  have hsmall : ∀ q v, ‖fderiv ℝ g₀ q (flat v)‖ ≤ 1 / 4 * ‖v‖ := fun q v => by
    have hd1 : HasFDerivAt (fun q => ρ (flat q)) ((fderiv ℝ ρ (flat q)).comp flat) q :=
      ((ρ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp q flat.hasFDerivAt
    have hd2 : HasFDerivAt (fun q : E3 => B (q 2)) ((fderiv ℝ B (q 2)).comp ht) q :=
      (hB.differentiable (by simp) _).hasFDerivAt.comp q ht.hasFDerivAt
    have hh : ht (flat v) = 0 := flat_two v
    have hff : flat (flat v) = flat v := by rw [flat_eq, flat_two, zero_smul, sub_zero]
    rw [show fderiv ℝ g₀ q = _ from ((hd1.smul hd2).neg).fderiv]
    simp only [neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, hh, hff, map_zero, smul_zero, zero_add, norm_neg, norm_smul]
    calc ‖fderiv ℝ ρ (flat q) (flat v)‖ * ‖B (q 2)‖ ≤ (max C 0 + 1) * ‖v‖ * (((L : ℝ) + 1) * η) := by
          refine mul_le_mul ?_ ((hBbd _).1.trans (by gcongr; linarith)) (norm_nonneg _)
            (by positivity)
          refine ((fderiv ℝ ρ (flat q)).le_opNorm _).trans ?_
          gcongr
          · linarith [hC (flat q), le_max_left C 0]
          · exact norm_flat_le v
      _ ≤ (max C 0 + 1) * ‖v‖ * (((L : ℝ) + 1) * (1 / (4 * (max C 0 + 1) * ((L : ℝ) + 1)))) := by
          gcongr
          exact min_le_right _ _
      _ = 1 / 4 * ‖v‖ := by
          have : max C 0 + 1 ≠ 0 := by positivity
          field_simp
  set r : ℝ := min (η / 2) (R / 4) / ((L : ℝ) + 1) with hr
  have hm : 0 < min (η / 2) (R / 4) := lt_min (half_pos hη0) (by linarith [hR.1])
  have hrle : r ≤ min (η / 2) (R / 4) := div_le_self hm.le (by linarith [L.coe_nonneg])
  have hr0 : 0 < r := div_pos hm (by linarith [L.coe_nonneg])
  have hh1 : τ 1 = 1 ∧ τ 0 = 0 := ⟨Real.smoothTransition.one, Real.smoothTransition.zero⟩
  have hval : ∀ q, |q 2| < r → ‖flat q‖ ≤ (L : ℝ) * r →
      q + τ 1 • g₀ q = q - V (q 2) := fun q h2 h3 => by
    have hρ : ρ (flat q) = 1 := ρ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      have : ((L : ℝ) + 1) * r = min (η / 2) (R / 4) := by
        rw [hr]; field_simp
      show ‖flat q‖ ≤ R / 4
      nlinarith [min_le_right (η / 2) (R / 4), hr0])
    have hβ : β (q 2) = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      show |q 2| ≤ η / 2
      linarith [min_le_left (η / 2) (R / 4)])
    simp [hg₀, hBdef, hρ, hβ, hh1.1, sub_eq_add_neg]
  have hon : ∀ t ∈ Ioo (-δ') δ', |γ t 2| < r →
      γ t + τ 1 • g₀ (γ t) = γ t 2 • up := fun t ht' hz => by
    have hzε : γ t 2 ∈ Ioo (-ε) ε :=
      abs_lt.1 (hz.trans_le (hrle.trans (by linarith [min_le_left (η / 2) (R / 4), hηe.2])))
    have hkz : k (γ t 2) = t := hmono.injOn (hfk _ hzε).1 ht' (hfk _ hzε).2
    have hγV : flat (γ t) = V (γ t 2) := by simp [hVdef, hkz, flat_eq]
    rw [hval _ hz ?_, ← hγV, flat_eq, sub_sub_cancel]
    rw [hγV]
    refine (hLbd _ (hz.trans_le (hrle.trans ?_))).trans (by gcongr)
    linarith [min_le_left (η / 2) (R / 4), hηe.1]
  refine ⟨fun p => p.2 + τ p.1 • g₀ p.2, r, hr0, contDiff_snd.add
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hg₀s.comp contDiff_snd)),
    fun s => ?_, fun q => by simp [hh1.2], fun s q hq => by simp [hsupp q hq],
    fun q => by simp [hg2], fun q hq => by simp [hg₀, hBdef, hq, hV0], fun t ht' hn => ?_,
    fun z hz => ?_⟩
  · refine exists_inverse_shear (g := fun q => τ s • g₀ q) (hg₀s.const_smul _) ?_
      (fun q => by simp [hg2]) fun q v => ?_
    · exact HasCompactSupport.intro (isCompact_closedBall 0 R) fun q hq => by simp [hsupp q hq]
    · rw [fderiv_fun_const_smul (hg₀s.differentiable (by simp) q), smul_apply, norm_smul,
        Real.norm_of_nonneg (hτb s).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hτb s).2).trans (hsmall q v)
  · refine hon t ht' ?_
    refine lt_of_le_of_lt ?_ hn
    refine le_of_eq_of_le ?_ (abs_two_le _)
    simp [hg2]
  · have hzε : z ∈ Ioo (-ε) ε :=
      abs_lt.1 (hz.trans_le (hrle.trans (by linarith [min_le_left (η / 2) (R / 4), hηe.2])))
    refine ⟨k z, (hfk z hzε).1, ?_⟩
    have h2 := (hfk z hzε).2
    show γ (k z) + τ 1 • g₀ (γ (k z)) = z • up
    rw [hon (k z) (hfk z hzε).1 (by rw [h2]; exact hz), h2]

/-- The weight with which the height `z` follows a move of the height `a` to another one, within
the heights of absolute value `A`. -/
private def follow (A a z : ℝ) : ℝ := max 0 (min 1 (min (z / a) ((A - |z|) / (A - |a|))))

private theorem follow_mem (A a z : ℝ) : 0 ≤ follow A a z ∧ follow A a z ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem follow_zero_right (A a : ℝ) : follow A a 0 = 0 := by
  rw [follow, zero_div]
  exact max_eq_left (le_trans (min_le_right _ _) (min_le_left _ _))

/-- The moved height, for positive heights. -/
private theorem follow_cases {A a z : ℝ} (ha : 0 < a) (haA : a < A) :
    (z ≤ 0 → follow A a z = 0) ∧ (A ≤ |z| → follow A a z = 0) ∧
    (0 ≤ z → z ≤ a → follow A a z = z / a) ∧
    (a ≤ z → z ≤ A → follow A a z = (A - z) / (A - a)) := by
  have hA : 0 < A - a := by linarith
  have hab : A - |a| = A - a := by rw [abs_of_pos ha]
  refine ⟨fun hz => ?_, fun hz => ?_, fun hz hza => ?_, fun hz hzA => ?_⟩
  · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
      (div_nonpos_of_nonpos_of_nonneg hz ha.le)))
  · refine max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
    rw [hab]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
  · have h1 : z / a ≤ 1 := (div_le_one ha).2 hza
    have h2 : 1 ≤ (A - |z|) / (A - |a|) := by
      rw [hab, le_div_iff₀ hA, abs_of_nonneg hz]; linarith
    rw [follow, min_eq_left (h1.trans h2), min_eq_right h1, max_eq_right (div_nonneg hz ha.le)]
  · have h1 : (A - |z|) / (A - |a|) = (A - z) / (A - a) := by
      rw [hab, abs_of_nonneg (ha.le.trans hz)]
    have h2 : (A - z) / (A - a) ≤ 1 := (div_le_one hA).2 (by linarith)
    have h3 : 1 ≤ z / a := (one_le_div ha).2 hz
    rw [follow, h1, min_eq_right (h2.trans h3), min_eq_right h2,
      max_eq_right (div_nonneg (by linarith) hA.le)]

private theorem follow_neg (A a z : ℝ) : follow A (-a) (-z) = follow A a z := by
  simp [follow, neg_div_neg_eq]

/-- Moving the height `a` by `d` and back is the identity, and keeps the signs. -/
private theorem follow_follow {A a d : ℝ} (h : d = 0 ∨
    (0 < a * (a + d) ∧ |a| < A ∧ |a + d| < A)) (z : ℝ) :
    (z + d * follow A a z) + -d * follow A (a + d) (z + d * follow A a z) = z ∧
      (z + d * follow A a z ≤ 0 ↔ z ≤ 0) ∧ (0 ≤ z + d * follow A a z ↔ 0 ≤ z) ∧
      (A ≤ |z| → d * follow A a z = 0) := by
  rcases h with rfl | ⟨hpos, ha, hb⟩
  · simp
  wlog hap : 0 < a generalizing a d z
  · have ha0 : a < 0 := lt_of_le_of_ne (not_lt.1 hap) fun e => by simp [e] at hpos
    obtain ⟨h1, h2, h3, h4⟩ := this (a := -a) (d := -d) (-z) (by nlinarith) (by rwa [abs_neg])
      (by rwa [← neg_add, abs_neg]) (neg_pos.2 ha0)
    rw [follow_neg, neg_mul, ← neg_add, ← neg_add, follow_neg] at h1
    rw [follow_neg, neg_mul, ← neg_add] at h2 h3
    rw [follow_neg, neg_mul, abs_neg] at h4
    exact ⟨by linarith,
      ⟨fun h => neg_nonneg.1 (h3.1 (neg_nonneg.2 h)), fun h => neg_nonneg.1 (h3.2 (neg_nonneg.2 h))⟩,
      ⟨fun h => neg_nonpos.1 (h2.1 (neg_nonpos.2 h)), fun h => neg_nonpos.1 (h2.2 (neg_nonpos.2 h))⟩,
      fun hz => by linarith [h4 hz]⟩
  have hbp : 0 < a + d := (mul_pos_iff_of_pos_left hap).1 hpos
  rw [abs_of_pos hap] at ha
  rw [abs_of_pos hbp] at hb
  obtain ⟨f1, f2, f3, f4⟩ := follow_cases (z := z) hap ha
  have g := fun w => follow_cases (z := w) hbp hb
  rcases le_or_gt z 0 with hz | hz
  · rw [f1 hz]
    simp [(g z).1 hz]
  rcases le_or_gt z a with hza | hza
  · rw [f3 hz.le hza]
    have hw : z + d * (z / a) = (a + d) * (z / a) := by field_simp
    have h0 : 0 < z / a := div_pos hz hap
    have h1 : z / a ≤ 1 := (div_le_one hap).2 hza
    rw [hw, (g _).2.2.1 (mul_nonneg hbp.le h0.le) (mul_le_of_le_one_right hbp.le h1),
      mul_div_cancel_left₀ _ hbp.ne']
    refine ⟨by field_simp; ring, iff_of_false (not_le.2 (mul_pos hbp h0)) (not_le.2 hz),
      iff_of_true (mul_pos hbp h0).le hz.le, fun hA => ?_⟩
    rw [abs_of_pos hz] at hA
    linarith
  rcases le_or_gt z A with hzA | hzA
  · rw [f4 hza.le hzA]
    set l := (A - z) / (A - a) with hl
    have hAa : 0 < A - a := by linarith
    have hz' : z = A - l * (A - a) := by rw [hl, div_mul_cancel₀ _ hAa.ne', sub_sub_cancel]
    have hw : z + d * l = A - l * (A - (a + d)) := by rw [hz']; ring
    have h0 : 0 ≤ l := div_nonneg (by linarith) hAa.le
    have h1 : l ≤ 1 := (div_le_one hAa).2 (by linarith)
    have hA' : 0 < A - (a + d) := by linarith
    have hwlo : a + d ≤ A - l * (A - (a + d)) := by nlinarith
    have hwhi : A - l * (A - (a + d)) ≤ A := by nlinarith
    rw [hw, (g _).2.2.2 hwlo hwhi, sub_sub_cancel, mul_div_cancel_right₀ _ hA'.ne']
    refine ⟨by rw [hz']; ring, iff_of_false (not_le.2 (hbp.trans_le hwlo)) (not_le.2 hz),
      iff_of_true (hbp.le.trans hwlo) hz.le, fun hA => ?_⟩
    rw [abs_of_pos hz] at hA
    rw [hl, le_antisymm hzA hA, sub_self, zero_div, mul_zero]
  · have hA : A ≤ |z| := by rw [abs_of_pos hz]; linarith
    rw [f2 hA]
    simp [(g z).2.1 hA]

/-- Moving the heights over the plane: a homeomorphism which moves along the verticals, fixes the
plane and carries the height `a` to `a + d` over each point. -/
private theorem exists_homeomorph_follow {A : ℝ} {a d : E3 → ℝ} (ha : Continuous a)
    (hd : Continuous d) (haf : ∀ q, a (flat q) = a q) (hdf : ∀ q, d (flat q) = d q)
    (h : ∀ q, d q = 0 ∨ (0 < a q * (a q + d q) ∧ |a q| < A ∧ |a q + d q| < A)) :
    ∃ T : E3 ≃ₜ E3, (∀ q, T q = q + (d q * follow A (a q) (q 2)) • up) ∧
      (∀ q, T q 2 ≤ 0 ↔ q 2 ≤ 0) ∧ (∀ q, 0 ≤ T q 2 ↔ 0 ≤ q 2) ∧
      ∀ q, A ≤ |q 2| → T q = q := by
  have hinv : ∀ (q : E3) (c : ℝ) (f : E3 → ℝ), (∀ q, f (flat q) = f q) → f (q + c • up) = f q :=
    fun q c f hf => by
      rw [← hf, ← hf q, flat_eq, flat_eq]
      congr 1
      ext i; fin_cases i <;> simp [up]
  have hcont : ∀ a d : E3 → ℝ, Continuous a → Continuous d →
      (∀ q, d q = 0 ∨ (0 < a q * (a q + d q) ∧ |a q| < A ∧ |a q + d q| < A)) →
      Continuous fun q : E3 => q + (d q * follow A (a q) (q 2)) • up := by
    intro a d ha hd h
    suffices hw : Continuous fun q : E3 => d q * follow A (a q) (q 2) from
      continuous_id.add (hw.smul continuous_const)
    refine continuous_iff_continuousAt.2 fun q => ?_
    by_cases hdq : d q = 0
    · have h0 : d q * follow A (a q) (q 2) = 0 := by rw [hdq, zero_mul]
      rw [ContinuousAt, h0]
      refine squeeze_zero_norm (fun p => ?_) (by simpa [hdq] using hd.norm.tendsto q)
      rw [norm_mul, Real.norm_of_nonneg (follow_mem _ _ _).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (follow_mem _ _ _).2
    · obtain ⟨hp, hA, -⟩ := (h q).resolve_left hdq
      have hz : ContinuousAt (fun p : E3 => p 2) q := (PiLp.continuous_apply 2 _ 2).continuousAt
      refine hd.continuousAt.mul (continuousAt_const.max (continuousAt_const.min
        ((hz.div ha.continuousAt fun e => by simp [e] at hp).min
          ((continuousAt_const.sub hz.abs).div (continuousAt_const.sub ha.continuousAt.abs) ?_))))
      exact (sub_pos.2 hA).ne'
  have h' : ∀ q, -d q = 0 ∨ (0 < (a q + d q) * ((a q + d q) + -d q) ∧ |a q + d q| < A ∧
      |(a q + d q) + -d q| < A) := fun q => (h q).imp (fun e => by rw [e, neg_zero])
    fun e => by rw [add_neg_cancel_right]; exact ⟨by rw [mul_comm]; exact e.1, e.2.2, e.2.1⟩
  have two : ∀ (q : E3) (c : ℝ), (q + c • up) 2 = q 2 + c := fun q c => by simp [up]
  let T : E3 ≃ₜ E3 :=
    { toFun := fun q => q + (d q * follow A (a q) (q 2)) • up
      invFun := fun q => q + (-d q * follow A (a q + d q) (q 2)) • up
      left_inv := fun q => by
        dsimp only
        rw [hinv q _ d hdf, hinv q _ a haf, two, add_assoc, ← add_smul]
        have := (follow_follow (h q) (q 2)).1
        rw [show d q * follow A (a q) (q 2) + -d q * follow A (a q + d q)
          (q 2 + d q * follow A (a q) (q 2)) = 0 by linarith, zero_smul, add_zero]
      right_inv := fun q => by
        dsimp only
        rw [hinv q _ d hdf, hinv q _ a haf, two, add_assoc, ← add_smul]
        have := (follow_follow (h' q) (q 2)).1
        rw [neg_neg, add_neg_cancel_right] at this
        rw [show -d q * follow A (a q + d q) (q 2) + d q * follow A (a q)
          (q 2 + -d q * follow A (a q + d q) (q 2)) = 0 by linarith, zero_smul, add_zero]
      continuous_toFun := hcont a d ha hd h
      continuous_invFun := hcont _ _ (ha.add hd) hd.neg h' }
  have hT : ∀ q, T q = q + (d q * follow A (a q) (q 2)) • up := fun q => rfl
  refine ⟨T, hT, fun q => ?_, fun q => ?_, fun q hq => ?_⟩
  · rw [hT, two]; exact (follow_follow (h q) (q 2)).2.1
  · rw [hT, two]; exact (follow_follow (h q) (q 2)).2.2.1
  · rw [hT, (follow_follow (h q) (q 2)).2.2.2 hq, zero_smul, add_zero]

/-- **The push.** A curve through the origin which goes from below the plane to above it, tangent
to the plane, becomes transverse to it by a small push of the heights, and on the curve the push
agrees with a homeomorphism which fixes the plane and keeps the half spaces. -/
theorem exists_push_transverse {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {δ : ℝ} (hδ : 0 < δ)
    (hγ : ContDiffOn ℝ ∞ γ (Ioo (-δ) δ)) (h0 : γ 0 = 0) (hne : deriv γ 0 ≠ 0)
    (hd : deriv (fun t => γ t 2) 0 = 0)
    (hsign : ∀ t ∈ Ioo (-δ) δ, t ≠ 0 → 0 < t * γ t 2) :
    ∃ (δ' R₀ : ℝ), 0 < δ' ∧ δ' ≤ δ ∧ 0 < R₀ ∧ ∀ R ∈ Ioc 0 R₀,
      ∃ (h : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (T : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)),
        ContDiff ℝ ∞ h ∧
        (∀ s, ∃ k, ContDiff ℝ ∞ k ∧ LeftInverse k (fun q => h (s, q)) ∧
          RightInverse k (fun q => h (s, q))) ∧
        (∀ q, h (0, q) = q) ∧ (∀ s, ∀ q ∉ closedBall 0 R, h (s, q) = q) ∧
        (∀ q ∉ closedBall 0 R, T q = q) ∧ (∀ q, q 2 = 0 → T q = q) ∧
        (∀ q, T q 2 ≤ 0 ↔ q 2 ≤ 0) ∧ (∀ q, 0 ≤ T q 2 ↔ 0 ≤ q 2) ∧
        (∀ t ∈ Ioo (-δ') δ', T (γ t) = h (1, γ t)) ∧
        0 < deriv (fun t => h (1, γ t) 2) 0 := by
  have hd0 : DifferentiableAt ℝ γ 0 :=
    (hγ.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
  set v : E3 := deriv γ 0 with hv
  have hv2 : v 2 = 0 := by
    rw [← hd]
    exact (ht.hasFDerivAt.comp_hasDerivAt 0 hd0.hasDerivAt).deriv.symm
  have hfv : flat v = v := by rw [flat_eq, hv2, zero_smul, sub_zero]
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hne
  set l : E3 →L[ℝ] ℝ := (‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).comp flat with hldef
  have hlflat : ∀ q, l (flat q) = l q := fun q => by
    have : flat (flat q) = flat q := by rw [flat_eq, flat_two, zero_smul, sub_zero]
    simp [hldef, this]
  have hlv : l v = 1 := by
    simp only [hldef, smul_apply, ContinuousLinearMap.comp_apply, hfv, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul]
    exact inv_mul_cancel₀ (by positivity)
  have hld : HasDerivAt (fun t => l (γ t)) 1 0 :=
    (l.hasFDerivAt.comp_hasDerivAt 0 hd0.hasDerivAt).congr_deriv hlv
  obtain ⟨δ', ε₀, k, hδ', hδδ, hε₀, hk, hmono, hfk⟩ :=
    exists_inverse hδ (l.contDiff.comp_contDiffOn hγ) (by simp [h0])
      (hld.deriv.symm ▸ one_pos)
  have hsub : Ioo (-δ') δ' ⊆ Ioo (-δ) δ := Ioo_subset_Ioo (neg_le_neg hδδ) hδδ
  set a₀ := ε₀ / 2 with ha₀
  have ha₀0 : 0 < a₀ := half_pos hε₀
  set cl : ℝ → ℝ := fun x => max (-a₀) (min a₀ x) with hcl
  have hclm : ∀ x, cl x ∈ Ioo (-ε₀) ε₀ := fun x =>
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _),
      (max_le (by linarith) (min_le_left _ _)).trans_lt (by linarith)⟩
  have hcle : ∀ x, |x| ≤ a₀ → cl x = x := fun x hx => by
    rw [hcl]
    simp only
    rw [min_eq_right (abs_le.1 hx).2, max_eq_right (abs_le.1 hx).1]
  have hclc : Continuous cl := by fun_prop
  set Γ : ℝ → E3 := fun x => γ (k (cl x)) with hΓ
  have hΓc : Continuous Γ :=
    (hγ.continuousOn.comp hk.continuousOn fun z hz => hsub (hfk z hz).1).comp_continuous hclc hclm
  have hΓl : ∀ x, l (Γ x) = cl x := fun x => (hfk _ (hclm x)).2
  have hΓsign : ∀ x, cl x ≠ 0 → 0 < cl x * Γ x 2 := fun x hx => by
    obtain ⟨hk1, hk2⟩ := hfk _ (hclm x)
    have hm0 : (0 : ℝ) ∈ Ioo (-δ') δ' := ⟨by linarith, hδ'⟩
    have hne : k (cl x) ≠ 0 := fun e => hx (by rw [← hk2, e]; simp [h0])
    have hs := hsign _ (hsub hk1) hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : cl x < 0 := by
        rw [← hk2]
        simpa [h0] using hmono hk1 hm0 hlt
      exact mul_pos_of_neg_of_neg this (neg_of_mul_pos_right hs hlt.le)
    · have : 0 < cl x := by
        rw [← hk2]
        simpa [h0] using hmono hm0 hk1 hgt
      exact mul_pos this (pos_of_mul_pos_right hs hgt.le)
  set L : ℝ := ‖l‖ + 1 with hLdef
  have hL : 0 < L := by positivity
  refine ⟨δ', a₀ / L, hδ', hδδ, div_pos ha₀0 hL, fun R hR => ?_⟩
  set r : ℝ := R / 4 with hrdef
  have hr : 0 < r := by linarith [hR.1]
  have hLr : L * r < a₀ := by
    have : L * R ≤ a₀ := by rw [mul_comm]; exact (le_div_iff₀ hL).1 hR.2
    nlinarith
  have hlle : ∀ q, |l q| ≤ L * ‖q‖ := fun q =>
    (l.le_opNorm q).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  let χ : ContDiffBump (0 : E3) := ⟨r / 2, r, half_pos hr, by linarith⟩
  have hχ0 : ∀ q, r ≤ ‖q‖ → χ q = 0 := fun q hq => χ.zero_of_le_dist (by simpa using hq)
  set g₀ : E3 → E3 := fun q => (χ q * l q) • up with hg₀
  have hg₀s : ContDiff ℝ ∞ g₀ := (χ.contDiff.mul l.contDiff).smul contDiff_const
  have hsupp : ∀ q ∉ closedBall (0 : E3) R, g₀ q = 0 := fun q hq => by
    rw [mem_closedBall_zero_iff, not_le] at hq
    simp [hg₀, hχ0 q (by linarith)]
  obtain ⟨C, hC⟩ := ((HasCompactSupport.intro (isCompact_closedBall (0 : E3) R) hsupp).fderiv
    ℝ).exists_bound_of_continuous (hg₀s.continuous_fderiv (by simp))
  set e : ℝ := min (1 / (2 * L)) (1 / (2 * (max C 0 + 1))) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  have heL : e * L ≤ 1 / 2 := by
    calc e * L ≤ 1 / (2 * L) * L := by gcongr; exact min_le_left _ _
      _ = 1 / 2 := by field_simp
  -- the homeomorphism
  set c : ℝ → ℝ := fun x => e * (χ (Γ x) * cl x) with hc
  have hcc : Continuous c := continuous_const.mul ((χ.continuous.comp hΓc).mul hclc)
  set τ : E3 → ℝ := fun q => max 0 (1 - ‖flat q - flat (Γ (l q))‖ / r) with hτ
  have hflat2 : ∀ q, flat (flat q) = flat q := fun q => by
    rw [flat_eq, flat_two, zero_smul, sub_zero]
  have hτf : ∀ q, τ (flat q) = τ q := fun q => by simp only [hτ, hlflat, hflat2]
  have hτm : ∀ q, 0 ≤ τ q ∧ τ q ≤ 1 := fun q =>
    ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (by positivity))⟩
  have hcne : ∀ x, c x ≠ 0 → ‖Γ x‖ < r ∧ |c x| ≤ r / 2 ∧ 0 < cl x * c x := fun x hx => by
    have h1 : χ (Γ x) ≠ 0 := fun e0 => hx (by simp [hc, e0])
    have h2 : cl x ≠ 0 := fun e0 => hx (by simp [hc, e0])
    have hn : ‖Γ x‖ < r := not_le.1 fun hle => h1 (hχ0 _ hle)
    have hcl' : |cl x| ≤ L * r := by
      rw [← hΓl]
      exact (hlle _).trans (mul_le_mul_of_nonneg_left hn.le hL.le)
    refine ⟨hn, ?_, ?_⟩
    · rw [hc, abs_mul, abs_mul, abs_of_pos he0, abs_of_nonneg χ.nonneg]
      calc e * (χ (Γ x) * |cl x|) ≤ e * (1 * (L * r)) := by
            gcongr
            exact χ.le_one
        _ = e * L * r := by ring
        _ ≤ r / 2 := by nlinarith
    · rw [show cl x * c x = e * χ (Γ x) * (cl x * cl x) by simp only [hc]; ring]
      exact mul_pos (mul_pos he0 (lt_of_le_of_ne χ.nonneg (Ne.symm h1))) (mul_self_pos.2 h2)
  obtain ⟨T, hT, hT1, hT2, hTA⟩ := exists_homeomorph_follow (A := 2 * r)
    (a := fun q => Γ (l q) 2) (d := fun q => τ q * c (l q))
    ((PiLp.continuous_apply 2 _ 2).comp (hΓc.comp l.continuous))
    ((continuous_const.max (continuous_const.sub ((flat.continuous.sub
      (flat.continuous.comp (hΓc.comp l.continuous))).norm.div_const r))).mul
      (hcc.comp l.continuous))
    (fun q => by simp only [hlflat]) (fun q => by simp only [hlflat, hτf]) fun q => by
      by_cases h : τ q * c (l q) = 0
      · exact Or.inl h
      obtain ⟨hn, hcr, hpos⟩ := hcne (l q) fun e0 => h (by rw [e0, mul_zero])
      have hne : cl (l q) ≠ 0 := fun e0 => by simp [e0] at hpos
      have hG := hΓsign _ hne
      have hGr : |Γ (l q) 2| < r := (abs_two_le _).trans_lt hn
      have htc : |τ q * c (l q)| ≤ r / 2 := by
        rw [abs_mul, abs_of_nonneg (hτm q).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hτm q).2).trans hcr
      have hGc : 0 ≤ Γ (l q) 2 * (τ q * c (l q)) := by
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact mul_nonneg_of_nonpos_of_nonpos (neg_of_mul_pos_right hG h'.le).le
            (mul_nonpos_of_nonneg_of_nonpos (hτm q).1 (neg_of_mul_pos_right hpos h'.le).le)
        · exact mul_nonneg (pos_of_mul_pos_right hG h'.le).le
            (mul_nonneg (hτm q).1 (pos_of_mul_pos_right hpos h'.le).le)
      have hG0 : Γ (l q) 2 ≠ 0 := fun e0 => by simp [e0] at hG
      exact Or.inr ⟨by nlinarith [mul_self_pos.2 hG0], by linarith,
        (abs_add_le _ _).trans_lt (by linarith)⟩
  have hTball : ∀ q ∉ closedBall (0 : E3) R, T q = q := fun q hq => by
    rw [mem_closedBall_zero_iff, not_le] at hq
    rcases le_or_gt (2 * r) |q 2| with h | h
    · exact hTA q h
    rw [hT]
    suffices h' : τ q * c (l q) = 0 by simp [h']
    by_contra hne
    obtain ⟨hn, -, -⟩ := hcne (l q) fun e0 => hne (by rw [e0, mul_zero])
    have hlt : ‖flat q - flat (Γ (l q))‖ < r := by
      by_contra! hle
      refine hne ?_
      have : τ q = 0 := max_eq_left (sub_nonpos.2 ((one_le_div hr).2 hle))
      rw [this, zero_mul]
    linarith [norm_le_flat_add q, norm_flat_le (Γ (l q)),
      norm_le_norm_sub_add (flat q) (flat (Γ (l q)))]
  set s₀ : ℝ → ℝ := fun s => Real.smoothTransition s * e with hs₀
  have hkey : ∀ t ∈ Ioo (-δ') δ', T (γ t) = γ t + e • g₀ (γ t) := fun t ht' => by
    rw [hT]
    congr 1
    rw [hg₀, smul_smul]
    congr 1
    by_cases hx : |l (γ t)| ≤ a₀
    · have hm : l (γ t) ∈ Ioo (-ε₀) ε₀ := abs_lt.1 (hx.trans_lt (by linarith))
      have hkt : k (l (γ t)) = t := hmono.injOn (hfk _ hm).1 ht' (hfk _ hm).2
      have hΓt : Γ (l (γ t)) = γ t := by simp only [hΓ, hcle _ hx, hkt]
      have hτ1 : τ (γ t) = 1 := by simp [hτ, hΓt]
      rw [hτ1, one_mul, hΓt, hc]
      simp only [hΓt, hcle _ hx]
      by_cases hct : χ (γ t) * l (γ t) = 0
      · simp [hct]
      · have hne : γ t 2 ≠ 0 := fun e0 => by
          have : cl (l (γ t)) ≠ 0 := by
            rw [hcle _ hx]; exact right_ne_zero_of_mul hct
          simpa [hΓt, e0] using hΓsign _ this
        have hn : ‖γ t‖ < r := not_le.1 fun hle => hct (by rw [hχ0 _ hle, zero_mul])
        have hf : follow (2 * r) (γ t 2) (γ t 2) = 1 := by
          have hz := (abs_two_le (γ t)).trans_lt hn
          rw [follow, div_self hne, div_self (by linarith : (2 * r - |γ t 2|) ≠ 0), min_self,
            min_self, max_eq_right zero_le_one]
        rw [hf, mul_one]
    · have hbig : r ≤ ‖γ t‖ := by
        by_contra! hlt
        refine hx ((hlle _).trans ?_)
        nlinarith
      have hc0 : c (l (γ t)) = 0 := by
        by_contra hne
        obtain ⟨hn, -, -⟩ := hcne _ hne
        have : |cl (l (γ t))| < a₀ := by
          rw [← hΓl]
          exact lt_of_le_of_lt ((hlle _).trans (mul_le_mul_of_nonneg_left hn.le hL.le)) hLr
        rw [hcl] at this
        simp only at this
        rw [not_le] at hx
        rcases lt_abs.1 hx with h' | h'
        · rw [min_eq_left h'.le, max_eq_right (by linarith), abs_of_pos ha₀0] at this
          exact lt_irrefl _ this
        · rw [min_eq_right (by linarith), max_eq_left (by linarith), abs_neg,
            abs_of_pos ha₀0] at this
          exact lt_irrefl _ this
      rw [hc0, hχ0 _ hbig]
      simp
  refine ⟨fun p => p.2 + s₀ p.1 • g₀ p.2, T, contDiff_snd.add
    (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).smul
      (hg₀s.comp contDiff_snd)), fun s => ?_, fun q => by simp [hs₀],
    fun s q hq => by simp [hsupp q hq], hTball, fun q hq => ?_, hT1, hT2, fun t ht' => ?_, ?_⟩
  · obtain ⟨K, hK, hKl, hKr⟩ := IsotopyExtension.exists_contDiff_inverse_id_add (n := ∞) (by simp)
      (g := fun q => s₀ s • g₀ q) (hg₀s.const_smul _) (c := 1 / 2) (by norm_num) fun q => by
        rw [← NNReal.coe_le_coe, coe_nnnorm,
          fderiv_fun_const_smul (hg₀s.differentiable (by simp) q), norm_smul,
          Real.norm_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg s) he0.le)]
        calc s₀ s * ‖fderiv ℝ g₀ q‖ ≤ 1 * (1 / (2 * (max C 0 + 1))) * (max C 0 + 1) :=
              mul_le_mul (mul_le_mul (Real.smoothTransition.le_one s) (min_le_right _ _) he0.le
                zero_le_one) (by linarith [hC q, le_max_left C 0]) (norm_nonneg _) (by positivity)
          _ = _ := by
              have : max C 0 + 1 ≠ 0 := by positivity
              field_simp
              norm_num
    exact ⟨K, hK, hKl, hKr⟩
  · rw [hT, hq, follow_zero_right]
    simp
  · simp [hs₀, hkey t ht']
  · have hev : (fun t => (γ t + s₀ 1 • g₀ (γ t)) 2) =ᶠ[𝓝 0] fun t => γ t 2 + e * l (γ t) := by
      have hc0 : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ closedBall (0 : E3) (r / 2) :=
        hd0.continuousAt.eventually_mem (by rw [h0]; exact closedBall_mem_nhds _ (half_pos hr))
      filter_upwards [hc0] with t ht'
      simp [hs₀, hg₀, χ.one_of_mem_closedBall ht', up]
    show 0 < deriv (fun t => (γ t + s₀ 1 • g₀ (γ t)) 2) 0
    rw [hev.deriv_eq]
    have hder := ((ht.hasFDerivAt.comp_hasDerivAt 0 hd0.hasDerivAt).add (hld.const_mul e)).deriv
    exact lt_of_lt_of_eq (by simp [ht, ← hv, hv2, he0]) hder.symm

end FloerAnalysis.MOV

end
