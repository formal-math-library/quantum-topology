/-
Maps to the unit quaternions extend over balls in a three-manifold.
-/
import Canon.HeegaardFloer.SpinClass
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Maps to the unit quaternions on the complement of balls

A smooth map from the boundary of a ball in a three-manifold to the unit quaternions misses a point,
so it can be changed inside the ball into a constant.

## Main results

* `FloerAnalysis.SpinClass.exists_unit_eq_off_balls`: such maps extend over disjoint balls.
-/

open Filter HeegaardFloer.IsGeneratorSpinClass Metric Module Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FloerAnalysis.SpinClass

/-- A smooth map from a sphere to the unit quaternions misses a point. -/
private theorem exists_forall_ne_neg {h : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
    {c : EuclideanSpace ℝ (Fin 3)} {r : ℝ} (hr : 0 < r)
    (hh : ∀ y ∈ sphere c r, ContDiffAt ℝ 1 h y) :
    ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∀ y ∈ sphere c r, h y ≠ -p := by
  set F : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun y => ‖y‖ • h (c + (r / ‖y‖) • y) with hF
  have h1 : dimH (F '' {0}ᶜ) < finrank ℝ ℍ[ℝ] := by
    refine (dimH_image_le_of_locally_lipschitzOn fun y hy => ?_).trans_lt
      ((dimH_mono (subset_univ _)).trans_lt ?_)
    · have hy0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
      have h2 : ContDiffAt ℝ 1 F y := by
        refine (contDiffAt_norm ℝ hy).smul (ContDiffAt.comp y (g := h) (hh _ ?_) ?_)
        · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
            Real.norm_of_nonneg hr.le, div_mul_cancel₀ _ hy0]
        · exact contDiffAt_const.add ((contDiffAt_const.div (contDiffAt_norm ℝ hy) hy0).smul
            contDiffAt_id)
      obtain ⟨K, t, ht, hK⟩ := h2.exists_lipschitzOnWith
      exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
    · rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin, Quaternion.finrank_eq_four]
      norm_num
  obtain ⟨q, hq, hq0⟩ := (dense_compl_of_dimH_lt_finrank h1).exists_mem_open
    (isOpen_ne (x := (0 : ℍ[ℝ]))) ⟨1, one_ne_zero⟩
  have hq1 : ‖q‖ ≠ 0 := norm_ne_zero_iff.2 hq0
  refine ⟨-(‖q‖⁻¹ • q), ?_, fun y hy hyq => hq ⟨(‖q‖ / r) • (y - c), ?_, ?_⟩⟩
  · rw [norm_neg, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hq1]
  · rw [mem_sphere, dist_eq_norm] at hy
    have : y - c ≠ 0 := norm_ne_zero_iff.1 (hy ▸ hr.ne')
    simp [this, hq1, hr.ne']
  · rw [mem_sphere, dist_eq_norm] at hy
    have h2 : ‖(‖q‖ / r) • (y - c)‖ = ‖q‖ := by
      rw [norm_smul, hy, norm_div, norm_norm, Real.norm_of_nonneg hr.le, div_mul_cancel₀ _ hr.ne']
    simp only [hF, h2, smul_smul]
    rw [div_mul_div_cancel₀ hq1, div_self hr.ne', one_smul, add_sub_cancel, hyq, neg_neg, smul_smul,
      mul_inv_cancel₀ hq1, one_smul]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]

/-- A smooth map to the unit quaternions extends over a ball. -/
private theorem exists_unit_eq_off_ball {B : Set M} (hB : IsChartBall B) {U : Set M}
    (hU : IsOpen U) (hBU : B \ interior B ⊆ U) {g : M → ℍ[ℝ]}
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g U) (h1 : ∀ x ∈ U, ‖g x‖ = 1) :
    ∃ G : M → ℍ[ℝ], ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G (U ∪ interior B) ∧
      (∀ x ∈ U ∪ interior B, ‖G x‖ = 1) ∧ ∀ x ∉ interior B, G x = g x := by
  classical
  obtain ⟨e, he, c, r, hr, hball, rfl⟩ := hB
  have hcl (s : ℝ) (hs : s ≤ r) : IsClosed (e.symm '' closedBall c s) :=
    ((isCompact_closedBall c s).image_of_continuousOn
      (e.continuousOn_symm.mono ((closedBall_subset_closedBall hs).trans hball))).isClosed
  have hBs : e.symm '' closedBall c r ⊆ e.source := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_target (hball hy)
  have himg : e.IsImage (e.symm '' closedBall c r) (closedBall c r) := fun x hx =>
    ⟨fun h => ⟨e x, h, e.left_inv hx⟩, by
      rintro ⟨y, hy, rfl⟩
      rwa [e.right_inv (hball hy)]⟩
  have hint : ∀ x ∈ e.source, e x ∈ ball c r ↔ x ∈ interior (e.symm '' closedBall c r) :=
    fun x hx => by
      rw [← himg.interior hx, interior_closedBall c hr.ne']
  -- the map in the coordinates
  set h : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun y => g (e.symm y)
  set V : Set (EuclideanSpace ℝ (Fin 3)) := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V := e.symm.isOpen_inter_preimage hU
  have hh : ∀ y ∈ V, ContDiffAt ℝ ∞ h y := fun y hy => ((hg.contMDiffAt (hU.mem_nhds hy.2)).comp y
    ((contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt
      (e.open_target.mem_nhds hy.1))).contDiffAt
  have hSV : sphere c r ⊆ V := fun y hy => by
    have hy' : y ∈ closedBall c r := sphere_subset_closedBall hy
    refine ⟨hball hy', hBU ⟨⟨y, hy', rfl⟩, fun hi => ?_⟩⟩
    have h2 := (hint _ (e.map_target (hball hy'))).2 hi
    rw [e.right_inv (hball hy'), mem_ball, mem_sphere.1 hy] at h2
    exact h2.false
  obtain ⟨p, hp, hhp⟩ := exists_forall_ne_neg hr fun y hy => (hh y (hSV hy)).of_le (by simp)
  have hW : IsOpen (V ∩ h ⁻¹' {-p}ᶜ) :=
    ContinuousOn.isOpen_inter_preimage (fun y hy => (hh y hy).continuousAt.continuousWithinAt) hV
      isOpen_compl_singleton
  obtain ⟨δ', hδ', hδW⟩ := (isCompact_sphere c r).exists_thickening_subset_open hW
    fun y hy => ⟨hSV hy, hhp y hy⟩
  set δ := min δ' r
  have hδ : 0 < δ := lt_min hδ' hr
  have hδr : δ ≤ r := min_le_right _ _
  have hδy : ∀ y, r - δ < ‖y - c‖ → ‖y - c‖ < r + δ → y ∈ V ∧ h y ≠ -p := fun y hy hy' => by
    have hy0 : 0 < ‖y - c‖ := by linarith
    refine hδW (mem_thickening_iff.2 ⟨c + (r / ‖y - c‖) • (y - c), ?_, ?_⟩)
    · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div, norm_norm,
        Real.norm_of_nonneg hr.le, div_mul_cancel₀ _ hy0.ne']
    · have h3 : y - (c + (r / ‖y - c‖) • (y - c)) = (1 - r / ‖y - c‖) • (y - c) := by
        rw [sub_smul, one_smul]
        abel
      rw [dist_eq_norm, h3, norm_smul, ← norm_norm (y - c), ← norm_mul, norm_norm, sub_mul, one_mul,
        div_mul_cancel₀ _ hy0.ne', Real.norm_eq_abs, abs_lt]
      exact ⟨by linarith [min_le_left δ' r], by linarith [min_le_left δ' r]⟩
  -- the interpolation
  set χ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => Real.smoothTransition
    ((‖y - c‖ ^ 2 - (r - δ / 2) ^ 2) / ((r - δ / 4) ^ 2 - (r - δ / 2) ^ 2))
  have hd : 0 < (r - δ / 4) ^ 2 - (r - δ / 2) ^ 2 := by nlinarith
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _)
  have hχ0 : ∀ y, ‖y - c‖ ≤ r - δ / 2 → χ y = 0 := fun y hy =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2)) hd.le)
  have hχ1 : ∀ y, r - δ / 4 ≤ ‖y - c‖ → χ y = 1 := fun y hy =>
    Real.smoothTransition.one_of_one_le ((one_le_div hd).2
      (sub_le_sub_right (pow_le_pow_left₀ (by linarith) hy 2) _))
  set k : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun y => (1 - χ y) • p + χ y • h y
  have hk0 : ∀ y ∈ ball c r, k y ≠ 0 := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    obtain h3 | h3 := le_or_gt ‖y - c‖ (r - δ / 2)
    · simp only [k, hχ0 y h3, sub_zero, one_smul, zero_smul, add_zero]
      exact norm_ne_zero_iff.1 (hp ▸ one_ne_zero)
    · obtain ⟨h4, h5⟩ := hδy y (by linarith) (by linarith)
      intro h6
      have h7 : (1 - χ y) • p = -(χ y • h y) := eq_neg_of_add_eq_zero_left h6
      have h8 := congrArg norm h7
      rw [norm_neg, norm_smul, norm_smul, hp, h1 _ h4.2, mul_one, mul_one,
        Real.norm_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _)),
        Real.norm_of_nonneg (Real.smoothTransition.nonneg _)] at h8
      rw [h8, ← smul_neg] at h7
      exact h5 (neg_eq_iff_eq_neg.1 (smul_right_injective _ (by linarith : χ y ≠ 0) h7).symm)
  have hk : ∀ y ∈ ball c r, ContDiffAt ℝ ∞ k y := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy
    obtain h3 | h3 := lt_or_ge ‖y - c‖ (r - δ / 2)
    · refine (contDiffAt_const (c := p)).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_id.sub continuous_const).norm.continuousAt.eventually_lt_const h3]
        with z hz
      simp [k, hχ0 z hz.le]
    · exact ((contDiffAt_const.sub hχ.contDiffAt).smul contDiffAt_const).add
        (hχ.contDiffAt.smul (hh y (hδy y (by linarith) (by linarith)).1))
  refine ⟨fun x => if x ∈ interior (e.symm '' closedBall c r) then ‖k (e x)‖⁻¹ • k (e x) else g x,
    fun x hx => ContMDiffAt.contMDiffWithinAt ?_, fun x hx => ?_, fun x hx => if_neg hx⟩
  · by_cases hxi : x ∈ interior (e.symm '' closedBall c r)
    · have hxs := hBs (interior_subset hxi)
      have hxb := (hint x hxs).2 hxi
      refine ContMDiffAt.congr_of_eventuallyEq (f := fun x => ‖k (e x)‖⁻¹ • k (e x)) ?_ ?_
      · exact ContMDiffAt.comp x (g := fun y => ‖k y‖⁻¹ • k y)
          (((hk _ hxb).norm ℝ (hk0 _ hxb)).inv (norm_ne_zero_iff.2 (hk0 _ hxb)) |>.smul
            (hk _ hxb)).contMDiffAt
          ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hxs))
      · filter_upwards [isOpen_interior.mem_nhds hxi] with z hz using if_pos hz
    · have hxU := hx.resolve_right hxi
      refine (hg.contMDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq ?_
      have h3 : x ∉ e.symm '' closedBall c (r - δ / 4) := by
        rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ ball c r := closedBall_subset_ball (by linarith) hy
        have hyt := hball (ball_subset_closedBall hy')
        exact hxi ((hint _ (e.map_target hyt)).1 (by rwa [e.right_inv hyt]))
      filter_upwards [hU.mem_nhds hxU, (hcl _ (by linarith)).isOpen_compl.mem_nhds h3] with z hz hz'
      split_ifs with hzi
      · have hzs := hBs (interior_subset hzi)
        have h4 : χ (e z) = 1 := hχ1 _ (le_of_not_gt fun h5 => hz' ⟨e z, by
          rw [mem_closedBall, dist_eq_norm]; exact h5.le, e.left_inv hzs⟩)
        simp [k, h4, h, e.left_inv hzs, h1 z hz]
      · rfl
  · dsimp only
    split_ifs with hxi
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2
        (hk0 _ ((hint x (hBs (interior_subset hxi))).2 hxi)))]
    · exact h1 x (hx.resolve_right hxi)

/-- **Maps to the unit quaternions extend** over disjoint balls. -/
theorem exists_unit_eq_off_balls {ι : Type*} [Finite ι] {B : ι → Set M}
    (hB : ∀ i, IsChartBall (B i)) (hd : Pairwise fun i j => Disjoint (B i) (B j)) {U : Set M}
    (hU : IsOpen U) (hBU : (⋃ i, interior (B i))ᶜ ⊆ U) {g : M → ℍ[ℝ]}
    (hg : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g U) (h1 : ∀ x ∈ U, ‖g x‖ = 1) :
    ∃ G : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G ∧ (∀ x, ‖G x‖ = 1) ∧
      ∀ x ∉ ⋃ i, interior (B i), G x = g x := by
  classical
  have := Fintype.ofFinite ι
  have h2 (s : Finset ι) : ∃ G : M → ℍ[ℝ],
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ G (U ∪ ⋃ i ∈ s, interior (B i)) ∧
        (∀ x ∈ U ∪ ⋃ i ∈ s, interior (B i), ‖G x‖ = 1) ∧
          ∀ x ∉ ⋃ i ∈ s, interior (B i), G x = g x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨g, by simpa using hg, by simpa using h1, fun _ _ => rfl⟩
    | insert a s _ ih =>
      obtain ⟨G, hG, hG1, hGg⟩ := ih
      have h3 : B a \ interior (B a) ⊆ U ∪ ⋃ i ∈ s, interior (B i) := fun x hx =>
        Or.inl (hBU fun h => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 h
          obtain rfl | hja := eq_or_ne j a
          · exact hx.2 hj
          · exact disjoint_left.1 (hd hja) (interior_subset hj) hx.1)
      obtain ⟨G', hG', hG1', hGg'⟩ := exists_unit_eq_off_ball (hB a)
        (hU.union (isOpen_iUnion fun i => isOpen_iUnion fun _ => isOpen_interior)) h3 hG hG1
      rw [union_assoc, union_comm _ (interior (B a)),
        ← Finset.set_biUnion_insert a s fun i => interior (B i)] at hG' hG1'
      refine ⟨G', hG', hG1', fun x hx => ?_⟩
      rw [Finset.set_biUnion_insert, mem_union, not_or] at hx
      rw [hGg' x hx.1, hGg x hx.2]
  obtain ⟨G, hG, hG1, hGg⟩ := h2 Finset.univ
  have h3 : U ∪ ⋃ i ∈ Finset.univ, interior (B i) = univ := by
    simp only [Finset.mem_univ, iUnion_true]
    exact eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun h => hBU h
  rw [h3] at hG hG1
  exact ⟨G, contMDiffOn_univ.1 hG, fun x => hG1 x trivial, by simpa using hGg⟩

end FloerAnalysis.SpinClass
