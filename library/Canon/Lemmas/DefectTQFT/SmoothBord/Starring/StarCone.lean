/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.MoveChains
import Canon.Lemmas.DefectTQFT.SmoothBord.Starring.StarComplex

/-!
# The cone over the boundary of a linear star

The coordinates of the cone from the origin over the boundary of a linear star around the origin,
and those of the cone from a point near the origin, are joined by a deformation.

## Main results

* `DefectTQFT.Linear.IsStar.isDeformation_cone`: the vertex of the cone is moved to the origin.
* `DefectTQFT.Linear.IsStar.areJoined_of_subsingleton`: the case of dimension zero.
-/

open Set Filter Topology Module Manifold

noncomputable section

namespace DefectTQFT.Linear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N : ℕ}

namespace IsStar

variable {p : Fin N → E} {a : Fin N → ℝ} {b : E → Fin N → ℝ} {ρ : E → ℝ}

/-- The size is determined by the coordinates. -/
theorem size_eq (h : IsStar p a b ρ) {z : E} {r : ℝ} (h₁ : ∀ i, 0 ≤ b z i + r * a i)
    (h₂ : ∃ i, 0 < a i ∧ b z i + r * a i = 0) : ρ z = r := by
  obtain ⟨i, hi, hi₀⟩ := h₂
  obtain ⟨j, hj, hj₀⟩ := h.exists_eq_zero z
  have h₃ := h.add_nonneg z i
  have h₄ := h₁ j
  refine le_antisymm (le_of_mul_le_mul_right ?_ hj) (le_of_mul_le_mul_right ?_ hi) <;> linarith

theorem size_nonneg (h : IsStar p a b ρ) (z : E) : 0 ≤ ρ z := by
  have h₁ : ∑ i, (b z i + ρ z * a i) = ρ z := by
    rw [Finset.sum_add_distrib, h.sum_eq_zero, ← Finset.mul_sum, h.sum_eq_one, zero_add, mul_one]
  rw [← h₁]
  exact Finset.sum_nonneg fun i _ => h.add_nonneg z i

theorem size_smul (h : IsStar p a b ρ) (z : E) {t : ℝ} (ht : 0 ≤ t) : ρ (t • z) = t * ρ z := by
  refine h.size_eq (fun i => ?_) ?_
  · rw [h.smul z t ht, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_add]
    exact mul_nonneg ht (h.add_nonneg z i)
  · obtain ⟨i, hi, hi₀⟩ := h.exists_eq_zero z
    refine ⟨i, hi, ?_⟩
    rw [h.smul z t ht, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_add, hi₀, mul_zero]

/-- The coordinates on the boundary of the stars of all sizes change linearly. -/
theorem eventually_rim (h : IsStar p a b ρ) {z : E} {e : Fin N → ℝ}
    (he : ∀ i, e i ≠ 0 → 0 < b z i + ρ z * a i) : ∀ᶠ q : E × ℝ in 𝓝 (z, 0),
      ρ (q.1 + q.2 • ∑ i, e i • p i) = ρ q.1 + q.2 * ∑ i, e i ∧
        b (q.1 + q.2 • ∑ i, e i • p i) = b q.1 + q.2 • (e - (∑ i, e i) • a) := by
  set m := ∑ i, e i with hm
  obtain ⟨C, hC⟩ := h.lipschitz
  obtain ⟨C', hC'⟩ := h.exists_lipschitzWith
  have h₁ := h.apply_add z (e - m • a)
    (by simp [Finset.sum_sub_distrib, ← Finset.mul_sum, h.sum_eq_one, ← hm]) fun i hi => by
      by_contra! h'
      have h₂ : a i = 0 := le_antisymm h'.1 (h.nonneg i)
      have h₃ : e i ≠ 0 := by simpa [h₂] using hi
      have h₄ := he i h₃
      rw [h₂, mul_zero, add_zero] at h₄
      exact h₄.not_ge h'.2
  have h₂ : ∑ i, (e - m • a) i • p i = ∑ i, e i • p i := by
    simp [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h.sum_smul]
  rw [h₂] at h₁
  have hcont (i : Fin N) : Continuous fun q : E × ℝ => b q.1 i + ρ q.1 * a i :=
    (((continuous_apply i).comp hC.continuous).comp continuous_fst).add
      ((hC'.continuous.comp continuous_fst).mul continuous_const)
  have h₃ : ∀ᶠ q : E × ℝ in 𝓝 (z, 0), ∀ i, 0 < b z i + ρ z * a i →
      0 < b q.1 i + ρ q.1 * a i ∧ 0 < b q.1 i + ρ q.1 * a i + q.2 * e i := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : 0 < b z i + ρ z * a i
    swap
    · exact .of_forall fun q h => (hi h).elim
    have h₄ : Continuous fun q : E × ℝ => b q.1 i + ρ q.1 * a i + q.2 * e i :=
      (hcont i).add (continuous_snd.mul continuous_const)
    filter_upwards [((hcont i).tendsto (z, 0)).eventually_const_lt hi,
      (h₄.tendsto (z, 0)).eventually_const_lt (by simpa using hi)] with q h₁ h₂ _ using ⟨h₁, h₂⟩
  filter_upwards [h₁, h₃] with q h₁ h₃
  refine ⟨h.size_eq (fun i => ?_) ?_, h₁⟩
  · have h₄ : b (q.1 + q.2 • ∑ i, e i • p i) i + (ρ q.1 + q.2 * m) * a i =
        b q.1 i + ρ q.1 * a i + q.2 * e i := by
      rw [h₁]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [h₄]
    by_cases hi : e i = 0
    · rw [hi, mul_zero, add_zero]
      exact h.add_nonneg _ i
    · exact (h₃ i (he i hi)).2.le
  · obtain ⟨i, hi, hi₀⟩ := h.exists_eq_zero q.1
    have h₅ : e i = 0 := by_contra fun h' => (h₃ i (he i h')).1.ne' hi₀
    refine ⟨i, hi, ?_⟩
    rw [h₁, ← hi₀]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h₅]
    ring

/-- The coordinates of the cone with the vertex at the origin. -/
theorem hasVerticesAt_cone (h : IsStar p a b ρ) {j : Fin N} (hj : a j = 0) (hbj : ∀ z, b z j = 0)
    {p' : Fin N → E} (hp : ∀ i ≠ j, p' i = p i) (hpj : p' j = 0) (z : E) :
    HasVerticesAt p' (fun z => b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1) z := by
  intro e he hez
  obtain ⟨C, hC⟩ := h.exists_lipschitzWith
  set d := Function.update e j 0 with hd
  have hdj : d j = 0 := Function.update_self ..
  have hdi : ∀ i ≠ j, d i = e i := fun i hi => Function.update_of_ne hi ..
  have h₁ : ∑ i, d i = -e j := by
    rw [hd, Finset.sum_update_of_mem (Finset.mem_univ j), zero_add, eq_neg_iff_add_eq_zero, ← he,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
  have h₂ : ∑ i, e i • p' i = ∑ i, d i • p i := Finset.sum_congr rfl fun i _ => by
    by_cases hi : i = j
    · rw [hi, hpj, hdj, smul_zero, zero_smul]
    · rw [hp i hi, hdi i hi]
  rw [h₂]
  have h₃ := h.eventually_rim (z := z) (e := d) fun i hi => by
    have hij : i ≠ j := fun h => hi (h ▸ hdj)
    simpa [Pi.single_eq_of_ne hij] using hez i (hdi i hij ▸ hi)
  have h₄ : ∀ᶠ q : E × ℝ in 𝓝 (z, 0),
      max 0 (1 - (ρ q.1 + q.2 * -e j)) = max 0 (1 - ρ q.1) + q.2 * e j := by
    by_cases hej : e j = 0
    · simp [hej]
    have hz : 0 < 1 - ρ z := by
      simpa [hj, hbj] using hez j hej
    have h₅ : Continuous fun q : E × ℝ => 1 - ρ q.1 := continuous_const.sub
      (hC.continuous.comp continuous_fst)
    have h₆ : Continuous fun q : E × ℝ => 1 - (ρ q.1 + q.2 * -e j) := continuous_const.sub
      ((hC.continuous.comp continuous_fst).add (continuous_snd.mul continuous_const))
    filter_upwards [(h₅.tendsto (z, 0)).eventually_const_lt hz,
      (h₆.tendsto (z, 0)).eventually_const_lt (u := 0) (by simpa using hz)] with q h₅ h₆
    rw [max_eq_right h₅.le, max_eq_right h₆.le]
    ring
  filter_upwards [h₃, h₄] with q h₃ h₄
  rw [h₃.1, h₃.2, h₁, h₄]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hi : i = j
  · subst hi
    rw [Pi.single_eq_same, hdj, hj]
    ring
  · rw [Pi.single_eq_of_ne hi, hdi i hi]
    ring

theorem single_one_nonneg (j i : Fin N) : 0 ≤ (Pi.single j 1 : Fin N → ℝ) i := by
  rw [Pi.single_apply]
  split_ifs
  exacts [zero_le_one, le_rfl]

/-- The coordinates of a cone are nonnegative. -/
theorem cone_nonneg (h : IsStar p a b ρ) (j : Fin N) (z : E) (i : Fin N) :
    0 ≤ (b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1 : Fin N → ℝ) i := by
  exact _root_.add_nonneg (h.add_nonneg z i) (mul_nonneg (le_max_left _ _) (single_one_nonneg j i))

/-- The sum of the coordinates of a cone is one, or more outside the star. -/
theorem one_le_sum_cone (h : IsStar p a b ρ) (j : Fin N) (z : E) :
    1 ≤ ∑ i, (b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1 : Fin N → ℝ) i := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, h.sum_eq_zero,
    ← Finset.mul_sum, h.sum_eq_one, Finset.sum_pi_single', Finset.mem_univ, if_true, mul_one]
  linarith [le_max_right 0 (1 - ρ z)]

/-- The star is compact. -/
theorem isCompact [FiniteDimensional ℝ E] (h : IsStar p a b ρ) : IsCompact {z | ρ z ≤ 1} := by
  obtain ⟨C, hC⟩ := h.exists_lipschitzWith
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hC.continuous continuous_const)
    (isBounded_iff_forall_norm_le.2 ⟨∑ i, ‖p i‖, fun z (hz : ρ z ≤ 1) => ?_⟩)
  rw [← h.sum_apply_smul z]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  have h₀ := h.size_nonneg z
  have h₁ : ∑ i, (b z i + ρ z * a i) = ρ z := by
    rw [Finset.sum_add_distrib, h.sum_eq_zero, ← Finset.mul_sum, h.sum_eq_one, zero_add, mul_one]
  have h₂ := Finset.single_le_sum (f := fun i => b z i + ρ z * a i)
    (fun i _ => h.add_nonneg z i) (Finset.mem_univ i)
  have h₃ := Finset.single_le_sum (f := a) (fun i _ => h.nonneg i) (Finset.mem_univ i)
  have h₄ := h.nonneg i
  have h₅ := h.add_nonneg z i
  rw [h.sum_eq_one] at h₃
  simp only [h₁] at h₂
  have h₆ : ρ z * a i ≤ 1 := mul_le_one₀ hz h₄ h₃
  have h₇ : 0 ≤ ρ z * a i := mul_nonneg h₀ h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The functions `F` are the coordinates of the cone from the point `p j` over the boundary of the
star.  When this point is near the origin, they are deformed to those of the cone from the
origin. -/
theorem isDeformation_cone [FiniteDimensional ℝ E] (h : IsStar p a b ρ) {j : Fin N} (hj : a j = 0)
    (hbj : ∀ z, b z j = 0) {J : Finset (Fin N)} (hjJ : j ∈ J)
    (hJ : ∀ i ∉ J, a i = 0 ∧ ∀ z, b z i = 0) {G : E → Fin N → ℝ}
    (hG : G = fun z => b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1) {C : NNReal}
    (hC : LipschitzWith C G) (hp : C * ‖p j‖ * J.card < 1) {F : E → Fin N → ℝ}
    (hF : ∀ z, ρ z ≤ 1 → HasVerticesAt p F z ∧ IsLipschitzAt 𝓘(ℝ, E) F z ∧
      F z = G (z - F z j • p j)) (hF' : ∀ z, 1 < ρ z → F z = b z + ρ z • a) {U : Set E}
    (hU : {z | ρ z ≤ 1} ⊆ U) : IsDeformation 𝓘(ℝ, E) U F G := by
  have hG₀ (z i) : 0 ≤ G z i := hG ▸ h.cone_nonneg j z i
  have hG₁ (z) : 1 ≤ ∑ i, G z i := hG ▸ h.one_le_sum_cone j z
  have hGJ (z) (i) (hi : i ∉ J) : G z i = 0 := by
    have hij : i ≠ j := fun h => hi (h ▸ hjJ)
    simp [hG, hJ i hi, hij]
  have hGj (z) : G z j ≤ 1 := by
    simpa [hG, hj, hbj] using h.size_nonneg z
  refine ⟨{z | ρ z ≤ 1}, hU, h.isCompact, fun z hz => ?_, fun x hx => ⟨(hF x hx).2.1,
    isLipschitzAt_iff.2 ⟨C, univ, univ_mem, hC.lipschitzOnWith⟩, fun s hs c hc hc₀ hcs => ?_⟩⟩
  · have hz : 1 < ρ z := not_le.1 hz
    rw [hF' z hz, hG]
    simp [max_eq_left (sub_nonpos.2 hz.le)]
  obtain ⟨hv, -, hFx⟩ := hF x hx
  set δ : ℝ := C * ‖p j‖ with hδ
  have hδ₀ : 0 ≤ δ := by positivity
  -- both families are near to each other at `x`
  have hFj : F x j ∈ Icc (0 : ℝ) 1 := by
    rw [hFx]
    exact ⟨hG₀ _ _, hGj _⟩
  have hFG (i) : |F x i - G x i| ≤ δ := by
    have h₁ : dist (F x) (G x) ≤ C * dist (x - F x j • p j) x := by
      nth_rw 1 [hFx]
      exact hC.dist_le_mul _ _
    rw [dist_eq_norm (x - _), sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hFj.1] at h₁
    refine (dist_le_pi_dist (F x) (G x) i).trans (h₁.trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hFj.2) C.2
  -- the largest functions are positive
  have hpos (i) (hi : c i ≠ 0) : 0 < F x i ∧ 0 < G x i := by
    have h₁ : 1 ≤ ∑ k, ((1 - s) * F x k + s * G x k) := by
      have h₂ := hG₁ (x - F x j • p j)
      rw [← hFx] at h₂
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [hG₁ x, hs.1, hs.2]
    have h₂ : ∑ k, ((1 - s) * F x k + s * G x k) ≤ J.card * ((1 - s) * F x i + s * G x i) := by
      rw [← Finset.sum_subset (Finset.subset_univ J) fun k _ hk => by
        rw [hFx, hGJ _ k hk, hGJ _ k hk, mul_zero, mul_zero, add_zero], ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun k _ => hcs i hi k
    have h₃ := abs_le.1 (hFG i)
    have h₄ : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
    constructor <;> by_contra! h'
    · have h₅ : (1 - s) * F x i + s * G x i ≤ δ := by nlinarith [hs.1, hs.2]
      nlinarith
    · have h₅ : (1 - s) * F x i + s * G x i ≤ δ := by nlinarith [hs.1, hs.2]
      nlinarith
  have hcJ (i) (hi : i ∉ J) : c i = 0 := by_contra fun h => (hpos i h).2.ne' (hGJ x i hi)
  have : Nonempty (Fin N) := ⟨j⟩
  obtain ⟨m, hm⟩ := Finite.exists_max fun i => |c i|
  have hm₀ : 0 < |c m| := by
    by_contra! h'
    exact hc (funext fun i => abs_nonpos_iff.1 ((hm i).trans h'))
  -- the growth of both families along one vector
  set u := ∑ i, c i • p i with hu
  have h₁ := hv c hc₀ fun i hi => (hpos i hi).1
  rw [← hu] at h₁
  have h₂ := h.hasVerticesAt_cone hj hbj (p' := Function.update p j 0)
    (fun i hi => Function.update_of_ne hi ..) (Function.update_self ..) x
  rw [← hG] at h₂
  have h₂ := h₂ c hc₀ fun i hi => (hpos i hi).2
  have hu' : ∑ i, c i • Function.update p j 0 i = u - c j • p j := by
    rw [hu, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ (fun i => c i • p i) (Finset.mem_univ j), Function.update_self,
      smul_zero, zero_add, add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hu'] at h₂
  refine ⟨u, (1 - δ * J.card) * |c m| ^ 2, mul_pos (sub_pos.2 hp) (by positivity), ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm, id_eq]
  have hle : 𝓝 x ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝 (x, 0) := by
    rw [nhds_prod_eq]
    exact prod_mono le_rfl nhdsWithin_le_nhds
  filter_upwards [hle h₁, hle h₂, eventually_mem_nhdsWithin.prod_inr (𝓝 x)]
    with q h₁ h₂ (h₃ : 0 < q.2)
  set r := G (q.1 + q.2 • u) - (G q.1 + q.2 • c) with hr
  have h₄ (i) : |r i| ≤ q.2 * |c m| * δ := by
    have h₄ := hC.dist_le_mul (q.1 + q.2 • u) (q.1 + q.2 • (u - c j • p j))
    rw [h₂, dist_eq_norm, dist_eq_norm, smul_sub, add_sub_add_left_eq_sub, sub_sub_cancel,
      norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos h₃, Real.norm_eq_abs] at h₄
    refine (norm_le_pi_norm r i).trans (h₄.trans ?_)
    have h₅ := mul_le_mul_of_nonneg_left (hm j) (mul_nonneg hδ₀ h₃.le)
    rw [hδ] at h₅ ⊢
    linarith
  have h₅ : c m ^ 2 ≤ ∑ i, c i ^ 2 :=
    Finset.single_le_sum (f := fun i => c i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ m)
  have h₆ : |∑ i, c i * r i| ≤ J.card * (|c m| * (q.2 * |c m| * δ)) := by
    rw [← Finset.sum_subset (Finset.subset_univ J) fun k _ hk => by rw [hcJ k hk, zero_mul],
      ← nsmul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hm i) (h₄ i) (abs_nonneg _) hm₀.le
  have h₇ : ∑ i, c i * ((1 - s) • F + s • G) (q.1 + q.2 • u) i -
      ∑ i, c i * ((1 - s) • F + s • G) q.1 i = q.2 * ∑ i, c i ^ 2 + s * ∑ i, c i * r i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h₁, hr]
    ring
  have h₈ : -(J.card * (|c m| * (q.2 * |c m| * δ))) ≤ s * ∑ i, c i * r i := by
    refine (neg_le_neg (h₆.trans' ?_)).trans (neg_abs_le _)
    rw [abs_mul, abs_of_nonneg hs.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hs.2
  have h₉ := mul_le_mul_of_nonneg_left h₅ h₃.le
  rw [← sq_abs] at h₉
  rw [h₇]
  linarith

/-- In dimension zero the star is a vertex, which gets another number. -/
theorem areJoined_of_subsingleton [Subsingleton E] (h : IsStar p a b ρ) {j : Fin N} (hj : a j = 0)
    {U : Set E} (hU : {z | ρ z ≤ 1} ⊆ U) :
    AreJoined 𝓘(ℝ, E) U (fun z => b z + max 1 (ρ z) • a) fun z =>
      b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1 := by
  have hz (z : E) : z = 0 := Subsingleton.elim z 0
  have hb (z : E) : b z = 0 := by
    rw [hz z, ← zero_smul ℝ (0 : E), h.smul 0 0 le_rfl, zero_smul]
  have hρ (z : E) : ρ z = 0 := by
    obtain ⟨i, hi, hi₀⟩ := h.exists_eq_zero z
    rw [hb, Pi.zero_apply, zero_add] at hi₀
    exact (mul_eq_zero.1 hi₀).resolve_right hi.ne'
  have h₀ (z : E) : z ∈ U := hU ((hρ z).trans_le zero_le_one)
  obtain ⟨i, hi, -⟩ := h.exists_eq_zero 0
  have hij : i ≠ j := fun h => hi.ne' (h ▸ hj)
  have ha : a = Pi.single i 1 := by
    refine sub_eq_zero.1 (h.eq_zero_of_sum_smul (s := ∅) ⟨0, by simp⟩
      (by simp [Finset.sum_sub_distrib, h.sum_eq_one]) (fun k hk => .inl ?_)
      (Subsingleton.elim _ _))
    by_cases hki : k = i
    · exact hki ▸ hi
    · exact (h.nonneg k).lt_of_ne' (by simpa [hki] using hk)
  have hF : (fun z => b z + max 1 (ρ z) • a) = fun _ => Pi.single i 1 := by
    ext1 z
    rw [hb, hρ, ha, max_eq_left zero_le_one, zero_add, one_smul]
  have hG : (fun z => b z + ρ z • a + max 0 (1 - ρ z) • Pi.single j 1) =
      fun _ => (Pi.single j 1 : Fin N → ℝ) := by
    ext1 z
    rw [hb, hρ, zero_smul, sub_zero, max_eq_right zero_le_one, zero_add, zero_add, one_smul]
  rw [hF, hG]
  have hconv (z : E) : z ∈ convexHull ℝ (p '' ({i, j} : Finset (Fin N))) := by
    rw [hz z, ← hz (p i)]
    exact subset_convexHull ℝ _ (mem_image_of_mem p (by simp))
  refine areJoined_of_circuit (p := p) (Q := {i, j}) (c := Pi.single j 1 - Pi.single i 1)
    (by rw [Finset.card_pair hij, finrank_zero_of_subsingleton]) (fun k => ?_) (by simp)
    (Subsingleton.elim _ _) (fun k hk => ?_) (fun z _ => ⟨fun e he hes => ?_, ?_⟩)
    (fun z _ => ⟨⟨?_, ?_, ?_, Subsingleton.elim _ _⟩, j, ?_, ?_⟩)
    (fun z _ => ⟨⟨?_, ?_, ?_, Subsingleton.elim _ _⟩, i, ?_, ?_⟩) (fun z hz => (hz (hconv z)).elim)
    (fun z _ => h₀ z)
  · by_cases hi : k = i
    · simp [hi, hij]
    · by_cases hj : k = j <;> simp [hi, hj, hij.symm]
  · have : Subsingleton (({i, j} : Finset (Fin N)).erase k) := by
      rw [← Fintype.card_le_one_iff_subsingleton, Fintype.card_coe, Finset.card_erase_of_mem hk,
        Finset.card_pair hij]
    exact affineIndependent_of_subsingleton ℝ _
  · have he₀ : ∀ k ≠ i, e k = 0 := fun k hk => by_contra fun h => by simpa [hk] using hes k h
    have : e = 0 := by
      ext k
      by_cases hk : k = i
      · rw [hk, Pi.zero_apply, ← he, Finset.sum_eq_single i (fun k _ => he₀ k) (by simp)]
      · exact he₀ k hk
    simp [this]
  · exact isLipschitzAt_iff.2 ⟨0, univ, univ_mem, (LipschitzWith.const _).lipschitzOnWith⟩
  · exact single_one_nonneg _
  · simp
  · intro k hk
    simp_all
  · simp [hij]
  · simp [hij.symm]
  · exact single_one_nonneg _
  · simp
  · intro k hk
    simp_all
  · simp [hij]
  · simp [hij]

end IsStar

end DefectTQFT.Linear
