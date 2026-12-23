/-
Level sets which contain a segment are graphs near its ends.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.PlaneShear

/-!
# Levels beyond a segment

A regular level of a function of the plane which in the square around the origin is the vertical
axis is near the ends of the axis the graph of a function of the height which vanishes over the
square.

## Main results

* `DefectTQFT.Plane.exists_levelGraph`: the graph.
-/

open Set Filter Function
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Plane

open FRS (heightCutoff contDiff_heightCutoff heightCutoff_of_abs_le heightCutoff_of_le_abs)

/-- **The level beyond the segment.**  The function `F` takes the value `1` on the segment from
`(0, -1)` to `(0, 1)` and increases or decreases strictly across its ends: near both ends its level
`1` is one graph, which is the segment over the square. -/
theorem exists_levelGraph {F : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)} (hO : IsOpen O)
    (hF : ContDiffOn ℝ ∞ F O) (hseg : ∀ b ∈ Icc (-1 : ℝ) 1, (0, b) ∈ O ∧ F (0, b) = 1)
    (hd : ∀ o : ℝ, o = 1 ∨ o = -1 → fderiv ℝ F (0, o) (1, 0) ≠ 0) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ (∀ b ∈ Icc (-1 : ℝ) 1, c b = 0) ∧
      ∀ o : ℝ, o = 1 ∨ o = -1 → ∀ᶠ q in 𝓝 ((0, o) : ℝ × ℝ), F q = 1 ↔ q.1 = c q.2 := by
  -- the graph near one end
  have key : ∀ o : ℝ, o = 1 ∨ o = -1 → ∃ g : ℝ → ℝ, ∃ r ∈ Ioc (0 : ℝ) 1,
      ContDiffOn ℝ ∞ g (Metric.ball o r) ∧
      (∀ b ∈ Icc (-1 : ℝ) 1, |b - o| < r → g b = 0) ∧
      ∀ᶠ q in 𝓝 ((0, o) : ℝ × ℝ), F q = 1 ↔ q.1 = g q.2 := by
    intro o ho
    have hoI : o ∈ Icc (-1 : ℝ) 1 := by rcases ho with rfl | rfl <;> simp
    obtain ⟨hoO, hoF⟩ := hseg o hoI
    set L := fderiv ℝ F (0, o)
    have hL : HasFDerivAt F L (0, o) :=
      ((hF.contDiffAt (hO.mem_nhds hoO)).differentiableAt (by simp)).hasFDerivAt
    have hinj : Injective (L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h1, h2⟩ := Prod.mk_inj.1 hv
      have h2' : v.2 = 0 := h2
      have hv' : v = v.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [h2']
      rw [hv', map_smul, smul_eq_mul] at h1
      exact Prod.ext ((mul_eq_zero.1 h1).resolve_right (hd o ho)) h2'
    set A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective
      (L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap
      ⟨hinj, (LinearMap.injective_iff_surjective
        (f := (L.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)).toLinearMap)).1
        hinj⟩).toContinuousLinearEquiv
    obtain ⟨Γ, hΓ0, hΓO, hΓ, -, hΓ'⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hO hoO
      (G := fun q => (F q, q.2)) (hF.prodMk contDiff_snd.contDiffOn) (A := A)
      (show HasFDerivAt (fun q => (F q, q.2))
        (A : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, o) from hL.prodMk hasFDerivAt_snd)
    have ho1 : (1, o) ∈ Γ.target := by
      have h := Γ.map_source hΓ0
      rwa [hΓ, hoF] at h
    obtain ⟨r₀, hr₀, hr₀T⟩ := Metric.isOpen_iff.1 Γ.open_target (1, o) ho1
    obtain ⟨r₁, hr₁, hr₁S⟩ := Metric.isOpen_iff.1 Γ.open_source (0, o) hΓ0
    set g : ℝ → ℝ := fun b => (Γ.symm (1, b)).1
    set r := min (min r₀ r₁) 1
    have hr : 0 < r := lt_min (lt_min hr₀ hr₁) one_pos
    have hrT : ∀ b, |b - o| < r → (1, b) ∈ Γ.target := fun b hb => hr₀T <| by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        max_eq_right (abs_nonneg _)]
      exact hb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    refine ⟨g, r, ⟨hr, min_le_right _ _⟩, ?_, fun b hb hbo => ?_, ?_⟩
    · exact (contDiff_fst.comp_contDiffOn (hΓ'.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun b hb => hrT b (by rwa [← Real.dist_eq])))
    · have hsrc : (0, b) ∈ Γ.source := hr₁S <| by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_right (abs_nonneg _)]
        exact hbo.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h := Γ.left_inv hsrc
      rw [hΓ, (hseg b hb).2] at h
      show (Γ.symm (1, b)).1 = 0
      rw [h]
    · filter_upwards [Γ.open_source.mem_nhds hΓ0,
        (continuous_snd.tendsto ((0, o) : ℝ × ℝ)).eventually (Metric.ball_mem_nhds o hr)]
        with q hq hqo
      have hb : |q.2 - o| < r := by rwa [← Real.dist_eq]
      constructor
      · intro h
        have h' := Γ.left_inv hq
        rw [hΓ, h] at h'
        show q.1 = (Γ.symm (1, q.2)).1
        rw [h']
      · intro h
        have e := Γ.right_inv (hrT q.2 hb)
        rw [hΓ] at e
        obtain ⟨e1, e2⟩ := Prod.mk_inj.1 e
        have : q = Γ.symm (1, q.2) := Prod.ext h e2.symm
        rw [this]
        exact e1
  obtain ⟨g₁, r₁, hr₁, hg₁, hg₁0, hg₁F⟩ := key 1 (Or.inl rfl)
  obtain ⟨g₂, r₂, hr₂, hg₂, hg₂0, hg₂F⟩ := key (-1) (Or.inr rfl)
  have hsm : ∀ (o r : ℝ) (g : ℝ → ℝ), 0 < r → ContDiffOn ℝ ∞ g (Metric.ball o r) →
      ContDiff ℝ ∞ fun b => heightCutoff (r / 4) (r / 2) (b - o) * g b := by
    intro o r g hr hg
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ Metric.ball o r
    · exact ((contDiff_heightCutoff _ _).comp (contDiff_id.sub contDiff_const)).contDiffAt.mul
        (hg.contDiffAt (Metric.isOpen_ball.mem_nhds hy))
    · have hlt : r / 2 < |y - o| := by
        rw [Metric.mem_ball, Real.dist_eq, not_lt] at hy
        linarith
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [((continuous_id.sub continuous_const).abs.tendsto y).eventually
        (lt_mem_nhds hlt)] with u hu
      rw [heightCutoff_of_le_abs (by linarith) (by linarith) (show r / 2 ≤ |u - o| from hu.le),
        zero_mul]
  refine ⟨fun b => heightCutoff (r₁ / 4) (r₁ / 2) (b - 1) * g₁ b +
    heightCutoff (r₂ / 4) (r₂ / 2) (b - -1) * g₂ b,
    (hsm 1 r₁ g₁ hr₁.1 hg₁).add (hsm (-1) r₂ g₂ hr₂.1 hg₂), fun b hb => ?_, fun o ho => ?_⟩
  · have h : ∀ (o r : ℝ) (g : ℝ → ℝ), 0 < r → (|b - o| < r → g b = 0) →
        heightCutoff (r / 4) (r / 2) (b - o) * g b = 0 := fun o r g hr hg => by
      by_cases h : |b - o| < r
      · rw [hg h, mul_zero]
      · rw [heightCutoff_of_le_abs (by linarith) (by linarith) (by linarith [not_lt.1 h]),
          zero_mul]
    simp only
    rw [h 1 r₁ g₁ hr₁.1 (hg₁0 b hb), h (-1) r₂ g₂ hr₂.1 (hg₂0 b hb), add_zero]
  · have hcut : ∀ (o' r : ℝ) (_ : r ∈ Ioc (0 : ℝ) 1), o' = 1 ∨ o' = -1 →
        ∀ᶠ q in 𝓝 ((0, o) : ℝ × ℝ),
          heightCutoff (r / 4) (r / 2) (q.2 - o') = if o = o' then 1 else 0 := by
      intro o' r hr ho'
      split_ifs with e
      · subst e
        filter_upwards [((continuous_snd.sub continuous_const).abs.tendsto
          ((0, o) : ℝ × ℝ)).eventually
            (gt_mem_nhds (show |o - o| < r / 4 by simp; linarith [hr.1]))]
          with q hq
        exact heightCutoff_of_abs_le (by linarith [hr.1]) (by linarith [hr.1]) hq.le
      · have hfar : r / 2 < |o - o'| := by
          rcases ho with rfl | rfl <;> rcases ho' with rfl | rfl
          · exact absurd rfl e
          · norm_num; linarith [hr.2]
          · norm_num; linarith [hr.2]
          · exact absurd rfl e
        filter_upwards [((continuous_snd.sub continuous_const).abs.tendsto
          ((0, o) : ℝ × ℝ)).eventually (lt_mem_nhds hfar)] with q hq
        exact heightCutoff_of_le_abs (by linarith [hr.1]) (by linarith [hr.1]) hq.le
    rcases ho with rfl | rfl
    · filter_upwards [hg₁F, hcut 1 r₁ hr₁ (Or.inl rfl), hcut (-1) r₂ hr₂ (Or.inr rfl)]
        with q h e1 e2
      rw [h, e1, e2]
      norm_num
    · filter_upwards [hg₂F, hcut 1 r₁ hr₁ (Or.inl rfl), hcut (-1) r₂ hr₂ (Or.inr rfl)]
        with q h e1 e2
      rw [h, e1, e2]
      norm_num

end DefectTQFT.Plane

end
