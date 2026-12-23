/-
The middle of a cube turned and shrunk so that the coupons in it stand upright.
-/
import Canon.DGGPR.Proofs.Local.BallStraighten
import Canon.Lemmas.RibbonGraph.CollarPush
import Canon.Lemmas.RibbonGraph.PositiveDerivative
import Canon.Lemmas.RibbonGraph.RowSqueeze

/-!
# Coupons turned upright

A map of space that preserves the orientation at the centre of the cube need not keep the coupons of
a diagram upright.  It does so after a diffeomorphism that shrinks the part of the diagram away from
the faces to a small copy about the centre, turned by the inverse of the differential there.

## Main results

* `DGGPR.Spanning.exists_upright`.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory RibbonGraphB Set Metric Filter

noncomputable section

universe v u

namespace DGGPR.Spanning

/-- A linear map of positive determinant is, up to a homothety, near a given point inverse to a
diffeomorphism supported near this point. -/
theorem exists_turn {A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ}
    (hA : 0 < det3 (A (1, 0, 0)) (A (0, 1, 0)) (A (0, 0, 1))) (c : ℝ × ℝ × ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (g : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)) (M : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (k : ℝ),
      IsCompact K ∧ K ⊆ ball c ρ ∧ (∀ x ∉ K, g x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ g x (1, 0, 0)) (fderiv ℝ g x (0, 1, 0))
          (fderiv ℝ g x (0, 0, 1))) ∧
        0 < k ∧ (∀ v, A (M v) = k • v) ∧ ∀ᶠ y in 𝓝 c, g y = c + M (y - c) := by
  have hinj := injective_of_det3_pos A hA
  let e := (LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv
  have he : ∀ v, A (e.symm v) = v := fun v => e.apply_symm_apply v
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => c + A (x - c) with hΦ
  have hc : Φ c = c := by simp [hΦ]
  have hΦc : ContDiff ℝ ∞ Φ := contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have hΦd : ∀ x, fderiv ℝ Φ x = A := fun x => by
    have h : HasFDerivAt Φ (A.comp (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) x :=
      (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)).const_add c
    exact h.fderiv
  obtain ⟨r, hr, hmaps⟩ := Metric.continuousAt_iff.1 (hΦc.continuous.continuousAt (x := c)) ρ hρ
  obtain ⟨g, K, hK, hKs, hfix, hor, hg⟩ := exists_straighten_ball hr hρ hΦc
    (fun x _ y _ h => sub_left_injective (hinj (add_left_cancel h)))
    (fun x _ => by simpa only [hΦd] using hA) fun x hx => hmaps hx
  refine ⟨g, K, (ρ / r) • (e.symm : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ), ρ / r, hK, hc ▸ hKs, hfix,
    fun x => det3_fderiv_pos_of_preservesAt_space
      (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hor _) x), div_pos hρ hr,
    fun v => ?_, ?_⟩
  · show A ((ρ / r) • e.symm v) = _
    rw [map_smul, he]
  · have h : ∀ᶠ y in 𝓝 c, ‖e.symm (y - c)‖ < r / 4 := by
      have h1 : ContinuousAt (fun y => ‖e.symm (y - c)‖) c :=
        (e.symm.continuous.comp (continuous_id.sub continuous_const)).norm.continuousAt
      exact h1.eventually (gt_mem_nhds (by simpa using hr))
    filter_upwards [h] with y hy
    have h2 := hg (c + e.symm (y - c)) (by rwa [add_sub_cancel_left])
    have h3 : Φ (c + e.symm (y - c)) = y := by
      rw [hΦ]
      dsimp only
      rw [add_sub_cancel_left, he, add_sub_cancel]
    rw [h3, hc, add_sub_cancel_left] at h2
    exact h2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Coupons turned upright.** -/
theorem exists_upright {Q : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hdet : 0 < det3 (fderiv ℝ Q (1 / 2, 1 / 2, 1 / 2) (1, 0, 0))
      (fderiv ℝ Q (1 / 2, 1 / 2, 1 / 2) (0, 1, 0)) (fderiv ℝ Q (1 / 2, 1 / 2, 1 / 2) (0, 0, 1)))
    {μ μ' : ℝ} (hμ : μ < μ') (hμ' : μ' < 1 / 2) (D : Diagram A B)
    (hD : ∀ w ∈ D.figure.2, ∀ q, w.1 q ∈ interior (innerCube μ')) :
    ∃ m : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      (∃ K, IsCompact K ∧ K ⊆ interior (innerCube μ) ∧ ∀ x ∉ K, m x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ m x (1, 0, 0)) (fderiv ℝ m x (0, 1, 0))
          (fderiv ℝ m x (0, 0, 1))) ∧
        ∀ c, ∀ q ∈ unitSquare, 0 < (fderiv ℝ (fun q => Q (m (D.plaque c q))) q (0, 1)).2.2 := by
  set c₀ : ℝ × ℝ × ℝ := (1 / 2, 1 / 2, 1 / 2) with hc₀
  have hc₀μ : c₀ ∈ interior (innerCube μ) := by
    rw [interior_innerCube]
    have h : (1 / 2 : ℝ) ∈ Ioo μ (1 - μ) := ⟨by linarith, by linarith⟩
    exact ⟨h, h, h⟩
  obtain ⟨ρ, hρ, hρs⟩ := Metric.isOpen_iff.1 isOpen_interior c₀ hc₀μ
  obtain ⟨g, K, M, k, hK, hKs, hfix, hgd, hk, hM, hg⟩ := exists_turn hdet c₀ hρ
  -- the ratio of the homothety
  have h1 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ innerCube μ', ∀ᶠ y in 𝓝 (c₀ + ε • (x - c₀)),
      g y = c₀ + M (y - c₀) := by
    refine (isCompact_innerCube μ').eventually_forall_of_forall_eventually fun x _ => ?_
    have hc : Continuous fun z : ℝ × ℝ × ℝ × ℝ => c₀ + z.1 • (z.2 - c₀) := by fun_prop
    have h := hc.tendsto (0, x)
    simp only [zero_smul, add_zero] at h
    exact h.eventually hg.eventually_nhds
  have h2 : ∀ c, ∀ᶠ ε : ℝ in 𝓝 0, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ Q (c₀ + M (ε • (D.plaque c q - c₀)))
        (M (fderiv ℝ (D.plaque c) q (0, 1)))).2.2 := fun c => by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun q hq => ?_
    have hp := D.plaque_contDiff c
    have hc : Continuous fun z : ℝ × ℝ × ℝ => (fderiv ℝ Q (c₀ + M (z.1 • (D.plaque c z.2 - c₀)))
        (M (fderiv ℝ (D.plaque c) z.2 (0, 1)))).2.2 := by
      have h3 := hQ.continuous_fderiv (by simp)
      have h4 := hp.continuous_fderiv (by simp)
      have h5 := hp.continuous
      fun_prop
    refine (hc.tendsto (0, q)).eventually (lt_mem_nhds ?_)
    simp only [zero_smul, map_zero, add_zero, hM]
    exact mul_pos hk (D.plaque_upward c q hq)
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((h1.and (eventually_all.2 h2)).filter_mono
    nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)).exists
  -- the squeeze
  set ν := (μ + μ') / 2 with hν
  have hin : (1 / 2 : ℝ) ∈ Icc μ' (1 - μ') := ⟨hμ'.le, by linarith⟩
  have hr : 0 < (μ' - μ) / 2 := by linarith
  have hac : μ' ≤ (1 / 2 : ℝ) ∧ μ' ≤ (1 / 2 : ℝ) ∧ μ' ≤ (1 / 2 : ℝ) := ⟨hin.1, hin.1, hin.1⟩
  have hcb : (1 / 2 : ℝ) ≤ 1 - μ' ∧ (1 / 2 : ℝ) ≤ 1 - μ' ∧ (1 / 2 : ℝ) ≤ 1 - μ' :=
    ⟨hin.2, hin.2, hin.2⟩
  have hs : 1 - ε ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  set σ := boxSqueeze ((μ' - μ) / 2) (μ', μ', μ') (1 - μ', 1 - μ', 1 - μ') c₀ (1 - ε) with hσ
  have hσfix : ∀ x ∉ innerCube ν, σ x = x := fun x hx => boxSqueeze_eq_self hr fun h => hx <| by
    have h3 : Ioo (μ' - (μ' - μ) / 2) (1 - μ' + (μ' - μ) / 2) ⊆ Icc ν (1 - ν) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨h3 h.1, h3 h.2.1, h3 h.2.2⟩
  have hσbox : ∀ x ∈ innerCube μ', σ x = c₀ + ε • (x - c₀) := fun x hx => by
    rw [hσ, boxSqueeze_eq hr hac hcb hs hx.1 hx.2.1 hx.2.2, sub_sub_cancel]
  have hσd : ∀ x, 0 < det3 (fderiv ℝ σ x (1, 0, 0)) (fderiv ℝ σ x (0, 1, 0))
      (fderiv ℝ σ x (0, 0, 1)) := fun x => det3_fderiv_boxSqueeze_pos hr hac hcb hs x
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_det3_pos (contDiff_boxSqueeze_right _ _ _ _ _)
    (boxSqueeze_injective hr hac hcb hs) hσd (isCompact_innerCube ν) hσfix
  have hm : ⇑(φ.trans g) = g ∘ σ := congrArg (g ∘ ·) hφ
  have hgs : Differentiable ℝ g := g.contMDiff.contDiff.differentiable (by simp)
  have hσs : Differentiable ℝ σ := (contDiff_boxSqueeze_right _ _ _ _ _).differentiable (by simp)
  refine ⟨φ.trans g, ⟨K ∪ innerCube ν, hK.union (isCompact_innerCube ν), ?_, fun x hx => ?_⟩,
    fun x => ?_, fun c q hq => ?_⟩
  · refine union_subset (hKs.trans hρs) ?_
    have h3 : Icc ν (1 - ν) ⊆ Ioo μ (1 - μ) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [interior_innerCube]
    exact prod_mono h3 (prod_mono h3 h3)
  · rw [hm, Function.comp_apply, hσfix x fun h => hx (Or.inr h), hfix x fun h => hx (Or.inl h)]
  · rw [hm, fderiv_comp x (hgs _) (hσs x)]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [det3_map]
    exact mul_pos (hgd _) (hσd x)
  · have hp := D.plaque_contDiff c
    have hq' : D.plaque c q ∈ interior (innerCube μ') := hD _ ⟨c, rfl⟩ ⟨q, hq⟩
    have he : (fun q => Q (φ.trans g (D.plaque c q))) =ᶠ[𝓝 q]
        fun q => Q (c₀ + M (ε • (D.plaque c q - c₀))) := by
      have hc : Continuous fun q => c₀ + ε • (D.plaque c q - c₀) := by
        have := hp.continuous
        fun_prop
      filter_upwards [hp.continuous.continuousAt.eventually (isOpen_interior.mem_nhds hq'),
        hc.continuousAt.eventually (h1 _ (interior_subset hq'))] with q hq hg
      rw [hm, Function.comp_apply, hσbox _ (interior_subset hq), hg, add_sub_cancel_left]
    have hd : HasFDerivAt (fun q => c₀ + M (ε • (D.plaque c q - c₀)))
        (M.comp (ε • fderiv ℝ (D.plaque c) q)) q :=
      (M.hasFDerivAt.comp q
        (((hp.differentiable (by simp) q).hasFDerivAt.sub_const c₀).const_smul ε)).const_add c₀
    have hd' := (hQ.differentiable (by simp) _).hasFDerivAt.comp q hd
    rw [he.fderiv_eq, show fderiv ℝ (fun q => Q (c₀ + M (ε • (D.plaque c q - c₀)))) q = _ from
      hd'.fderiv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, smul_apply, map_smul]
    exact mul_pos hε.1 (by simpa only [map_smul] using h2 c q hq)

end DGGPR.Spanning

end
