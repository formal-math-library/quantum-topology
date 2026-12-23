/-
Families of embedded discs with the same boundary values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.ChartEquivalence
import Canon.Lemmas.FactorizationHomology.SmoothPaths.Proofs.AlexanderAtInfinity

/-!
# Families of embedded discs with the same boundary values

The plane is identified with the open unit disc by the radial map `squeeze 1`. Two continuous
families of embeddings of the closed disc with the same boundary values and images, smooth inside,
are joined through such embeddings.

## Main definitions

* `FactorizationHomology.Bridge.IsPlaneFamily`: a continuous family of embeddings of the plane.

## Main results

* `FactorizationHomology.Bridge.exists_transition`
* `FactorizationHomology.Bridge.exists_homotopy_of_eqOn_sphere`
-/

open Filter Metric Set Topology
open scoped ContDiff unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

variable {T : Type*} [TopologicalSpace T] {e F : T → ℂ → ℂ}

/-- A continuous family of embeddings of the plane with values in given sets. The derivatives need
not be continuous in the parameter. -/
structure IsPlaneFamily (V : T → Set ℂ) (f : T → ℂ → ℂ) : Prop where
  embedding : ∀ t, IsPlaneEmbedding (f t)
  mem : ∀ t v, f t v ∈ V t
  continuous : Continuous fun q : T × ℂ => f q.1 q.2

/-- Two families of embedded discs with the same images differ by a family of maps of the disc. -/
theorem exists_transition
    (hc : ContinuousOn (fun p : T × ℂ => e p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hFc : ContinuousOn (fun p : T × ℂ => F p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hFi : ∀ t, InjOn (F t) (closedBall 0 1)) (hb : ∀ t, F t '' ball 0 1 = e t '' ball 0 1)
    (hs : ∀ t, F t '' sphere 0 1 = e t '' sphere 0 1) :
    ∃ h : T → ℂ → ℂ, ContinuousOn (fun p : T × ℂ => h p.1 p.2) (univ ×ˢ closedBall 0 1) ∧
      (∀ t, MapsTo (h t) (ball 0 1) (ball 0 1)) ∧ (∀ t, MapsTo (h t) (sphere 0 1) (sphere 0 1)) ∧
        ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, F t (h t z) = e t z := by
  have himg : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, e t z ∈ F t '' closedBall 0 1 := fun t z hz => by
    rw [← ball_union_sphere, image_union, hb, hs, ← image_union, ball_union_sphere]
    exact mem_image_of_mem _ hz
  let h : T → ℂ → ℂ := fun t z => Function.invFunOn (F t) (closedBall 0 1) (e t z)
  have hFh : ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, F t (h t z) = e t z := fun t z hz =>
    Function.invFunOn_eq (himg t z hz)
  have hhK : ∀ t, MapsTo (h t) (closedBall 0 1) (closedBall 0 1) := fun t z hz =>
    Function.invFunOn_mem (himg t z hz)
  refine ⟨h, Canon.continuousOn_of_injOn_family (isCompact_closedBall _ _) hFc hFi continuousOn_fst
    (fun p hp => hhK _ hp.2) (hc.congr fun p hp => hFh _ _ hp.2), fun t z hz => ?_,
      fun t z hz => ?_, hFh⟩
  · obtain ⟨w, hw, hwz⟩ := (hb t).symm.subset (mem_image_of_mem (e t) hz)
    rwa [hFi t (hhK t (ball_subset_closedBall hz)) (ball_subset_closedBall hw)
      ((hFh t z (ball_subset_closedBall hz)).trans hwz.symm)]
  · obtain ⟨w, hw, hwz⟩ := (hs t).symm.subset (mem_image_of_mem (e t) hz)
    rwa [hFi t (hhK t (sphere_subset_closedBall hz)) (sphere_subset_closedBall hw)
      ((hFh t z (sphere_subset_closedBall hz)).trans hwz.symm)]

theorem spreadBall_squeeze (v : ℂ) : spreadBall (squeeze 1 v) = v :=
  isPlaneEmbedding_squeeze_one.injective (squeeze_spreadBall (norm_squeeze_one_lt v))

/-- **Families of discs with the same boundary values are joined** through embeddings of the
plane. -/
theorem exists_homotopy_of_eqOn_sphere [CompactSpace T]
    (hc : ContinuousOn (fun p : T × ℂ => e p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hFc : ContinuousOn (fun p : T × ℂ => F p.1 p.2) (univ ×ˢ closedBall 0 1))
    (hFi : ∀ t, InjOn (F t) (closedBall 0 1)) (hb : ∀ t, F t '' ball 0 1 = e t '' ball 0 1)
    (hs : ∀ t, EqOn (F t) (e t) (sphere 0 1)) (he : ∀ t, IsPlaneEmbedding (e t ∘ squeeze 1))
    (hF : ∀ t, IsPlaneEmbedding (F t ∘ squeeze 1)) :
    ∃ H : I × T → ℂ → ℂ, IsPlaneFamily (fun p => e p.2 '' ball 0 1) H ∧
      (∀ t, H (0, t) = e t ∘ squeeze 1) ∧ (∀ t, H (1, t) = F t ∘ squeeze 1) ∧
        ∀ s t, EqOn (F t) (e t) (ball 0 1) → H (s, t) = e t ∘ squeeze 1 := by
  obtain ⟨h, hhc, hhb, hhs, hFh⟩ := exists_transition hc hFc hFi hb fun t => (hs t).image_eq
  have hq : ∀ v, squeeze 1 v ∈ ball (0 : ℂ) 1 := fun v =>
    mem_ball_zero_iff.2 (norm_squeeze_one_lt v)
  have hqc := isPlaneEmbedding_squeeze_one.contDiff.continuous
  have hid : ∀ t, ∀ z ∈ sphere (0 : ℂ) 1, h t z = z := fun t z hz =>
    hFi t (sphere_subset_closedBall (hhs t hz)) (sphere_subset_closedBall hz)
      ((hFh t z (sphere_subset_closedBall hz)).trans (hs t hz).symm)
  let k : T → ℂ → ℂ := fun t v => spreadBall (h t (squeeze 1 v))
  have hk : ∀ t v, squeeze 1 (k t v) = h t (squeeze 1 v) := fun t v =>
    squeeze_spreadBall (mem_ball_zero_iff.1 (hhb t (hq v)))
  have hkc : Continuous fun p : T × ℂ => k p.1 p.2 :=
    contDiffOn_spreadBall.continuousOn.comp_continuous
      (hhc.comp_continuous (f := fun p : T × ℂ => (p.1, squeeze 1 p.2))
        (continuous_fst.prodMk (hqc.comp continuous_snd))
          fun p => ⟨mem_univ _, ball_subset_closedBall (hq p.2)⟩) fun p => hhb _ (hq p.2)
  have hke : ∀ t, IsPlaneEmbedding (k t) := fun t => (he t).of_comp_eq (hF t) fun v => by
    rw [Function.comp_apply, hk, hFh t _ (ball_subset_closedBall (hq v)), Function.comp_apply]
  have hkb : ∀ ε : ℝ, 0 < ε → ∃ R, ∀ t v, R ≤ ‖v‖ → ‖squeeze 1 (k t v) - squeeze 1 v‖ < ε := by
    intro ε hε
    have hcl : IsClosed (univ ×ˢ closedBall (0 : ℂ) 1 : Set (T × ℂ)) :=
      isClosed_univ.prod isClosed_closedBall
    have hK := (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
      ((hhc.sub continuousOn_snd).norm.preimage_isClosed_of_isClosed hcl (isClosed_Ici (a := ε)))
        inter_subset_left
    obtain ⟨m, hm, hmK⟩ : ∃ m < (1 : ℝ), ∀ t, ∀ z ∈ closedBall (0 : ℂ) 1, ε ≤ ‖h t z - z‖ →
        ‖z‖ ≤ m := by
      rcases eq_empty_or_nonempty (univ ×ˢ closedBall (0 : ℂ) 1 ∩
        (fun p : T × ℂ => ‖h p.1 p.2 - p.2‖) ⁻¹' Ici ε) with h0 | h0
      · exact ⟨0, one_pos, fun t z hz hzε =>
          ((eq_empty_iff_forall_notMem.1 h0) (t, z) ⟨⟨mem_univ _, hz⟩, hzε⟩).elim⟩
      · obtain ⟨p, ⟨⟨-, hp⟩, hpε⟩, hmax⟩ := hK.exists_isMaxOn h0 continuous_snd.norm.continuousOn
        refine ⟨‖p.2‖, (mem_closedBall_zero_iff.1 hp).lt_of_ne fun h1 => ?_, fun t z hz hzε =>
          hmax (a := (t, z)) ⟨⟨mem_univ _, hz⟩, hzε⟩⟩
        have hpε' : ε ≤ ‖h p.1 p.2 - p.2‖ := hpε
        rw [hid _ _ (mem_sphere_zero_iff_norm.2 h1), sub_self, norm_zero] at hpε'
        exact hpε'.not_gt hε
    refine ⟨1 + 1 / (1 - m), fun t v hv => ?_⟩
    rw [hk]
    by_contra! hlt
    have h1 := hmK t _ (ball_subset_closedBall (hq v)) hlt
    have h2 := norm_squeeze_sq v
    have h3 := norm_nonneg (squeeze 1 v)
    have h4 : 1 / (1 - m) * (1 - m) = 1 := one_div_mul_cancel (sub_pos.2 hm).ne'
    have h5 : 0 < 1 / (1 - m) := one_div_pos.2 (sub_pos.2 hm)
    have h6 : ‖v‖ ^ 2 * (1 - m) ≤ ‖squeeze 1 v‖ ^ 2 := by
      have h7 : 1 - m ≤ (1 - ‖squeeze 1 v‖) * (1 + ‖squeeze 1 v‖) := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h7 (sq_nonneg ‖v‖)]
    have h7 : 2 * (1 / (1 - m)) ≤ ‖v‖ ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h7 (sub_pos.2 hm).le]
  obtain ⟨H, hHc, hH, hH0, hH1, hHid⟩ := exists_homotopy_id hkc hke hkb
  refine ⟨fun p v => F p.2 (squeeze 1 (H p v)), ⟨fun p => (hF p.2).comp (hH p),
    fun p v => (hb p.2).subset (mem_image_of_mem _ (hq _)), hFc.comp_continuous
      (f := fun p : (I × T) × ℂ => (p.1.2, squeeze 1 (H p.1 p.2)))
        (continuous_fst.snd.prodMk (hqc.comp hHc))
          fun p => ⟨mem_univ _, ball_subset_closedBall (hq _)⟩⟩, fun t => ?_, fun t => ?_,
            fun s t hst => ?_⟩
  · funext v
    show F t (squeeze 1 (H (0, t) v)) = _
    rw [hH0, hk, hFh t _ (ball_subset_closedBall (hq v)), Function.comp_apply]
  · funext v
    show F t (squeeze 1 (H (1, t) v)) = _
    rw [hH1, id_eq, Function.comp_apply]
  · have h1 : k t = id := funext fun v => by
      refine (hF t).injective ?_
      rw [Function.comp_apply, hk, hFh t _ (ball_subset_closedBall (hq v)), id_eq,
        Function.comp_apply, hst (hq v)]
    funext v
    show F t (squeeze 1 (H (s, t) v)) = _
    rw [hHid s t h1, id_eq, hst (hq v), Function.comp_apply]

end FactorizationHomology.Bridge

end
