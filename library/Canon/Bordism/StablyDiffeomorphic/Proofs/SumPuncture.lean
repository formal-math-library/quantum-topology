/-
Sums formed away from a puncture.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Lemmas.Bordism.StableInvariance.SphereDisc
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Punctures and connected sums

The neck of a sum may be shrunk into a small ball, so that a puncture of the summed bordism gives
the same sum of the punctured bordisms.

## Main results

* `BordismB.IsBall.exists_neckMap`: the neck profile, spread along a ball.
* `BordismB.IsSumData.shrink`: the shrunk data of a sum.
* `BordismB.IsInteriorSum.puncture`: sums descend to punctures.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A bordism is a domain of itself. -/
theorem isDomain_id {m : ℕ} {M N : ClosedOrientedManifold m} (W : BordismB M N) :
    IsDomain W.orientation W id :=
  ⟨injective_id, contMDiff_id, fun {_ _ _ _ _} _ {_ _ _} _ _ hf => hf,
    Manifold.Orientation.preserves_iff_forall_preservesAt.2 fun x =>
      W.orientation.preservesAt_id x⟩

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A radial map of `ℝ^(m + 1)` without the origin, the identity outside the ball of radius `2`,
spreads along a positive embedding of `ℝ^(m + 1)`. -/
theorem exists_neckMap {X : BordismB M N} {og : Manifold.Orientation (𝓡∂ (m + 1)) X.carrier}
    {i : EuclideanSpace ℝ (Fin (m + 1)) → X.carrier}
    (hd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞ i)
    (hi : Injective i) (ho : (Manifold.Orientation.euclidean (m + 1)).Preserves og i)
    {ρ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hρd : ∀ v, v ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) ∞ ρ v)
    (hρo : ∀ v, v ≠ 0 → (Manifold.Orientation.euclidean (m + 1)).PreservesAt
      (Manifold.Orientation.euclidean (m + 1)) ρ v)
    (hρinj : InjOn ρ {0}ᶜ) (hρr : ρ '' {0}ᶜ = (closedBall 0 (1 / 2))ᶜ)
    (hρid : ∀ v, 2 ≤ ‖v‖ → ρ v = v) :
    ∃ R : X.carrier → X.carrier, (∀ v, R (i v) = i (ρ v)) ∧ (∀ x, x ∉ range i → R x = x) ∧
      IsLocalDiffeomorphOn (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ R {i 0}ᶜ ∧ InjOn R {i 0}ᶜ ∧
      (∀ x, x ≠ i 0 → og.PreservesAt og R x) ∧ R '' {i 0}ᶜ = (i '' closedBall 0 (1 / 2))ᶜ := by
  let R : X.carrier → X.carrier := Function.extend i (i ∘ ρ) id
  have hR : ∀ v, R (i v) = i (ρ v) := fun v => hi.extend_apply _ _ v
  have hout : ∀ x, x ∉ range i → R x = x := fun x hx => Function.extend_apply' _ _ _ hx
  have hρne : ∀ v, v ≠ 0 → ρ v ∉ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2) :=
    fun v hv => hρr.subset ⟨v, hv, rfl⟩
  have hcl : IsClosed (i '' closedBall 0 3) :=
    ((isCompact_closedBall 0 3).image hd.contMDiff.continuous).isClosed
  have hid : ∀ x, x ∉ i '' closedBall 0 3 → R =ᶠ[𝓝 x] id := fun x hx => by
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    by_cases hy' : y ∈ range i
    · obtain ⟨v, rfl⟩ := hy'
      rw [hR, hρid v]
      · rfl
      · by_contra hv
        exact hy ⟨v, mem_closedBall_zero_iff.2 (by linarith), rfl⟩
    · exact hout y hy'
  have hloc : ∀ x, x ≠ i 0 → IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ R x ∧
      og.PreservesAt og R x := by
    intro x hx
    by_cases hx' : x ∈ range i
    · obtain ⟨v, rfl⟩ := hx'
      have hv : v ≠ 0 := fun e => hx (congrArg i e)
      have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) (𝓡∂ (m + 1)) ∞
          (R ∘ i) v :=
        Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (IsLocalDiffeomorphAt.comp _ _ (hρd v hv) (hd _))
          (Eventually.of_forall fun u => (hR u).symm)
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (hd v) h1
      refine ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (ho v) ?_
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((hd v).contMDiffAt.mdifferentiableAt (by simp))⟩
      exact (Manifold.Orientation.PreservesAt.comp (ho (ρ v)) (hρo v hv)
        ((hd _).contMDiffAt.mdifferentiableAt (by simp))
        ((hρd v hv).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (Eventually.of_forall fun u => (hR u).symm)
    · have he := hid x fun h => hx' (image_subset_range _ _ h)
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡∂ (m + 1)) X.carrier ∞).isLocalDiffeomorph x) he.symm,
        (og.preservesAt_id x).congr_of_eventuallyEq he.symm⟩
  refine ⟨R, hR, hout, fun x => (hloc x x.2).1, ?_, fun x hx => (hloc x hx).2, ?_⟩
  · intro x hx y hy e
    by_cases hx' : x ∈ range i <;> by_cases hy' : y ∈ range i
    · obtain ⟨v, rfl⟩ := hx'
      obtain ⟨w, rfl⟩ := hy'
      rw [hR, hR] at e
      exact congrArg i (hρinj (fun h => hx (congrArg i h)) (fun h => hy (congrArg i h)) (hi e))
    · obtain ⟨v, rfl⟩ := hx'
      rw [hR, hout y hy'] at e
      exact absurd ⟨_, e⟩ hy'
    · obtain ⟨w, rfl⟩ := hy'
      rw [hR, hout x hx'] at e
      exact absurd ⟨_, e.symm⟩ hx'
    · rwa [hout x hx', hout y hy'] at e
  · refine subset_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩ ⟨w, hw, hwx⟩
      by_cases hx' : x ∈ range i
      · obtain ⟨v, rfl⟩ := hx'
        rw [hR] at hwx
        exact hρne v (fun e => hx (congrArg i e)) (hi hwx ▸ hw)
      · rw [hout x hx'] at hwx
        exact hx' ⟨w, hwx⟩
    · by_cases hy' : y ∈ range i
      · obtain ⟨w, rfl⟩ := hy'
        obtain ⟨v, hv, rfl⟩ := hρr.symm.subset (fun h => hy ⟨w, h, rfl⟩ : w ∈ _)
        exact ⟨i v, fun e => hv (hi e), hR v⟩
      · exact ⟨y, fun e => hy' ⟨0, e.symm⟩, hout y hy'⟩

variable {A B : ClosedOrientedManifold 3}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}

/-- The neck of a sum may be moved into the image of the ball of radius `2`. -/
theorem IsSumData.shrink {W W' : BordismB A B} {i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier} {j₁ : W.carrier → W'.carrier}
    {j₂ : S.carrier → W'.carrier} (h : IsSumData stdOrientation S W W' i₁ i₂ j₁ j₂) :
    ∃ i₁' i₂' j₁' j₂', IsSumData stdOrientation S W W' i₁' i₂' j₁' j₂' ∧
      range i₁' ⊆ i₁ '' ball 0 2 := by
  obtain ⟨σ, ρ, hσd, hσi, hσ0, hσr, hσo, hρd, hρo, hρinj, hρr, hρid, hρσ, hρσr, -⟩ :=
    Manifold.exists_neckShrink (n := 3) (by norm_num)
  obtain ⟨R₁, hR₁, hR₁out, hR₁d, hR₁i, hR₁o, hR₁r⟩ :=
    exists_neckMap h.left h.left_inj h.preserves hρd hρo hρinj hρr hρid
  obtain ⟨R₂, hR₂, -, hR₂d, hR₂i, hR₂o, hR₂r⟩ :=
    exists_neckMap h.right h.right_inj h.reverses hρd hρo hρinj hρr hρid
  have e₁ : (i₁ ∘ σ) 0 = i₁ 0 := congrArg i₁ hσ0
  have e₂ : (i₂ ∘ σ) 0 = i₂ 0 := congrArg i₂ hσ0
  have hσne : ∀ v, v ≠ 0 → σ v ≠ 0 := fun v hv e => hv (hσi (e.trans hσ0.symm))
  have hne₁ : ∀ x, x ≠ i₁ 0 → R₁ x ≠ i₁ 0 := fun x hx e =>
    hR₁r.subset ⟨x, hx, rfl⟩ ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hne₂ : ∀ x, x ≠ i₂ 0 → R₂ x ≠ i₂ 0 := fun x hx e =>
    hR₂r.subset ⟨x, hx, rfl⟩ ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hi1 : (j₁ ∘ R₁) '' {i₁ 0}ᶜ = j₁ '' (i₁ '' closedBall 0 (1 / 2))ᶜ := by
    rw [image_comp, hR₁r]
  have hi2 : (j₂ ∘ R₂) '' {i₂ 0}ᶜ = j₂ '' (i₂ '' closedBall 0 (1 / 2))ᶜ := by
    rw [image_comp, hR₂r]
  have hK₁ : ∀ x, x ∉ i₁ '' closedBall 0 (1 / 2) → x ≠ i₁ 0 := fun x hx e =>
    hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hK₂ : ∀ x, x ∉ i₂ '' closedBall 0 (1 / 2) → x ≠ i₂ 0 := fun x hx e =>
    hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hnorm : ∀ v : EuclideanSpace ℝ (Fin 4),
      ‖EuclideanGeometry.inversion 0 1 v‖ = 1 / ‖v‖ := fun v => by
    rw [Manifold.inversion_eq_div_sq_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ‖v‖ 0 with e | e
    · simp [e]
    · field_simp
  refine ⟨i₁ ∘ σ, i₂ ∘ σ, j₁ ∘ R₁, j₂ ∘ R₂, ?_, by rw [range_comp, hσr]⟩
  exact
    { left := fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (h.left _)
      left_inj := h.left_inj.comp hσi
      right := fun v => IsLocalDiffeomorphAt.comp _ _ (hσd v) (h.right _)
      right_inj := h.right_inj.comp hσi
      preserves := fun v => Manifold.Orientation.PreservesAt.comp (h.preserves _) (hσo v)
        ((h.left _).contMDiffAt.mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp))
      reverses := fun v => Manifold.Orientation.PreservesAt.comp (h.reverses _) (hσo v)
        ((h.right _).contMDiffAt.mdifferentiableAt (by simp))
        ((hσd v).contMDiffAt.mdifferentiableAt (by simp))
      smooth₁ := fun x => by
        have hx : (x : W.carrier) ≠ i₁ 0 := e₁ ▸ x.2
        exact IsLocalDiffeomorphAt.comp _ _ (hR₁d ⟨x, hx⟩) (h.smooth₁ ⟨_, hne₁ _ hx⟩)
      injOn₁ := by
        rw [e₁]
        exact fun x hx y hy e => hR₁i hx hy (h.injOn₁ (hne₁ _ hx) (hne₁ _ hy) e)
      smooth₂ := fun x => by
        have hx : (x : S.carrier) ≠ i₂ 0 := e₂ ▸ x.2
        exact IsLocalDiffeomorphAt.comp _ _ (hR₂d ⟨x, hx⟩) (h.smooth₂ ⟨_, hne₂ _ hx⟩)
      injOn₂ := by
        rw [e₂]
        exact fun x hx y hy e => hR₂i hx hy (h.injOn₂ (hne₂ _ hx) (hne₂ _ hy) e)
      preserves₁ := fun x hx => by
        rw [e₁] at hx
        exact Manifold.Orientation.PreservesAt.comp (h.preserves₁ _ (hne₁ _ hx)) (hR₁o x hx)
          ((h.smooth₁ ⟨_, hne₁ _ hx⟩).contMDiffAt.mdifferentiableAt (by simp))
          ((hR₁d ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp))
      preserves₂ := fun x hx => by
        rw [e₂] at hx
        exact Manifold.Orientation.PreservesAt.comp (h.preserves₂ _ (hne₂ _ hx))
          (Manifold.Orientation.preservesAt_neg_neg_iff.1 (hR₂o x hx))
          ((h.smooth₂ ⟨_, hne₂ _ hx⟩).contMDiffAt.mdifferentiableAt (by simp))
          ((hR₂d ⟨x, hx⟩).contMDiffAt.mdifferentiableAt (by simp))
      cover := by
        rw [e₁, e₂, hi1, hi2, eq_univ_iff_forall]
        intro y
        rcases h.cover.symm.subset (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨z, hz, rfl⟩
        · by_cases hxK : x ∈ i₁ '' closedBall 0 (1 / 2)
          · obtain ⟨v, hv, rfl⟩ := hxK
            have hv0 : v ≠ 0 := fun e => hx (congrArg i₁ e)
            refine Or.inr ⟨_, ?_, (h.glue v hv0).symm⟩
            rintro ⟨w, hw, e⟩
            rw [h.right_inj e, mem_closedBall_zero_iff, hnorm,
              div_le_iff₀ (norm_pos_iff.2 hv0)] at hw
            rw [mem_closedBall_zero_iff] at hv
            nlinarith
          · exact Or.inl ⟨x, hxK, rfl⟩
        · by_cases hzK : z ∈ i₂ '' closedBall 0 (1 / 2)
          · obtain ⟨w, hw, rfl⟩ := hzK
            have hw0 : w ≠ 0 := fun e => hz (congrArg i₂ e)
            have hv0 : EuclideanGeometry.inversion 0 1 w ≠ 0 := fun e =>
              hw0 ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
            refine Or.inl ⟨_, ?_, (h.glue _ hv0).trans (congrArg (j₂ ∘ i₂)
              (EuclideanGeometry.inversion_inversion _ one_ne_zero _))⟩
            rintro ⟨u, hu, e⟩
            rw [h.left_inj e, mem_closedBall_zero_iff, hnorm,
              div_le_iff₀ (norm_pos_iff.2 hw0)] at hu
            rw [mem_closedBall_zero_iff] at hw
            nlinarith
          · exact Or.inr ⟨z, hzK, rfl⟩
      inter := by
        have hr : (j₁ ∘ R₁) '' ((i₁ ∘ σ) '' {0}ᶜ) =
            j₁ '' (i₁ '' (ball 0 2 \ closedBall 0 (1 / 2))) := by
          rw [← hρσr, image_comp i₁ σ, image_comp j₁ R₁]
          congr 1
          simp only [image_image, hR₁]
        rw [e₁, e₂, hi1, hi2, hr]
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨x, hx, rfl⟩, ⟨z, hz, e⟩⟩
          obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq (hK₁ x hx) (hK₂ z hz) e.symm
          refine ⟨_, ⟨v, ⟨?_, fun hv' => hx ⟨v, hv', rfl⟩⟩, rfl⟩, rfl⟩
          rw [mem_ball_zero_iff]
          by_contra hv2
          refine hz ⟨_, ?_, rfl⟩
          rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ (norm_pos_iff.2 hv)]
          linarith
        · rintro _ ⟨_, ⟨v, ⟨hv2, hv⟩, rfl⟩, rfl⟩
          have hv0 : v ≠ 0 := fun e => hv (e ▸ mem_closedBall_self (by norm_num))
          refine ⟨⟨_, fun ⟨w, hw, e⟩ => hv (h.left_inj e ▸ hw), rfl⟩, _, ?_, (h.glue v hv0).symm⟩
          rintro ⟨w, hw, e⟩
          rw [h.right_inj e, mem_closedBall_zero_iff, hnorm,
            div_le_iff₀ (norm_pos_iff.2 hv0)] at hw
          rw [mem_ball_zero_iff] at hv2
          linarith
      glue := fun x hx => by
        simp only [Function.comp_apply, hR₁, hR₂]
        rw [← hρσ x hx]
        exact h.glue _ fun e =>
          hρr.subset ⟨σ x, hσne x hx, rfl⟩ (e ▸ mem_closedBall_self (by norm_num))
      map_inEnd := fun a => by
        rw [Function.comp_apply, hR₁out _ fun ⟨v, hv⟩ =>
          h.isBall.notMem_boundary v (hv ▸ inEnd_mem_boundary W a), h.map_inEnd]
      map_outEnd := fun b => by
        rw [Function.comp_apply, hR₁out _ fun ⟨v, hv⟩ =>
          h.isBall.notMem_boundary v (hv ▸ outEnd_mem_boundary W b), h.map_outEnd] }

/-- **Sums descend to punctures.** -/
theorem IsInteriorSum.puncture {N : ClosedOrientedManifold 3}
    {U V : BordismB (ClosedOrientedManifold.empty 3) N} [ConnectedSpace U.carrier]
    [ConnectedSpace V.carrier] {P Q : BordismB (ClosedOrientedManifold.sphere 3) N}
    {i : EuclideanSpace ℝ (Fin 4) → U.carrier} {k : EuclideanSpace ℝ (Fin 4) → V.carrier}
    (hs : IsInteriorSum S U V) (hP : U.IsPuncture i P) (hQ : V.IsPuncture k Q) :
    IsInteriorSum S P Q := by
  obtain ⟨b₁, b₂, c₁, c₂, hb⟩ := hs.exists_euclidean
  obtain ⟨i₁, i₂, j₁, j₂, h, hr⟩ := hb.shrink
  obtain ⟨σ, -, hσd, hσi, -, hσr, hσo, -⟩ := Manifold.exists_neckShrink (n := 3) (by norm_num)
  let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 5
  have hed : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      (fun v : EuclideanSpace ℝ (Fin 4) => e + v) :=
    (Diffeomorph.mk (Equiv.addLeft e) (contDiff_const.add contDiff_id).contMDiff
      (contDiff_const.add contDiff_id).contMDiff).isLocalDiffeomorph
  have heo : ∀ v, (Manifold.Orientation.euclidean 4).PreservesAt
      (Manifold.Orientation.euclidean 4) (fun u => e + σ u) v := fun v => by
    obtain ⟨A, hA, hAo⟩ := hσo v
    refine ⟨A, fun w => (hA w).trans ?_, hAo⟩
    rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, fderiv_const_add]
    rfl
  let a : EuclideanSpace ℝ (Fin 4) → U.carrier := fun v => b₁ (e + σ v)
  have ha : U.IsBall a :=
    ⟨fun v => IsLocalDiffeomorphAt.comp _ _
        (IsLocalDiffeomorphAt.comp _ _ (hσd v) (hed _)) (hb.left _),
      fun v w hvw => hσi (add_left_cancel (hb.left_inj hvw)),
      fun v => Manifold.Orientation.PreservesAt.comp (hb.preserves _) (heo v)
        ((hb.left _).contMDiffAt.mdifferentiableAt (by simp))
        ((IsLocalDiffeomorphAt.comp _ _ (hσd v) (hed _)).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hdisj : ∀ v w, a v ≠ i₁ w := fun v w hvw => by
    obtain ⟨u, hu, huw⟩ := hr ⟨w, rfl⟩
    have h1 : e + σ v = u := hb.left_inj (hvw.trans huw.symm)
    have h2 : ‖σ v‖ < 2 := mem_ball_zero_iff.1 (hσr.subset ⟨v, rfl⟩)
    rw [mem_ball_zero_iff, ← h1] at hu
    have he : ‖e‖ = 5 := by simp [e]
    have h3 : ‖e‖ - ‖σ v‖ ≤ ‖e + σ v‖ := by
      simpa using norm_sub_norm_le e (-σ v)
    linarith
  have ha0 : ∀ v, a v ≠ i₁ 0 := fun v => hdisj v 0
  let c : EuclideanSpace ℝ (Fin 4) → V.carrier := j₁ ∘ a
  have hc : V.IsBall c :=
    ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (ha.1 v) (h.smooth₁ ⟨a v, ha0 v⟩),
      fun v w hvw => ha.2.1 (h.inj_left (ha0 v) (ha0 w) hvw),
      fun v => Manifold.Orientation.PreservesAt.comp (h.preserves₁ _ (ha0 v)) (ha.2.2 v)
        ((h.smooth₁ ⟨a v, ha0 v⟩).contMDiffAt.mdifferentiableAt (by simp))
        ((ha.1 v).contMDiffAt.mdifferentiableAt (by simp))⟩
  obtain ⟨P₀, hP₀⟩ := exists_isPuncture (by norm_num) ha
  obtain ⟨Q₀, hQ₀⟩ := exists_isPuncture (by norm_num) hc
  refine ((?_ : IsInteriorSum S P₀ Q₀).of_equiv_left (hP₀.equiv hP)).of_equiv_right (hQ₀.equiv hQ)
  obtain ⟨-, u, hu, hur, huin, huout⟩ := hP₀
  obtain ⟨-, v, hv, hvr, hvin, hvout⟩ := hQ₀
  have : Nonempty P₀.carrier :=
    ⟨P₀.inEnd (ClosedOrientedManifold.nonempty_sphere_carrier 3).some⟩
  have : Nonempty Q₀.carrier :=
    ⟨Q₀.inEnd (ClosedOrientedManifold.nonempty_sphere_carrier 3).some⟩
  have hbig : range i₁ ⊆ range u := fun x ⟨w, hw⟩ => by
    rw [hur]
    rintro ⟨z, -, hz⟩
    exact hdisj z w (hz.trans hw.symm)
  have hu0 : u (invFun u (i₁ 0)) = i₁ 0 := invFun_eq (hbig ⟨0, rfl⟩)
  have hune : ∀ x, x ≠ invFun u (i₁ 0) → u x ≠ i₁ 0 := fun x hx e =>
    hx (by rw [← e, leftInverse_invFun hu.1 x])
  have hiff : ∀ x, x ≠ i₁ 0 → (x ∈ range u ↔ j₁ x ∈ range v) := fun x hx => by
    rw [hur, hvr, mem_compl_iff, mem_compl_iff, not_iff_not]
    exact ⟨fun ⟨z, hz, e⟩ => ⟨z, hz, congrArg j₁ e⟩,
      fun ⟨z, hz, e⟩ => ⟨z, hz, h.inj_left (ha0 z) hx e⟩⟩
  have hj₂ : ∀ y, y ≠ i₂ 0 → j₂ y ∈ range v := fun y hy => by
    rw [hvr]
    rintro ⟨z, -, hz⟩
    obtain ⟨w, -, hw, -⟩ := h.exists_of_eq (ha0 z) hy hz
    exact hdisj z w hw
  let f₁ : P₀.carrier → Q₀.carrier := fun x => invFun v (j₁ (u x))
  let f₂ : S.carrier → Q₀.carrier := fun y => invFun v (j₂ y)
  have hf₁ : ∀ x, x ≠ invFun u (i₁ 0) → v (f₁ x) = j₁ (u x) := fun x hx =>
    invFun_eq ((hiff _ (hune x hx)).1 ⟨x, rfl⟩)
  have hf₂ : ∀ y, y ≠ i₂ 0 → v (f₂ y) = j₂ y := fun y hy => invFun_eq (hj₂ y hy)
  have hu' : ∀ w, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ u (invFun u (i₁ w)) := fun w =>
    hu.isLocalDiffeomorphAt (by
      rw [invFun_eq (hbig ⟨w, rfl⟩)]
      exact mem_of_superset (h.left.isOpen_range.mem_nhds ⟨w, rfl⟩) hbig)
  have hd₁ : ∀ x, x ≠ invFun u (i₁ 0) → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f₁ x :=
    fun x hx => hu.isLocalDiffeomorphAt_lift hv
      (by
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
        exact hf₁ z hz)
      (h.smooth₁ ⟨u x, hune x hx⟩)
      (by
        filter_upwards [isOpen_compl_singleton.mem_nhds (hune x hx)] with z hz
        exact hiff z hz)
  have hd₂ : ∀ y, y ≠ i₂ 0 → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f₂ y := fun y hy =>
    (isDomain_id S).isLocalDiffeomorphAt_lift hv
      (by
        filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
        exact hf₂ z hz)
      (h.smooth₂ ⟨y, hy⟩)
      (by
        filter_upwards [isOpen_compl_singleton.mem_nhds (show id y ≠ i₂ 0 from hy)] with z hz
        exact ⟨fun _ => hj₂ z hz, fun _ => ⟨z, rfl⟩⟩)
  have hud : ∀ x, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) u x := fun x =>
    hu.2.1.mdifferentiableAt (by simp)
  have hvd : ∀ x, MDifferentiableAt (𝓡∂ 4) (𝓡∂ 4) v x := fun x =>
    hv.2.1.mdifferentiableAt (by simp)
  refine IsSumData.isInteriorSum (o := stdOrientation) (i₁ := fun w => invFun u (i₁ w))
    (i₂ := i₂) (j₁ := f₁) (j₂ := f₂) ?_
  exact
    { left := fun w => by
        have h1 := Manifold.invFun_eventuallyEq_localInverse (hu' w) hu.1
        rw [invFun_eq (hbig ⟨w, rfl⟩)] at h1
        refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
          (f := (hu' w).localInverse ∘ i₁) (IsLocalDiffeomorphAt.comp _ _ (h.left w) ?_) ?_
        · have h2 := (hu' w).localInverse_isLocalDiffeomorphAt
          rwa [invFun_eq (hbig ⟨w, rfl⟩)] at h2
        · exact (h.left.contMDiff.continuous.continuousAt.eventually h1).mono fun z hz => hz.symm
      left_inj := fun x y (e : invFun u (i₁ x) = invFun u (i₁ y)) => h.left_inj (by
        rw [← invFun_eq (hbig ⟨x, rfl⟩), e, invFun_eq (hbig ⟨y, rfl⟩)])
      right := h.right
      right_inj := h.right_inj
      preserves := fun w => by
        refine Manifold.Orientation.PreservesAt.of_comp_left (hu.2.2.2 _) ?_ (hud _) ?_
        · exact (h.preserves w).congr_of_eventuallyEq
            (Eventually.of_forall fun z => (invFun_eq (hbig ⟨z, rfl⟩)).symm)
        · refine (((hu' w).localInverse_isLocalDiffeomorphAt.contMDiffAt.mdifferentiableAt
            (by simp)).congr_of_eventuallyEq
            (Manifold.invFun_eventuallyEq_localInverse (hu' w) hu.1)
            |> fun h' => ?_)
          rw [invFun_eq (hbig ⟨w, rfl⟩)] at h'
          exact h'.comp w ((h.left w).contMDiffAt.mdifferentiableAt (by simp))
      reverses := h.reverses
      smooth₁ := fun x => hd₁ _ x.2
      injOn₁ := fun x hx y hy e => hu.1 (h.inj_left (hune x hx) (hune y hy)
        (by rw [← hf₁ x hx, e, hf₁ y hy]))
      smooth₂ := fun y => hd₂ _ y.2
      injOn₂ := fun x hx y hy e => h.injOn₂ hx hy (by rw [← hf₂ x hx, e, hf₂ y hy])
      preserves₁ := fun x hx => by
        refine Manifold.Orientation.PreservesAt.of_comp_left (hv.2.2.2 _) ?_ (hvd _)
          ((hd₁ x hx).contMDiffAt.mdifferentiableAt (by simp))
        refine (Manifold.Orientation.PreservesAt.comp (h.preserves₁ _ (hune x hx)) (hu.2.2.2 x)
          ((h.smooth₁ ⟨_, hune x hx⟩).contMDiffAt.mdifferentiableAt (by simp))
          (hud x)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hx] with z hz
        exact (hf₁ z hz).symm
      preserves₂ := fun y hy => by
        refine Manifold.Orientation.PreservesAt.of_comp_left (hv.2.2.2 _) ?_ (hvd _)
          ((hd₂ y hy).contMDiffAt.mdifferentiableAt (by simp))
        refine (h.preserves₂ y hy).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
        exact (hf₂ z hz).symm
      cover := by
        refine eq_univ_iff_forall.2 fun z => ?_
        rcases h.cover.symm.subset (mem_univ (v z)) with ⟨x, hx, e⟩ | ⟨y, hy, e⟩
        · obtain ⟨p, rfl⟩ := (hiff x hx).2 ⟨z, e.symm⟩
          refine Or.inl ⟨p, fun hp => hx ((congrArg u hp).trans hu0), hv.1 ?_⟩
          rw [hf₁ p fun hp => hx ((congrArg u hp).trans hu0), e]
        · exact Or.inr ⟨y, hy, hv.1 ((hf₂ y hy).trans e)⟩
      inter := by
        refine subset_antisymm ?_ ?_
        · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, e⟩⟩
          obtain ⟨w, hw, hxw, -⟩ := h.exists_of_eq (hune x hx) hy
            (by rw [← hf₁ x hx, ← e, hf₂ y hy])
          exact ⟨x, ⟨w, hw, (congrArg (invFun u) hxw).symm.trans (leftInverse_invFun hu.1 x)⟩, rfl⟩
        · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          have hx : invFun u (i₁ w) ≠ invFun u (i₁ 0) := fun e => hw (h.left_inj (by
            rw [← invFun_eq (hbig ⟨w, rfl⟩), e, hu0]))
          refine ⟨⟨_, hx, rfl⟩, i₂ (EuclideanGeometry.inversion 0 1 w), fun e => hw ?_, hv.1 ?_⟩
          · exact (EuclideanGeometry.inversion_eq_center one_ne_zero).1 (h.right_inj e)
          · rw [hf₁ _ hx, invFun_eq (hbig ⟨w, rfl⟩), h.glue w hw]
            exact hf₂ _ fun e => hw
              ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 (h.right_inj e))
      glue := fun w hw => by
        show invFun v (j₁ (u (invFun u (i₁ w)))) = _
        rw [invFun_eq (hbig ⟨w, rfl⟩), h.glue w hw]
      map_inEnd := fun z => hv.1 (by
        have hz : P₀.inEnd z ≠ invFun u (i₁ 0) := fun e =>
          hdisj z.1 0 ((huin z).symm.trans (by rw [e, hu0]))
        rw [hf₁ _ hz]
        exact (congrArg j₁ (huin z)).trans (hvin z).symm)
      map_outEnd := fun z => hv.1 (by
        have hz : P₀.outEnd z ≠ invFun u (i₁ 0) := fun e =>
          h.isBall.notMem_boundary 0 (by
            rw [← hu0, ← e, huout]; exact outEnd_mem_boundary U z)
        rw [hf₁ _ hz, huout, hvout, h.map_outEnd]) }

end BordismB
