/-
The part of a product with the line without a tube does not depend on the place of the tube.
-/
import Canon.Bordism.SemisimpleLocalOperators.Proofs.BandTube

/-!
# Moving tubes in the product with the line

Diffeomorphisms of the plane supported in a strip extend to `K × ℝ` through the tube of a band of
spheres, so the part of `K × ℝ` over an interval without a tube over a disc depends neither on the
interval nor on the disc.

## Main results

* `RefinedNotions.exists_extend`: the extension.
* `RefinedNotions.exists_forall_isTubeStrip`: one bordism is the part for all intervals and discs.
-/

open Set Function BordismB Module HandleCalculus.RoundAlgebra Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

variable {K : ClosedOrientedManifold 3} {Y : ClosedOrientedManifold 3}
  {e : Y.carrier ≃ₘ^∞⟮𝓡 3, (𝓡 2).prod (𝓡 1)⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle}
  {β : ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → K.carrier}

/-- The change of the second coordinate of the plane by an increasing affine map. -/
def heightMap (l m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeSplit.symm (v 0, m + l * v 1)

/-- The first coordinate is kept. -/
theorem heightMap_zero (l m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : heightMap l m v 0 = v 0 :=
  congrArg Prod.fst (planeSplit.apply_symm_apply (v 0, m + l * v 1))

/-- The second coordinate is changed by the affine map. -/
theorem heightMap_one (l m : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : heightMap l m v 1 = m + l * v 1 :=
  congrArg Prod.snd (planeSplit.apply_symm_apply (v 0, m + l * v 1))

/-- The derivative of an affine map. -/
theorem hasDerivAt_affine (l m t : ℝ) : HasDerivAt (fun t : ℝ => m + l * t) l t := by
  simpa using ((hasDerivAt_id t).const_mul l).const_add m

/-- Increasing affine maps preserve orientation. -/
theorem preservesAt_affine {l : ℝ} (hl : 0 < l) (m t : ℝ) :
    Manifold.lineOrientation.PreservesAt Manifold.lineOrientation (fun t : ℝ => m + l * t) t :=
  Manifold.Orientation.preservesAt_ofModel_of_hasDerivAt_pos (hasDerivAt_affine l m t) hl _

/-- Increasing affine maps are local diffeomorphisms. -/
theorem isLocalDiffeomorph_affine {l : ℝ} (hl : 0 < l) (m : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => m + l * t := fun t =>
  RoundModel.lineMap_spec (by fun_prop) (hasDerivAt_affine l m t) hl.ne'

/-- The change of the second coordinate is an orientation-preserving embedding. -/
theorem isEmb_heightMap {l : ℝ} (hl : 0 < l) (m : ℝ) :
    IsEmb (Manifold.Orientation.euclidean 2) (heightMap l m) := by
  have hs : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : ℝ → ℝ) fun t : ℝ => m + l * t) := fun p => IsLocalDiffeomorphAt.prodMap
    ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
    (isLocalDiffeomorph_affine hl m p.2)
  refine ⟨fun v => ((planeSplit.isLocalDiffeomorph v).comp _ _ (hs _)).comp _ _
    (planeSplit.symm.isLocalDiffeomorph _), fun v w h => planeSplit.injective ?_, fun v => ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp only [heightMap_zero, heightMap_one] at h0 h1
    exact Prod.ext h0 (mul_left_cancel₀ hl.ne' (add_left_cancel h1))
  · have h1 := Manifold.Orientation.PreservesAt.prodMap (p := planeSplit v)
      (Manifold.lineOrientation.preservesAt_id _) (preservesAt_affine hl m _)
      mdifferentiableAt_id ((isLocalDiffeomorph_affine hl m _).mdifferentiableAt (by simp))
    have h2 : (Manifold.Orientation.euclidean 2).PreservesAt
        (Manifold.lineOrientation.prod Manifold.lineOrientation)
        (Prod.map (id : ℝ → ℝ) (fun t : ℝ => m + l * t) ∘ planeSplit) v :=
      h1.comp (preserves_planeSplit v) ((hs _).mdifferentiableAt (by simp))
        (planeSplit.mdifferentiable (by simp) v)
    exact Manifold.Orientation.PreservesAt.comp (g := planeSplit.symm)
      (f := Prod.map (id : ℝ → ℝ) (fun t : ℝ => m + l * t) ∘ planeSplit)
      (preserves_planeSplit.diffeomorph_symm _) h2 (planeSplit.symm.mdifferentiable (by simp) _)
      (((hs _).mdifferentiableAt (by simp)).comp v (planeSplit.mdifferentiable (by simp) v))

/-- A diffeomorphism of the plane supported in a strip extends to `K × ℝ`. -/
theorem exists_extend (hβ : IsSphereBand K β) {a b : ℝ}
    {h : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2)}
    (ho : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2) h)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C) (hCa : ∀ v ∈ C, v 1 ∈ Ioo a b)
    (hCh : ∀ v ∉ C, h v = v) :
    ∃ Ψ : (K.carrier × ℝ) ≃ₘ^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), (𝓡 3).prod 𝓘(ℝ, ℝ)⟯ (K.carrier × ℝ),
      (lineProd K).Preserves (lineProd K) Ψ ∧
      (∀ q, Ψ (bandTube β q) = bandTube β (Prod.map id h q)) ∧
      ∀ p, p.2 ∉ Ioo a b → Ψ p = p := by
  obtain ⟨hF, hFi, hFo⟩ := bandTube_spec hβ
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  set Γ := (Diffeomorph.refl (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).prodCongr h
  obtain ⟨Ψ, hΨ, hΨ'⟩ := Manifold.exists_diffeomorph_comp_eq (I := (𝓡 3).prod 𝓘(ℝ, ℝ)) hFi hF
    (isCompact_univ.prod hC) Γ fun q hq => Prod.ext rfl (hCh q.2 fun h => hq ⟨mem_univ _, h⟩)
  have hfix : ∀ p ∉ bandTube β '' (univ ×ˢ C), Ψ p = p := fun p hp => by
    by_cases hr : p ∈ range (bandTube β)
    · obtain ⟨q, rfl⟩ := hr
      rw [hΨ]
      exact congrArg _ (Prod.ext rfl (hCh q.2 fun h => hp ⟨q, ⟨mem_univ _, h⟩, rfl⟩))
    · exact hΨ' p hr
  refine ⟨Ψ, fun p => ?_, hΨ, fun p hp => hfix p ?_⟩
  · by_cases hr : p ∈ range (bandTube β)
    · obtain ⟨q, rfl⟩ := hr
      refine Manifold.Orientation.PreservesAt.of_comp_right (hFo q) ?_
        (Ψ.mdifferentiable (by simp) _) ((hF q).mdifferentiableAt (by simp))
      rw [show (Ψ : K.carrier × ℝ → K.carrier × ℝ) ∘ bandTube β = bandTube β ∘ Γ from funext hΨ]
      exact Manifold.Orientation.PreservesAt.comp (hFo _) (Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.sphereOrientation 2).preservesAt_id q.1) (ho q.2) mdifferentiableAt_id
        (h.mdifferentiable (by simp) _)) ((hF _).mdifferentiableAt (by simp))
        (Γ.mdifferentiable (by simp) _)
    · refine ((lineProd K).preservesAt_id p).congr_of_eventuallyEq ?_
      filter_upwards [((isCompact_univ.prod hC).image hF.contMDiff.continuous).isClosed
        |>.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h)] with x hx
      exact (hfix x hx).symm
  · rintro ⟨q, hq, rfl⟩
    exact hp (hCa q.2 hq.2)

/-- **The part over an interval without a tube does not depend on the interval nor on the disc.** -/
theorem exists_forall_isTubeStrip (hβ : IsSphereBand K β)
    (he : Y.orientation.Preserves
      ((Manifold.sphereOrientation 2).prod Surface.circleOrientation) e) :
    ∃ T, ∀ (a b : ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsEmb (Manifold.Orientation.euclidean 2) g → (∀ v, g v 1 ∈ Ioo a b) →
        IsTubeStrip β he a b g T := by
  obtain ⟨T, hT⟩ := exists_isTubeStrip hβ he
  refine ⟨T, fun a b g hg hgr => ?_⟩
  have hab : a < b := (hgr 0).1.trans (hgr 0).2
  obtain ⟨σ, hσ, hσr, hσ1⟩ := exists_ball_round le_rfl (0 : EuclideanSpace ℝ (Fin 2)) one_pos
  set l := (b - a) / 4 with hl
  set m := (a + b) / 2 with hm
  have hl0 : 0 < l := by rw [hl]; linarith
  have hα := isEmb_heightMap hl0 m
  have hr : ∀ v, heightMap l m (σ v) 1 ∈ Ioo a b := fun v => by
    have h1 : ‖σ v‖ < 2 := by simpa using hσr (mem_range_self v)
    have h2 := abs_lt.1 ((PiLp.norm_apply_le (σ v) 1).trans_lt h1)
    rw [heightMap_one, hl, hm]
    constructor <;> nlinarith [h2.1, h2.2]
  obtain ⟨h, ⟨C, hC, hCa, hCh⟩, hho, hhb⟩ := Manifold.exists_diffeomorph_eqOn_ball
    (W := {v : EuclideanSpace ℝ (Fin 2) | v 1 ∈ Ioo a b})
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
    ((convex_Ioo a b).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap
      |>.isPreconnected) (hα.comp_pos hσ).1 (hα.comp_pos hσ).2.1 (hα.comp_pos hσ).2.2
    (range_subset_iff.2 hr) hg.1 hg.2.1 hg.2.2 (range_subset_iff.2 hgr)
  obtain ⟨Ψ, hΨo, hΨ, hΨ'⟩ := exists_extend hβ hho hC hCa hCh
  have hA : IsLocalDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (id : K.carrier → K.carrier) fun t : ℝ => m + l * t) := fun p =>
    IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl (𝓡 3) K.carrier ∞).isLocalDiffeomorph p.1)
      (isLocalDiffeomorph_affine hl0 m p.2)
  have hAi : Injective (Prod.map (id : K.carrier → K.carrier) fun t : ℝ => m + l * t) :=
    injective_id.prodMap fun s t e => mul_left_cancel₀ hl0.ne' (add_left_cancel e)
  have hFb : ∀ q, Ψ (Prod.map id (fun t : ℝ => m + l * t) (bandTube β q)) =
      bandTube β (Prod.map id (h ∘ heightMap l m) q) := fun q => by
    have : Prod.map id (fun t : ℝ => m + l * t) (bandTube β q) =
        bandTube β (Prod.map id (heightMap l m) q) := by
      simp [bandTube, heightMap_zero, heightMap_one]
    rw [this, hΨ]
    rfl
  have hGg : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ≤ 1 → (h ∘ heightMap l m) v = g v := fun v hv => by
    rw [← hhb v (mem_closedBall_zero_iff.2 hv), comp_apply, comp_apply, hσ1 v hv, hom, one_smul,
      zero_add]
  set F : K.carrier × ℝ → K.carrier × ℝ :=
    Ψ ∘ Prod.map (id : K.carrier → K.carrier) fun t : ℝ => m + l * t with hF
  have hFi : Injective F := Ψ.injective.comp hAi
  have hFx : ∀ (x : K.carrier) (t : ℝ), m + l * t ∉ Ioo a b → F (x, t) = (x, m + l * t) :=
    fun x t ht => hΨ' _ ht
  refine (hT.map (F := F) isOpen_univ (subset_univ _) hFi.injOn fun p _ =>
      ⟨(hA p).comp _ _ (Ψ.isLocalDiffeomorph _), ?_⟩).congr ?_ ?_ ?_
  · exact Manifold.Orientation.PreservesAt.comp (hΨo _) (Manifold.Orientation.PreservesAt.prodMap
      (K.orientation.preservesAt_id p.1) (preservesAt_affine hl0 m p.2) mdifferentiableAt_id
      ((isLocalDiffeomorph_affine hl0 m p.2).mdifferentiableAt (by simp)))
      (Ψ.mdifferentiable (by simp) _) ((hA p).mdifferentiableAt (by simp))
  · rw [image_sdiff hFi]
    congr 1
    · have h1 : (Prod.map (id : K.carrier → K.carrier) fun t : ℝ => m + l * t) ''
          (univ ×ˢ Icc (-2) 2) = univ ×ˢ Icc a b := by
        rw [prodMap_image_prod, image_id]
        congr 1
        ext t
        constructor
        · rintro ⟨s, hs, rfl⟩
          constructor <;> dsimp only <;> rw [hl, hm] <;> nlinarith [hs.1, hs.2]
        · intro ht
          refine ⟨(t - m) / l, ⟨(le_div_iff₀ hl0).2 ?_, (div_le_iff₀ hl0).2 ?_⟩, ?_⟩
          · rw [hl, hm]; linarith [ht.1]
          · rw [hl, hm]; linarith [ht.2]
          · dsimp only
            rw [mul_div_cancel₀ _ hl0.ne', add_sub_cancel]
      rw [hF, image_comp, h1]
      refine Subset.antisymm ?_ fun p hp => ?_
      · rintro _ ⟨p, hp, rfl⟩
        refine ⟨mem_univ _, ?_⟩
        by_contra hc
        have e1 := Ψ.injective (hΨ' _ fun h => hc (Ioo_subset_Icc_self h))
        exact hc (e1.symm ▸ hp.2)
      · refine ⟨Ψ.symm p, ⟨mem_univ _, ?_⟩, Ψ.apply_symm_apply p⟩
        by_contra hc
        have e1 := hΨ' (Ψ.symm p) fun h => hc (Ioo_subset_Icc_self h)
        rw [Ψ.apply_symm_apply] at e1
        exact hc (e1 ▸ hp.2)
    · rw [← image_comp]
      ext p
      constructor
      · rintro ⟨q, ⟨v, hv, hvq⟩, rfl⟩
        exact ⟨_, ⟨v, hv, (hGg v (mem_ball_zero_iff.1 hv).le).symm.trans (congrArg _ hvq)⟩,
          (hFb q).symm⟩
      · rintro ⟨q, ⟨v, hv, hvq⟩, rfl⟩
        refine ⟨(q.1, v), ⟨v, hv, rfl⟩, (hFb _).trans (congrArg _ (Prod.ext rfl ?_))⟩
        exact (hGg v (mem_ball_zero_iff.1 hv).le).trans hvq
  · funext y
    refine (hFb _).trans (congrArg _ ?_)
    exact ((tubeModel he).lift_boundary _ _ y).trans
      (congrFun ((tubeModel he).boundary_congr fun v hv => hGg v hv.le) y)
  · have e1 : m + l * -2 = a := by rw [hl, hm]; ring
    have e2 : m + l * 2 = b := by rw [hl, hm]; ring
    funext y
    rcases y with y | y
    · exact (hFx y _ fun h => h.1.ne e1.symm).trans (by rw [e1]; rfl)
    · exact (hFx y _ fun h => h.2.ne e2).trans (by rw [e2]; rfl)

end RefinedNotions
