import Canon.Lemmas.BranchedCover.GreatCircleDouble
import Canon.Lemmas.BranchedCover.Unique
import Canon.Lemmas.Covering.Classification

/-!
# Two disjoint copies of the double covering of the 3-sphere over the great circle

The map `(x, b) ↦ polarCover x` on `S³ × Bool` is a covering of the 3-sphere with four sheets
branched over the great circle, in which going once around the circle exchanges the sheets in two
pairs.
-/

open Metric Set Topology Sphere3

noncomputable section

/-- A map evenly covered over `x`, composed with the projection of two copies of its domain, is
evenly covered over `x`. -/
theorem IsEvenlyCovered.comp_fst {E X J : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace J] [DiscreteTopology J] {I : Type*} [TopologicalSpace I] {f : E → X} {x : X}
    (h : IsEvenlyCovered f x I) :
    IsEvenlyCovered (fun q : E × J => f q.1) x (I × J) := by
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := h
  refine ⟨inferInstance, U, hxU, hU, hfU.preimage continuous_fst, ?_, ?_⟩
  · exact
      { toFun := fun q => ((H ⟨q.1.1, q.2⟩).1, ((H ⟨q.1.1, q.2⟩).2, q.1.2))
        invFun := fun v => ⟨((H.symm (v.1, v.2.1) : E), v.2.2), (H.symm (v.1, v.2.1)).2⟩
        left_inv := fun q => by
          refine Subtype.ext (Prod.ext ?_ rfl)
          show ((H.symm ((H ⟨q.1.1, q.2⟩).1, (H ⟨q.1.1, q.2⟩).2)) : E) = q.1.1
          rw [Prod.mk.eta, H.symm_apply_apply]
        right_inv := fun v => by
          have h1 : H ⟨(H.symm (v.1, v.2.1) : E), (H.symm (v.1, v.2.1)).2⟩ = (v.1, v.2.1) := by
            rw [Subtype.coe_eta, H.apply_symm_apply]
          simp only [h1]
        continuous_toFun := by
          have hsub : Continuous fun q : ↥((fun q : E × J => f q.1) ⁻¹' U) =>
              H ⟨q.1.1, q.2⟩ :=
            H.continuous.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
          exact hsub.fst.prodMk (hsub.snd.prodMk (continuous_snd.comp continuous_subtype_val))
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd)) _
          exact continuous_subtype_val.comp
            (H.symm.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))) }
  · exact fun q => hH ⟨q.1.1, q.2⟩

namespace BranchedCover

/-- Two disjoint copies of `polarCover` form a branched covering of the 3-sphere over the great
circle. -/
theorem isBranchedCoveringOverLink_polarCover_bool :
    IsBranchedCoveringOverLink greatCircle
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool => polarCover q.1) := by
  have := locallyConnectedSpace_sphere
  refine isBranchedCoveringOverLink_of_finite isClassicalLink_greatCircle
    (continuous_polarCover.comp continuous_fst)
    (polarCover_surjective.comp Prod.fst_surjective) (fun y => ?_)
    (fun y hy => ((isDoubleBranchedCover_polarCover.1 y hy).comp_fst
      (J := Bool)).to_isEvenlyCovered_preimage) fun x hx => ?_
  · exact ((finite_preimage_polarCover y).prod finite_univ).subset fun q hq => ⟨hq, mem_univ _⟩
  · obtain ⟨a, b⟩ := x
    have ha : a ∈ greatCircle := (polarCover_mem_greatCircle_iff a).1 hx
    refine ⟨fun N => ⟨fun hN => ?_, ?_⟩⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hN
      obtain ⟨V, ⟨hVo, haV, hVc⟩, hVu⟩ := (hasBasis_nhds_of_mem_greatCircle ha).mem_iff.1 hu
      refine ⟨V ×ˢ {b}, ⟨hVo.prod (isOpen_discrete _), ⟨haV, rfl⟩, ?_⟩, ?_⟩
      · have h : V ×ˢ ({b} : Set Bool) ∩
            (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool => polarCover q.1) ⁻¹'
              greatCircleᶜ = (V ∩ greatCircleᶜ) ×ˢ {b} := by
          ext q
          simp only [mem_inter_iff, mem_prod, mem_preimage, mem_singleton_iff, mem_compl_iff,
            polarCover_mem_greatCircle_iff]
          tauto
        rw [h]
        exact hVc.prod isConnected_singleton
      · exact (prod_mono hVu (singleton_subset_iff.2 (mem_of_mem_nhds hv))).trans huv
    · rintro ⟨W, ⟨hWo, hxW, -⟩, hWN⟩
      exact Filter.mem_of_superset (hWo.mem_nhds hxW) hWN

/-- Monodromy in two copies of a covering is monodromy in each copy. -/
theorem monodromy_comp_fst {E X J : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [TopologicalSpace J] {f : E → X} {B : Set X} (hp : IsCoveringMap (Bᶜ.restrictPreimage f))
    (hq : IsCoveringMap (Bᶜ.restrictPreimage fun q : E × J => f q.1)) {x y : ↥Bᶜ}
    (m : Path x y) (e : Bᶜ.restrictPreimage (fun q : E × J => f q.1) ⁻¹' {x})
    (e₁ : Bᶜ.restrictPreimage f ⁻¹' {x}) (he : (e₁.1 : E) = e.1.1.1) :
    (hq.monodromy (Path.Homotopic.Quotient.mk m) e).1.1 =
      (((hp.monodromy (Path.Homotopic.Quotient.mk m) e₁).1 : E), e.1.1.2) := by
  have h0 : (m : C(unitInterval, ↥Bᶜ)) 0 = Bᶜ.restrictPreimage f e₁ := by simpa using e₁.2.symm
  set L := hp.liftPath m e₁.1 h0 with hL
  have hL0 : L 0 = e₁.1 := hp.liftPath_zero ..
  have hLp : ∀ t, Bᶜ.restrictPreimage f (L t) = m t := fun t =>
    congrFun (hp.liftPath_lifts ..) t
  let Γ : unitInterval → ↥((fun q : E × J => f q.1) ⁻¹' Bᶜ) := fun t =>
    ⟨((L t : E), e.1.1.2), (L t).2⟩
  have hΓ : Continuous Γ :=
    ((continuous_subtype_val.comp L.continuous).prodMk continuous_const).subtype_mk _
  have h1 := hq.monodromy_mk_eq_of_lift m e hΓ
    (fun t => Subtype.ext (congrArg Subtype.val (hLp t) :))
    (Subtype.ext (Prod.ext ((congrArg Subtype.val hL0).trans he) rfl))
  have h2 := hp.monodromy_mk_eq_of_lift m e₁ L.continuous hLp hL0
  rw [h1, h2]

end BranchedCover
