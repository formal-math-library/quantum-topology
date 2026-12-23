/-
Two cappings of a cobordism are homeomorphic, preserving orientation.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Capping
import Canon.Lemmas.FiniteTypeFoundations.Capping.CubeGluing
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalSign
import Canon.Lemmas.FiniteTypeFoundations.Capping.PositiveCharts
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamHomology

/-!
# Uniqueness of cappings

Two cappings of a cobordism are gluings to the cube, hence homeomorphic compatibly with the
cobordism.  A capping takes positive charts of the cobordism to positive maps, at one point by
definition and so, the interior being connected, at every point; hence the homeomorphism preserves
the local signs, first on the cobordism and then, the capped manifold being connected, everywhere.

## Main results

* `FiniteTypeFoundations.Cobordism.IsCappedBy.exists_homeomorph`: cappings are unique.
-/

open AlgebraicTopology Set Topology TopManifold Filter DoubleModels
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations

open FiniteTypeFoundations.LocalDegree

/-- **Two cappings are orientation preservingly homeomorphic.** -/
theorem Cobordism.IsCappedBy.exists_homeomorph {M : Cobordism 0 0}
    {P P' : BordismB.ClosedOrientedManifold 3} (hP : M.IsCappedBy P) (hP' : M.IsCappedBy P') :
    ∃ h : P.carrier ≃ₜ P'.carrier, P.orientation.HomeomorphPreserves P'.orientation h := by
  obtain ⟨i, j, hi, hj, hu, hb, hs, U, ψ, hψ, hU, ⟨q₀, hq₀⟩, hemb, hsm, hpres, hcl⟩ := hP
  obtain ⟨i', j', hi', hj', hu', hb', hs', U', ψ', hψ', hU', ⟨q₁, hq₁⟩, hemb', hsm', hpres',
    hcl'⟩ := hP'
  obtain ⟨J, hJ⟩ := M.exists_isSeamGluing_of_capping hi hj hu hb hs
  obtain ⟨J', hJ'⟩ := M.exists_isSeamGluing_of_capping hi' hj' hu' hb' hs'
  obtain ⟨F, hF, -⟩ := hJ.exists_homeomorph hJ'
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have := M.connectedSpace
  have : PathConnectedSpace (modelSurface 0 0) := pathConnectedSpace_modelSurface_zero
  have := hJ.connectedSpace
  have hinj : InjOn ψ U := injOn_iff_injective.2 hemb.injective
  have hinj' : InjOn ψ' U' := injOn_iff_injective.2 hemb'.injective
  -- the two given patches are positive
  have hpos : ∀ {Q : BordismB.ClosedOrientedManifold 3} {g : Space → Q.carrier} {V : Set Space}
      {q : Space}, IsOpen V → q ∈ V → ContMDiffOn (𝓡 3) (𝓡 3) ∞ g V →
      (Manifold.Orientation.euclidean 3).PreservesAt Q.orientation g q →
      Q.orientation.HasLocalSign g q 1 := fun {Q g V q} hV hq hg hp =>
    hasLocalSign_of_preservesAt hp
      ((hg.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp))
      (eventually_of_mem (hV.mem_nhds hq) fun z hz => hg.continuousOn.continuousAt
        (hV.mem_nhds hz))
  obtain ⟨hm₀, hc₀⟩ := hcl q₀ hq₀
  obtain ⟨hm₁, hc₁⟩ := hcl' q₁ hq₁
  rw [localClass_eq M.orientation ⟨ψ q₀, hm₀⟩] at hc₀
  rw [localClass_eq M.orientation ⟨ψ' q₁, hm₁⟩] at hc₁
  have hcar₀ := (hasSimplexClass_iff_carries hψ hinj hU Subset.rfl hq₀ _).1 hc₀
  have hcar₁ := (hasSimplexClass_iff_carries hψ' hinj' hU' Subset.rfl hq₁ _).1 hc₁
  have hs₀ : P.orientation.HasLocalSign (i ∘ ψ) q₀ 1 := hpos hU hq₀ hsm (hpres q₀ hq₀)
  have hs₀' : P'.orientation.HasLocalSign (i' ∘ ψ) q₀ 1 :=
    M.hasLocalSign_of_carries hi'.injective hU' hψ' hinj' hq₁ hm₁ hcar₁
      (hpos hU' hq₁ hsm' (hpres' q₁ hq₁)) hU hψ hinj hq₀ hm₀ hcar₀
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) P.carrier
  have hPm : IsTopologicalManifold 3 P.carrier := .of_chartedSpace_euclideanSpace
  have hopen : ∀ (V : Set Space) (g : Space → P.carrier), IsOpen V → ContinuousOn g V →
      InjOn g V → IsOpenEmbedding (V.domRestrict g) := fun V g hV hgc hgi =>
    (isOpenEmbedding_interior_of_injective hPm (X := V) (fun w => by
      have : Nonempty V := ⟨w⟩
      exact ⟨hV.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _, trivial⟩)
      hgc.domRestrict hgi.injective).1
  -- the set of points at which the homeomorphism keeps the positive maps positive
  let Good : P.carrier → Prop := fun x => ∀ (V : Set Space) (g : Space → P.carrier) (y : Space),
    IsOpen V → ContinuousOn g V → InjOn g V → y ∈ V → g y = x →
      P.orientation.HasLocalSign g y 1 → P'.orientation.HasLocalSign (F ∘ g) y 1
  have hgood : ∀ (V : Set Space) (g : Space → P.carrier), IsOpen V → ContinuousOn g V →
      InjOn g V → ∀ y ∈ V, P.orientation.HasLocalSign g y 1 →
      P'.orientation.HasLocalSign (F ∘ g) y 1 → Good (g y) := by
    intro V g hV hgc hgi y hy hs hs' V' g' y' hV' hgc' hgi' hy' he hs''
    obtain ⟨W, T, hW, hyW, hTc, hTi, hTm, hTy, heq⟩ :=
      exists_transition hV' hgc' hgi' hy' (hopen V g hV hgc hgi) hy he
    have hT := isOrientationPreservingAt_of_hasLocalSign hW hTc hTi hTm hyW hgc hgi
      (hTy.symm ▸ hs) (hs''.congr heq.symm)
    exact (hasLocalSign_comp (f := F ∘ g) (hTy.symm ▸ hs') hT).congr
      (heq.mono fun v hv => congrArg F hv)
  have hlc : IsLocallyConstant Good := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    obtain ⟨V, g, hV, hVc, hgc, hgi, ⟨y, hy, rfl⟩, hsign⟩ :=
      exists_positive_map P.orientation x
    refine eventually_of_mem
      ((range_domRestrict g V ▸ (hopen V g hV hgc hgi).isOpen_range).mem_nhds ⟨y, hy, rfl⟩) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hiff : ∀ a ∈ V, Good (g a) ↔ P'.orientation.HasLocalSign (F ∘ g) a 1 := fun a ha =>
      ⟨fun hG => hG V g a hV hgc hgi ha rfl (hsign a ha),
        fun hs' => hgood V g hV hgc hgi a ha (hsign a ha) hs'⟩
    refine propext ?_
    rw [hiff w hw, hiff y hy]
    exact ⟨fun hw' => hw'.of_isPreconnected (by norm_num) hV (F.continuous.comp_continuousOn hgc)
        (F.injective.comp_injOn hgi) hVc Subset.rfl hw hy,
      fun hy' => hy'.of_isPreconnected (by norm_num) hV (F.continuous.comp_continuousOn hgc)
        (F.injective.comp_injOn hgi) hVc Subset.rfl hy hw⟩
  have hG₀ : Good (i (ψ q₀)) := hgood U (i ∘ ψ) hU (i.continuous.comp_continuousOn hψ)
    (hi.injective.comp_injOn hinj) q₀ hq₀ hs₀
    (hs₀'.congr (Eventually.of_forall fun v => (hF (ψ v)).symm))
  refine ⟨F, homeomorphPreserves_of_hasLocalSign fun V g hV hgc hgi y hy hsign => ?_⟩
  exact ((hlc.apply_eq_of_preconnectedSpace (i (ψ q₀)) (g y)).mp hG₀) V g y hV hgc hgi hy rfl hsign

end FiniteTypeFoundations

end
