import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Manifold.Double
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.OrientedHomeomorph
import Canon.Other.Proofs.Manifold.Double
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# Doubles of manifolds in the two parts of the library

A double with differentiable copies preserving and reversing orientation is a double in the
topological sense of the other part of the library.  Compact manifolds are small, so both the manifold and
its double have models in the lowest universe, where the other part of the library works.

## Main results

* `Manifold.IsDouble.isDoubleAlong`: a double is one in the other part of the library.
* `Manifold.IsDouble.exists_smallModel`: the same in the lowest universe.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) 1 N]

/-- A continuous map from a manifold with boundary to one without which at every interior point is
differentiable and preserves orientation is topologically orientation-preserving. -/
theorem isTopologicallyOrientationPreserving_of_interior
    {o : ManifoldOrientation (𝓡∂ n) M} {o' : ManifoldOrientation (𝓡 n) N} {f : M → N}
    (hf : Continuous f) (h : ∀ x, (𝓡∂ n).IsInteriorPoint x →
      MDifferentiableAt (𝓡∂ n) (𝓡 n) f x ∧ PreservesOrientationAt o o' f x) :
    IsTopologicallyOrientationPreserving o o' f := by
  refine ⟨hf, fun x hx => ?_⟩
  obtain ⟨hfd, ho⟩ := h x hx
  let D := differential (𝓡∂ n) (𝓡 n) f x
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearEquiv.ofBijective D.toLinearMap ho.bijective).toContinuousLinearEquiv
  refine ⟨L, ho, (isOrientationPreservingAt_iff_det_pos (L := ContinuousLinearEquiv.refl ℝ _)
    ?_ ?_).2 (by simp [ContinuousLinearMap.det])⟩
  · have hr : range (𝓡∂ n) ∈ 𝓝 (extChartAt (𝓡∂ n) x x) := mem_interior_iff_mem_nhds.1 hx
    have hc : HasFDerivAt (writtenInExtChartAt (𝓡∂ n) (𝓡 n) x f) D (extChartAt (𝓡∂ n) x x) :=
      hfd.hasMFDerivAt.2.hasFDerivAt hr
    have he : ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n))) :
        EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp D :=
      ContinuousLinearMap.ext fun v => (L.symm_apply_apply v).symm
    exact he ▸ L.symm.hasFDerivAt.comp _ hc
  · have hT : (extChartAt (𝓡∂ n) x).target ∈ 𝓝 (extChartAt (𝓡∂ n) x x) := by
      rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hx)]
      exact extChartAt_target_mem_nhdsWithin x
    have hs : f ∘ (extChartAt (𝓡∂ n) x).symm ⁻¹' (extChartAt (𝓡 n) (f x)).source ∈
        𝓝 (extChartAt (𝓡∂ n) x x) := by
      refine (hf.continuousAt.comp (continuousAt_extChartAt_symm x)).preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds ?_)
      rw [Function.comp_apply, extChartAt_to_inv]
      exact mem_extChartAt_source _
    filter_upwards [eventually_mem_nhds_iff.2 hT,
      hs] with v hv hv'
    exact L.symm.continuous.continuousAt.comp ((continuousAt_extChartAt' hv').comp
      (hf.continuousAt.comp ((continuousOn_extChartAt_symm x).continuousAt hv)))

/-- A differentiable orientation-preserving map from a manifold with boundary to one without is
topologically orientation-preserving. -/
theorem isTopologicallyOrientationPreserving_of_mdifferentiable_halfSpace
    {o : ManifoldOrientation (𝓡∂ n) M} {o' : ManifoldOrientation (𝓡 n) N} {f : M → N}
    (hfd : MDifferentiable (𝓡∂ n) (𝓡 n) f) (h : IsOrientationPreserving o o' f) :
    IsTopologicallyOrientationPreserving o o' f :=
  isTopologicallyOrientationPreserving_of_interior hfd.continuous fun x _ => ⟨hfd x, h x⟩

end Canon

namespace Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) 1 M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) 1 N]

/-- A map preserving orientation everywhere is differentiable. -/
theorem Orientation.Preserves.mdifferentiable {o : Orientation (𝓡∂ 3) M}
    {o' : Orientation (𝓡 3) N} {f : M → N} (h : o.Preserves o' f) :
    MDifferentiable (𝓡∂ 3) (𝓡 3) f := by
  intro x
  by_contra hx
  obtain ⟨A, hA, -⟩ := h x
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 3))
  exact hv (A.injective (((hA v).trans
    (DFunLike.congr_fun (mfderiv_zero_of_not_mdifferentiableAt hx) v)).trans A.map_zero.symm))

/-- A double with differentiable orientation-preserving and reversing copies is a double in the
other part of the library. -/
theorem IsDouble.isDoubleAlong {oM : Orientation (𝓡∂ 3) M} {oN : Orientation (𝓡 3) N}
    {j₀ j₁ : M → N} (h : IsDouble oM oN j₀ j₁) :
    Canon.IsDoubleAlong oM.toOther oN.toOther j₀ j₁ := by
  obtain ⟨⟨h₀, h₁, hu, he⟩, hp, hr⟩ := h
  have hr' : (-oM).Preserves oN j₁ := by
    have := Orientation.preserves_neg_neg_iff.2 hr
    rwa [Orientation.neg_neg] at this
  refine ⟨h₀, h₁, Canon.isTopologicallyOrientationPreserving_of_mdifferentiable_halfSpace
    hp.mdifferentiable ((Orientation.preserves_toOther_iff _ _ _).2 hp), ?_, hu, ?_,
    fun x hx => (he x x).2 ⟨rfl, hx⟩⟩
  · rw [← Orientation.toOther_neg]
    exact Canon.isTopologicallyOrientationPreserving_of_mdifferentiable_halfSpace
      hr'.mdifferentiable ((Orientation.preserves_toOther_iff _ _ _).2 hr')
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, rfl⟩, y, hy⟩
      exact mem_image_of_mem _ ((he x y).1 hy.symm).2
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mem_range_self x, x, ((he x x).2 ⟨rfl, hx⟩).symm⟩

universe u v

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {N : Type v} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- A manifold and its double have models in the lowest universe, forming a double in the other
part of the library, the double being oriented homeomorphic to the given one. -/
theorem IsDouble.exists_smallModel {oM : Orientation (𝓡∂ 3) M} {oN : Orientation (𝓡 3) N}
    {j₀ j₁ : M → N} (hj : IsDouble oM oN j₀ j₁) :
    ∃ (M₀ : Type) (_ : TopologicalSpace M₀) (_ : T2Space M₀) (_ : CompactSpace M₀)
      (_ : ChartedSpace (EuclideanHalfSpace 3) M₀) (_ : IsManifold (𝓡∂ 3) ∞ M₀)
      (o₀ : Canon.ManifoldOrientation (𝓡∂ 3) M₀) (D : Canon.ClosedOrientedManifold 3),
      Nonempty (M ≃ₜ M₀) ∧ Canon.IsDouble o₀ D.orientation ∧
        Canon.AreOrientedHomeomorphic oN.toOther D.orientation := by
  have : Small.{0} M := small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  have : Small.{0} N := small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) N
  let h : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let g : N ≃ₜ Shrink.{0} N := Shrink.homeomorph N
  let : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) :=
    h.isLocalHomeomorph.chartedSpace h.surjective
  let : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Shrink.{0} N) :=
    g.isLocalHomeomorph.chartedSpace g.surjective
  have := isManifold_chartedSpace (I := 𝓡∂ 3) (n := ∞) h.isLocalHomeomorph h.surjective
    (hasContMDiffTransitions_of_injective h.injective)
  have := isManifold_chartedSpace (I := 𝓡 3) (n := ∞) g.isLocalHomeomorph g.surjective
    (hasContMDiffTransitions_of_injective g.injective)
  have : T2Space (Shrink.{0} M) := h.t2Space
  have : CompactSpace (Shrink.{0} M) := h.compactSpace
  have : T2Space (Shrink.{0} N) := g.t2Space
  have : CompactSpace (Shrink.{0} N) := g.compactSpace
  have hh : IsLocalDiffeomorph (𝓡∂ 3) (𝓡∂ 3) ∞ h :=
    isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g :=
    isLocalDiffeomorph_chartedSpace g.isLocalHomeomorph g.surjective
      (hasContMDiffTransitions_of_injective g.injective)
  obtain ⟨o₀, ho₀, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) oM hh h.surjective fun x y hxy =>
      ⟨id, h.injective hxy, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
        oM.preservesAt_id x⟩
  obtain ⟨oD, hoD, -⟩ := Orientation.existsUnique_preserves_of_isLocalDiffeomorph
    (n := ∞) (by simp) oN hg g.surjective fun x y hxy =>
      ⟨id, g.injective hxy, Eventually.of_forall fun _ => rfl, mdifferentiableAt_id,
        oN.preservesAt_id x⟩
  let dM := hh.diffeomorphOfBijective h.bijective
  have hs : o₀.Preserves oM dM.symm := Orientation.Preserves.diffeomorph_symm (f := dM) ho₀
  have hds : (dM.symm : Shrink.{0} M → M) = h.symm :=
    funext fun y => h.injective (by rw [Homeomorph.apply_symm_apply]; exact dM.apply_symm_apply y)
  rw [hds] at hs
  have hd : MDifferentiable (𝓡∂ 3) (𝓡∂ 3) (h.symm : Shrink.{0} M → M) :=
    hds ▸ dM.symm.mdifferentiable (by simp)
  have hgd : MDifferentiable (𝓡 3) (𝓡 3) (g : N → Shrink.{0} N) :=
    hg.contMDiff.mdifferentiable (by simp)
  obtain ⟨⟨h₀, h₁, hu, he⟩, hp, hr⟩ := hj
  have hpD : o₀.Preserves oD (g ∘ j₀ ∘ h.symm) := fun x =>
    (hoD _).comp ((hp _).comp (hs x) (hp.mdifferentiable _) (hd x)) (hgd _)
      ((hp.mdifferentiable.comp hd) x)
  have hrd : MDifferentiable (𝓡∂ 3) (𝓡 3) j₁ := Orientation.Preserves.mdifferentiable hr
  have hrD : o₀.Reverses oD (g ∘ j₁ ∘ h.symm) := fun x =>
    (Orientation.preserves_neg_neg_iff.2 hoD _).comp ((hr _).comp (hs x) (hrd _) (hd x)) (hgd _)
      ((hrd.comp hd) x)
  have hD : IsDouble o₀ oD (g ∘ j₀ ∘ h.symm) (g ∘ j₁ ∘ h.symm) := by
    refine ⟨⟨g.isClosedEmbedding.comp (h₀.comp h.symm.isClosedEmbedding),
      g.isClosedEmbedding.comp (h₁.comp h.symm.isClosedEmbedding), ?_, fun x y => ?_⟩, hpD, hrD⟩
    · rw [range_comp g, range_comp g, h.symm.surjective.range_comp, h.symm.surjective.range_comp,
        ← image_union, hu, image_univ, g.surjective.range_eq]
    · simp only [Function.comp_apply, g.injective.eq_iff, he, h.symm.injective.eq_iff]
      refine and_congr_right fun _ => ?_
      rw [← mem_preimage, ← IsLocalDiffeomorph.preimage_boundary (by simp) hh]
      simp
  refine ⟨Shrink.{0} M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    o₀.toOther, ⟨Shrink.{0} N, oD.toOther⟩, ⟨h⟩, ⟨_, _, hD.isDoubleAlong⟩, g, ?_⟩
  exact Canon.isTopologicallyOrientationPreserving_of_mdifferentiable hgd
    ((Orientation.preserves_toOther_iff _ _ _).2 hoD)

end Manifold
