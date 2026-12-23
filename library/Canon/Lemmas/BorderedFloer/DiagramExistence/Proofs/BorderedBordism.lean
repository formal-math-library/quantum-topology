/-
A bordered manifold as a bordism from its boundary to nothing, in the lowest universe.
-/
import Canon.BorderedFloer.BorderedManifold
import Canon.Bordism.Empty
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.Manifold.SmallCompact

/-!
# Bordered manifolds as bordisms

A bordered manifold of any universe is the image of one in the lowest universe, and a bordered
manifold there is a bordism with empty end, the start being parametrised by the pointed matched
circle.

## Main results

* `BorderedFloer.IsBorderedManifold.exists_smallModel`.
* `BorderedFloer.exists_bordismB_boundary`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BorderedFloer

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **A model in the lowest universe**: the charts are carried back, so that the comparison is the
identity in charts. -/
theorem IsBorderedManifold.exists_smallModel {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    {o : Manifold.Orientation (𝓡∂ 3) Y} {φ : Z.Surface → Y} (h : IsBorderedManifold Z o φ) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N)
      (_ : ChartedSpace (EuclideanHalfSpace 3) N) (_ : IsManifold (𝓡∂ 3) ∞ N)
      (oN : Manifold.Orientation (𝓡∂ 3) N) (φN : Z.Surface → N) (G : N ≃ₜ Y),
      IsBorderedManifold Z oN φN ∧ (∀ y, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ G y) ∧
        (∀ y, (𝓡∂ 3).IsInteriorPoint y → (𝓡∂ 3).IsInteriorPoint (G y)) ∧ oN.Preserves o G ∧
        ∀ x, G (φN x) = φ x := by
  have := h.compactSpace
  have := h.connectedSpace
  have := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) Y
  set G : Shrink.{0} Y ≃ₜ Y := (Shrink.homeomorph Y).symm
  let _ := G.chartedSpacePullback (H := EuclideanHalfSpace 3)
  have := G.isManifold_pullback (𝓡∂ 3) ∞
  have : T2Space (Shrink.{0} Y) := G.symm.t2Space
  let D := G.diffeomorphPullback (𝓡∂ 3) ∞
  have hld : ∀ y, IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ G y := fun y => D.isLocalDiffeomorph y
  have hdif : ∀ y, HasMFDerivAt (𝓡∂ 3) (𝓡∂ 3) G y (ContinuousLinearMap.id ℝ E3) := fun y =>
    hasMFDerivWithinAt_univ.1 ((G.hasMFDerivWithinAt_pullback_iff (I := 𝓡∂ 3) (J := 𝓡∂ 3)
      (f := id)).1 (hasMFDerivAt_id (I := 𝓡∂ 3) y).hasMFDerivWithinAt)
  set oN := o.comap G (D.contMDiff.of_le (by simp))
    fun y => (D.isLocalDiffeomorph y).bijective_mfderiv (by simp)
  have hpres : oN.Preserves o G := Manifold.Orientation.preserves_comap o G _ _
  have heq : ∀ y (b : Module.Basis (Fin (Module.finrank ℝ E3)) ℝ E3),
      b.orientation = oN.toFun y ↔ b.orientation = o.toFun (G y) := fun y b => by
    obtain ⟨A, hA, hAo⟩ := hpres y
    have hA' : A = LinearEquiv.refl ℝ E3 :=
      LinearEquiv.ext fun w => (hA w).trans (by rw [(hdif y).mfderiv]; rfl)
    subst hA'
    have h2 : (oN.toFun y : _root_.Orientation ℝ E3 (Fin (Module.finrank ℝ E3))) =
        o.toFun (G y) := by
      refine Eq.trans ?_ hAo
      exact (by simp [_root_.Orientation.map_refl, _root_.Orientation.reindex_refl]; rfl :
        _root_.Orientation.reindex ℝ E3 (Equiv.refl (Fin (Module.finrank ℝ E3)))
          (_root_.Orientation.map _ (LinearEquiv.refl ℝ E3) (oN.toFun y)) = oN.toFun y).symm
    exact ⟨fun hb => hb.trans h2, fun hb => hb.trans h2.symm⟩
  have hG : ∀ x, G (G.symm (φ x)) = φ x := fun x => G.apply_symm_apply _
  have hbd : ∀ y, (𝓡∂ 3).IsBoundaryPoint y ↔ (𝓡∂ 3).IsBoundaryPoint (G y) := fun y => Iff.rfl
  refine ⟨Shrink.{0} Y, _, inferInstance, _, inferInstance, oN, fun x => G.symm (φ x), G,
    ⟨G.symm.compactSpace, G.symm.surjective.connectedSpace G.symm.continuous, ⟨G.symm.isEmbedding.comp h.isEmbedding_boundary.1,
      ?_⟩, ?_⟩, hld, fun y hy => ?_, hpres, hG⟩
  · ext y
    change y ∈ range (G.symm ∘ φ) ↔ (𝓡∂ 3).IsBoundaryPoint y
    rw [range_comp, h.isEmbedding_boundary.2]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hbd _).2 (by rw [G.apply_symm_apply]; exact hz)
    · exact fun hy => ⟨G y, (hbd y).1 hy, G.symm_apply_apply y⟩
  · obtain ⟨b, ε, hb, hε, δ, hδ, hr⟩ := h.orientation
    set y₀ := G.symm (φ (PointedMatchedCircle.Surface.polar Z 0 0))
    have hy₀ : G y₀ = φ (PointedMatchedCircle.Surface.polar Z 0 0) := hG _
    refine ⟨b, ε, hb, hε.trans (((heq y₀ b).trans (by rw [hy₀]; exact Iff.rfl)).symm), δ, hδ, fun r hr' => ?_⟩
    have hext : ∀ z, z ∈ (extChartAt (𝓡∂ 3) y₀).source ↔
        G z ∈ (extChartAt (𝓡∂ 3) (G y₀)).source := fun z => by
      simp only [extChartAt_source]
      show z ∈ (G.toOpenPartialHomeomorph.trans (chartAt (EuclideanHalfSpace 3) (G y₀))).source ↔ _
      simp
    have hval : ∀ z, extChartAt (𝓡∂ 3) y₀ z = extChartAt (𝓡∂ 3) (G y₀) (G z) := fun z => rfl
    obtain ⟨hsrc, θ, hθ, hθ1, hθt⟩ := hr r hr'
    refine ⟨fun t => (hext _).2 (by rw [hy₀, hG]; exact hsrc t), θ, hθ, hθ1, fun t ht => ?_⟩
    simp only [hval, hy₀, hG, y₀]
    exact hθt t ht
  · rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at hy ⊢
    exact fun hb' => hy ((hbd y).2 hb')

/-- **A compact bordered manifold is a bordism** from a parametrised start to nothing. -/
theorem exists_bordismB_boundary {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]
    (o : Manifold.Orientation (𝓡∂ 3) Y) :
    ∃ (M : BordismB.ClosedOrientedManifold 2)
      (c : EuclideanHalfSpace 1 × M.carrier → Y) (hM : M.carrier ≃ₜ (𝓡∂ 3).boundary Y),
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c ∧ Injective c ∧
        (BordismB.halfLine.prod M.orientation).Preserves o c ∧
        ∀ x, c (Manifold.halfLineMk 0, x) = hM x := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary Y) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 Y
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary Y) :=
    Manifold.BoundaryChart.isManifold_boundary 3 Y
  have : CompactSpace ((𝓡∂ 3).boundary Y) := isCompact_iff_compactSpace.1
    ((𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hce, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := Y)
  have hbij : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c p) := fun p =>
    ((hc p).mfderivToContinuousLinearEquiv (by simp)).bijective
  let P := o.comap c (hc.contMDiff.of_le (by simp)) hbij
  obtain ⟨oM, hM⟩ :=
    Manifold.Orientation.exists_eq_prod_right BordismB.halfLine (Manifold.halfLineMk 0) P
  refine ⟨{ carrier := (𝓡∂ 3).boundary Y, orientation := oM }, c, Homeomorph.refl _, hc,
    hce.injective, ?_, hc0⟩
  rintro ⟨t, x⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp)
    (isPreconnected_range (f := fun q : EuclideanHalfSpace 1 => (q, x)) (Continuous.prodMk_left x))
    (fun p _ => hc p) ⟨Manifold.halfLineMk 0, rfl⟩ ?_ ⟨t, rfl⟩
  obtain ⟨A, hA, hAo⟩ := Manifold.Orientation.preserves_comap o c _ hbij (Manifold.halfLineMk 0, x)
  exact ⟨A, hA, by rw [← hM x]; exact hAo⟩

end BorderedFloer
