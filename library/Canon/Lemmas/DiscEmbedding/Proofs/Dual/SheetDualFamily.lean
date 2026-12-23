/-
Geometric duals with zero disc counts on every sheet.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.SheetCountsStay
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.SheetDuals

/-!
# Geometric duals with zero counts on every sheet

Discs whose sheet numbers with one another vanish and with the spheres are those of dual families
move to geometrically dual families with lifts whose sheet numbers with one another still vanish.
The thickenings rescale the old ones near the rims and the lifts agree there with the old ones.

## Main results

* `DiscEmbedding.exists_sheetDualFamily`: the family.
-/

open Set Metric Function Manifold OpenPartialHomeomorph
open Manifold.Orientation (euclidean)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*} [Finite ι]
  [DecidableEq ι] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → M}
  {G : Type*} [Group G] [MulAction G E]

open scoped Classical in
/-- **Geometric duals with zero sheet counts.** -/
theorem exists_sheetDualFamily (hp : IsQuotientCoveringMap p G)
    (o : Manifold.Orientation (𝓡∂ 4) M) {f : ι → Plane → M} {F : ι → Plane × Plane → M}
    {g : ι → TwoSphere → M} {H : ι → TwoSphere × Plane → M} {fl : ι → Plane → E}
    {gl : ι → TwoSphere → E} (h : IsTubeFamily f F g H)
    (hgen : IsGenericFamilyOn (𝓡 2) f (closedBall 0 1)) (hc : HasSimpleCrossings f g)
    (hflc : ∀ a, ContinuousOn (fl a) (closedBall 0 1))
    (hf : ∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl a x) = f a x)
    (hglc : ∀ b, Continuous (gl b)) (hg : ∀ b y, p (gl b y) = g b y)
    (hlam : ∀ a b (k : G), sheetNumber (euclidean 2) (sphereOrientation 2) o (f a ∘ univUnitBall)
      (g b) (fl a ∘ univUnitBall) (gl b) k = if a = b ∧ k = 1 then 1 else 0)
    (hdisc : ∀ a c (k : G), sheetNumber (euclidean 2) (euclidean 2) o (f a ∘ univUnitBall)
      (f c ∘ univUnitBall) (fl a ∘ univUnitBall) (fl c ∘ univUnitBall) k = 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : ι → TwoSphere → M)
      (H' : ι → TwoSphere × Plane → M) (fl' : ι → Plane → E),
      IsTubeFamily f' F' g' H' ∧ (∀ a, IsRescaledNearRim (F a) (F' a)) ∧
      HasSimpleCrossings f' g' ∧ (∀ c ∈ crossings f' g', c.1.1 = c.2.1) ∧
      (∀ a, ∃! c, c ∈ crossings f' g' ∧ c.1.1 = a) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧
      (∀ a, ContinuousOn (fl' a) (closedBall 0 1)) ∧
      (∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl' a x) = f' a x) ∧
      (∀ a, ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' a x = fl a x) ∧
      (∀ a c (k : G), sheetNumber (euclidean 2) (euclidean 2) o (f' a ∘ univUnitBall)
        (f' c ∘ univUnitBall) (fl' a ∘ univUnitBall) (fl' c ∘ univUnitBall) k = 0) ∧
      ∀ a, (∑ᶠ q : Plane × Plane,
        if q.1 ≠ q.2 ∧ fl' a (univUnitBall q.1) = fl' a (univUnitBall q.2) then
          intersectionSign (euclidean 2) (euclidean 2) o
            (f' a ∘ univUnitBall) (f' a ∘ univUnitBall) q.1 q.2 else 0) = 0 := by
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  let _ : ChartedSpace (EuclideanHalfSpace 4) E := hloc.pullbackChartedSpace
  have hd := hloc.isLocalDiffeomorph_pullbackChartedSpace (𝓡∂ 4) ∞
  obtain ⟨f', F', g', H', fl', gl', h', hres, hff, -, hgen', -, hc', hdiag, hone, hflh, -, hf', -,
    -⟩ := exists_geometricDuals_of_sheets hp hd o h hc hflc hf hglc hg hlam
  have hflc' := fun a => (hflh a).contMDiffOn.continuousOn
  have hrim : ∀ a, ∀ x ∈ Metric.sphere (0 : Plane) 1, fl' a x = fl a x := fun a x hx => by
    obtain ⟨K, -, hK, hEq⟩ := (hflh a).exists_eqOn_compl
    exact hEq fun hxK => (mem_ball.1 (hK hxK)).ne (Metric.mem_sphere.1 hx)
  have hdisc' : ∀ a c (k : G), sheetNumber (euclidean 2) (euclidean 2) o (f' a ∘ univUnitBall)
      (f' c ∘ univUnitBall) (fl' a ∘ univUnitBall) (fl' c ∘ univUnitBall) k = 0 := fun a c k =>
    (h.sheetNumber_discs_eq_of_homotopic hp o h' hgen hgen' hres hff hflc hf hflc' hf' hrim
      a c k).symm.trans (hdisc a c k)
  exact ⟨f', F', g', H', fl', h', hres, hc', hdiag, hone, hgen', hflc', hf', hrim, hdisc',
    fun a => (finsum_double_eq_sheetNumber_one (G := G) o (f' a ∘ univUnitBall)
      (fl' a ∘ univUnitBall)).trans (hdisc' a a 1)⟩

end DiscEmbedding
