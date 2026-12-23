/-
Discs with algebraically dual spheres become discs with geometric duals and zero counts.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEnd
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.GeometricDuals
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.Tubing

/-!
# Geometrically dual spheres

Generic discs with algebraically dual framed spheres move to a tube family in which every sphere
meets the discs once, in its own disc, and the discs cross with zero counts.  The steps are general
position, tubing into the spheres and Casson moves; the first keeps all counts, the second kills
the counts between the discs, the third keeps them.  The thickenings of the new discs rescale the
old ones near the rims.

## Main results

* `DiscEmbedding.exists_dualTubeFamily`: the family.
-/

open Set Metric Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*} [Finite ι]
  [DecidableEq ι]

/-- **Geometric duals with zero counts.** Generic discs with disjoint rims and algebraically dual
framed spheres of vanishing counts move to a tube family in which each sphere crosses the discs
once, in its own disc, and all counts between the discs vanish. -/
theorem exists_dualTubeFamily [SimplyConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 4) M)
    (f : ι → Plane → M) (g : ι → Manifold.FramedImmersedSphere M) {F : ι → Plane × Plane → M}
    (hf : ∀ i, Manifold.IsGenericDiscImmersion (f i))
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (hdisj : Pairwise fun i j => Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    (hfg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
      (f i ∘ OpenPartialHomeomorph.univUnitBall) (if i = j then 1 else 0))
    (hgg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.sphereOrientation 2) (g i).core 0)
    (hμ : ∀ i, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o (g i).core = 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : ι → TwoSphere → M)
      (G' : ι → TwoSphere × Plane → M), IsTubeFamily f' F' g' G' ∧
      (∀ a, IsRescaledNearRim (F a) (F' a)) ∧ HasSimpleCrossings f' g' ∧
      (∀ c ∈ crossings f' g', c.1.1 = c.2.1) ∧ (∀ a, ∃! c, c ∈ crossings f' g' ∧ c.1.1 = a) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧
      (∀ a c, a ≠ c → intersectionNumber (Orientation.euclidean 2) (Orientation.euclidean 2) o
        (f' a ∘ OpenPartialHomeomorph.univUnitBall) (f' c ∘ OpenPartialHomeomorph.univUnitBall)
          = 0) ∧
      ∀ a, selfIntersectionNumber (Orientation.euclidean 2) o
        (f' a ∘ OpenPartialHomeomorph.univUnitBall) = 0 := by
  obtain ⟨f₀, F₀, g₀, G₀, h₀, hr₀, hgen₀, hgeng₀, hc₀, hlam₀, hgg₀, hmu₀⟩ :=
    exists_balancedTubeFamily o f F g hf hF hdisj hfg hgg hμ
  obtain ⟨f₁, F₁, h₁, hr₁, hgen₁, hc₁, hlam₁, hN₁, hmu₁⟩ :=
    exists_zeroDiscCounts o h₀ hgen₀ hgeng₀ hc₀ (fun a b => by convert hlam₀ a b) hgg₀ hmu₀
  obtain ⟨f₂, F₂, g₂, G₂, h₂, hr₂, hh₂, -, hgen₂, -, hc₂, hdiag, hone⟩ :=
    exists_geometricDuals o h₁ hc₁ fun a b => by convert hlam₁ a b
  exact ⟨f₂, F₂, g₂, G₂, h₂, fun a => (hr₀ a).trans ((hr₁ a).trans (hr₂ a)), hc₂, hdiag, hone,
    hgen₂, fun a c hac => (intersectionNumber_discs_eq_of_homotopic o h₁ h₂ hh₂ hgen₁ hgen₂
      hac).symm.trans (hN₁ a c), fun a => (selfIntersectionNumber_disc_eq_of_homotopic o h₁ h₂
      hh₂ hgen₁ hgen₂ a (hr₂ a)).symm.trans (hmu₁ a)⟩

end DiscEmbedding
