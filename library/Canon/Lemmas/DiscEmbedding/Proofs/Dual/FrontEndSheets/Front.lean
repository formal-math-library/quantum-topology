/-
Geometric duals with zero disc counts on every sheet from algebraically dual framed spheres.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.FrontEndSheets.Balanced
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.SheetDualFamily
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.Tubing

/-!
# The front end by sheets

Generic discs and framed spheres are lifted to a simply connected quotient covering, and their
sheet numbers are those of dual families.  General position keeps the sheet numbers, tubing into
the spheres makes those of the discs with one another vanish, and Casson moves make the spheres
geometric duals.  The thickenings rescale the given ones near the rims, where the lifts agree.

## Main results

* `DiscEmbedding.exists_dualTubeFamily_of_sheets`: the family.
-/

open Set Metric Function Filter Manifold
open Manifold.Orientation (euclidean)
open OpenPartialHomeomorph (univUnitBall)
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] {ι : Type*} [Finite ι]
  {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → M}
  {G : Type*} [Group G] [MulAction G E]

open scoped Classical in
/-- **Geometric duals with zero sheet counts from algebraically dual framed spheres.** -/
theorem exists_dualTubeFamily_of_sheets (hp : IsQuotientCoveringMap p G)
    (o : Manifold.Orientation (𝓡∂ 4) M) (f : ι → Plane → M) (F : ι → Plane × Plane → M)
    (g : ι → FramedImmersedSphere M) (hf : ∀ i, Manifold.IsGenericDiscImmersion (f i))
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (hdisj : Pairwise fun i j => Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    {fl : ι → Plane → E} {gl : ι → TwoSphere × Plane → E}
    (hfl : ∀ i, ContinuousOn (fl i) (closedBall 0 1))
    (hlift : ∀ i, ∀ z ∈ closedBall (0 : Plane) 1, p (fl i z) = f i z)
    (hgl : ∀ j, Continuous (gl j)) (hlifts : ∀ j q, p (gl j q) = (g j).toFun q)
    (hfg : ∀ i j, ∀ᶠ v in 𝓝[≠] (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (f i ∘ univUnitBall) ((g j).pushoff v) ∧
      ∀ x : G, sheetNumber (euclidean 2) (sphereOrientation 2) o (f i ∘ univUnitBall)
        ((g j).pushoff v) (fl i ∘ univUnitBall) (fun u => gl j (u, v)) x =
          if i = j ∧ x = 1 then 1 else 0)
    (hgg : ∀ i j, ∀ᶠ v in 𝓝[≠] (0 : Plane),
      Transverse (𝓡 2) (𝓡 2) (𝓡∂ 4) (g i).core ((g j).pushoff v) ∧
      ∀ x : G, sheetNumber (sphereOrientation 2) (sphereOrientation 2) o (g i).core
        ((g j).pushoff v) (fun u => gl i (u, 0)) (fun u => gl j (u, v)) x = 0)
    (hμ : ∀ i, (∑ᶠ q : TwoSphere × TwoSphere,
      if q.1 ≠ q.2 ∧ gl i (q.1, 0) = gl i (q.2, 0) then
        intersectionSign (sphereOrientation 2) (sphereOrientation 2) o
          (g i).core (g i).core q.1 q.2 else 0) = 0) :
    ∃ (f' : ι → Plane → M) (F' : ι → Plane × Plane → M) (g' : ι → TwoSphere → M)
      (T' : ι → TwoSphere × Plane → M) (fl' : ι → Plane → E),
      IsTubeFamily f' F' g' T' ∧ (∀ a, IsRescaledNearRim (F a) (F' a)) ∧
      HasSimpleCrossings f' g' ∧ (∀ c ∈ crossings f' g', c.1.1 = c.2.1) ∧
      (∀ a, ∃! c, c ∈ crossings f' g' ∧ c.1.1 = a) ∧
      IsGenericFamilyOn (𝓡 2) f' (closedBall 0 1) ∧
      (∀ a, ContinuousOn (fl' a) (closedBall 0 1)) ∧
      (∀ a, ∀ x ∈ closedBall (0 : Plane) 1, p (fl' a x) = f' a x) ∧
      (∀ a c (k : G), sheetNumber (euclidean 2) (euclidean 2) o (f' a ∘ univUnitBall)
        (f' c ∘ univUnitBall) (fl' a ∘ univUnitBall) (fl' c ∘ univUnitBall) k = 0) ∧
      ∀ a, (∑ᶠ q : Plane × Plane,
        if q.1 ≠ q.2 ∧ fl' a (univUnitBall q.1) = fl' a (univUnitBall q.2) then
          intersectionSign (euclidean 2) (euclidean 2) o
            (f' a ∘ univUnitBall) (f' a ∘ univUnitBall) q.1 q.2 else 0) = 0 := by
  classical
  obtain ⟨f₀, F₀, g₀, T₀, fl₀, gl₀, h₀, hr₀, hgen₀, hgeng₀, hc₀, hflc₀, hfl₀, -, hglc₀, hgl₀,
      hlam₀, hsph₀⟩ :=
    exists_balancedTubeFamily_of_sheets hp o f F g hf hF hdisj hfl hlift hgl hlifts hfg hgg hμ
  obtain ⟨f₁, F₁, fl₁, h₁, hr₁, hgen₁, hc₁, hflc₁, hfl₁, hlam₁, hzero⟩ :=
    exists_zeroDiscCounts_of_sheets o hp h₀ hgen₀ hgeng₀ hc₀ hflc₀ hfl₀ hglc₀ hgl₀ hlam₀ hsph₀
  obtain ⟨f₂, F₂, g₂, T₂, fl₂, h₂, hr₂, hc₂, hdiag, hone, hgen₂, hflc₂, hfl₂, -, hzero₂, hself⟩ :=
    exists_sheetDualFamily hp o h₁ hgen₁ hc₁ hflc₁ hfl₁ hglc₀ hgl₀ hlam₁ hzero
  exact ⟨f₂, F₂, g₂, T₂, fl₂, h₂, fun a => ((hr₀ a).trans (hr₁ a)).trans (hr₂ a), hc₂, hdiag,
    hone, hgen₂, hflc₂, hfl₂, hzero₂, hself⟩

end DiscEmbedding
