/-
The disc embedding theorem for thickened discs.
-/
import Canon.Lemmas.DiscEmbedding.Main.BackEnd
import Canon.Lemmas.DiscEmbedding.Main.FramedBoundary
import Canon.Lemmas.DiscEmbedding.Main.TowerToDiscs
import Canon.Lemmas.DiscEmbedding.Proofs.Dual.DualTubeFamily
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.NodeStep
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.TowerModels
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.InteriorMove

/-!
# The disc embedding theorem

The spheres are made geometrically dual with all counts between the discs zero, the discs get
collars and first stages with dual spheres in the simply connected complement of the half collars,
tower models grow on the first stages, and the endgame turns them into flat discs.

## Main results

* `DiscEmbedding.exists_flatDiscs_of_dualSpheres`: flat discs squeezed from given thickenings
  over the circles.
-/

open Set Metric Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] [SimplyConnectedSpace M]
  {ι : Type} [Finite ι]

/-- **The disc embedding theorem, keeping thickenings.** Generic discs with disjoint rims and
algebraically dual framed spheres of vanishing counts in a simply connected manifold are replaced
by disjoint flat discs which over every circle are the given thickenings, squeezed. -/
theorem exists_flatDiscs_of_dualSpheres [DecidableEq ι] (o : Manifold.Orientation (𝓡∂ 4) M)
    (f : ι → Plane → M) (g : ι → Manifold.FramedImmersedSphere M) {F : ι → Plane × Plane → M}
    (hf : ∀ i, Manifold.IsGenericDiscImmersion (f i))
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i))
    (hdisj : Pairwise fun i j => Disjoint (f i '' Metric.sphere 0 1) (f j '' Metric.sphere 0 1))
    (hfg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.Orientation.euclidean 2)
      (f i ∘ OpenPartialHomeomorph.univUnitBall) (if i = j then 1 else 0))
    (hgg : ∀ i j, (g j).HasIntersectionNumber o (Manifold.sphereOrientation 2) (g i).core 0)
    (hμ : ∀ i, Manifold.selfIntersectionNumber (Manifold.sphereOrientation 2) o (g i).core = 0) :
    ∃ e : ι → closedBall (0 : Plane) 1 × Plane → M,
      (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ (s : sphere (0 : Plane) 1) v,
        e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
          F i (s, c • OpenPartialHomeomorph.univUnitBall v) := by
  obtain ⟨f₂, F₂, g₂, G₂, h2, hr, hc2, hdiag, hone, hgen2, hlam, hmu⟩ :=
    exists_dualTubeFamily o f g hf hF hdisj hfg hgg hμ
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun i => hι.elim i, fun i => hι.elim i, fun i => hι.elim i, fun i => hι.elim i⟩
  have hM : IsSimplyConnected ((𝓡∂ 4).interior M) :=
    SimplyConnectedFour.simplyConnectedSpace_interior (𝓡∂ 4) M
      (let a : TwoSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
       ⟨g₂ i₀ a, h2.core i₀ a ▸ (h2.sphere i₀).mem_interior _⟩)
  obtain ⟨δ, b, P, p, hC, hPr, hPX, hsc, hPo, ⟨r', hr', hrim⟩, hdual⟩ :=
    exists_firstStages o (Module.finBasis ℝ ℂ).orientation h2 hM hc2 hdiag hone hgen2 hlam hmu
  choose x hx using hdual
  obtain ⟨η, G, R, Φ, ⟨hη, hηP⟩, hG, hR, hΦc, hΦi, hΦint, hΦd, hΦe, hΦX⟩ :=
    P.exists_towerModels (isNodeStep o) hPo (isCompact_collarUnion h2.disc δ).isClosed hPX
      (hC.exists_rimBox P ⟨r', hr', hrim⟩) hsc hx (fun i => (h2.sphere i).contMDiff)
      (fun i a => (h2.sphere i).bijective_mfderiv (a, 0)) h2.core P.radius_pos
  obtain ⟨e, he, hed, hes, -⟩ := exists_flatDiscs_of_placedModels h2.disc hC b (η := η) hη
    (by linarith) hG hR hΦc hΦi hΦint
    hΦd (fun i z w hz hw => by rw [hΦe i z w hz hw, hrim i z _ (by linarith)]) hΦX
  exact exists_flatDiscs_of_rescaledNearRim hr he hed
    (fun _ => by positivity) hes

end DiscEmbedding
