/-
An incompressible surface from a level that injects.
-/
import Canon.Bridge.Proofs.CassonGordon.Discs
import Canon.Bridge.Proofs.Waldhausen.SurfaceGenus
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Surface.TorusType
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.LevelPlane
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PictureSpace

/-!
# An incompressible surface from a level that injects

If a regular level of a closed oriented three-manifold injects and has a loop which is not
null-homotopic, the component of that loop is a closed incompressible surface: it is not a sphere,
and a compressing disc would make its rim null in the manifold, hence in the level.

## Main results

* `CassonGordon.exists_isClosedIncompressibleSurface`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise WaldhausenSphere TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {g : N → ℝ}

/-- A component of a regular level is a smooth surface. -/
theorem isSmoothSurface_component (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) {x₀ : N} (hx₀ : g x₀ = 0) :
    Manifold3.IsSmoothSurface (connectedComponentIn {y | g y = 0} x₀) := by
  intro x hx
  obtain ⟨O, hO, hOK⟩ := exists_isOpen_component hg hreg hx₀
  obtain ⟨hxO, hxg : g x = 0⟩ := hOK.superset hx
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ) := by
    by_contra hc
    push Not at hc
    exact hreg x hxg (ContinuousLinearMap.ext hc)
  obtain ⟨ψ, hxψ, hψO, hψg, hψ, hψ'⟩ := exists_levelCoordinates hO hg.contMDiffOn hxO hv
  let L := FourPuncturedSphere.pictureEquiv
  let φ := ψ.transHomeomorph L.toHomeomorph
  refine ⟨⟨φ.toPartialEquiv, φ.open_source, φ.open_target,
    L.contDiff.contMDiff.comp_contMDiffOn hψ,
    hψ'.comp L.symm.contDiff.contMDiff.contMDiffOn fun y hy => hy⟩, hxψ, ?_⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨y, ⟨hys, hyK⟩, rfl⟩
    refine ⟨φ.map_source hys, fun i hi => ?_⟩
    obtain rfl : i = 2 := by omega
    show L (ψ y) 2 = 0
    rw [show L (ψ y) 2 = (ψ y).2 from by simp [L], hψg y hys]
    exact (hOK.superset hyK).2
  · rintro p ⟨hp, hp2⟩
    have hys : φ.symm p ∈ ψ.source := φ.map_target hp
    refine ⟨φ.symm p, ⟨hys, hOK.subset ⟨hψO hys, ?_⟩⟩, φ.right_inv hp⟩
    show g (φ.symm p) = 0
    rw [← hψg _ hys]
    have h2 := hp2 (2 : Fin 3) le_rfl
    rw [← show φ (φ.symm p) = p from φ.right_inv hp] at h2
    simpa [φ, L] using h2

/-- A component of a regular level in an oriented manifold is a surface of some genus. -/
theorem exists_isOfType_component (o : ManifoldOrientation (𝓡 3) N)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) {x : N} (hx : g x = 0) :
    ∃ n, Surface.IsOfType ↥(connectedComponentIn {y | g y = 0} x) n 0 0 := by
  have hside : IsCompactSide g :=
    ⟨hg, hreg, (isClosed_le continuous_const hg.continuous).isCompact⟩
  obtain ⟨f, -, hf, ⟨m⟩⟩ := hside.exists_levelModel o
  let φ : m.surface.carrier ≃ₜ {y | g y = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hf))
  set p := φ.symm ⟨x, hx⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  let U : Opens m.surface.carrier := ⟨connectedComponent p, isOpen_connectedComponent⟩
  let T := m.surface.part U isClosed_connectedComponent
  have : ConnectedSpace T.carrier :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponent (x := p))
  have hcomp : φ '' connectedComponent p = connectedComponent ⟨x, hx⟩ := by
    refine Subset.antisymm ?_ fun y hy => ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    · simpa [p] using φ.continuous.image_connectedComponent_subset p
    · exact φ.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem _ hy)
  let k : T.carrier ≃ₜ ↥(connectedComponentIn {y | g y = 0} x) :=
    ((φ.image (connectedComponent p)).trans (Homeomorph.setCongr hcomp)).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image (show x ∈ {y | g y = 0} from hx)).symm))
  obtain ⟨n, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface T
  obtain ⟨j⟩ := Surface.nonempty_homeomorph_closedModel_standard n
  exact ⟨n, Surface.isOfType_of_homeomorph_standard (k.symm.trans (e.toHomeomorph.trans j))⟩

/-- **A regular level that injects and has an essential loop gives a closed incompressible
surface.** -/
theorem exists_isClosedIncompressibleSurface (o : ManifoldOrientation (𝓡 3) N)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) (hin : InjectsIn g univ)
    {γ : C(Circle, {x // g x = 0})} (hγ : ¬γ.Nullhomotopic) :
    ∃ S : Set N, Manifold3.IsClosedIncompressibleSurface S := by
  set Z := {y | g y = 0}
  set x₀ : N := ↑(γ 1)
  have hx₀ : g x₀ = 0 := (γ 1).2
  set K := connectedComponentIn Z x₀
  have hKZ : K ⊆ Z := connectedComponentIn_subset _ _
  have : LocallyPathConnectedSpace Circle :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 1)) Circle
  have : PreconnectedSpace Circle := inferInstance
  have hγK : ∀ u, (γ u : N) ∈ K := fun u =>
    (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_connectedComponentIn
      ⟨1, rfl⟩ (range_subset_iff.2 fun v => (γ v).2) ⟨u, rfl⟩
  let γK : C(Circle, ↥K) :=
    ⟨fun u => ⟨γ u, hγK u⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩
  obtain ⟨n, hn⟩ := exists_isOfType_component o hg hreg hx₀
  refine ⟨K, isSmoothSurface_component hg hreg hx₀, ⟨n, ?_, hn⟩, ?_⟩
  · by_contra hn0
    obtain rfl : n = 0 := by omega
    obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := id hn
    obtain rfl := Finset.card_eq_zero.1 hP
    let φ : ↥K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans
        (Homeomorph.setCongr Surface.standard_zero_eq_sphere)
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
    have : SimplyConnectedSpace ↥K := φ.toHomotopyEquiv.simplyConnectedSpace
    exact hγ ((nullhomotopic_of_simplyConnectedSpace γK).comp_right
      (⟨inclusion hKZ, continuous_inclusion hKZ⟩ : C(↥K, {x // g x = 0})))
  rintro D ⟨⟨f, ⟨U, -, hU, hf⟩, hi, -, himg, hrim⟩, hno⟩
  have hfc : ContinuousOn f (closedBall 0 1) := hf.continuousOn.mono hU
  have hfK : ∀ z ∈ sphere (0 : ℂ) 1, f z ∈ K := fun z hz =>
    (hrim.subset (mem_image_of_mem f hz)).2
  let δ : C(Circle, {x // g x = 0}) :=
    ⟨fun u => ⟨f u, hKZ (hfK u (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u)))⟩,
      (hfc.comp_continuous continuous_subtype_val fun u =>
        sphere_subset_closedBall (mem_sphere_zero_iff_norm.2 (Circle.norm_coe u))).subtype_mk _⟩
  obtain ⟨G, hG, hGZ, hGf⟩ := (nullhomotopic_iff_exists_disc (Z := Z) δ).1
    (hin f δ hfc (mapsTo_univ _ _) fun _ => rfl)
  have hGf' : EqOn G f (sphere 0 1) := fun z hz => hGf ⟨z, hz⟩
  obtain ⟨d, hd, hdrim⟩ := boundsDisk_of_disc hg hreg hG hGZ fun z hz w hw e =>
    hi (sphere_subset_closedBall hz) (sphere_subset_closedBall hw) (by
      rwa [hGf' hz, hGf' hw] at e)
  rw [hGf'.image_eq, hrim] at hdrim
  -- the embedded disc is connected, so it lies in the component
  have hdK : ∀ z, (d z : N) ∈ K := by
    have hone : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have h1 : (d ⟨1, hone⟩ : N) ∈ D ∩ K :=
      hdrim.subset (mem_image_of_mem d
        (show ‖((⟨1, hone⟩ : closedBall (0 : ℂ) 1) : ℂ)‖ = 1 by simp))
    have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    intro z
    rw [show K = connectedComponentIn Z _ from connectedComponentIn_eq h1.2]
    exact (isPreconnected_range (continuous_subtype_val.comp hd.continuous)
      ).subset_connectedComponentIn ⟨_, rfl⟩ (range_subset_iff.2 fun w => (d w).2) ⟨z, rfl⟩
  refine hno ⟨fun z => ⟨d z, hdK z⟩, IsEmbedding.of_comp
    ((hd.continuous.subtype_val).subtype_mk _) (continuous_inclusion hKZ) hd, ?_⟩
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (hdrim.subset ⟨z, hz, rfl⟩).1
  · intro hy
    obtain ⟨z, hz, e⟩ := hdrim.superset (show inclusion hKZ y ∈ _ from ⟨hy, y.2⟩)
    exact ⟨z, hz, Subtype.ext (congrArg Subtype.val e :)⟩

end CassonGordon
