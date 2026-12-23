/-
A thin band of a regular level in which spheres bound balls.
-/
import Canon.Bridge.Proofs.CassonGordon.Balls
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Manifold3.ThurstonNorm.Proofs.CoverIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OpenPlane
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SphereClassification
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Lemmas.Topology.UniversalCoverMonodromy
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover

/-!
# A thin band of a regular level

A regular level of a closed oriented 3-manifold has a neighbourhood that is the product of the
level and the line.  Over a component that is not a sphere this product is covered by three-space,
so it is irreducible.  Over a sphere component that bounds a ball a thin part of the product lies
in the chart of that ball, where spheres bound balls by Alexander's theorem.  So when the sphere
components bound balls, so do the spheres of a thin band about the level.

## Main results

* `CassonGordon.isIrreducible_surface_prod_real`
* `CassonGordon.exists_ballsIn_band`
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- A universal cover of a Hausdorff space with infinite fundamental group is not compact. -/
theorem noncompactSpace_of_infinite {V X : Type*} [TopologicalSpace V] [TopologicalSpace X]
    [T2Space X] {q : V → X} (hq : IsUniversalCover q) (v : V)
    [Infinite (FundamentalGroup X (q v))] : NoncompactSpace V := by
  refine not_compactSpace_iff.1 fun _ => ?_
  have : DiscreteTopology ↥(q ⁻¹' {q v}) := (hq.isCoveringMap (q v)).1
  have : CompactSpace ↥(q ⁻¹' {q v}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage hq.isCoveringMap.continuous).isCompact
  have hinj : Injective fun γ : FundamentalGroup X (q v) =>
      hq.isCoveringMap.monodromy γ.toPath ⟨v, rfl⟩ := fun γ γ' h =>
    hq.eq_of_monodromy_eq ⟨v, rfl⟩ h
  exact (Infinite.of_injective _ hinj).not_finite finite_of_compact_of_discrete

/-- A closed connected oriented surface that is not simply connected has infinite group. -/
theorem infinite_fundamentalGroup {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F]
    (o : ManifoldOrientation (𝓡 2) F) (hns : ¬ SimplyConnectedSpace F) (x : F) :
    Infinite (FundamentalGroup F x) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨htf, -⟩ := isMulTorsionFree_and_noncommutingPairsFree_of_surface (I := 𝓡 2)
    finrank_euclideanSpace_fin (fun _ => BoundarylessManifold.isInteriorPoint) o x
  by_cases h : Nontrivial (FundamentalGroup F x)
  · obtain ⟨a, ha⟩ := exists_ne (1 : FundamentalGroup F x)
    exact Infinite.of_injective (fun n : ℕ => a ^ n) fun m n h => by
      have h' : a ^ ((m : ℤ) - n) = 1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, show a ^ m = a ^ n from h, mul_inv_cancel]
      have := (IsMulTorsionFree.zpow_eq_one_iff_right ha).1 h'
      omega
  · have hsub : ∀ y : F, Subsingleton (FundamentalGroup F y) := fun y =>
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x).toEquiv.subsingleton_congr.2
        (not_nontrivial_iff_subsingleton.1 h)
    refine absurd (simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun y p => ?_⟩) hns
    exact Path.Homotopic.Quotient.eq.1 ((hsub y).elim (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk p)) (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (Path.refl y))))

/-- The product of the line and a closed oriented surface other than the sphere is irreducible: it
is covered by the product of the plane and the line. -/
theorem isIrreducible_surface_prod_real {F : Type} [TopologicalSpace F] [T2Space F]
    [CompactSpace F] [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : ManifoldOrientation (𝓡 2) F) (hns : ¬ SimplyConnectedSpace F) :
    Manifold3.IsIrreducible (F × ℝ) := by
  have hF : IsTopologicalManifoldWithBoundary 2 F :=
    have : SecondCountableTopology F :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have hplaneF : HasPlaneCharts F :=
    hasPlaneCharts_of_manifoldInterior_eq_univ manifoldInterior_eq_univ_of_chartedSpace
  obtain ⟨V, _, q, hq⟩ := hF.exists_isUniversalCover
  have := hq.simplyConnectedSpace
  have hloc := hq.isCoveringMap.isLocalHomeomorph
  obtain ⟨v⟩ : Nonempty V := inferInstance
  have := infinite_fundamentalGroup o hns (q v)
  have := noncompactSpace_of_infinite hq v
  have : T2Space V := t2Space_of_isCoveringMap hq.isCoveringMap
  have : SecondCountableTopology V :=
    have := hF.secondCountable
    secondCountableTopology_of_isCoveringMap hq.isCoveringMap
  have : LocallyCompactSpace V :=
    have := hF.locallyCompactSpace
    locallyCompactSpace_of_isCoveringMap hq.isCoveringMap
  have hplane : HasPlaneCharts V := fun w => by
    obtain ⟨φ, hw, -⟩ := hloc w
    obtain ⟨c, hc⟩ := hplaneF (φ w)
    exact ⟨φ.trans c, hw, hc⟩
  obtain ⟨e⟩ := hplane.nonempty_homeomorph_complex (not_compactSpace_iff.2 inferInstance)
  let e' : V × ℝ ≃ₜ ℂ × ℝ := e.symm.prodCongr (Homeomorph.refl ℝ)
  have : SimplyConnectedSpace (V × ℝ) :=
    have : ContractibleSpace (V × ℝ) := e'.contractibleSpace
    inferInstance
  have : LocallyPathConnectedSpace (V × ℝ) := e'.symm.isQuotientMap.locallyPathConnectedSpace
  have hp : IsCoveringMap (Prod.map q (id : ℝ → ℝ)) := by
    have := (isCoveringMap_iff_isCoveringMapOn_univ.1 hq.isCoveringMap).prodMap_id (Y := ℝ)
    rwa [univ_prod_univ, ← isCoveringMap_iff_isCoveringMapOn_univ] at this
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace
      rfl
  exact Manifold3.isIrreducible_of_homeomorph_prod hp (hq.surjective.prodMap surjective_id)
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace) e'

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N] {g : N → ℝ}
  {o : ManifoldOrientation (𝓡 3) N}

/-- Over a component other than a sphere the spheres of the collar bound balls; over a sphere
component that bounds a ball those of a thin collar do. -/
theorem exists_ballsIn_component (m : LevelModel o g)
    (hsph : ∀ x, g x = 0 →
      Nonempty (connectedComponentIn {y | g y = 0} x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      BoundsSmoothBallIn univ (connectedComponentIn {y | g y = 0} x))
    (p : m.surface.carrier) :
    ∃ η > 0, BallsIn (m.collar '' (connectedComponent p ×ˢ Ioo (-η) η)) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  let U : TopologicalSpace.Opens m.surface.carrier :=
    ⟨connectedComponent p, isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  by_cases hsc : SimplyConnectedSpace U
  · -- a sphere, a thin collar of which is in the chart of its ball
    obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_simplyConnected (S := U)
      manifoldInterior_eq_univ_of_chartedSpace
    set x := m.collar (p, 0)
    have hx : g x = 0 := (m.zero_iff p 0).2 rfl
    have hz : ∀ q, (m.zeroHomeomorph q : N) = m.collar (q, 0) := fun q => rfl
    have hK : connectedComponentIn {y | g y = 0} x =
        (fun q => m.collar (q, 0)) '' connectedComponent p := by
      rw [connectedComponentIn_eq_image (show x ∈ {y | g y = 0} from hx),
        show (⟨x, hx⟩ : {y | g y = 0}) = m.zeroHomeomorph p from Subtype.ext (hz p).symm,
        ← connectedComponentIn_univ, ← image_univ_of_surjective m.zeroHomeomorph.surjective,
        ← m.zeroHomeomorph.image_connectedComponentIn (mem_univ p), connectedComponentIn_univ,
        image_image]
      exact image_congr fun q _ => hz q
    let i : U ≃ₜ ↥((fun q => m.collar (q, 0)) '' connectedComponent p) :=
      (m.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).homeomorphImage _
    obtain ⟨Φ, h1, h2, h3, h4, -⟩ := hsph x hx ⟨((Homeomorph.setCongr hK).trans i.symm).trans e⟩
    obtain ⟨A, B, -, hB, hA, hB0, hAB⟩ := generalized_tube_lemma
      (isClosed_connectedComponent (x := p)).isCompact (isCompact_singleton (x := (0 : ℝ)))
      (Φ.open_source.preimage m.isOpenEmbedding.continuous) (by
        rintro ⟨q, t⟩ ⟨hq, rfl : t = 0⟩
        obtain ⟨z, -, hzq⟩ : m.collar (q, (0 : ℝ)) ∈ Φ.symm '' sphere 0 1 :=
          h4 ▸ hK ▸ mem_image_of_mem _ hq
        rw [mem_preimage, ← hzq]
        exact Φ.map_target (h3 ▸ mem_univ z))
    obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB 0 (hB0 rfl)
    refine ⟨η, hη, (ballsIn_of_chart h1 h2 h3).mono ?_⟩
    rintro _ ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
    exact hAB ⟨hA hq, hηB (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])⟩
  · -- a product covered by three-space
    refine ⟨1, one_pos, BallsIn.mono ?_ (image_mono (prod_mono Subset.rfl (subset_univ _)))⟩
    let O : TopologicalSpace.Opens N := ⟨m.collar '' (connectedComponent p ×ˢ univ),
      m.isOpenEmbedding.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ)⟩
    let e : U × ℝ ≃ₜ O :=
      ((((Homeomorph.refl U).prodCongr (Homeomorph.Set.univ ℝ).symm).trans
        (Homeomorph.Set.prod _ _).symm).trans (m.isOpenEmbedding.isEmbedding.homeomorphImage _))
    have hirr : Manifold3.IsIrreducible O :=
      Manifold3.forall_bicollar_exists_ball_of_homeomorph e
        (isIrreducible_surface_prod_real (m.surface.orientation.restrict U) hsc)
    have : SecondCountableTopology N :=
      ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
    exact ballsIn_of_spheresBoundBalls (spheresBoundBalls_of_isIrreducible o O (hirr.toOther
      (.ofOther (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
        manifoldInterior_eq_univ_of_chartedSpace))))

/-- **A thin band of a regular level.** When the sphere components of a regular level bound
balls, so do the smooth spheres of a thin band about it. -/
theorem exists_ballsIn_band (o : Manifold.Orientation (𝓡 3) N)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ x, g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0)
    (hsph : ∀ x, g x = 0 →
      Nonempty (connectedComponentIn {y | g y = 0} x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      BoundsSmoothBallIn univ (connectedComponentIn {y | g y = 0} x)) :
    ∃ δ > 0, BallsIn {x | |g x| < δ} := by
  obtain ⟨m⟩ := nonempty_levelModel o.toOther hg hreg
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  choose η hη hb using fun p => exists_ballsIn_component m hsph p
  -- one width for all components
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun p : m.surface.carrier => connectedComponent p) (fun _ => isOpen_connectedComponent)
    fun p _ => mem_iUnion.2 ⟨p, mem_connectedComponent⟩
  obtain ⟨η₀, hη₀, hle⟩ : ∃ η₀ > 0, ∀ p ∈ s, η₀ ≤ η p := by
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · exact ⟨s.inf' hne η, (Finset.lt_inf'_iff hne).2 fun p _ => hη p, fun p hp =>
        Finset.inf'_le _ hp⟩
  set T := m.collar '' ((univ : Set m.surface.carrier) ×ˢ Ioo (-η₀) η₀)
  have hT : BallsIn T := fun Z hZ hZT => by
    have hC := hZ.isConnected.isPreconnected.preimage_of_isOpenMap m.injective
      m.isOpenEmbedding.isOpenMap (hZT.trans (image_subset_range _ _))
    obtain ⟨x, hx⟩ := hZ.isConnected.nonempty
    obtain ⟨⟨q, t⟩, -, rfl⟩ := hZT hx
    obtain ⟨p, hp, hqp⟩ := mem_iUnion₂.1 (hs (mem_univ q))
    refine hb p Z hZ fun y hy => ?_
    obtain ⟨⟨q', t'⟩, ⟨-, ht'⟩, rfl⟩ := hZT hy
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · rw [connectedComponent_eq hqp]
      exact (hC.image Prod.fst continuous_fst.continuousOn).subset_connectedComponent
        (mem_image_of_mem _ (show (q, t) ∈ m.collar ⁻¹' Z from hx))
        (mem_image_of_mem Prod.fst (show (q', t') ∈ m.collar ⁻¹' Z from hy))
    · exact ⟨lt_of_le_of_lt (neg_le_neg (hle p hp)) ht'.1, ht'.2.trans_le (hle p hp)⟩
  -- a band inside
  have hTo : IsOpen T := m.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  obtain ⟨δ, hδ, hlt⟩ : ∃ δ > 0, ∀ x ∈ Tᶜ, δ ≤ |g x| := by
    refine hTo.isClosed_compl.isCompact.exists_forall_le' hg.continuous.abs.continuousOn
      fun x hx => abs_pos.2 fun h0 => hx ?_
    obtain ⟨⟨q, t⟩, rfl⟩ := m.zeros_subset h0
    obtain rfl := (m.zero_iff q t).1 h0
    exact mem_image_of_mem _ ⟨mem_univ _, by simpa using hη₀⟩
  exact ⟨δ, hδ, hT.mono fun x hx => by_contra fun hxT => not_le.2 hx (hlt x hxT)⟩

end CassonGordon
