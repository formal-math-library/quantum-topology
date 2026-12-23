/-
The rim circles of a cut surface lie in no disc of the boundary.
-/
import Canon.Manifold3.Hierarchy.Proofs.Bounded.ComponentCut
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryInjective
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Manifold.DehnLemma.BoundaryCurve
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# Essential rims

Each rim circle of a cut surface is an embedded circle that lies in no closed disc of the boundary:
otherwise it would be null-homotopic, the surface would be a disc and its rim would bound one.

## Main results

* `NormalSurfaces.Haken.Hierarchy.IsCutSurface.exists_rim_circle`
* `NormalSurfaces.Haken.Hierarchy.IsCutSurface.rim_not_subset_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {S : Set M}

/-- A rim of a cut surface is an embedded circle. -/
theorem IsCutSurface.exists_rim_circle (hS : IsCutSurface S) {z : manifoldBoundary 3 M}
    (hz : (z : M) ∈ S) :
    ∃ c : C(Circle, manifoldBoundary 3 M), IsEmbedding c ∧
      range c = connectedComponentIn (Subtype.val ⁻¹' S) z :=
  hS.1.isProperlyEmbeddedSurface.exists_boundary_circle hz

/-- A rim of a cut surface lies in no disc of the boundary. -/
theorem IsCutSurface.rim_not_subset_disc (hS : IsCutSurface S) {G : ℂ → manifoldBoundary 3 M}
    (hG : IsDiscMap G) {z : manifoldBoundary 3 M} (hz : (z : M) ∈ S) :
    ¬ connectedComponentIn (Subtype.val ⁻¹' S) z ⊆ G '' closedBall 0 1 := fun hsub => by
  classical
  obtain ⟨c, hc, hcr⟩ := hS.exists_rim_circle hz
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : IsTopologicalManifoldWithBoundary 3 M :=
    ⟨inferInstance, inferInstance, fun x => ⟨chartAt _ x, mem_chart_source _ x⟩⟩
  -- the circle is null-homotopic in the boundary
  have hcG : ∀ u, c u ∈ G '' closedBall 0 1 := fun u => hsub (hcr.le (mem_range_self u))
  obtain ⟨F, hF, hFG, hFc⟩ : ∃ F : ℂ → manifoldBoundary 3 M, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) (G '' closedBall 0 1) ∧ ∀ u : Circle, F u = c u := by
    refine Chartwise.exists_disc_of_nullhomotopic (S := G '' closedBall 0 1)
      ⟨fun u => ⟨c u, hcG u⟩, c.continuous.subtype_mk _⟩ ?_
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace
      (nonempty_closedBall.2 zero_le_one)
    let e : closedBall (0 : ℂ) 1 ≃ₜ G '' closedBall 0 1 :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.Set.imageOfInjOn G (closedBall 0 1) hG.injOn)
        ((hG.continuousOn.comp_continuous continuous_subtype_val fun w => w.2).subtype_mk _)
    have : ContractibleSpace (G '' closedBall (0 : ℂ) 1) :=
      e.symm.toHomotopyEquiv.contractibleSpace
    have := id_nullhomotopic (G '' closedBall (0 : ℂ) 1)
    exact this.comp_left (⟨fun u => ⟨c u, hcG u⟩, c.continuous.subtype_mk _⟩ :
      C(Circle, G '' closedBall (0 : ℂ) 1))
  have hnullM : ((⟨Subtype.val, continuous_subtype_val⟩ : C(manifoldBoundary 3 M, M)).comp
      c).Nullhomotopic := by
    refine ⟨F 0, ⟨⟨⟨fun q => (F ((1 - (q.1 : ℝ)) • (q.2 : ℂ)) : M), ?_⟩, fun u => ?_, fun u => ?_⟩⟩⟩
    · refine continuous_subtype_val.comp (hF.comp_continuous (by fun_prop) fun q => ?_)
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs,
        abs_le]
      constructor <;> linarith [q.1.2.1, q.1.2.2]
    · show (F ((1 - ((0 : unitInterval) : ℝ)) • (u : ℂ)) : M) = _
      simp [hFc]
    · show (F ((1 - ((1 : unitInterval) : ℝ)) • (u : ℂ)) : M) = _
      simp
  -- so the surface is a disc
  obtain ⟨hs, hinj, hconn, -, -⟩ := id hS
  have hP := hs.isProperlyEmbeddedSurface
  have : CompactSpace S := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hconn
  have hcS : ∀ u, (c u : M) ∈ S := fun u =>
    show c u ∈ Subtype.val ⁻¹' S from connectedComponentIn_subset _ _ (hcr.le (mem_range_self u))
  let j : C(Circle, S) := ⟨fun u => ⟨c u, hcS u⟩, by fun_prop⟩
  have hjb : ∀ u, j u ∈ manifoldBoundary 2 S := fun u => (hs.mem_boundary_iff _).2 (c u).2
  have hjn : j.Nullhomotopic :=
    nullhomotopic_of_injective ⟨Subtype.val, continuous_subtype_val⟩ j (hinj _) hnullM
  let φ : manifoldBoundary 2 S ≃ₜ (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M)) :=
    { toFun := fun w => ⟨⟨w.1.1, (hs.mem_boundary_iff _).1 w.2⟩, w.1.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, (hs.mem_boundary_iff _).2 p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨-, hcomp⟩ := hP.isSurface.boundary_circles
  have hjo : IsOpen (Subtype.val ⁻¹' range j : Set (manifoldBoundary 2 S)) := by
    have hpre : Subtype.val ⁻¹' range j = connectedComponent (φ.symm ⟨z, hz⟩) := by
      rw [← connectedComponentIn_univ, ← image_univ_of_surjective φ.symm.surjective,
        ← φ.symm.image_connectedComponentIn (mem_univ _), connectedComponentIn_univ]
      ext w
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨⟨c u, hcS u⟩, ?_, Subtype.ext hu⟩
        have h := hcr.le (mem_range_self u)
        rw [connectedComponentIn_eq_image (show z ∈ Subtype.val ⁻¹' S from hz)] at h
        obtain ⟨p, hp, hpe⟩ := h
        rwa [show (⟨c u, hcS u⟩ : (Subtype.val ⁻¹' S : Set _)) = p from Subtype.ext hpe.symm]
      · rintro ⟨p, hp, rfl⟩
        have h : (p : manifoldBoundary 3 M) ∈ connectedComponentIn (Subtype.val ⁻¹' S) z := by
          rw [connectedComponentIn_eq_image (show z ∈ Subtype.val ⁻¹' S from hz)]
          exact ⟨p, hp, rfl⟩
        obtain ⟨u, hu⟩ := hcr.ge h
        exact ⟨u, Subtype.ext (congrArg Subtype.val hu :)⟩
    exact hpre ▸ (hcomp _).1.2
  have hji : Injective j := fun u v h => hc.injective (Subtype.ext (congrArg Subtype.val h :))
  have := hP.isSurface.contractibleSpace_of_nullhomotopic_boundary j hji hjb hjo hjn
  obtain ⟨ψ⟩ := nonempty_homeomorph_closedBall_of_simplyConnected hP.isSurface ⟨_, hjb 1⟩
  -- so the rim is this circle, and it bounds a disc
  have hall : Subtype.val ⁻¹' S = range c := by
    refine Subset.antisymm (fun p hp => ?_) (hcr.le.trans (connectedComponentIn_subset _ _))
    rw [hcr]
    have hone : IsPreconnected (univ : Set (manifoldBoundary 2 S)) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, image_univ, Subtype.range_coe]
      let e : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
      rw [← image_manifoldBoundary (ψ.trans e).symm]
      refine IsPreconnected.image ?_ _ (ψ.trans e).symm.continuous.continuousOn
      rw [← IsInducing.subtypeVal.isPreconnected_image]
      rw [show Subtype.val '' manifoldBoundary 2 (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) =
          sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 from ?_]
      · exact isPreconnected_sphere (Module.lt_rank_of_lt_finrank (by simp)) 0 1
      ext w
      simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right,
        mem_manifoldBoundary_closedBall_iff, mem_sphere_zero_iff_norm]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨mem_closedBall_zero_iff.2 h.le, h⟩⟩
    rw [connectedComponentIn_eq_image (show z ∈ Subtype.val ⁻¹' S from hz)]
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    exact (hone.image φ φ.continuous.continuousOn).subset_connectedComponent
      ⟨φ.symm ⟨z, hz⟩, trivial, φ.apply_symm_apply _⟩
      ⟨φ.symm ⟨p, hp⟩, trivial, φ.apply_symm_apply _⟩
  have hX := DehnLemma.hasPlaneCharts_manifoldBoundary hM
  obtain ⟨D, hD, hDs⟩ := exists_isDiscMap_of_injOn_sphere hX hF fun u hu v hv h => by
    have hu' := hFc ⟨u, hu⟩
    have hv' := hFc ⟨v, hv⟩
    exact congrArg Subtype.val (hc.injective (hu'.symm.trans (h.trans hv')))
  refine hS.not_boundsDiscIn ?_
  let L := Complex.orthonormalBasisOneI.repr
  have hL : ∀ p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, L.symm p ∈ closedBall (0 : ℂ) 1 :=
    fun p => mem_closedBall_zero_iff.2 (by simpa using mem_closedBall_zero_iff.1 p.2)
  let f : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M := fun p => (D (L.symm p) : M)
  have hfc : Continuous f := continuous_subtype_val.comp
    (hD.continuousOn.comp_continuous (L.symm.continuous.comp continuous_subtype_val) hL)
  refine ⟨f, (hfc.isClosedEmbedding fun p q h => Subtype.ext (L.symm.injective
    (hD.injOn (hL p) (hL q) (Subtype.ext h)))).isEmbedding,
    range_subset_iff.2 fun p => (D _).2, ?_⟩
  have hsph : F '' sphere 0 1 = range c := Subset.antisymm
    (image_subset_iff.2 fun u hu => ⟨⟨u, hu⟩, (hFc ⟨u, hu⟩).symm⟩)
    (range_subset_iff.2 fun u => ⟨u, u.2, hFc u⟩)
  rw [hsph, ← hall] at hDs
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨hDs.le (mem_image_of_mem D (by simpa using hp)), (D _).2⟩
  · rintro ⟨hyS, hyb⟩
    obtain ⟨w, hw, he⟩ :=
      hDs.ge (show (⟨y, hyb⟩ : manifoldBoundary 3 M) ∈ Subtype.val ⁻¹' S from hyS)
    exact ⟨⟨L w, by simpa using sphere_subset_closedBall hw⟩, by simpa using hw,
      by simp [f, he]⟩

end NormalSurfaces.Haken.Hierarchy
