/-
Filling a tube of the three-sphere along its longitude gives a closed oriented manifold.
-/
import Canon.Bridge.Proofs.Knot.HalvedTube
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.Manifold.DehnFilling
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Knot.GordonLuecke.Surgery.Proofs
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Pair.SmoothTube
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.GeneralPosition.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceHomology.ZeroSurgeryClosed

/-!
# Filling a tube along its longitude

An embedded solid torus of the three-sphere with open interior, halved in thickness, is carried by
a motion to a smooth oriented tube, keeping the longitude, and surgery there is a smooth closed
oriented manifold.

## Main results

* `Export.exists_homeomorph_closedOrientedManifold_of_longitudeSurgery`
* `Export.closedOrientable_of_longitudeSurgery`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace Export

open Canon SolidTorus

/-- Surgery along the longitude of a tube of the three-sphere is homeomorphic to a smooth closed
oriented manifold. -/
theorem exists_homeomorph_closedOrientedManifold_of_longitudeSurgery
    {τ : Canon.SolidTorus → SphereThree} (hτ : Canon.IsTube τ) {W : Type} [TopologicalSpace W]
    (hW : Canon.IsDehnSurgery τ (Slope.ofCoprime 0 1 isCoprime_one_right) W) :
    ∃ M : Canon.ClosedOrientedManifold 3, Nonempty (W ≃ₜ M.carrier) := by
  obtain ⟨L, g, hg, hgo, hgl, hgL, -, e, he⟩ := hτ.exists_knot_openTube
  have hWg : Canon.IsDehnSurgery (closedUnitTube g)
      (Slope.ofCoprime 0 1 isCoprime_one_right) W := by
    obtain ⟨_, hN⟩ := hW
    exact ⟨hg.isTubeFamily, hN.transfer e (fun _ => .refl _) (fun _ t => he t)
      fun _ C hC => by rwa [show (⇑(Homeomorph.refl Torus)) = id from rfl, image_id]⟩
  obtain ⟨T, hTo, hWT⟩ : ∃ T : Circle × ℂ → SphereThree,
      IsOrientedTube (ManifoldOrientation.sphere 3) L.1.sphereImage T ∧
      Canon.IsDehnSurgery (closedUnitTube T) (Slope.ofCoprime 0 1 isCoprime_one_right) W := by
    rcases isOrientedTube_or_discConj (o := ManifoldOrientation.sphere 3) hgo hgl hgL with h | h
    · exact ⟨g, h, hWg⟩
    refine ⟨g ∘ discConj, h, ?_⟩
    have hT : Canon.IsTube (closedUnitTube (g ∘ discConj)) :=
      ⟨g ∘ discConj, h.isOpenEmbedding, fun _ => rfl⟩
    have hext : knotExterior (closedUnitTube g) =
        knotExterior (closedUnitTube (g ∘ discConj)) := by
      simp only [tubeExterior, iUnion_const]
      refine congrArg compl (Set.ext fun x => ⟨?_, ?_⟩) <;> rintro ⟨p, hp, rfl⟩ <;>
        refine ⟨(p.1, ⟨(starRingEnd ℂ) p.2, mem_closedBall_zero_iff.2
          ((Complex.norm_conj _).trans_le (mem_closedBall_zero_iff.1 p.2.2))⟩),
          (Complex.norm_conj _).trans_lt hp, ?_⟩
      · exact congrArg g (Prod.ext rfl (Complex.conj_conj _))
      · rfl
    obtain ⟨_, hN⟩ := hWg
    refine ⟨hT.isTubeFamily, hN.transfer (Homeomorph.setCongr hext)
      (fun _ => (Homeomorph.refl Circle).prodCongr (Homeomorph.inv Circle))
      (fun _ t => Subtype.ext ?_) fun _ D hD =>
        Slope.IsRepresentedBy.map_ofCoprime (h := isCoprime_one_right) _ ?_ hD⟩
    · exact congrArg g (Prod.ext rfl (((congrArg (starRingEnd ℂ)
        (Circle.coe_inv_eq_conj t.2)).trans (Complex.conj_conj _)).symm))
    · rw [← range_comp]
      exact congrArg range (funext fun z => by simp [torusCurve])
  have htubes : IsFramedLinkTubes (ManifoldOrientation.sphere 3) fun _ : Unit => T :=
    ⟨fun _ => (show coreCircle T = L.1.sphereImage from hTo.range_core).symm ▸ hTo,
      Subsingleton.pairwise, inferInstance⟩
  have : CompactSpace SphereThree :=
    isCompact_iff_compactSpace.1 (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)
  obtain ⟨N₀, σ, ψ, G⟩ := htubes.exists_isFramedSurgery
  exact ⟨N₀, Canon.IsDehnFilling.nonempty_homeomorph hWT.choose_spec G.isLinkSurgery.choose_spec⟩

/-- Surgery along the longitude of a tube of the three-sphere is a closed connected orientable
manifold. -/
theorem closedOrientable_of_longitudeSurgery
    {τ : Canon.SolidTorus → SphereThree} (hτ : Canon.IsTube τ) {W : Type} [TopologicalSpace W]
    (hW : Canon.IsDehnSurgery τ (Slope.ofCoprime 0 1 isCoprime_one_right) W) :
    TopManifold.IsClosedManifold 3 W ∧ ConnectedSpace W ∧
      Nonempty (TopManifold.Orientation 3 W) := by
  obtain ⟨M, ⟨φ⟩⟩ := exists_homeomorph_closedOrientedManifold_of_longitudeSurgery hτ hW
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have : IsManifold (𝓡 3) 1 M.carrier := IsManifold.of_le (n := ∞) (by simp)
  have ho : Canon.IsOrientableManifold 3 W :=
    (isOrientableManifold_of_manifoldOrientation M.orientation).of_homeomorph φ.symm
  have hW' : TopManifold.IsClosedManifold 3 W := TopManifold.IsClosedManifold.ofOther
    ⟨φ.symm.compactSpace, ho.1.t2Space, ho.1.secondCountable, by
      rw [← image_manifoldInterior φ.symm, manifoldInterior_eq_univ_of_chartedSpace, image_univ,
        φ.symm.surjective.range_eq]⟩
  have := hW'.t2Space
  have hint : TopManifold.manifoldInterior 3 W = univ := eq_univ_of_forall fun x => fun {_} => by
    rw [hW'.boundary_eq_empty]
    exact Set.notMem_empty x
  have hρ : Nonempty (TopManifold.ROrientation ℤ 3 M.carrier) := by
    simpa using (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 3)).1
      ⟨Manifold.Orientation.ofOther M.orientation⟩
  let ψ : ↥(TopManifold.manifoldInterior 3 W) ≃ₜ M.carrier :=
    ((Homeomorph.setCongr hint).trans (Homeomorph.Set.univ W)).trans φ
  obtain ⟨ρ⟩ := hρ
  obtain ⟨ρ'⟩ := TopManifold.ROrientation.nonempty_of_homeomorph ψ.symm ρ
  refine ⟨hW', ?_, BorderedFloer.SolidTorus.nonempty_orientation_of_rOrientation
    (fun x => ⟨ψ.toOpenPartialHomeomorph.trans (chartAt (EuclideanSpace ℝ (Fin 3)) (ψ x)),
      mem_univ _, mem_chart_source _ _⟩) ρ'⟩
  obtain ⟨_, j, h, hf⟩ := hW
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := hτ.pathConnectedSpace_knotExterior
  have : ConnectedSpace Circle := isConnected_iff_connectedSpace.1
    (isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ) zero_le_one).isConnected
  have : ConnectedSpace ClosedDisc := isConnected_iff_connectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  have hmeet : (range j ∩ range (h ())).Nonempty := by
    rw [hf.inter_eq (), ← hf.image_torus ()]
    exact (range_nonempty _).image j
  refine connectedSpace_iff_univ.2 ?_
  rw [← hf.union_eq_univ, show (⋃ i, range (h i)) = range (h ()) from ciSup_unique]
  exact (isConnected_range hf.isClosedEmbedding.continuous).union hmeet
    (isConnected_range (hf.isClosedEmbedding_solidTorus ()).continuous)

end Export
