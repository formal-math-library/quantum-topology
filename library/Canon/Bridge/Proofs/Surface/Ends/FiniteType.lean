/-
A surface whose loops lie in a compact set is a closed surface less finitely many points.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.Ends.Charts
import Canon.Lemmas.Surface.PuncturedClassification

/-!
# Surfaces whose loops lie in a compact set have finite type

A connected oriented surface without boundary which has a compact set carrying all loops has end
charts (`Canon.exists_isEndCharts_of_killsLoops`).  Beyond a high level of a proper function its
ends are cylinders, so the surface is the interior of a compact bordism and has type `(g, 0, p)`.

## Main results

* `Surface.IsEndCharts.exists_isOfType`: a surface with end charts has finite type;
* `Surface.exists_isOfType_of_killsLoops`: a surface whose loops lie in a compact set, too.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

universe u

namespace Surface

/-- **A surface with end charts has finite type.** -/
theorem IsEndCharts.exists_isOfType {F : Type} [TopologicalSpace F] [T2Space F] [SigmaCompactSpace F]
    [ConnectedSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    [BoundarylessManifold (𝓡∂ 2) F] {ι : Type} [Finite ι]
    {e : ι → OpenPartialHomeomorph ℂ F} (he : IsEndCharts e) (o : Manifold.Orientation (𝓡∂ 2) F) :
    ∃ g p : ℕ, IsOfType F g 0 p := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  obtain ⟨f, hf, hproper, hreg⟩ :=
    Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt (I := 𝓡∂ 2) (F := F)
      fun x => BoundarylessManifold.isInteriorPoint' x
  obtain ⟨c, hmono, hge, hc⟩ := he.exists_strictMono_isEndLevel o hf hproper hreg
  have hlev : ∀ n, IsEndLevel e f (c n) := fun n => (hc n).1
  have D : ∀ n, LevelCollar o f (c n) := fun n => (hc n).2.some
  choose φ hφ using fun (j : ι) (n : ℕ) =>
    BordismB.ClosedOrientedManifold.exists_isParam (D n).L ((hlev n).endComponent (D n) j)
  choose Ψ ε hε hloc hinj hβ himage _ using fun j =>
    exists_endCylinder hmono hge hlev D j (hφ j)
  obtain ⟨L, W, K, hK, hKloc, -, hKr⟩ := (hlev 0).exists_bordism_injective_range_eq_interior (D 0)
    (fun j => hφ j 0) hε hloc hinj hβ himage
  have hemb : IsOpenEmbedding K :=
    .of_continuous_injective_isOpenMap hKloc.contMDiff.continuous hK hKloc.isOpenMap
  let k : F ≃ₜ (𝓡∂ 2).interior W.carrier :=
    hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hKr)
  have := k.surjective.connectedSpace k.continuous
  have := Manifold.connectedSpace_of_connectedSpace_interior (𝓡∂ 2) W.carrier
  obtain ⟨x⟩ : Nonempty W.carrier := inferInstance
  exact ⟨_, _, ((BordismB.isOfType_carrier_of_connectedSpace W (ConnectedComponents.mk x)).interior
    (𝓡∂ 2) (by simp)).of_homeomorph k.symm⟩

/-- End charts are transported by homeomorphisms. -/
theorem IsEndCharts.transHomeomorph {F F' : Type*} [TopologicalSpace F] [TopologicalSpace F']
    {ι : Type*} {e : ι → OpenPartialHomeomorph ℂ F} (he : IsEndCharts e) (h : F ≃ₜ F') :
    IsEndCharts fun j => (e j).transHomeomorph h where
  source_eq j := by simpa using he.source_eq j
  pairwise_disjoint i j hij := by
    simp only [OpenPartialHomeomorph.transHomeomorph_target]
    exact (he.pairwise_disjoint hij).preimage h.symm
  isCompact_compl r hr := by
    convert (he.isCompact_compl r hr).image h.continuous using 1
    rw [image_compl_eq h.bijective, image_iUnion]
    simp [image_image]
  exists_disjoint K hK := by
    obtain ⟨r, hr, hd⟩ := he.exists_disjoint _ (hK.image h.symm.continuous)
    refine ⟨r, hr, fun j => disjoint_left.2 ?_⟩
    rintro x hx ⟨z, hz, rfl⟩
    exact disjoint_left.1 (hd j) ⟨_, hx, rfl⟩ ⟨z, hz, by simp⟩

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M] [SecondCountableTopology M] [ConnectedSpace M]

/-- **A surface whose loops lie in a compact set has finite type.**  A connected oriented surface
without boundary with a compact subset `K`, such that maps constant on `K` take every loop to a
null homotopic one, is a closed orientable surface less finitely many points. -/
theorem exists_isOfType_of_killsLoops (o : Manifold.Orientation I M) {K : Set M} (hK : IsCompact K)
    (hkill : ∀ {Y : Type} [TopologicalSpace Y] (f : C(M, Y)) (y : Y), (∀ x ∈ K, f x = y) →
      ∀ (x : M) (q : Path x x), (q.map f.continuous).Homotopic (Path.refl (f x))) :
    ∃ g p : ℕ, IsOfType M g 0 p := by
  -- a copy charted over the plane on a type of the lowest universe
  let Φ := Manifold.OverVectorSpace.diffeomorph I M ∞
  have : SecondCountableTopology (Manifold.OverVectorSpace I M) :=
    Φ.toHomeomorph.symm.secondCountableTopology
  have : T2Space (Manifold.OverVectorSpace I M) := Φ.toHomeomorph.t2Space
  have : LocallyCompactSpace (Manifold.OverVectorSpace I M) :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) _
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty (Manifold.OverVectorSpace I M)
  let a : range f ≃ₜ Manifold.OverVectorSpace I M := hf.toHomeomorph.symm
  obtain ⟨_, _, oP, -, -, -⟩ :=
    a.exists_orientation_pullback (Manifold.OverVectorSpace.orientation o)
  let h : M ≃ₜ range f := Φ.toHomeomorph.trans a.symm
  have : SecondCountableTopology (range f) := a.secondCountableTopology
  have : ConnectedSpace (range f) := h.surjective.connectedSpace h.continuous
  obtain ⟨ι, _, e, he, -⟩ := Canon.exists_isEndCharts_of_killsLoops oP.toOther
    (hK.image h.continuous) fun {Y} _ g y hg x q => by
      obtain ⟨x, rfl⟩ := h.surjective x
      have hx := hkill (g.comp h) y (fun z hz => hg _ ⟨z, hz, rfl⟩) x
        ((q.map h.symm.continuous).cast (h.symm_apply_apply x).symm (h.symm_apply_apply x).symm)
      convert hx using 1
      all_goals first | rfl | (ext t; simp)
  -- a copy charted over the half-plane
  obtain ⟨P, _, _, _, o', Ψ, -⟩ :=
    Manifold.exists_overHalfSpace (m := 2) finrank_euclideanSpace_fin oP
  have : T2Space P := Ψ.toHomeomorph.t2Space
  have : ConnectedSpace P := Ψ.toHomeomorph.surjective.connectedSpace Ψ.continuous
  have : SecondCountableTopology P := Ψ.toHomeomorph.symm.secondCountableTopology
  have : LocallyCompactSpace P := Manifold.locallyCompact_of_finiteDimensional (𝓡∂ 2)
  have : BoundarylessManifold (𝓡∂ 2) P := ⟨fun y =>
    ((Ψ.symm.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).2
      BoundarylessManifold.isInteriorPoint⟩
  obtain ⟨g, p, hgp⟩ := (he.transHomeomorph Ψ.toHomeomorph).exists_isOfType o'
  exact ⟨g, p, hgp.of_homeomorph (h.trans Ψ.toHomeomorph).symm⟩

end Surface

end
