/-
Closed non-orientable surfaces less finitely many points are built from disks.
-/
import Canon.HomologyTheories.Proofs.Surface.BandPunctures
import Canon.HomologyTheories.Proofs.Surface.GoodCover
import Canon.HomologyTheories.Proofs.Surface.Puncture
import Canon.HomologyTheories.Proofs.Surface.CrosscapBands

/-!
# Surfaces with crosscaps

Without its vertex the polygon model of a closed non-orientable surface has bands, one along
each letter.  So the surface less any non-empty finite set has bands, hence a collar-gluing from
disks, and the surface itself is glued from a disc and a surface with one puncture.

## Main results

* `HomologyTheories.IsBuiltFromDisks.of_isNonorientableOfGenus`
-/

universe u v

open Set Topology FactorizationHomology

noncomputable section

namespace HomologyTheories

variable {X : Type v} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]

/-- A compact Hausdorff space charted over the plane is a topological `2`-manifold. -/
theorem isManifold_two_of_chartedSpace : IsCollarGluing.IsManifold 2 X := by
  let h : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ℂ :=
    h.toOpenPartialHomeomorph.singletonChartedSpace rfl
  exact ⟨inferInstance, ChartedSpace.secondCountable_of_sigmaCompact ℂ X,
    ⟨ChartedSpace.comp (EuclideanSpace ℝ (Fin 2)) ℂ X⟩⟩

omit [T2Space X] [CompactSpace X] in
/-- Every point is the image of the origin under an open embedding of the plane. -/
theorem exists_isOpenEmbedding_complex (x : X) :
    ∃ φ : ℂ → X, IsOpenEmbedding φ ∧ φ 0 = x := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 e.open_target (e x) (e.map_source hx)
  let b := OpenPartialHomeomorph.univBall (e x) r
  have hb : ∀ z, z ∈ b.source := fun z => by simp [b]
  refine ⟨b.trans e.symm, (b.trans e.symm).isOpenEmbedding (eq_univ_of_forall fun z => ⟨hb z,
    hball (OpenPartialHomeomorph.univBall_target (e x) hr ▸ b.map_source (hb z))⟩), ?_⟩
  simp [b, e.left_inv hx]

namespace IsBuiltFromDisks

/-- A closed non-orientable surface less finitely many points is built from disks. -/
theorem of_isNonorientableOfGenus {g : ℕ} (hX : Surface.IsNonorientableOfGenus X g) {P : Set X}
    (hP : P.Finite) : IsBuiltFromDisks.{u} ↥Pᶜ := by
  obtain ⟨v, k, β, hβ, hd, hc, hm⟩ := exists_bands_compl_vertex hX
  obtain ⟨-, f, hf, -⟩ := hX
  have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
  have : PreconnectedSpace X := hf.surjective.denseRange.preconnectedSpace hf.continuous
  have hman : IsCollarGluing.IsManifold 2 X := isManifold_two_of_chartedSpace
  have hglue : ∀ {Q : Set X}, Q.Finite → Q.Nonempty → HasDiskGluing ↥Qᶜ := fun hQ hne =>
    (hasBands_compl_finite β hβ hd hc hm hQ hne).hasDiskGluing
      (hman.of_isOpen hQ.isClosed.isOpen_compl)
  rcases P.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨φ, hφ, -⟩ := exists_isOpenEmbedding_complex v
    have h := hglue (finite_singleton (φ 0)) (singleton_nonempty _)
    exact (of_puncture hman hφ h.isFinitaryManifold (of_hasDiskGluing h)).congr
      ((Homeomorph.Set.univ X).symm.trans (Homeomorph.setCongr compl_empty.symm))
  · exact of_hasDiskGluing (hglue hP hne)

end IsBuiltFromDisks

end HomologyTheories

end
