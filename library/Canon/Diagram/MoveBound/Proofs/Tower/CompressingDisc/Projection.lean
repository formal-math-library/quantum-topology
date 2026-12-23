/-
The disc below an odd pattern of a double cover that is apart from its translate.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.CoveredDisc
import Canon.Diagram.MoveBound.Proofs.Tower.CompressingDisc.Sheets
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.OfVector
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.NormalDisc

/-!
# The projection of a disc pattern

The surface of a connected acyclic reduced pattern that is odd for a root cocycle is a spanning
disc.  When it is apart from its translate by the exchange of the sheets of a double cover, the
covering map embeds it, and the image is a normal spanning disc with coordinates at most twice
the weight of the pattern.

## Main results

* `LowDimensionalTopology.Tower.isSpanningDisc_discSpace`: the disc of a pattern.
* `LowDimensionalTopology.Tower.exists_projected_disc`: its image below.
-/

open Set Function Topology Metric
open Canon Canon.TetraComplex Canon.TetraComplex.Pattern SmithConjecture.Engine

noncomputable section

namespace LowDimensionalTopology.Tower

variable {M : Type*} [TopologicalSpace M] {T : Canon.Triangulation M}
  {P : T.tetraComplex.Pattern}

/-- **The surface of an odd disc pattern is a spanning disc.** -/
theorem isSpanningDisc_discSpace (hM : IsTopologicalManifoldWithBoundary 3 M) [CompactSpace M]
    (hK : T.tetraComplex.IsPseudoManifold) (hR : P.IsReduced) (ha : P.IsAcyclic)
    (hc : P.IsConnected) {θ : (Fin T.numVertices → ℝ) → ℂ}
    {w : Fin T.numVertices → Fin T.numVertices → ZMod 2}
    (hθ : ContinuousOn θ (plBoundary 3 T.geometricComplex.space))
    (h0 : ∀ x ∈ plBoundary 3 T.geometricComplex.space, θ x ≠ 0) (hw : T.IsRootCocycle θ w)
    (hodd : (P.countOn (T.tetraComplex.capEdges w) : ZMod 2) = 1) :
    IsSpanningDisc (T.spaceHomeo '' (Subtype.val ⁻¹' P.discSpace)) := by
  classical
  have hX := T.isPLManifoldSet_geometricComplex hM
  have : T2Space M := hM.t2Space
  obtain ⟨e, he⟩ := (Canon.Triangulation.isDisc_disc hK hR ha hc
    (Canon.Triangulation.exists_boundary_incidence_of_odd hodd)).exists_homeomorph_closedDisc
      hR.isEmbedded_disc_place
  let x : ClosedDisc → T.geometricComplex.space := fun u =>
    ⟨(e u).1, Canon.Triangulation.discSpace_subset_space hR (e u).2⟩
  have hxe : IsClosedEmbedding fun u => T.spaceHomeo (x u) :=
    (T.spaceHomeo.continuous.comp ((continuous_subtype_val.comp e.continuous).subtype_mk
      _)).isClosedEmbedding fun u u' h => e.injective (Subtype.ext
        (congrArg (fun q : T.geometricComplex.space => q.1) (T.spaceHomeo.injective h)))
  set D := T.spaceHomeo '' (Subtype.val ⁻¹' P.discSpace) with hDdef
  have hran : range (fun u => T.spaceHomeo (x u)) = D := by
    ext q
    exact ⟨fun ⟨u, hu⟩ => ⟨x u, (e u).2, hu⟩, fun ⟨y, hy, hq⟩ => ⟨e.symm ⟨y, hy⟩, by
      simp only [x, e.apply_symm_apply]; exact hq⟩⟩
  let φ : ClosedDisc ≃ₜ D := hxe.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hran)
  have hsurf : IsTopologicalManifoldWithBoundary 2 D :=
    isTopologicalManifoldWithBoundary_closedDisc.of_homeomorph φ
  have hbi : IsLocallyBicollared D :=
    (Canon.Triangulation.isLocallyBicollared_discSpace hX hR).image T.spaceHomeo.isOpenEmbedding
  have hcirc : ∀ u, T.spaceHomeo (x u) ∈ manifoldBoundary 3 M ↔ ‖(u : ℂ)‖ = 1 := fun u => by
    show (φ u : M) ∈ _ ↔ _
    rw [hbi.mem_manifoldBoundary_iff hsurf, ← mem_manifoldBoundary_closedDisc_iff]
    exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff φ.toOpenPartialHomeomorph
      (mem_univ u)).symm
  let u₀ : Circle → ClosedDisc := fun z => ⟨z, by simp [Circle.norm_coe]⟩
  have hu₀ : Continuous u₀ := continuous_subtype_val.subtype_mk _
  let c : C(Circle, manifoldBoundary 3 M) :=
    ⟨fun z => ⟨T.spaceHomeo (x (u₀ z)), (hcirc _).2 (Circle.norm_coe z)⟩,
      (hxe.continuous.comp hu₀).subtype_mk _⟩
  have hci : Injective c := fun z z' h => Subtype.ext
    (congrArg (fun u : ClosedDisc => (u : ℂ)) (hxe.injective (congrArg Subtype.val h)))
  refine ⟨⟨hM, inferInstance⟩, ⟨hran ▸ hxe.isClosed_range, hsurf,
    hbi.image_manifoldBoundary_eq hsurf, hbi⟩, ⟨φ.symm⟩, c,
    (c.continuous.isClosedEmbedding hci).isEmbedding, ?_, fun hn => ?_⟩
  · ext q
    refine ⟨fun ⟨z, hz⟩ => hz ▸ hran.subset (mem_range_self _), fun hq => ?_⟩
    obtain ⟨u, hu⟩ := hran.symm.subset hq
    exact ⟨⟨u, mem_sphere_zero_iff_norm.2 ((hcirc u).1 (Set.mem_of_eq_of_mem hu q.2))⟩,
      Subtype.ext hu⟩
  -- a null rim would carry a root
  have hbd : ∀ q : manifoldBoundary 3 M,
      (T.spaceHomeo.symm q.1).1 ∈ plBoundary 3 T.geometricComplex.space := fun q => by
    rw [T.mem_plBoundary_iff hM, Homeomorph.apply_symm_apply]
    exact q.2
  let θ' : C(manifoldBoundary 3 M, {v : ℂ // v ≠ 0}) :=
    ⟨fun q => ⟨θ (T.spaceHomeo.symm q.1).1, h0 _ (hbd q)⟩, (hθ.comp_continuous
      (continuous_subtype_val.comp (T.spaceHomeo.symm.continuous.comp continuous_subtype_val))
      hbd).subtype_mk _⟩
  obtain ⟨r, hrc, hr⟩ := exists_sq_root_of_nullhomotopic (hn.comp_right θ')
  let ι : Circle → Fin T.numVertices → ℝ := fun z => (e (u₀ z)).1
  have hι : IsEmbedding ι := (Continuous.isClosedEmbedding
    (continuous_subtype_val.comp (e.continuous.comp hu₀)) fun z z' h =>
      Subtype.ext (congrArg (fun u : ClosedDisc => (u : ℂ))
        (e.injective (Subtype.ext h)))).isEmbedding
  have hroot : ContinuousOn (extend ι r 0) (range ι) := by
    rw [← image_univ, hι.isInducing.continuousOn_image_iff, extend_comp hι.injective]
    exact hrc.continuousOn
  have hpos : ∀ y ∈ P.pts, place y ∈ closedSimplex y.1 := fun y hy =>
    Canon.Triangulation.mem_closedSimplex_iff_isWeight.2 (isWeight_place (P.card_fst hy))
  refine absurd (hw.countOn_capEdges_eq_zero_of_root
    (fun F hF y hy => h0 y (Canon.Triangulation.closedSimplex_subset_plBoundary hX hF hy)) hK hpos
    hroot ?_ fun F y hF hi => ?_) (by rw [hodd]; decide)
  · rintro _ ⟨z, rfl⟩
    rw [hι.injective.extend_apply, hr]
    show θ (T.spaceHomeo.symm (T.spaceHomeo (x (u₀ z)))).1 = θ (ι z)
    rw [Homeomorph.symm_apply_apply]
  · refine ⟨segment ℝ (place y) (place (P.partner F y)), (convex_segment _ _).isPreconnected,
      subset_inter ((Canon.Triangulation.convex_closedSimplex F).segment_subset
        (closedSimplex_mono hi.2.2 (hpos y hi.2.1))
        (closedSimplex_mono hi.partner.2.2 (hpos _ hi.partner.2.1))) fun q hq => ?_,
      left_mem_segment ℝ _ _, right_mem_segment ℝ _ _⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := he.symm.subset
      (mem_iUnion₂_of_mem (hR.mem_boundary_disc.2 ⟨F, y, hi, hF, rfl⟩)
        (show q ∈ convexHull ℝ (place '' ((({y, P.partner F y} : Finset _)) : Set _)) by
          rwa [Finset.coe_pair, image_pair, convexHull_pair]))
    exact ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩

/-- A coordinate of a reduced pattern is at most its weight. -/
theorem coord_le_weight (hR : P.IsReduced) (τ : T.NormalDiscType) :
    Canon.Triangulation.onDiscTypes P.coord τ ≤ P.weight := by
  classical
  have hsub : τ.part ⊆ τ.tetrahedron := τ.2.2.1
  have h4 : τ.tetrahedron.card = 4 := T.tetraComplex.card_of_mem _ τ.2.1
  have hle : τ.part.card = 1 ∨ τ.part.card = 2 := τ.2.2.2.imp id And.left
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (show 0 < τ.part.card by omega)
  obtain ⟨j, hj⟩ : ∃ j, j ∈ τ.tetrahedron \ τ.part := Finset.card_pos.1 (by
    rw [Finset.card_sdiff_of_subset hsub]
    omega)
  obtain ⟨hjs, hjp⟩ := Finset.mem_sdiff.1 hj
  have hij : i ≠ j := fun e => hjp (e ▸ hi)
  have hes : ({i, j} : Finset _) ⊆ τ.tetrahedron := by
    simp [Finset.insert_subset_iff, hsub hi, hjs]
  have h1 : (τ.part ∩ {i, j}).card = 1 := Finset.card_eq_one.2 ⟨i, by
    ext k
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hk, e⟩ => e.resolve_right fun e => hjp (e ▸ hk),
      fun e => ⟨e ▸ hi, Or.inl e⟩⟩⟩
  calc Canon.Triangulation.onDiscTypes P.coord τ ≤ crossing P.coord τ.tetrahedron {i, j} :=
        Finset.single_le_sum (f := fun U => P.coord τ.tetrahedron U) (fun _ _ => Nat.zero_le _)
          (Finset.mem_filter.2 ⟨τ.part_mem_discParts, h1⟩)
    _ = P.count {i, j} := (hR.count_eq_crossing τ.2.1 hes (Finset.card_pair hij)).symm
    _ ≤ P.weight := Finset.card_filter_le _ _

/-- A point of a triangulated space read in the surface of a pattern lies in a tetrahedron. -/
theorem exists_mem_closedSimplex (hR : P.IsReduced) {x : Fin T.numVertices → ℝ}
    (hx : x ∈ P.discSpace) : ∃ s ∈ T.tetraComplex.tets, x ∈ closedSimplex s := by
  rw [Pattern.discSpace_eq] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨s, hs, C, hC, hx⟩ := hx
  exact ⟨s, hs, Canon.Triangulation.mem_closedSimplex_iff_isWeight.2
    (hR.isWeight_of_mem_curveDisc hs hC hx)⟩

/-- **The projected disc.**  An odd reduced disc pattern of a double cover that is apart from its
translate has an image that is a normal spanning disc, with coordinates at most twice its
weight. -/
theorem exists_projected_disc {M' : Type*} [TopologicalSpace M'] {T' : Canon.Triangulation M'}
    {σ : Equiv.Perm (Fin T'.numVertices)} {b : Fin T'.numVertices → Fin T.numVertices}
    {sheet : Fin T'.numVertices → ZMod 2} {κ : Fin T.numVertices → Fin T.numVertices → ZMod 2}
    (h : IsSheeted T'.tetraComplex T.tetraComplex σ b sheet κ) {p : M' → M}
    (hp : IsCoveringMap p)
    (hval : ∀ y, (T.spaceHomeo.symm (p y)).1 = sheetSum b (T'.spaceHomeo.symm y).1)
    (hM : IsTopologicalManifoldWithBoundary 3 M) [CompactSpace M]
    (hM' : IsTopologicalManifoldWithBoundary 3 M') [CompactSpace M']
    (hK : T'.tetraComplex.IsPseudoManifold) {Q : T'.tetraComplex.Pattern} (hR : Q.IsReduced)
    (ha : Q.IsAcyclic) (hc : Q.IsConnected) {θ : (Fin T'.numVertices → ℝ) → ℂ}
    {w : Fin T'.numVertices → Fin T'.numVertices → ZMod 2}
    (hθ : ContinuousOn θ (plBoundary 3 T'.geometricComplex.space))
    (h0 : ∀ x ∈ plBoundary 3 T'.geometricComplex.space, θ x ≠ 0) (hw : T'.IsRootCocycle θ w)
    (hodd : (Q.countOn (T'.tetraComplex.capEdges w) : ZMod 2) = 1)
    (hdisj : Disjoint (permCoord σ '' Q.discSpace) Q.discSpace) :
    ∃ (D : Set M) (v : T.NormalDiscType → ℕ), IsSpanningDisc D ∧
      T.IsNormalSurfaceWithCoordinates D v ∧ (∀ τ, v τ ≤ 2 * Q.weight) ∧
      ∀ q ∈ D, ∃ x ∈ Q.discSpace, sheetSum b x = (T.spaceHomeo.symm q).1 := by
  classical
  have hmem : ∀ y ∈ T'.spaceHomeo '' (Subtype.val ⁻¹' Q.discSpace),
      (T'.spaceHomeo.symm y).1 ∈ Q.discSpace := by
    rintro _ ⟨z, hz, rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  have hinj : InjOn (sheetSum b) Q.discSpace := fun x hx x' hx' e => by
    obtain ⟨s, hs, hxs⟩ := exists_mem_closedSimplex hR hx
    obtain ⟨s', hs', hxs'⟩ := exists_mem_closedSimplex hR hx'
    rcases h.eq_or_eq_permCoord hs hxs hs' hxs' e with e' | e'
    · exact e'.symm
    · exact absurd hx' fun hx' =>
        Set.disjoint_left.1 hdisj (mem_image_of_mem _ hx) (e' ▸ hx')
  have hpinj : InjOn p (T'.spaceHomeo '' (Subtype.val ⁻¹' Q.discSpace)) :=
    fun y hy y' hy' e => T'.spaceHomeo.symm.injective (Subtype.ext
      (hinj (hmem y hy) (hmem y' hy') (by rw [← hval, ← hval, e])))
  have hD := isSpanningDisc_image hp hM
    (isSpanningDisc_discSpace hM' hK hR ha hc hθ h0 hw hodd) hpinj
  obtain ⟨v, hv, hdiscs⟩ := exists_discs_sheetSum h (N := Q.weight)
    (v := Canon.Triangulation.onDiscTypes Q.coord) (fun τ => coord_le_weight hR τ)
    (fun x hx => exists_mem_closedSimplex hR hx) hinj fun s hs =>
      Canon.Triangulation.exists_discs_discSpace hR (fun _ _ _ _ => rfl) hs
  refine ⟨_, v, hD, ⟨⟨hM, hD.2.1⟩, fun t ht => ?_⟩, hv, ?_⟩
  · have e : Subtype.val '' (T.homeo ⁻¹' (p '' (T'.spaceHomeo '' (Subtype.val ⁻¹' Q.discSpace)))) =
        sheetSum b '' Q.discSpace := by
      ext z
      constructor
      · rintro ⟨q, ⟨y, hy, hyq⟩, rfl⟩
        refine ⟨_, hmem y hy, (hval y).symm.trans ?_⟩
        rw [hyq]
        exact congrArg Subtype.val (T.homeo.symm_apply_apply q)
      · rintro ⟨x, hx, rfl⟩
        let y := T'.spaceHomeo ⟨x, Canon.Triangulation.discSpace_subset_space hR hx⟩
        refine ⟨T.homeo.symm (p y), ⟨y, mem_image_of_mem _ hx, (T.homeo.apply_symm_apply _).symm⟩,
          (show (T.homeo.symm (p y)).1 = (T.spaceHomeo.symm (p y)).1 from rfl).trans ?_⟩
        rw [hval, Homeomorph.symm_apply_apply]
    rw [e]
    exact hdiscs t ht
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, hmem y hy, (hval y).symm⟩

end LowDimensionalTopology.Tower
