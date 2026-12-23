/-
The closed pieces of a geometric decomposition of a compact manifold in space.
-/
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.TorusTheorem.ToralPiece
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.BandCollapse
import Canon.Lemmas.LowDimensionalTopology.Tower.Polyhedron
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Hyperbolic
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction
import Canon.Manifold3.GeometricDecomposition.Proofs.Uniqueness
import Canon.Manifold3.Models.SeifertSolidTorus
import Canon.Manifold3.TorusDecomposition.Proofs.BoundaryInjective
import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Topology.ThreeManifold.Moise.Proofs.Boundary.Smoothing

/-!
# Closed geometric pieces in space

A geometric family of tori speaks of the open components of its complement.  In space every torus
separates, so the closure of such a component is homeomorphic to a piece of the cut space of a
band family: it is a compact connected irreducible manifold with tori as boundary, Seifert fibred
or hyperbolic of finite volume.

Route: the finite volume is derived from atoroidality of the piece, so the family carries no
hypothesis on volumes.

## Main results

* `LowDimensionalTopology.Tower.piece_closure_component`: the closure of a component is a piece.
* `LowDimensionalTopology.Tower.geometric_closure_component`: it is geometric.
* `LowDimensionalTopology.Tower.discsRetreat_closure_component`: it is injective on fundamental groups.
* `LowDimensionalTopology.Tower.hasDepthLE_closure_component`: its depth is at most that of the manifold.
* `LowDimensionalTopology.Tower.closedPiece_of_isGeometricFamily`: both, for a polyhedron.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricFamily)
open NormalSurfaces (TorusFamily.isConnected TorusFamily.isCompact)

variable {M : Set (EuclideanSpace ℝ (Fin 3))}

/-- The boundary of a closed manifold in space is its frontier. -/
theorem mem_boundary_iff_mem_frontier (hc : IsClosed M) (hman : IsTopologicalManifold 3 M)
    (x : M) : x ∈ boundary 3 M ↔ x.1 ∈ frontier M := by
  rw [hman.boundary_eq_other,
    ← Canon.image_manifoldBoundary_eq_frontier (n := 3) finrank_euclideanSpace_fin hc]
  exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy⟩

/-- A closed manifold in space is orientable. -/
theorem isOrientableManifold_of_isClosed (hc : IsClosed M) (hman : IsTopologicalManifold 3 M) :
    Canon.IsOrientableManifold 3 M := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨hman.toOther, ∅, fun x => (hM.false x).elim, by simp⟩
  let U : Set M := Subtype.val ⁻¹' interior M
  have hU : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hint : Canon.manifoldInterior 3 M ⊆ U := fun x hx => by
    by_contra hxU
    exact hman.boundary_eq_other.le
      ((mem_boundary_iff_mem_frontier hc hman x).2 ⟨subset_closure x.2, hxU⟩) hx
  rcases isEmpty_or_nonempty U with hU' | hU'
  · exact ⟨hman.toOther, ∅, fun x hx => (hU'.false ⟨x, hint hx⟩).elim, by simp⟩
  have he : IsOpenEmbedding fun u : U => (u.1 : EuclideanSpace ℝ (Fin 3)) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    rw [show range (fun u : U => (u.1 : EuclideanSpace ℝ (Fin 3))) = interior M from
      Subset.antisymm (range_subset_iff.2 fun u => u.2)
        fun x hx => ⟨⟨⟨x, interior_subset hx⟩, hx⟩, rfl⟩]
    exact isOpen_interior
  exact Canon.isOrientableManifold_of_partialHomeomorph hman.toOther
    (Canon.isOrientableManifold_of_isOpenEmbedding (IsOpenEmbedding.id))
    ((he.toOpenPartialHomeomorph _).lift_openEmbedding hU.isOpenEmbedding_subtypeVal)
    fun x hx => ⟨⟨x, hint hx⟩, mem_univ _, rfl⟩

/-- A map which is an open embedding into the part of a closed manifold off its boundary is one
into space. -/
theorem isOpenEmbedding_val_comp (hc : IsClosed M) (hman : IsTopologicalManifold 3 M) {X : Type*}
    [TopologicalSpace X] {f : X → M} (hf : IsOpenEmbedding f)
    (hint : Disjoint (range f) (boundary 3 M)) :
    IsOpenEmbedding fun x => (f x : EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨IsEmbedding.subtypeVal.comp hf.isEmbedding, ?_⟩
  obtain ⟨O, hO, hOf⟩ := isOpen_induced_iff.1 hf.isOpen_range
  convert hO.inter isOpen_interior (s := O) (t := interior M) using 1
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨hOf.symm.subset (mem_range_self x), by_contra fun h => ?_⟩
    exact disjoint_left.1 hint (mem_range_self x)
      ((mem_boundary_iff_mem_frontier hc hman _).2 ⟨subset_closure (f x).2, h⟩)
  · rintro ⟨hz, hzi⟩
    obtain ⟨x, hx⟩ := hOf.subset (show (⟨z, interior_subset hzi⟩ : M) ∈ Subtype.val ⁻¹' O from hz)
    exact ⟨x, congrArg Subtype.val hx⟩

/-- The closure in space of a subset of a closed set. -/
theorem closure_val_image (hc : IsClosed M) (A : Set M) :
    closure (Subtype.val '' A) = Subtype.val '' closure A :=
  hc.isClosedEmbedding_subtypeVal.closure_image_eq A

/-- A geometrically atoroidal manifold with non-empty boundary of tori is Seifert fibred or
hyperbolic of finite volume: the torus theorem and hyperbolisation, or a solid torus. -/
theorem seifert_or_finiteVolume_of_tori {K : Type} [TopologicalSpace K] [CompactSpace K]
    [ConnectedSpace K] (hor : Canon.IsOrientableManifold 3 K) (hirr : Canon.IsIrreducible K)
    (hbd : ∀ z ∈ Canon.manifoldBoundary 3 K,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 K) z ≃ₜ Circle × Circle))
    (hne : (Canon.manifoldBoundary 3 K).Nonempty)
    (hg : NormalSurfaces.TorusUniqueness.IsGeomAtoroidal K) :
    Nonempty (Manifold3.SeifertFibration K) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(boundary 3 K)ᶜ, H.volume < ⊤ := by
  have hKt := IsTopologicalManifold.ofOther hor.1
  have : T2Space K := hKt.t2Space
  have : SecondCountableTopology K := hKt.secondCountableTopology
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hKt
  let := cs
  have : IsManifold (𝓡∂ 3) 1 K := IsManifold.of_le (n := ∞) (by simp)
  rcases NormalSurfaces.TorusUniqueness.isPi1Injective_manifoldBoundary_or_solidTorus hirr hbd with
    hinj | ⟨⟨e⟩⟩
  · exact Manifold3.seifert_or_finiteVolume_of_isGeomAtoroidal
      ⟨inferInstance, inferInstance, hor, hirr, hne, hbd, hinj⟩ hg
  · exact .inl ⟨Manifold3.nonempty_seifertFibration_solidTorus.some.map
      ((Homeomorph.prodComm _ _).trans e.symm)⟩

section Band

variable [ChartedSpace (EuclideanHalfSpace 3) M] {𝒰 : Set (Set M)} (hfin : 𝒰.Finite)
  (hd : 𝒰.PairwiseDisjoint id) (hinc : ∀ T ∈ 𝒰, Manifold3.IsIncompressibleTorus (𝓡∂ 3) T)
  {c : ↥(⋃₀ 𝒰) × ℝ → M} (hce : IsOpenEmbedding c) (h0 : ∀ u, c (u, 0) = u)
  (hint : range c ⊆ (𝓡∂ 3).interior M)

include hfin hd hinc hce h0 hint in
/-- **Tori separate in space.**  So the closure of a component of the complement of smooth tori is
homeomorphic to a piece of the cut space. -/
theorem exists_homeomorph_piece (hc : IsCompact M) {x : M} (hx : x ∉ ⋃₀ 𝒰) :
    ∃ y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ, ∃ e : ↥(closure (connectedComponentIn (⋃₀ 𝒰)ᶜ x)) ≃ₜ
        ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y),
      (⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y), M)).Homotopic
        ⟨fun z => (e.symm z : M), continuous_subtype_val.comp e.symm.continuous⟩ := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have hman : IsTopologicalManifold 3 M := IsTopologicalManifold.of_chartedSpace
  have hdis : Disjoint (range c) (boundary 3 M) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
    exact disjoint_compl_right.mono_left hint
  refine exists_homeomorph_closure_component
    (hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)) hce h0
    (fun y _ u hup hlow => ?_) hx
  obtain ⟨u, T, hT, huT⟩ := u
  have : ConnectedSpace T := isConnected_iff_connectedSpace.1 (TorusFamily.isConnected (hinc T hT))
  have : CompactSpace T := isCompact_iff_compactSpace.1 (TorusFamily.isCompact (hinc T hT))
  have hT' := NormalSurfaces.TorusFamily.isOpenEmbedding_inclusion hfin hd hinc hT
  have hcT : IsOpenEmbedding fun p : T × ℝ =>
      (c (inclusion (subset_sUnion_of_mem hT) p.1, p.2) : EuclideanSpace ℝ (Fin 3)) :=
    isOpenEmbedding_val_comp hc.isClosed hman (hce.comp (hT'.prodMap IsOpenEmbedding.id))
      (hdis.mono_left (range_comp_subset_range _ c))
  refine notMem_end_of_mem_end hcT ((isPreconnected_connectedComponentIn (x := y)
    (F := (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)).image Subtype.val
      continuous_subtype_val.continuousOn)
    (fun v hv => ?_) (a := ⟨u, huT⟩) (mem_image_of_mem _ hlow) ⟨u, huT⟩
    (mem_image_of_mem _ hup)
  obtain ⟨w, hw, hwv⟩ := hv
  exact connectedComponentIn_subset _ _ hw
    ⟨(inclusion (subset_sUnion_of_mem hT) v, 0), by norm_num, (Subtype.ext hwv).symm⟩

include hfin hd hinc hce h0 hint in
/-- The boundary of a piece consists of tori when the frontier of the manifold does. -/
theorem nonempty_torus_component_piece (hc : IsCompact M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    {y : M} (hy : y ∈ (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    {z : ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)}
    (hz : z ∈ Canon.manifoldBoundary 3 _) :
    Nonempty (connectedComponentIn (Canon.manifoldBoundary 3
      ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) z ≃ₜ Circle × Circle) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have hman : IsTopologicalManifold 3 M := IsTopologicalManifold.of_chartedSpace
  rcases (NormalSurfaces.TorusUniqueness.manifoldBoundary_piece
    (hfin.isCompact_sUnion fun T hT => TorusFamily.isCompact (hinc T hT)) hce hy).subset hz with
    hzE | hzb
  · exact NormalSurfaces.TorusUniqueness.nonempty_torus_component_end hfin hd hinc hce h0 hint hy
      ⟨z, hz⟩ hzE
  · obtain ⟨ε⟩ := NormalSurfaces.TorusUniqueness.nonempty_homeomorph_component_boundary hfin
      hinc hce hint hy ⟨z, hz⟩ hzb
    have hbd : Subtype.val '' ((𝓡∂ 3).boundary M) = frontier M := by
      rw [← TopManifold.boundary_eq_modelBoundary, hman.boundary_eq_other]
      exact Canon.image_manifoldBoundary_eq_frontier finrank_euclideanSpace_fin hc.isClosed
    obtain ⟨τ⟩ := htor z.1.1 (hbd.subset (mem_image_of_mem _ hzb))
    refine ⟨ε.trans ((IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr ?_).trans τ))⟩
    rw [Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal hzb, hbd]

end Band

/-- The frontier of a closed set homeomorphic to a manifold with tori as boundary has tori as
components. -/
theorem nonempty_torus_frontier {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : IsClosed P) {K : Type*}
    [TopologicalSpace K] (e : P ≃ₜ K) (hK : ∀ z ∈ Canon.manifoldBoundary 3 K,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 K) z ≃ₜ Circle × Circle)) :
    ∀ z ∈ frontier P, Nonempty (connectedComponentIn (frontier P) z ≃ₜ Circle × Circle) := by
  intro z hz
  rw [← Canon.image_manifoldBoundary_eq_frontier (n := 3) finrank_euclideanSpace_fin hP] at hz ⊢
  obtain ⟨q, hq, rfl⟩ := hz
  have hbK := Canon.image_manifoldBoundary (n := 3) e
  obtain ⟨τ⟩ := hK (e q) (hbK.subset (mem_image_of_mem e hq))
  have hcomp : e '' connectedComponentIn (Canon.manifoldBoundary 3 P) q =
      connectedComponentIn (Canon.manifoldBoundary 3 K) (e q) := by
    rw [e.image_connectedComponentIn hq, hbK]
  exact ⟨(Homeomorph.setCongr
    (Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal hq).symm).trans
    ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans
      ((e.image _).trans ((Homeomorph.setCongr hcomp).trans τ)))⟩

/-- The closure of a component, carried by a homeomorphism of the manifold. -/
theorem exists_homeomorph_of_image (hc : IsClosed M) (φ : M ≃ₜ M) {A B : Set M}
    (hAB : φ '' A = B) {x : M} (hx : x ∉ A) :
    φ x ∉ B ∧ Nonempty (↥(closure (Subtype.val '' connectedComponentIn Aᶜ x)) ≃ₜ
      ↥(closure (connectedComponentIn Bᶜ (φ x)))) := by
  refine ⟨fun hm => hx (by rw [← hAB] at hm; exact φ.injective.mem_set_image.1 hm), ?_⟩
  have hQ : φ '' connectedComponentIn Aᶜ x = connectedComponentIn Bᶜ (φ x) := by
    rw [φ.image_connectedComponentIn hx, φ.image_compl, hAB]
  exact ⟨((Homeomorph.setCongr (closure_val_image hc _)).trans
    (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans
      ((φ.image _).trans (Homeomorph.setCongr (by rw [φ.image_closure, hQ])))⟩

/-- **The closure of a component is a piece.**  A compact connected irreducible manifold in space
whose frontier consists of tori, and disjoint two-sided incompressible tori in it: the closure of a
component of the complement is such a manifold, and a toral piece if there are tori. -/
theorem piece_closure_component (hc : IsCompact M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧
      Manifold3.IsIncompressible T) {x : M} (hx : x ∉ ⋃₀ 𝒯)
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x)) :
    IsCompact P ∧ IsConnected P ∧ Manifold3.IsIrreducible P ∧ IsTopologicalManifold 3 P ∧
      (∀ z ∈ frontier P, Nonempty (connectedComponentIn (frontier P) z ≃ₜ Circle × Circle)) ∧
      (𝒯.Nonempty → NormalSurfaces.TorusUniqueness.IsToralPiece P) := by
  subst hP
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have horB : Manifold.IsOrientableB (𝓡∂ 3) M :=
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold
      (isOrientableManifold_of_isClosed hc.isClosed hman)
  obtain ⟨φ, S, -, hS⟩ :=
    Manifold3.GeometricDecompositionSmoothing.exists_bandFamily hfin hdis htori
  obtain ⟨c, hce, h0, hint, -⟩ := S.exists_collar
  have hinc := fun T (hT : T ∈ S.tori) => S.isIncompressibleTorus hT
  obtain ⟨hx', ⟨eQ⟩⟩ := exists_homeomorph_of_image hc.isClosed φ
    (show φ '' ⋃₀ 𝒯 = ⋃₀ S.tori by rw [hS, ← image_sUnion]) hx
  obtain ⟨y, hy, e₀, -⟩ := exists_homeomorph_piece S.finite_tori S.pairwiseDisjoint_tori hinc hce h0
    hint hc hx'
  let e := eQ.trans e₀
  obtain ⟨hKc, hKconn, hKor, hKirr⟩ := Manifold3.GeometricDecompositionUniqueness.piece_manifold
    horB hirr S.finite_tori S.pairwiseDisjoint_tori hinc hce h0 hint hy
  have hKtor := fun z hz => nonempty_torus_component_piece S.finite_tori S.pairwiseDisjoint_tori
    hinc hce h0 hint hc htor hy (z := z) hz
  have hPc := isCompact_iff_compactSpace.2 e.symm.compactSpace
  refine ⟨hPc,
    isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous),
    (hKirr.of_homeomorph e.symm).toManifold3,
    (IsTopologicalManifold.ofOther hKor.1).of_homeomorph e.symm,
    nonempty_torus_frontier hPc.isClosed e hKtor, fun hne => ?_⟩
  refine TorusTheorem.isToralPiece_of_homeomorph
    ((NormalSurfaces.TorusUniqueness.isBorderedPiece_piece S.finite_tori S.pairwiseDisjoint_tori
      hinc hce h0 hint horB hirr (hS ▸ hne.image _) hy).isToralPiece hKtor) e.symm

/-- **The closure of a component is a geometric piece.**  For a geometric family of tori in a
compact connected irreducible manifold in space whose frontier consists of tori, the closure of a
component of the complement is Seifert fibred or hyperbolic of finite volume. -/
theorem geometric_closure_component (hc : IsCompact M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    {𝒯 : Set (Set M)} (h : IsGeometricFamily 𝒯) {x : M} (hx : x ∉ ⋃₀ 𝒯)
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x)) :
    Nonempty (Manifold3.SeifertFibration P) ∨
      ∃ S : Hyperbolic.CompleteStructure ↥(univ \ boundary 3 P : Set P), S.volume < ⊤ := by
  subst hP
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have horB : Manifold.IsOrientableB (𝓡∂ 3) M :=
    Bridge.isOrientableB_halfSpace_of_isOrientableManifold
      (isOrientableManifold_of_isClosed hc.isClosed hman)
  obtain ⟨φ, S, -, hS⟩ :=
    Manifold3.GeometricDecompositionSmoothing.exists_bandFamily h.1 h.2.1 h.2.2.1
  have hgeo : IsGeometricFamily S.tori := hS ▸ h.image φ
  obtain ⟨c, hce, h0, hpiece⟩ := NormalSurfaces.TorusFamily.exists_collar
    (Manifold3.GeometricDecompositionUniqueness.isTorusDecomposition_tori horB hirr S hgeo)
  have hinc := fun T (hT : T ∈ S.tori) => S.isIncompressibleTorus hT
  have hint := Manifold3.GeometricDecompositionUniqueness.range_subset_interior S.finite_tori
    S.pairwiseDisjoint_tori hinc hce
  obtain ⟨hx', ⟨eQ⟩⟩ := exists_homeomorph_of_image hc.isClosed φ
    (show φ '' ⋃₀ 𝒯 = ⋃₀ S.tori by rw [hS, ← image_sUnion]) hx
  obtain ⟨y, hy, e₀, -⟩ := exists_homeomorph_piece S.finite_tori S.pairwiseDisjoint_tori hinc hce h0
    hint hc hx'
  let e := eQ.trans e₀
  obtain ⟨hKc, hKconn, hKor, hKirr⟩ := Manifold3.GeometricDecompositionUniqueness.piece_manifold
    horB hirr S.finite_tori S.pairwiseDisjoint_tori hinc hce h0 hint hy
  have hKtor := fun z hz => nonempty_torus_component_piece S.finite_tori S.pairwiseDisjoint_tori
    hinc hce h0 hint hc htor hy (z := z) hz
  have hPman := (IsTopologicalManifold.ofOther hKor.1).of_homeomorph e.symm
  set K := connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y
  have hbK : e '' boundary 3 _ = boundary 3 K := by
    rw [hPman.boundary_eq_other, TopManifold.boundary_eq_other_of_other hKor.1,
      Canon.image_manifoldBoundary (n := 3) e]
  have hgeom : Nonempty (Manifold3.SeifertFibration K) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(boundary 3 K)ᶜ, H.volume < ⊤ := by
    rcases hpiece y hy with hSF | hA
    · exact .inl hSF
    · refine seifert_or_finiteVolume_of_tori hKor hKirr hKtor ?_
        (Manifold3.GeometricDecompositionUniqueness.isGeomAtoroidal_of_isAtoroidal hKor hKirr hA)
      have hPc := isCompact_iff_compactSpace.2 e.symm.compactSpace
      obtain ⟨z, hz⟩ := nonempty_frontier_iff.2
        ⟨nonempty_subtype.1 ⟨e.symm ⟨y, mem_connectedComponentIn hy⟩⟩,
          fun hu => noncompact_univ (EuclideanSpace ℝ (Fin 3)) (hu ▸ hPc)⟩
      refine ⟨e ⟨z, hPc.isClosed.frontier_subset hz⟩, ?_⟩
      rw [← TopManifold.boundary_eq_other_of_other hKor.1, ← hbK]
      exact mem_image_of_mem e ((mem_boundary_iff_mem_frontier hPc.isClosed hPman _).2 hz)
  refine hgeom.imp (fun ⟨F⟩ => ⟨F.map e.symm⟩) fun ⟨H, hH⟩ => ?_
  refine ⟨{ H with homeomorph := (e.subtype fun q => ?_).trans H.homeomorph }, hH⟩
  rw [← hbK]
  exact ⟨fun h hm => h.2 (e.injective.mem_set_image.1 hm),
    fun h => ⟨mem_univ _, fun hm => h (mem_image_of_mem _ hm)⟩⟩

/-- **Closed pieces of a bounded polyhedron**, in the form the decomposition of a bounded
homeomorphism uses. -/
theorem closedPiece_of_isGeometricFamily (t : ℕ) (M : Set (EuclideanSpace ℝ (Fin 3)))
    (𝒯 : Set (Set M)) (hM : IsPolyhedronWith t M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    (h : IsGeometricFamily 𝒯) (x : M) (hx : x ∉ ⋃₀ 𝒯) :
    let P := closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x)
    IsConnected P ∧ Manifold3.IsIrreducible P ∧ IsTopologicalManifold 3 P ∧
      (∀ y ∈ frontier P, Nonempty (connectedComponentIn (frontier P) y ≃ₜ Circle × Circle)) ∧
      (Nonempty (Manifold3.SeifertFibration P) ∨
        ∃ S : Hyperbolic.CompleteStructure ↥(univ \ boundary 3 P : Set P), S.volume < ⊤) := by
  obtain ⟨-, h₁, h₂, h₃, h₄, -⟩ :=
    piece_closure_component hM.isCompact hconn hman hirr htor h.1 h.2.1 h.2.2.1 hx rfl
  exact ⟨h₁, h₂, h₃, h₄, geometric_closure_component hM.isCompact hconn hman hirr htor h hx rfl⟩

/-- **Closed pieces are injective on fundamental groups.**  Loops of the closure of a component of
the complement of disjoint two-sided incompressible tori that bound discs in the manifold bound
discs in the closure. -/
theorem discsRetreat_closure_component (hc : IsCompact M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M)
    {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧
      Manifold3.IsIncompressible T) {x : M} (hx : x ∉ ⋃₀ 𝒯) :
    Canon.Chartwise.DiscsRetreat M
      (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x)) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace M := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨cs, hcs⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  obtain ⟨φ, S, -, hS⟩ :=
    Manifold3.GeometricDecompositionSmoothing.exists_bandFamily hfin hdis htori
  obtain ⟨c, hce, h0, hint, -⟩ := S.exists_collar
  have hinc := fun T (hT : T ∈ S.tori) => S.isIncompressibleTorus hT
  have himg : φ '' ⋃₀ 𝒯 = ⋃₀ S.tori := by rw [hS, ← image_sUnion]
  obtain ⟨hx', -⟩ := exists_homeomorph_of_image hc.isClosed φ himg hx
  obtain ⟨y, hy, e, he⟩ := exists_homeomorph_piece S.finite_tori S.pairwiseDisjoint_tori hinc hce h0
    hint hc hx'
  -- retreat into the closure in the manifold
  have hQ : Canon.Chartwise.DiscsRetreat univ
      (closure (connectedComponentIn (⋃₀ S.tori)ᶜ (φ x))) := by
    refine .of_nullhomotopic fun γ γ' hγ hnull => ?_
    let δ : C(Circle, ↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y)) :=
      ⟨fun z => e (γ z), e.continuous.comp γ.continuous⟩
    have hK := Canon.Chartwise.DiscsRetreat.of_injective (O := (univ : Set M))
      ⟨fun z : connectedComponentIn (NormalSurfaces.TorusUniqueness.cutSet c) y => ⟨z, mem_univ _⟩,
        continuous_subtype_val.subtype_mk _⟩ (fun _ => rfl) fun z => by
      intro a b hab
      refine NormalSurfaces.TorusUniqueness.isPi1Injective_piece S.finite_tori
        S.pairwiseDisjoint_tori hinc hce h0 y z ?_
      have := congrArg (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set M), M)) _) hab
      rwa [← Canon.fundamentalGroup_map_comp_apply, ← Canon.fundamentalGroup_map_comp_apply] at this
    have hδnull : δ.Nullhomotopic := by
      refine hK.nullhomotopic δ ⟨fun z => ⟨δ z, mem_univ _⟩, by fun_prop⟩ (fun z => rfl) ?_
      obtain ⟨p, hp⟩ := hnull
      obtain ⟨H⟩ := he.comp (ContinuousMap.Homotopic.refl δ)
      let toU : C(M, (univ : Set M)) := ⟨fun z => ⟨z, mem_univ _⟩, by fun_prop⟩
      refine ⟨p, ((ContinuousMap.Homotopic.refl toU).comp ⟨H⟩).trans ?_⟩
      refine (Eq.subst (motive := fun f => ContinuousMap.Homotopic f (ContinuousMap.const Circle p))
        ?_ hp)
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      show _ = (e.symm (e (γ z)) : M)
      rw [e.symm_apply_apply]
      exact (hγ z).symm
    let back : C(↥(connectedComponentIn (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ y),
        ↥(closure (connectedComponentIn (⋃₀ S.tori)ᶜ (φ x)))) :=
      ⟨e.symm, e.symm.continuous⟩
    have h := hδnull.comp_right back
    rwa [show back.comp δ = γ from ContinuousMap.ext fun z => e.symm_apply_apply _] at h
  have hpre := hQ.preimage φ
  rw [preimage_univ, show φ ⁻¹' closure (connectedComponentIn (⋃₀ S.tori)ᶜ (φ x)) =
      closure (connectedComponentIn (⋃₀ 𝒯)ᶜ x) by
    rw [φ.preimage_closure, show connectedComponentIn (⋃₀ S.tori)ᶜ (φ x) =
      φ '' connectedComponentIn (⋃₀ 𝒯)ᶜ x by rw [φ.image_connectedComponentIn hx, φ.image_compl,
        himg], φ.preimage_image]] at hpre
  rw [closure_val_image hc.isClosed]
  simpa using
    discsRetreat_image (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) (subset_univ _) hpre

/-- **The depth does not grow in a closed piece** of a compact 3-manifold cut at disjoint
two-sided incompressible tori. -/
theorem hasDepthLE_closure_component (hc : IsCompact M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M)
    {𝒯 : Set (Set M)} (hfin : 𝒯.Finite) (hdis : 𝒯.PairwiseDisjoint id)
    (htori : ∀ T ∈ 𝒯, Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧
      Manifold3.IsIncompressible T) {x : M} (hx : x ∉ ⋃₀ 𝒯) {d : ℕ} (hd : HasDepthLE M d) :
    HasDepthLE (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒯)ᶜ x) :
      Set (EuclideanSpace ℝ (Fin 3))) d :=
  hd.of_discsRetreat (closure_minimal (Subtype.coe_image_subset _ _) hc.isClosed)
    (discsRetreat_closure_component hc hconn hman hfin hdis htori hx)

end LowDimensionalTopology.Tower

end
