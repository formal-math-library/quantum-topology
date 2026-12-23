import Canon.Lemmas.HandleCalculus.Collapse.Connected
import Canon.Lemmas.Supplements.RegularNeighbourhood.LineStar
import Canon.Lemmas.PiecewiseLinear.LineTriangulation
import Canon.Lemmas.RegularNeighbourhood.Collapse
import Canon.Lemmas.RegularNeighbourhood.Existence
import Canon.Manifold3.WaldhausenSphere.DerivedNeighbourhood
import Canon.FurtherTheorems.CurvedNeighbourhood
import Canon.Topology.PiecewiseLinear.LocallyFinite.Sanity
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for curved complexes and their derived neighbourhoods

A subcomplex is compact, has finitely many components, and lies in a locally compact space.  It has
derived neighbourhoods; these are compact neighbourhoods of it, collapse onto it, and are connected
exactly when it is.  For straight triangulations of a normed space they are the derived
neighbourhoods of polyhedra.

The round equator of the round sphere is a subcomplex of the triangulation by an octahedron
projected from the centre.  On the line cut at the integers the derived neighbourhoods of the origin
are the segments around it without a further integer.  The two ends of an edge have no connected
derived neighbourhood, although one derived subdivision would give one.  Half an edge is no
subcomplex, and a convergent sequence is a subcomplex of no triangulation of the line.
-/

namespace Supplements.CurvedNeighbourhoodTests

open Geometry Set Topology Published2.DerivedSubdivision ComparisonTheorems.RegularNeighbourhood
  Geometry.SimplicialComplex.LocallyFiniteSanity Supplements.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Complex

variable {K L : SimplicialComplex ℝ E} {c c' : Finset E → E}

/-- The part of a polyhedron over a compact subset of a simplex is compact. -/
theorem isCompact_of_subset_simplex {s : Finset E} (hs : s ∈ K.faces) {C : Set E} (hC : IsCompact C)
    (hCs : C ⊆ convexHull ℝ (s : Set E)) : IsCompact {p : K.Polyhedron | p.1 ∈ C} := by
  have h : {p : K.Polyhedron | p.1 ∈ C} = (fun x : convexHull ℝ (s : Set E) =>
      point K x.1 (SimplicialComplex.convexHull_subset_space hs x.2)) '' (Subtype.val ⁻¹' C) := by
    ext p
    exact ⟨fun hp => ⟨⟨p.1, hCs hp⟩, hp, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [h]
  exact ((s.finite_toSet.isClosed_convexHull ℝ).isClosedEmbedding_subtypeVal.isCompact_preimage
    hC).image (continuous_simplex K hs)

/-- Finitely many simplices of a locally finite complex meet a finite subcomplex. -/
theorem finite_meeting (hK : K.IsStarFinite) (hL : L.faces.Finite) (hLK : L ≤ K) :
    {s ∈ K.faces | (convexHull ℝ (s : Set E) ∩ L.space).Nonempty}.Finite := by
  classical
  refine (hL.biUnion fun t ht => t.finite_toSet.biUnion fun v hv => hK v ?_).subset ?_
  · exact K.down_closed (hLK ht) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
  · rintro s ⟨hs, x, hxs, hxL⟩
    obtain ⟨t, ht, hxt⟩ := SimplicialComplex.mem_space_iff.1 hxL
    obtain ⟨v, hv⟩ := convexHull_nonempty_iff.1
      ⟨x, K.inter_subset_convexHull hs (hLK ht) ⟨hxs, hxt⟩⟩
    exact mem_iUnion₂.2 ⟨t, ht, mem_iUnion₂.2 ⟨v, hv.2, hs, hv.1⟩⟩

/-- Derived subdivisions of locally finite complexes are locally finite. -/
theorem isStarFinite_derivedSubdivision (hK : K.IsStarFinite) (hc : IsCentreMap K c) :
    (derivedSubdivision K c hc).IsStarFinite := by
  classical
  intro v hv
  obtain ⟨s, hs, rfl⟩ := ((mem_faces_derivedSubdivision_iff hc).1 hv).2.1 v
    (Finset.mem_singleton_self v)
  obtain ⟨w, hw⟩ := K.nonempty_of_mem_faces hs
  have hfin : {u ∈ K.faces | u ⊆ s ∨ s ⊆ u}.Finite := by
    refine (s.powerset.finite_toSet.union (hK w (K.down_closed hs
      (Finset.singleton_subset_iff.2 hw) (Finset.singleton_nonempty w)))).subset ?_
    rintro u ⟨hu, h | h⟩
    exacts [.inl (Finset.mem_coe.2 (Finset.mem_powerset.2 h)), .inr ⟨hu, h hw⟩]
  refine ((hfin.image c).finite_subsets.preimage Finset.coe_injective.injOn).subset ?_
  rintro x ⟨hx, hsx⟩ p hp
  rw [mem_faces_derivedSubdivision_iff hc] at hx
  obtain ⟨u, hu, rfl⟩ := hx.2.1 p hp
  exact ⟨u, ⟨hu, hx.2.2 u hu s hs hp hsx⟩, rfl⟩

/-- Derived subdivisions are subdivisions. -/
theorem isSubdivisionOf_derivedSubdivision (hc : IsCentreMap K c) :
    (derivedSubdivision K c hc).IsSubdivisionOf K := by
  classical
  refine ⟨space_derivedSubdivision hc, ?_, fun t ht => ?_⟩
  · rintro x ⟨C, hne, hC, h, hx⟩
    obtain ⟨t, ht, hle⟩ := exists_top hne h
    refine ⟨t, hC ht, convexHull_min ?_ (convex_convexHull ℝ _)⟩
    rw [hx]
    rintro _ ⟨s, hs, rfl⟩
    exact (centre_mem_convexHull_iff hc (hC hs) (hC ht)).2 (hle s hs)
  · refine ((t.powerset.finite_toSet.image c).finite_subsets.preimage
      Finset.coe_injective.injOn).subset ?_
    rintro x ⟨hx, hxt⟩ p hp
    obtain ⟨s, hs, rfl⟩ := ((mem_faces_derivedSubdivision_iff hc).1 hx).2.1 p hp
    exact ⟨s, Finset.mem_coe.2 (Finset.mem_powerset.2 ((centre_mem_convexHull_iff hc hs ht).1
      (hxt (subset_convexHull ℝ _ hp)))), rfl⟩

/-- The polyhedron of a derived subdivision is that of the complex. -/
theorem exists_homeomorph_derivedSubdivision (hc : IsCentreMap K c) :
    ∃ f : (derivedSubdivision K c hc).Polyhedron ≃ₜ K.Polyhedron, ∀ p, (f p).1 = p.1 := by
  obtain ⟨f, hf⟩ := exists_homeomorph_of_isPLHomeomorphism
    (isPLHomeomorphism_of_isSubdivisionOf (isSubdivisionOf_derivedSubdivision hc))
  exact ⟨f, fun p => congrArg Subtype.val (hf p)⟩

/-- The closed simplices that meet a set form a neighbourhood of it in the polyhedron. -/
theorem mem_nhdsSet_of_meeting (K : SimplicialComplex ℝ E) (A : Set E) :
    {p : K.Polyhedron | ∃ s ∈ K.faces, (convexHull ℝ (s : Set E) ∩ A).Nonempty ∧
      p.1 ∈ convexHull ℝ (s : Set E)} ∈ 𝓝ˢ {p : K.Polyhedron | p.1 ∈ A} := by
  classical
  let U : Set K.Polyhedron :=
    {y | ∀ t ∈ K.faces, y.1 ∈ convexHull ℝ (t : Set E) → (convexHull ℝ (t : Set E) ∩ A).Nonempty}
  have hU : IsOpen U := by
    refine isOpen_iSup_iff.2 fun u => isOpen_coinduced.2 (isClosed_compl_iff.1 ?_)
    have hcl : IsClosed (⋃ r ∈ u.1.powerset.filter fun r : Finset E => r.Nonempty ∧
        ¬ (convexHull ℝ (r : Set E) ∩ A).Nonempty,
        (Subtype.val : convexHull ℝ (u.1 : Set E) → E) ⁻¹' convexHull ℝ (r : Set E)) :=
      isClosed_biUnion_finset fun r _ =>
        (r.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
    convert hcl using 1
    ext z
    change ¬ (∀ t ∈ K.faces, (z : E) ∈ convexHull ℝ (t : Set E) →
      (convexHull ℝ (t : Set E) ∩ A).Nonempty) ↔ _
    simp only [mem_iUnion, mem_preimage, Finset.mem_filter, Finset.mem_powerset, not_forall,
      exists_prop]
    constructor
    · rintro ⟨t, ht, hzt, hdis⟩
      have hz : (z : E) ∈ convexHull ℝ ((t ∩ u.1 : Finset E) : Set E) := by
        rw [Finset.coe_inter]
        exact K.inter_subset_convexHull ht u.2 ⟨hzt, z.2⟩
      refine ⟨t ∩ u.1, ⟨Finset.inter_subset_right, ?_, fun h => hdis (h.mono
        (inter_subset_inter_left _ (convexHull_mono ?_)))⟩, hz⟩
      · exact Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hz⟩)
      · exact Finset.coe_subset.2 Finset.inter_subset_left
    · rintro ⟨r, ⟨hru, hr, hdis⟩, hzr⟩
      exact ⟨r, K.down_closed u.2 hru hr, hzr, hdis⟩
  refine Filter.mem_of_superset (hU.mem_nhdsSet.2 fun p hp t _ hpt => ⟨p.1, hpt, hp⟩) fun p hp => ?_
  obtain ⟨t, ht, hpt⟩ := SimplicialComplex.mem_space_iff.1 p.2
  exact ⟨t, ht, hp t ht hpt, hpt⟩

/-- A compact part of a polyhedron is connected exactly when its image in the ambient space is. -/
theorem isConnected_image_val {S : Set K.Polyhedron} (hS : IsCompact S) :
    IsConnected ((fun p : K.Polyhedron => (p.1 : E)) '' S) ↔ IsConnected S := by
  have := isCompact_iff_compactSpace.1 hS
  have hi : IsClosedEmbedding fun p : S => ((p : K.Polyhedron).1 : E) :=
    Continuous.isClosedEmbedding ((continuous_val K).comp continuous_subtype_val)
      fun p q h => Subtype.ext (Subtype.ext h)
  rw [IsConnected, IsConnected, image_nonempty, show (fun p : K.Polyhedron => (p.1 : E)) '' S =
    (fun p : S => ((p : K.Polyhedron).1 : E)) '' univ by rw [image_univ, image_eq_range],
    hi.isInducing.isPreconnected_image, ← IsInducing.subtypeVal.isPreconnected_image, image_univ,
    Subtype.range_coe]

end Complex

section General

variable {M : Type*} [TopologicalSpace M] {X D : Set M}

/-- A subcomplex is compact. -/
theorem isCompact (T : SubcomplexTriangulation X E) : IsCompact X := by
  rw [← T.image_subcomplex]
  refine IsCompact.image ?_ T.homeo.continuous
  have h : {p : T.complex.Polyhedron | p.1 ∈ T.subcomplex.space} =
      ⋃ s ∈ T.subcomplex.faces, {p : T.complex.Polyhedron | p.1 ∈ convexHull ℝ (s : Set E)} := by
    ext p
    simp [SimplicialComplex.mem_space_iff]
  rw [h]
  exact T.finite_subcomplex.isCompact_biUnion fun s hs =>
    isCompact_of_subset_simplex (T.subcomplex_le hs) (s.finite_toSet.isCompact_convexHull ℝ)
      subset_rfl

/-- A space with such a triangulation is locally compact. -/
theorem weaklyLocallyCompactSpace (T : SubcomplexTriangulation X E) : WeaklyLocallyCompactSpace M :=
  weaklyLocallyCompactSpace_of_triangulation T.toSpaceTriangulation T.isStarFinite

/-- The fan of infinitely many edges with a common end is not locally compact, so that none of its
subsets is a subcomplex: only locally finite triangulations count. -/
theorem isEmpty_fan (X : Set SimplicialComplex.fan.Polyhedron) :
    IsEmpty (SubcomplexTriangulation X E) :=
  ⟨fun T => exists_triangulation_fan.2 (weaklyLocallyCompactSpace T)⟩

/-- Every subcomplex has derived neighbourhoods. -/
theorem exists_isDerivedNeighbourhood (T : SubcomplexTriangulation X E) :
    ∃ D, T.IsDerivedNeighbourhood D :=
  ⟨_, _, _, isCentreMap_barycentre _, isCentreMap_barycentre _, rfl⟩

/-- The second derived subdivision triangulates the space as well. -/
theorem exists_homeomorph_second (T : SubcomplexTriangulation X E) {c c' : Finset E → E}
    (hc : IsCentreMap T.complex c) (hc' : IsCentreMap (derivedSubdivision T.complex c hc) c') :
    ∃ g : (derivedSubdivision (derivedSubdivision T.complex c hc) c' hc').Polyhedron ≃ₜ M,
      ∀ P : E → Prop, g '' {p | P p.1} = T.homeo '' {p | P p.1} := by
  obtain ⟨f, hf⟩ := exists_homeomorph_derivedSubdivision hc
  obtain ⟨f', hf'⟩ := exists_homeomorph_derivedSubdivision hc'
  refine ⟨(f'.trans f).trans T.homeo, fun P => ?_⟩
  have h (p) : ((f'.trans f) p).1 = p.1 := (hf _).trans (hf' p)
  rw [show ((f'.trans f).trans T.homeo : _ → M) = T.homeo ∘ (f'.trans f) from rfl, image_comp]
  congr 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (congrArg P (h p)).mpr hp
  · intro hq
    obtain ⟨p, rfl⟩ := (f'.trans f).surjective q
    exact ⟨p, (congrArg P (h p)).mp hq, rfl⟩

/-- A derived neighbourhood of `X` is a neighbourhood of `X`. -/
theorem mem_nhdsSet {T : SubcomplexTriangulation X E} (h : T.IsDerivedNeighbourhood D) :
    D ∈ 𝓝ˢ X := by
  obtain ⟨c, c', hc, hc', rfl⟩ := h
  obtain ⟨g, hg⟩ := exists_homeomorph_second T hc hc'
  rw [← hg fun x => ∃ s ∈ (derivedSubdivision (derivedSubdivision T.complex c hc) c' hc').faces,
    (convexHull ℝ (s : Set E) ∩ T.subcomplex.space).Nonempty ∧ x ∈ convexHull ℝ (s : Set E)]
  have hX := T.image_subcomplex
  rw [← hg fun x => x ∈ T.subcomplex.space] at hX
  refine mem_nhdsSet_iff_forall.2 fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := hX.ge hx
  exact g.isOpenMap.image_mem_nhds
    (mem_nhdsSet_iff_forall.1 (mem_nhdsSet_of_meeting _ T.subcomplex.space) p hp)

/-- A derived neighbourhood is compact. -/
theorem isCompact_derived {T : SubcomplexTriangulation X E} (h : T.IsDerivedNeighbourhood D) :
    IsCompact D := by
  obtain ⟨c, c', hc, hc', rfl⟩ := h
  obtain ⟨g, hg⟩ := exists_homeomorph_second T hc hc'
  rw [← hg fun x => ∃ s ∈ (derivedSubdivision (derivedSubdivision T.complex c hc) c' hc').faces,
    (convexHull ℝ (s : Set E) ∩ T.subcomplex.space).Nonempty ∧ x ∈ convexHull ℝ (s : Set E)]
  refine IsCompact.image ?_ g.continuous
  have hL := isCentreMap_of_subset hc T.subcomplex_le
  have hL' : derivedSubdivision T.subcomplex c hL ≤ derivedSubdivision T.complex c hc :=
    fun x ⟨C, hne, hC, h⟩ => ⟨C, hne, hC.trans T.subcomplex_le, h⟩
  have hL₂ := isCentreMap_of_subset hc' hL'
  have hfin := finite_meeting (isStarFinite_derivedSubdivision (isStarFinite_derivedSubdivision
    T.isStarFinite hc) hc') (finite_derivedSubdivision (finite_derivedSubdivision
      T.finite_subcomplex hL) hL₂) fun x ⟨C, hne, hC, h⟩ => ⟨C, hne, hC.trans hL', h⟩
  rw [space_derivedSubdivision, space_derivedSubdivision] at hfin
  convert hfin.isCompact_biUnion fun s hs => isCompact_of_subset_simplex hs.1
    (s.finite_toSet.isCompact_convexHull ℝ) subset_rfl using 1
  ext p
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq, and_assoc]

/-- The part of a complex near a set: the faces of the simplices that meet it. -/
def nearPart (K : SimplicialComplex ℝ E) (A : Set E) : SimplicialComplex ℝ E where
  faces := {s ∈ K.faces | ∃ t ∈ K.faces, s ⊆ t ∧ (convexHull ℝ (t : Set E) ∩ A).Nonempty}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht, hst, hA⟩ => ⟨K.nonempty_of_mem_faces hs, fun _ hus hu =>
    ⟨K.down_closed hs hus hu, t, ht, hus.trans hst, hA⟩⟩
  indep := fun hs => K.indep hs.1
  inter_subset_convexHull := fun hs ht => K.inter_subset_convexHull hs.1 ht.1

/-- A derived neighbourhood comes from a derived subdivision of a finite complex in which the
subcomplex is full: the part of the first derived subdivision near it. -/
theorem exists_full {T : SubcomplexTriangulation X E} (h : T.IsDerivedNeighbourhood D) :
    ∃ (K L : SimplicialComplex ℝ E) (c : Finset E → E) (hc : IsCentreMap K c),
      K.faces.Finite ∧ K.space ⊆ T.complex.space ∧ L ≤ K ∧ L.space = T.subcomplex.space ∧
        (∀ s ∈ K.faces, (∀ v ∈ s, v ∈ L.vertices) → s ∈ L.faces) ∧
        D = T.homeo '' {p | p.1 ∈ ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces |
          (convexHull ℝ (s : Set E) ∩ L.space).Nonempty}, convexHull ℝ (s : Set E)} := by
  obtain ⟨c, c', hc, hc', rfl⟩ := h
  have hL := isCentreMap_of_subset hc T.subcomplex_le
  set K₁ := derivedSubdivision T.complex c hc with hK₁
  set L₁ := derivedSubdivision T.subcomplex c hL with hL₁
  have hLK : L₁ ≤ K₁ := fun x ⟨C, hne, hC, h⟩ => ⟨C, hne, hC.trans T.subcomplex_le, h⟩
  have hsp : L₁.space = T.subcomplex.space := space_derivedSubdivision hL
  have hfin := finite_meeting (isStarFinite_derivedSubdivision T.isStarFinite hc)
    (finite_derivedSubdivision T.finite_subcomplex hL) hLK
  have hn : (nearPart K₁ L₁.space).faces ⊆ K₁.faces := fun s hs => hs.1
  have hLn : L₁ ≤ nearPart K₁ L₁.space := fun s hs => ⟨hLK hs, s, hLK hs, subset_rfl, by
    obtain ⟨v, hv⟩ := L₁.nonempty_of_mem_faces hs
    have hv' := subset_convexHull ℝ (s : Set E) hv
    exact ⟨v, hv', SimplicialComplex.convexHull_subset_space hs hv'⟩⟩
  refine ⟨nearPart K₁ L₁.space, L₁, c', isCentreMap_of_subset hc' hn, ?_, ?_, hLn, hsp,
    fun s hs h => mem_faces_derivedSubdivision_of_subcomplex hc hL T.subcomplex_le hs.1 h, ?_⟩
  · refine (hfin.biUnion fun t _ => t.powerset.finite_toSet).subset ?_
    rintro s ⟨hs, t, ht, hst, h⟩
    exact mem_iUnion₂.2 ⟨t, ⟨ht, h⟩, Finset.mem_coe.2 (Finset.mem_powerset.2 hst)⟩
  · rw [← space_derivedSubdivision hc]
    intro x hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact SimplicialComplex.mem_space_iff.2 ⟨s, hn hs, hxs⟩
  · congr 1
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, ← hsp, and_assoc]
    refine exists_congr fun s =>
      ⟨fun ⟨hs, hm, hp⟩ => ⟨?_, hm, hp⟩, fun ⟨hs, hm, hp⟩ => ⟨?_, hm, hp⟩⟩
    · obtain ⟨u, hu, hus⟩ := (convexHull_inter_space_nonempty_iff hc' hLK hs).1 hm
      rw [mem_faces_derivedSubdivision_iff hc'] at hs
      refine (mem_faces_derivedSubdivision_iff _).2 ⟨hs.1, fun q hq => ?_,
        fun s hs' t ht => hs.2.2 s (hn hs') t (hn ht)⟩
      obtain ⟨t, ht, rfl⟩ := hs.2.1 q hq
      have hun := hLn hu
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      rcases hs.2.2 t ht u hun.1 hq hus with h | h
      · exact hun.2.imp fun v hv => ⟨hv.1, h.trans hv.2.1, hv.2.2⟩
      · obtain ⟨v, hv⟩ := L₁.nonempty_of_mem_faces hu
        exact ⟨t, ht, subset_rfl, v, subset_convexHull ℝ _ (h hv),
          SimplicialComplex.convexHull_subset_space hu (subset_convexHull ℝ _ hv)⟩
    · obtain ⟨C, hne, hC, h⟩ := hs
      exact ⟨C, hne, hC.trans hn, h⟩

/-- A derived neighbourhood of a subcomplex, seen in the complex, collapses onto it. -/
theorem polyhedronCollapses {T : SubcomplexTriangulation X E} (h : T.IsDerivedNeighbourhood D) :
    SimplicialComplex.PolyhedronCollapses {x | ∃ h : x ∈ T.complex.space, T.homeo ⟨x, h⟩ ∈ D}
      T.subcomplex.space := by
  obtain ⟨K, L, c, hc, hK, hKT, hLK, hL, hfull, rfl⟩ := exists_full h
  rw [← hL]
  convert polyhedronCollapses_of_full hc hK hLK hfull using 1
  ext x
  refine ⟨fun ⟨_, h⟩ => T.homeo.injective.mem_set_image.1 h, fun h => ?_⟩
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 h
  have hxK := SimplicialComplex.convexHull_subset_space hs.1 hx
  rw [space_derivedSubdivision] at hxK
  exact ⟨hKT hxK, mem_image_of_mem T.homeo h⟩

/-- The points of the complex that are carried into the subset are those of the subcomplex. -/
theorem mem_subcomplex_iff (T : SubcomplexTriangulation X E) {x : E} :
    x ∈ T.subcomplex.space ↔ ∃ h : x ∈ T.complex.space, T.homeo ⟨x, h⟩ ∈ X := by
  constructor
  · intro hx
    obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 hx
    exact ⟨SimplicialComplex.mem_space_iff.2 ⟨s, T.subcomplex_le hs, hxs⟩,
      T.image_subcomplex.le ⟨_, hx, rfl⟩⟩
  · rintro ⟨h, hx⟩
    obtain ⟨p, hp, e⟩ := T.image_subcomplex.ge hx
    exact (congrArg (fun p : T.complex.Polyhedron => p.1 ∈ T.subcomplex.space)
      (T.homeo.injective e)).mp hp

/-- A derived neighbourhood is connected exactly when the subcomplex is.  For this one derived
subdivision is not enough: it would join the two ends of an edge. -/
theorem isConnected_iff {T : SubcomplexTriangulation X E} (h : T.IsDerivedNeighbourhood D) :
    IsConnected D ↔ IsConnected X := by
  have key {A : Set M} (hA : IsCompact A) : IsConnected A ↔
      IsConnected {x | ∃ h : x ∈ T.complex.space, T.homeo ⟨x, h⟩ ∈ A} := by
    rw [← T.homeo.isConnected_preimage, ← isConnected_image_val (T.homeo.isCompact_preimage.2 hA)]
    congr! 1
    ext x
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ ⟨p.2, hp⟩, fun ⟨h, hx⟩ => ⟨⟨x, h⟩, hx, rfl⟩⟩
  rw [key (isCompact_derived h), key (isCompact T),
    HandleCalculus.isConnected_iff_of_polyhedronCollapses (polyhedronCollapses h)]
  simp_rw [← mem_subcomplex_iff T]
  rfl

/-! ### Straight triangulations -/

/-- For a straight triangulation of a normed space, one in which every point stays where it is, the
derived neighbourhoods are derived neighbourhoods in the straight sense. -/
theorem isDerivedNeighbourhood_of_straight {X D : Set E} {T : SubcomplexTriangulation X E}
    (hT : ∀ p, T.homeo p = p.1) (h : T.IsDerivedNeighbourhood D) : IsDerivedNeighbourhood X D := by
  have hnhds := mem_nhdsSet h
  obtain ⟨K, L, c, hc, hK, hKT, hLK, hL, hfull, hD⟩ := exists_full h
  set R := ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces |
    (convexHull ℝ (s : Set E) ∩ L.space).Nonempty}, convexHull ℝ (s : Set E) with hR
  have hRK : R ⊆ K.space := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    rw [← space_derivedSubdivision hc]
    exact SimplicialComplex.convexHull_subset_space hs.1 hxs
  have hDR : D = R := by
    rw [hD]
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, hKT (hRK hx)⟩, hx, hT _⟩⟩
    rintro ⟨p, hp, rfl⟩
    exact (hT p).symm ▸ hp
  have hLX : L.space = X := by
    rw [hL]
    ext x
    rw [mem_subcomplex_iff T]
    refine ⟨fun ⟨h, hx⟩ => (congrArg (· ∈ X) (hT ⟨x, h⟩)).mp hx, fun hx => ?_⟩
    have hxK := hKT (hRK (hDR ▸ subset_of_mem_nhdsSet hnhds hx))
    exact ⟨hxK, (hT ⟨x, hxK⟩).symm ▸ hx⟩
  refine ⟨K, L, c, hc, hK, Filter.mem_of_superset hnhds (hDR.trans_subset hRK), hLK, hLX, hfull, ?_⟩
  rw [hDR, hR, hLX]

end General

/-! ### The line -/

/-- The origin is a subcomplex of the line cut at the integers. -/
noncomputable def origin : SubcomplexTriangulation ({0} : Set ℝ) ℝ where
  toSpaceTriangulation :=
    SimplicialComplex.IntLineTriangulation.triangulation (Homeomorph.refl ℝ)
  isStarFinite := SimplicialComplex.IntLineTriangulation.isStarFinite
  subcomplex := SimplicialComplex.realPoints {0}
  subcomplex_le := by
    rintro _ ⟨x, rfl, rfl⟩
    exact isStarOfZero_intLine.zero_mem
  finite_subcomplex := (finite_singleton {0}).subset fun s ⟨x, hx, hs⟩ => by
    rw [hs, hx, mem_singleton_iff]
  image_subcomplex := by
    rw [SimplicialComplex.space_realPoints]
    ext x
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp,
      fun hx => ⟨SimplicialComplex.IntLineTriangulation.pt x, hx, rfl⟩⟩

/-- The derived neighbourhoods of the origin are the segments around it without a further integer:
the new vertices may lie anywhere inside the edges. -/
theorem isDerivedNeighbourhood_origin_iff {D : Set ℝ} : origin.IsDerivedNeighbourhood D ↔
    ∃ a ∈ Ioo (-1 : ℝ) 0, ∃ b ∈ Ioo (0 : ℝ) 1, D = Icc a b := by
  have key {c c' : Finset ℝ → ℝ} (hc : IsCentreMap SimplicialComplex.intLine c)
      (hc' : IsCentreMap (derivedSubdivision SimplicialComplex.intLine c hc) c') :
      origin.homeo '' {p | ∃ s ∈ (derivedSubdivision (derivedSubdivision
        SimplicialComplex.intLine c hc) c' hc').faces, (convexHull ℝ (s : Set ℝ) ∩
          origin.subcomplex.space).Nonempty ∧ p.1 ∈ convexHull ℝ (s : Set ℝ)} =
        Icc (c' {c {-1, 0}, 0}) (c' {0, c {0, 1}}) := by
    rw [← ((isStarOfZero_intLine.derivedSubdivision hc).derivedSubdivision hc').setOf_eq_Icc,
      show origin.subcomplex.space = {0} from SimplicialComplex.space_realPoints _]
    ext x
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp,
      fun hx => ⟨SimplicialComplex.IntLineTriangulation.pt x, hx, rfl⟩⟩
  constructor
  · rintro ⟨c, c', hc, hc', rfl⟩
    obtain ⟨ha, hb⟩ := isStarOfZero_intLine.centre_mem hc
    obtain ⟨ha', hb'⟩ := (isStarOfZero_intLine.derivedSubdivision hc).centre_mem hc'
    exact ⟨_, ⟨ha.1.trans ha'.1, ha'.2⟩, _, ⟨hb'.1, hb'.2.trans hb.2⟩, key hc hc'⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨p, hp⟩ := exists_between ha.1
    obtain ⟨q, hq⟩ := exists_between hb.2
    obtain ⟨c, hc, rfl, rfl⟩ := isStarOfZero_intLine.exists_isCentreMap ⟨hp.1, hp.2.trans ha.2⟩
      ⟨hb.1.trans hq.1, hq.2⟩
    obtain ⟨c', hc', rfl, rfl⟩ := (isStarOfZero_intLine.derivedSubdivision hc).exists_isCentreMap
      ⟨hp.2, ha.2⟩ ⟨hb.1, hq.1⟩
    exact ⟨c, c', hc, hc', (key hc hc').symm⟩

/-- The two ends of the edge from `0` to `1` are a subcomplex of the line cut at the integers. -/
noncomputable def twoPoints : SubcomplexTriangulation ({0, 1} : Set ℝ) ℝ where
  toSpaceTriangulation :=
    SimplicialComplex.IntLineTriangulation.triangulation (Homeomorph.refl ℝ)
  isStarFinite := SimplicialComplex.IntLineTriangulation.isStarFinite
  subcomplex := SimplicialComplex.realPoints {0, 1}
  subcomplex_le := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨Finset.singleton_nonempty x, 0, Finset.singleton_subset_iff.2 ?_⟩
    simpa using hx
  finite_subcomplex := by
    refine ((toFinite ({0, 1} : Set ℝ)).image fun x => ({x} : Finset ℝ)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  image_subcomplex := by
    rw [SimplicialComplex.space_realPoints]
    ext x
    exact ⟨fun ⟨p, hp, e⟩ => e ▸ hp,
      fun hx => ⟨SimplicialComplex.IntLineTriangulation.pt x, hx, rfl⟩⟩

/-- No derived neighbourhood joins the two ends of an edge.  A first derived subdivision would. -/
theorem not_isConnected_of_twoPoints {D : Set ℝ} (h : twoPoints.IsDerivedNeighbourhood D) :
    ¬ IsConnected D := by
  rw [isConnected_iff h]
  intro h
  have := h.isPreconnected.Icc_subset (mem_insert _ _) (mem_insert_of_mem _ rfl)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
  norm_num at this

/-- Half an edge is no subcomplex of the line cut at the integers. -/
theorem not_exists_halfEdge : ¬ ∃ T : SubcomplexTriangulation (Icc (0 : ℝ) (1 / 2)) ℝ,
    T.toSpaceTriangulation =
      SimplicialComplex.IntLineTriangulation.triangulation (Homeomorph.refl ℝ) := by
  rintro ⟨⟨T, -, L, hL, -, hX⟩, rfl : T = _⟩
  have hsp {x : ℝ} : x ∈ L.space ↔ x ∈ Icc (0 : ℝ) (1 / 2) := by
    rw [← hX]
    exact ⟨fun hx => ⟨SimplicialComplex.IntLineTriangulation.pt x, hx, rfl⟩,
      fun ⟨p, hp, e⟩ => e ▸ hp⟩
  obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 (hsp.2 ⟨one_half_pos.le, le_rfl⟩)
  obtain ⟨-, k, hk⟩ := hL hs
  have h0 : (s : Set ℝ) ⊆ {0} := fun v hv => by
    obtain ⟨h1, h2⟩ := hsp.1
      (SimplicialComplex.convexHull_subset_space hs (subset_convexHull ℝ _ hv))
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, (m : ℝ) = v := by
      rcases Finset.mem_insert.1 (hk hv) with rfl | h
      exacts [⟨k, rfl⟩, ⟨k + 1, by rw [Finset.mem_singleton.1 h]; push_cast; rfl⟩]
    have hm : m < 1 := by exact_mod_cast h2.trans_lt one_half_lt_one
    have hm' : 0 ≤ m := by exact_mod_cast h1
    simp [show m = 0 by omega]
  have := (convexHull_singleton (𝕜 := ℝ) (0 : ℝ)).le (convexHull_mono h0 hxs)
  norm_num at this

/-- A totally disconnected subcomplex has only finitely many points. -/
theorem finite_of_isTotallyDisconnected {M : Type*} [TopologicalSpace M] {X : Set M}
    (T : SubcomplexTriangulation X E) (hX : IsTotallyDisconnected X) : X.Finite := by
  let A (s : Finset E) : Set M :=
    T.homeo '' {p : T.complex.Polyhedron | p.1 ∈ convexHull ℝ (s : Set E)}
  have hA {s : Finset E} (hs : s ∈ T.subcomplex.faces) : A s ⊆ X ∧ IsPreconnected (A s) := by
    refine ⟨?_, IsPreconnected.image ?_ _ T.homeo.continuous.continuousOn⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact T.image_subcomplex.le ⟨p, SimplicialComplex.convexHull_subset_space hs hp, rfl⟩
    · have hsK := T.subcomplex_le hs
      have hpre := (isPreconnected_iff_preconnectedSpace.1
        (convex_convexHull ℝ (s : Set E)).isPreconnected).isPreconnected_univ.image _
          (continuous_simplex T.complex hsK).continuousOn
      convert hpre using 1
      ext p
      exact ⟨fun hp => ⟨⟨p.1, hp⟩, mem_univ _, rfl⟩, by rintro ⟨x, -, rfl⟩; exact x.2⟩
  refine (T.finite_subcomplex.biUnion fun s hs => (hX _ (hA hs).1 (hA hs).2).finite).subset ?_
  intro x hx
  obtain ⟨p, hp, rfl⟩ := T.image_subcomplex.ge hx
  obtain ⟨s, hs, hps⟩ := SimplicialComplex.mem_space_iff.1 hp
  exact mem_iUnion₂.2 ⟨s, hs, p, hps, rfl⟩

/-- A convergent sequence with its limit is compact, but is a subcomplex of no triangulation of the
line: it has infinitely many components. -/
theorem isEmpty_of_sequence : IsCompact (insert (0 : ℝ) (range fun n : ℕ => (1 : ℝ) / (n + 1))) ∧
    IsEmpty (SubcomplexTriangulation (insert 0 (range fun n : ℕ => (1 : ℝ) / (n + 1))) E) := by
  refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat.isCompact_insert_range, ⟨fun T => ?_⟩⟩
  have hc := Set.Countable.isTotallyDisconnected
    ((countable_range fun n : ℕ => (1 : ℝ) / (n + 1)).insert 0)
  have hinf : (range fun n : ℕ => (1 : ℝ) / (n + 1)).Infinite := infinite_range_of_injective
    fun m n h => by simpa using h
  exact hinf ((finite_of_isTotallyDisconnected T hc).subset (subset_insert 0 _))

/-! ### The round sphere -/

/-- The vertices and edges of the octahedron in the horizontal plane. -/
noncomputable def square : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3)) where
  faces := {s ∈ octahedron.faces | ∀ v ∈ s, v 2 = 0}
  isRelLowerSet_faces := fun _ ⟨hs, h⟩ => ⟨octahedron.nonempty_of_mem_faces hs, fun _ hts ht =>
    ⟨octahedron.down_closed hs hts ht, fun v hv => h v (hts hv)⟩⟩
  indep := fun hs => octahedron.indep hs.1
  inter_subset_convexHull := fun hs ht => octahedron.inter_subset_convexHull hs.1 ht.1

/-- The square is the horizontal section of the octahedron. -/
theorem mem_space_square {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ square.space ↔ x ∈ octahedron.space ∧ x 2 = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.1 h
    refine ⟨SimplicialComplex.convexHull_subset_space hs.1 hx, ?_⟩
    refine convexHull_min (s := (s : Set (EuclideanSpace ℝ (Fin 3)))) (t := {y | y 2 = 0}) hs.2
      (fun y hy z hz a b _ _ _ => ?_) hx
    show a * y 2 + b * z 2 = 0
    rw [hy, hz]
    ring
  · rintro ⟨hx, hx2⟩
    rw [mem_space_octahedron] at hx
    refine SimplicialComplex.mem_space_iff.2 ⟨(Finset.univ.filter fun i => x i ≠ 0).image
      fun i => octVertex i (decide (0 < x i)), ⟨⟨?_, fun i => decide (0 < x i), ?_⟩, ?_⟩,
        mem_convexHull_oct hx fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx.trans_ne one_ne_zero)
      exact ⟨_, Finset.mem_image_of_mem _
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, fun h => hi (by rw [h, abs_zero])⟩)⟩
    · rw [Finset.coe_image]
      exact image_subset_range _ _
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
      rw [octVertex_apply, if_neg]
      rintro rfl
      exact (Finset.mem_filter.1 hi).2 hx2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, by simp [h.ne'], by simp [h]⟩)
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, by simp [h.ne], by simp [not_lt.2 h.le]⟩)

/-- The equator of the round sphere, a round circle, is a subcomplex of a triangulation of the
sphere: that by the surface of the octahedron, projected from the centre. -/
theorem nonempty_equator : Nonempty (SubcomplexTriangulation
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | (x : EuclideanSpace ℝ (Fin 3)) 2 = 0}
    (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨T, hT, hTx⟩ := exists_triangulation_sphere
  refine ⟨{ toSpaceTriangulation := T
            isStarFinite := isStarFinite_of_finite _ (hT ▸ finite_faces_octahedron)
            subcomplex := square
            subcomplex_le := fun s hs => hT ▸ hs.1
            finite_subcomplex := finite_faces_octahedron.subset fun s hs => hs.1
            image_subcomplex := ?_ }⟩
  have h0 (p : T.complex.Polyhedron) : (T.homeo p : EuclideanSpace ℝ (Fin 3)) 2 = 0 ↔
      p.1 ∈ square.space := by
    have hp : p.1 ∈ octahedron.space := hT ▸ p.2
    have hne : (p.1 : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h => by
      simpa [h] using mem_space_octahedron.1 hp
    rw [hTx, mem_space_square, and_iff_right hp, PiLp.smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right (inv_ne_zero (norm_ne_zero_iff.2 hne))]
  ext x
  obtain ⟨p, rfl⟩ := T.homeo.surjective x
  rw [T.homeo.injective.mem_set_image]
  exact (h0 p).symm

end Supplements.CurvedNeighbourhoodTests
