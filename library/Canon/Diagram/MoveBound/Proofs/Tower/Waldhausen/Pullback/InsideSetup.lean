/-
The complex of a list with its orders, and its lakes.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.BoundaryFaces
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetLinks
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Simplicial
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Numbers
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.SideChoice

/-!
# The complex of ordered tetrahedra of a manifold

The orders of the corners of a listed three-manifold keep its edges linked and make a triangular
complex.  As every component of a manifold in euclidean space has boundary, every vertex of the
complex is joined along edges to a lake.

## Main results

* `LowDimensionalTopology.Tower.isEdgeLinked_perm`, `LowDimensionalTopology.Tower.isTriangular_perm`.
* `LowDimensionalTopology.Tower.exists_reflTransGen_lake`: every vertex is joined to a lake.
-/

open Set Function Relation Topology NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open Manifold3 NormalSurfaces.Knottedness StateCircles

noncomputable section

namespace LowDimensionalTopology.Tower

variable {d : ℕ × List (List ℕ)} {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  {σ : Fin (tetraList d).length → Equiv.Perm (Fin 4)}

/-- The labels of a tetrahedron do not depend on the order. -/
theorem range_comp_perm (t : Fin (tetraList d).length) : range (V t ∘ σ t) = range (V t) :=
  (σ t).surjective.range_comp (V t)

/-- So neither does their finite set. -/
theorem image_comp_perm (t : Fin (tetraList d).length) :
    Finset.univ.image (V t ∘ σ t) = Finset.univ.image (V t) :=
  Finset.coe_injective (by
    rw [Finset.coe_image, Finset.coe_image, Finset.coe_univ, image_univ, image_univ,
      range_comp_perm])

variable
  (hd : IsTetrahedronList d)
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
  (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
include hd hV

/-- The members have the labels of the tetrahedra in any order. -/
theorem exists_member_perm (t : Fin (tetraList d).length) :
    ∃ m ∈ d.2, ∀ b, ((V t (σ t b) : Fin (d.1 + 1)) : ℕ) ∈ m := by
  obtain ⟨m, hm, e⟩ := (exists_member_iff_image hd hV _).2 ⟨t, rfl⟩
  refine ⟨m, hm, fun b => ?_⟩
  have : V t (σ t b) ∈ Finset.univ.image (V t) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  rw [e] at this
  exact (Finset.mem_filter.1 this).2

/-- The placed tetrahedra in any order cover the space. -/
theorem space_eq_perm :
    tetrahedraSpace d = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) =>
      placeMap (fun t => V t ∘ σ t) t z) '' univ := by
  rw [← iUnion_placeMap_eq_space_of_perm hd (V := fun t => V t ∘ σ t) fun t =>
    ⟨σ t, fun a => (hV t (σ t a)).symm⟩]
  refine iUnion_congr fun t => ?_
  rw [image_univ]
  exact image_eq_range _ _

include hman

/-- Orders keep the edges linked. -/
theorem isEdgeLinked_perm : IsEdgeLinked fun t => V t ∘ σ t := by
  intro t u b c b' c' hbc hb hc
  refine ReflTransGen.mono (fun w w' hww => ?_) _ _ (isEdgeLinked_of_manifold hd hV hman t u
    (σ t b) (σ t c) (σ u b') (σ u c') ((σ t).injective.ne hbc) hb hc)
  obtain ⟨a, i, j, hij, hia, hja, hi, hj, hne, hsub⟩ := hww
  refine ⟨(σ w).symm a, (σ w).symm i, (σ w).symm j, (σ w).symm.injective.ne hij,
    (σ w).symm.injective.ne hia, (σ w).symm.injective.ne hja, by simpa using hi,
    by simpa using hj, hne, fun e he => ?_⟩
  rw [range_comp_perm]
  exact hsub _ fun e' => he (by rw [← e']; simp)

/-- The complex of the orders is triangular. -/
theorem isTriangular_perm (h : IsStageData fun t => V t ∘ σ t) :
    h.simplicialComplex.IsTriangular := by
  obtain ⟨hinj, hne⟩ := injective_label_and_range hd hV
  refine h.isTriangular_simplicialComplex fun a b hab t u hat hbt hau hbu => ?_
  rw [range_comp_perm] at hat hbt hau hbu
  refine ReflTransGen.mono (fun w w' hww => ?_) _ _
    (reflTransGen_around_edge hd hV hinj hne hman hab hat hbt hau hbu)
  obtain ⟨f, hf, ha, hb, hw, hw'⟩ := hww
  exact ⟨f, hf, ha, hb, (image_comp_perm w).symm ▸ hw,
    (image_comp_perm w').symm ▸ hw'⟩

/-- **Every vertex is joined along edges to a lake**, in a manifold in euclidean space. -/
theorem exists_reflTransGen_lake (h : IsStageData fun t => V t ∘ σ t)
    (hvert : Injective h.vertexLabel)
    (hemb : ∃ g : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding g)
    (a : h.simplicialComplex.Vertex) :
    ∃ e₀, h.simplicialComplex.kind e₀ ≠ .glued ∧
      ReflTransGen (fun a b => ∃ e, h.simplicialComplex.vertexOf e = a ∧
        h.simplicialComplex.vertexOf (h.simplicialComplex.flip e) = b) a
        (h.simplicialComplex.vertexOf e₀) := by
  classical
  by_contra! hno
  set v := fun t => V t ∘ σ t
  set R := ReflTransGen (fun a b => ∃ e, h.simplicialComplex.vertexOf e = a ∧
    h.simplicialComplex.vertexOf (h.simplicialComplex.flip e) = b) a
  have hvinj : ∀ t, Injective (v t) := h.injective
  -- all corners of a tetrahedron are joined to one of them
  have hdart : ∀ (t : Fin (tetraList d).length) (z : Simplicial.EdgeDart),
      ∃ e, h.dartCoord e = (t, z) := fun t z =>
    ⟨(Simplicial.edgeDartEquiv _).symm (t, z), Equiv.apply_symm_apply _ _⟩
  have hjoin : ∀ e e', (h.dartCoord e).1 = (h.dartCoord e').1 →
      R (h.simplicialComplex.vertexOf e) → R (h.simplicialComplex.vertexOf e') := by
    intro e e' ht he
    by_cases hc : (h.dartCoord e).2.1 = (h.dartCoord e').2.1
    · exact h.vertexOf_eq_of_corner ht hc ▸ he
    obtain ⟨e₁, he₁⟩ := hdart (h.dartCoord e).1
      ((h.dartCoord e).2.1, TruncatedTetrahedron.otherIndex (h.dartCoord e).2.1
        (h.dartCoord e').2.1)
    refine he.tail ⟨e₁, h.vertexOf_eq_of_corner ?_ ?_, h.vertexOf_eq_of_corner ?_ ?_⟩
    all_goals first
      | (show (h.dartCoord e₁).1 = _; rw [he₁])
      | (show (h.dartCoord e₁).2.1 = _; rw [he₁])
      | (show (h.dartCoord (h.simplicialComplex.flip e₁)).1 = _; rw [h.dartCoord_flip, he₁]
         exact ht)
      | (show (h.dartCoord (h.simplicialComplex.flip e₁)).2.1 = _
         rw [h.dartCoord_flip, he₁, (Simplicial.ends_flip_rot _).1]
         exact Simplicial.ends_otherIndex _ _ hc)
  -- the tetrahedra with a corner joined to the vertex
  let U : Set (tetrahedraSpace d) :=
    {z | ∃ t, (∃ e, (h.dartCoord e).1 = t ∧ R (h.simplicialComplex.vertexOf e)) ∧
      (z : Fin (d.1 + 1) → ℝ) ∈ (fun y : stdSimplex ℝ (Fin 4) => placeMap v t y) '' univ}
  have hU' : U = {z : tetrahedraSpace d |
      ∃ b, R b ∧ (z : Fin (d.1 + 1) → ℝ) (h.vertexLabel b) ≠ 0} := by
    ext z
    constructor
    · rintro ⟨t, ⟨e, het, he⟩, y, -, hy⟩
      obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (show ∑ c, (y : Fin 4 → ℝ) c ≠ 0 by rw [coord_sum]; exact one_ne_zero)
      obtain ⟨e', he'⟩ := hdart t (c, 0)
      refine ⟨_, hjoin e e' (het.trans (by rw [he'])) he, ?_⟩
      rw [IsStageData.vertexLabel_vertexOf, ← hy]
      show placeMap v t y (v (h.dartCoord e').1 (h.dartCoord e').2.1) ≠ 0
      rw [he', placeMap_apply_label hvinj]
      exact hc
    · rintro ⟨b, hb, hne⟩
      obtain ⟨t, y, -, hy⟩ := mem_iUnion.1 ((space_eq_perm hd hV (σ := σ)).subset z.2)
      obtain ⟨c, hc⟩ : ∃ c, v t c = h.vertexLabel b := by
        by_contra! hcon
        exact hne (hy ▸ placeMap_apply_of_notMem t _ hcon)
      obtain ⟨e', he'⟩ := hdart t (c, 0)
      have hb' : h.simplicialComplex.vertexOf e' = b := hvert (by
        rw [IsStageData.vertexLabel_vertexOf, ← hc]
        show v (h.dartCoord e').1 (h.dartCoord e').2.1 = v t c
        rw [he'])
      exact ⟨t, ⟨e', by rw [he'], hb' ▸ hb⟩, y, mem_univ _, hy⟩
  have hUc : IsCompact U := by
    have := compactSpace_tetrahedraSpace (d := d)
    refine IsClosed.isCompact ?_
    rw [show U = ⋃ t : {t // ∃ e, (h.dartCoord e).1 = t ∧ R (h.simplicialComplex.vertexOf e)},
      Subtype.val ⁻¹' ((fun y : stdSimplex ℝ (Fin 4) => placeMap v t.1 y) '' univ) from by
        ext z; simp [U]]
    exact isClosed_iUnion_of_finite fun t => (isCompact_univ.image
      ((placeMap v t.1).continuous_of_finiteDimensional.comp continuous_subtype_val)).isClosed
        |>.preimage continuous_subtype_val
  have hUo : IsOpen U := by
    rw [hU', show {z : tetrahedraSpace d | ∃ b, R b ∧
        (z : Fin (d.1 + 1) → ℝ) (h.vertexLabel b) ≠ 0} = ⋃ b : {b // R b},
        {z : tetrahedraSpace d | (z : Fin (d.1 + 1) → ℝ) (h.vertexLabel b.1) ≠ 0} from by ext; simp]
    exact isOpen_iUnion fun b => isOpen_ne_fun
      ((continuous_apply _).comp continuous_subtype_val) continuous_const
  obtain ⟨e, rfl⟩ := Quotient.exists_rep a
  have hne : U.Nonempty := by
    obtain ⟨y, -⟩ : ∃ y : stdSimplex ℝ (Fin 4), True :=
      ⟨⟨_, single_mem_stdSimplex ℝ (0 : Fin 4)⟩, trivial⟩
    refine ⟨⟨placeMap v (h.dartCoord e).1 y, ?_⟩, _, ⟨e, rfl, .refl⟩, y, mem_univ _, rfl⟩
    rw [space_eq_perm hd hV (σ := σ)]
    exact mem_iUnion.2 ⟨_, y, mem_univ _, rfl⟩
  -- no point of it is on the boundary
  have hUb : ∀ z ∈ U, z ∉ TopManifold.boundary 3 (tetrahedraSpace d) := by
    intro z hz hzb
    obtain ⟨u, w, e', hw, hwe, hlone⟩ :=
      exists_unmatched_face_of_mem_edgeSet hd hV hman (σ := σ) ⟨z, hzb, rfl⟩
    obtain ⟨b, hb, hbz⟩ := hU'.subset hz
    obtain ⟨c, hc⟩ : ∃ c, v u c = h.vertexLabel b := by
      by_contra! hcon
      exact hbz (hw ▸ placeMap_apply_of_notMem u _ hcon)
    have hce : c ≠ e' := fun e'' => hbz (by rw [← hw, ← hc, placeMap_apply_label hvinj, e'', hwe])
    obtain ⟨x, hx₁, hx₂⟩ := Simplicial.exists_dart_of_corner c e' hce
    obtain ⟨e₁, he₁⟩ := hdart u x
    refine hno e₁ (fun hk => ?_) ?_
    · obtain ⟨q, hq⟩ := Simplicial.exists_matched_of_kind h (d := h.dartCoord e₁) hk
      rw [he₁] at hq
      exact hlone q (hx₂ ▸ hq)
    · obtain rfl : h.simplicialComplex.vertexOf e₁ = b := hvert (by
        rw [IsStageData.vertexLabel_vertexOf, ← hc]
        show v (h.dartCoord e₁).1 (h.dartCoord e₁).2.1 = v u c
        rw [he₁, hx₁])
      exact hb
  -- so its image is open, and compact
  obtain ⟨g, hg⟩ := hemb
  let G := hg.toHomeomorph
  have hM := hman.of_homeomorph G
  have hopen : IsOpen (g '' U) := by
    obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 (G.isOpenMap U hUo)
    rw [show g '' U = interior (range g) ∩ O from ?_]
    · exact isOpen_interior.inter hO
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, (Set.ext_iff.1 hOU (G z)).2 (mem_image_of_mem _ hz)⟩
      have hb : G z ∉ TopManifold.boundary 3 (range g) := fun hb =>
        hUb z hz ((TopManifold.preimage_boundary G).subset hb)
      rw [boundary_eq_preimage_frontier hM, mem_preimage] at hb
      exact by_contra fun hint => hb ⟨subset_closure (G z).2, hint⟩
    · rintro ⟨hp, hpO⟩
      obtain ⟨z, hz, hzp⟩ := (Set.ext_iff.1 hOU ⟨p, interior_subset hp⟩).1 hpO
      exact ⟨z, hz, congrArg Subtype.val hzp⟩
  have hK := hUc.image hg.continuous
  exact noncompact_univ (EuclideanSpace ℝ (Fin 3))
    ((IsClopen.eq_univ ⟨hK.isClosed, hopen⟩ (hne.image g)) ▸ hK)

end LowDimensionalTopology.Tower
