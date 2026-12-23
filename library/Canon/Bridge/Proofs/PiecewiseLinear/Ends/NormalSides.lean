import Canon.Bridge.Proofs.PiecewiseLinear.Ends.NormalArcs
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SimplexBoundary
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.SpherePart
import Canon.Other.Proofs.Lemmas.Manifold.PL.CutAlongDisc

/-!
# The boundary of the inner part of one tetrahedron

With one crossing on each segment and a disc of level over each triangle of the base, the level in
a tetrahedron from the vertex is a disc with rim on the three triangles from the vertex, the inner
part of each of these is a disc, and so is their union, with the same rim as the level.

## Main definitions

* `Canon.Ends.sideUnion`: the triangles from the vertex in a tetrahedron.

## Main results

* `Canon.Ends.IsSignedSubdivision.isPLCell_pieceLevel`: the disc of level.
* `Canon.Ends.IsSignedSubdivision.isPLCell_innerSide`: the inner part of one triangle.
* `Canon.Ends.IsSignedSubdivision.isPLCell_boundaryParts`: the inner parts of the three triangles
  from the vertex and the rest of the boundary.
-/

noncomputable section

open Set Geometry

namespace Canon.Ends

open TriangleSurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable [DecidableEq E]

/-- The facets at `v` of the simplex on `v` and `t`. -/
def sideUnion (v : E) (t : Finset E) : Set E :=
  ⋃ j ∈ t, convexHull ℝ ((insert v (t.erase j) : Finset E) : Set E)

/-- The sides lie in the simplex. -/
theorem sideUnion_subset (v : E) (t : Finset E) :
    sideUnion v t ⊆ convexHull ℝ ((insert v t : Finset E) : Set E) :=
  iUnion₂_subset fun j _ ↦ convexHull_mono (Finset.coe_subset.2
    (Finset.insert_subset_insert v (Finset.erase_subset j t)))

end

variable [LinearOrder E] {K₀ K : SimplicialComplex ℝ E} {v : E} {P : E → ℝ} {pos : Prop}
  {N : E → ℕ} {t e : Finset E} {y : E}

/-- A triangle over an edge of a triangle of the base is one of the sides. -/
theorem IsConeOnSurface.subset_sideUnion (hK₀ : IsConeOnSurface K₀ v)
    (ht : t ∈ baseTriangles K₀ v hK₀.finite) (he : e ∈ edges (baseTriangles K₀ v hK₀.finite))
    (het : e ⊆ t) : convexHull ℝ ((insert v e : Finset E) : Set E) ⊆ sideUnion v t := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (show (t \ e).card = 1 by
    rw [Finset.card_sdiff_of_subset het, (mem_edges.1 he).1, (hK₀.tetrahedron ht).2.2.2])
  have hjt : j ∈ t \ e := hj ▸ Finset.mem_singleton_self j
  rw [Finset.mem_sdiff] at hjt
  refine subset_biUnion_of_mem (u := fun j ↦
    convexHull ℝ ((insert v (t.erase j) : Finset E) : Set E)) hjt.1 |>.trans' ?_
  refine convexHull_mono (Finset.coe_subset.2 (Finset.insert_subset_insert v
    (Finset.subset_erase.2 ⟨het, hjt.2⟩)))

/-- The sides stand over the edges of the triangle. -/
theorem IsConeOnSurface.mem_sideUnion_iff (hK₀ : IsConeOnSurface K₀ v)
    (ht : t ∈ baseTriangles K₀ v hK₀.finite) : y ∈ sideUnion v t ↔
      ∃ e ∈ edges (baseTriangles K₀ v hK₀.finite), e ⊆ t ∧
        y ∈ convexHull ℝ ((insert v e : Finset E) : Set E) := by
  constructor
  · intro hy
    obtain ⟨j, hj, hy⟩ := mem_iUnion₂.1 hy
    exact ⟨t.erase j, mem_edges.2
      ⟨by rw [Finset.card_erase_of_mem hj, (hK₀.tetrahedron ht).2.2.2], t, ht,
        Finset.erase_subset j t⟩, Finset.erase_subset j t, hy⟩
  · rintro ⟨e, he, het, hy⟩
    exact hK₀.subset_sideUnion ht he het hy

variable [FiniteDimensional ℝ E]

omit [LinearOrder E] in
/-- The boundary circle of a piecewise-linear disc is connected, of Euler characteristic zero. -/
theorem IsPLCell.rim {B R : Set E} (h : IsPLCell 1 B R) :
    _root_.IsConnected R ∧ R.Nontrivial ∧ HasPLEulerChar R 0 := by
  obtain ⟨j, hj, hjR⟩ := h
  have hj' := hj.isPiecewiseAffineOn
  rw [← hjR]
  refine ⟨⟨?_, ?_⟩, ?_, (hasPLEulerChar_disc hj' hj.bijOn.injOn).2⟩
  · exact (Set.Nonempty.image j ⟨fun _ ↦ 1, by simp [plSphere_eq_sphere, pi_norm_const]⟩)
  · refine IsPreconnected.image ?_ j (hj'.1.mono (plSphere_subset_plBall 1))
    rw [plSphere_eq_sphere]
    exact isPreconnected_sphere (by
      rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]; norm_num) _ _
  · refine ⟨j fun _ ↦ 1, mem_image_of_mem j (by simp [plSphere_eq_sphere, pi_norm_const]),
      j fun _ ↦ -1, mem_image_of_mem j (by simp [plSphere_eq_sphere, pi_norm_const]), fun he ↦ ?_⟩
    have h1 := hj.bijOn.injOn (plSphere_subset_plBall 1
      (by simp [plSphere_eq_sphere, pi_norm_const])) (plSphere_subset_plBall 1
      (by simp [plSphere_eq_sphere, pi_norm_const])) he
    have := congrFun h1 0
    norm_num at this

namespace IsSignedSubdivision

variable (hK₀ : IsConeOnSurface K₀ v) (h : IsSignedSubdivision K₀ K v P pos)
include hK₀ h

omit [FiniteDimensional ℝ E] hK₀ in
/-- The signs on the tetrahedra over a triangle of the base. -/
theorem signs_pieceTetrahedra :
    (∀ a ∈ posVertices K P h.finite, 0 < P a) ∧
      (∀ q ∈ pieceTetrahedra h.finite v t, ∀ b ∈ q, b ∉ posVertices K P h.finite → P b < 0) ∧
        ∀ q ∈ pieceTetrahedra h.finite v t, q ∈ K.faces :=
  ⟨fun _ ha ↦ (mem_posVertices.1 ha).2, fun _ hq _ hb ↦
    neg_of_notMem_posVertices h.finite h.ne_zero (mem_pieceTetrahedra.1 hq).1.1 hb,
    fun _ hq ↦ (mem_pieceTetrahedra.1 hq).1.1⟩

omit [FiniteDimensional ℝ E] hK₀ in
/-- The cuts of a face lie in it. -/
theorem convexHull_cutPoint_subset_face {d : Finset E} (hd : d ∈ K.faces) {X : Finset (E × E)}
    (hX : X ⊆ grid (posVertices K P h.finite) d) :
    convexHull ℝ (cutPoint P '' X) ⊆ convexHull ℝ (d : Set E) := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨h1, h2, h3⟩ := sub_pos_of_mem (fun a ha ↦ (mem_posVertices.1 ha).2)
    (fun b hb hn ↦ neg_of_notMem_posVertices h.finite h.ne_zero hd hb hn) (hX hp)
  obtain ⟨⟨hpa, -⟩, hpb, -⟩ := Canon.mem_grid.1 (hX hp)
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hpa) (subset_convexHull ℝ _ hpb)
    (div_nonneg (by linarith) h3.le) (div_nonneg h1.le h3.le) (by field_simp; ring)

/-- The level over a triangle is made of the realised triangles of its surface. -/
theorem pieceLevel_eq (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    levelSet K P ∩ convexHull ℝ ((insert v t : Finset E) : Set E) =
      ⋃ Y ∈ pieceSurface h.finite P v t, convexHull ℝ (cutPoint P '' ↑Y) := by
  obtain ⟨hA, hB, hQ⟩ := h.signs_pieceTetrahedra (t := t)
  obtain ⟨Kt, hKt, hspace, hmem, htop, hX⟩ := h.exists_pieceComplex hK₀ ht
  refine subset_antisymm ?_ (iUnion₂_subset fun Y hY z hz ↦ ?_)
  · rintro z ⟨⟨-, hz0⟩, hz⟩
    have hzK : z ∈ Kt.space := hspace.symm ▸ hz
    have h0 : vertexMap Kt P z = 0 := by
      rw [Canon.vertexMap_eq_of_subset (K := K) (fun d hd ↦ ((hmem d).1 hd).1) hzK]
      exact hz0
    obtain ⟨Y, hY, hzY⟩ := exists_cell_of_eq_zero (Q := pieceTetrahedra h.finite v t)
      (fun q hq ↦ (mem_pieceTetrahedra.1 hq).1.2) (fun d hd ↦
        (mem_simplices.1 ((h.mem_simplices_pieceTetrahedra hK₀ ht).2 ((hmem d).1 hd))).2)
      hA hB hzK h0
    exact mem_biUnion hY hzY
  · obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
    refine ⟨vertexMap_eq_zero_of_mem hA (hB q hq) (hQ q hq) hYq hz, ?_⟩
    exact convexHull_subset_of_openFace_subset (mem_pieceTetrahedra.1 hq).2
      (h.convexHull_cutPoint_subset_face (hQ q hq) (mem_cells hYq).1 hz)

/-- The level over a triangle is a disc whose rim lies on the sides. -/
theorem isPLCell_pieceLevel (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (hD : IsDisc (pieceSurface h.finite P v t)) :
    IsPLCell 1 (levelSet K P ∩ convexHull ℝ ((insert v t : Finset E) : Set E))
      (levelSet K P ∩ sideUnion v t) := by
  classical
  obtain ⟨hA, hB, hQ⟩ := h.signs_pieceTetrahedra (t := t)
  have hrim : ⋃ X ∈ boundary (pieceSurface h.finite P v t), convexHull ℝ (cutPoint P '' ↑X) =
      levelSet K P ∩ sideUnion v t := by
    refine subset_antisymm (iUnion₂_subset fun X hX z hz ↦ ?_) ?_
    · obtain ⟨-, Y, hY, hXY⟩ := mem_edges.1 (mem_boundary.1 hX).1
      have hzY : z ∈ levelSet K P ∩ convexHull ℝ ((insert v t : Finset E) : Set E) :=
        (h.pieceLevel_eq hK₀ ht).superset (mem_biUnion hY
          (convexHull_mono (image_mono (Finset.coe_subset.2 hXY)) hz))
      obtain ⟨e, he, het, u, hu, -, rfl⟩ := (h.mem_boundary_pieceSurface hK₀ ht).1 hX
      obtain ⟨huK, -, hus⟩ := h.sideTriangle_subset hu
      exact ⟨hzY.1, hK₀.subset_sideUnion ht he het (convexHull_subset_of_openFace_subset hus
        (h.convexHull_cutPoint_subset_face huK subset_rfl hz))⟩
    · rintro z ⟨hz, hzs⟩
      obtain ⟨e, he, het, hze⟩ := (hK₀.mem_sideUnion_iff ht).1 hzs
      rw [← (h.isDisc_sideTriangles hK₀ he).2] at hze
      obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hze
      obtain ⟨huK, -, -⟩ := h.sideTriangle_subset hu
      obtain ⟨Y, hY, hzY⟩ := mem_iUnion₂.1
        ((h.pieceLevel_eq hK₀ ht).subset ⟨hz, sideUnion_subset v t hzs⟩)
      obtain ⟨q, hq, hYq⟩ := mem_frontier.1 hY
      obtain ⟨w, hw, hw1, hwz⟩ := exists_cutPoint_weights hA (hB q hq) (hQ q hq) hYq subset_rfl hzY
      set S := Y.filter fun p ↦ 0 < w p
      have hzero : ∀ p ∈ Y, p ∉ S → w p = 0 := fun p hp hpS ↦
        le_antisymm (not_lt.1 fun h' ↦ hpS (Finset.mem_filter.2 ⟨hp, h'⟩)) (hw p hp)
      have hS1 : ∑ p ∈ S, w p = 1 := by
        rw [Finset.sum_subset (Finset.filter_subset _ _) hzero, hw1]
      have hSz : ∑ p ∈ S, w p • cutPoint P p = z := by
        rw [Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpS ↦ by
          rw [hzero p hp hpS, zero_smul], hwz]
      have hSq : S ⊆ grid (posVertices K P h.finite) q :=
        (Finset.filter_subset _ _).trans (mem_cells hYq).1
      have hne : S.Nonempty := Finset.nonempty_of_sum_ne_zero (hS1 ▸ one_ne_zero)
      have hzc : z ∈ openFace (coords S) :=
        hSz ▸ mem_openFace_coords hA (hB q hq) hSq (fun p hp ↦ (Finset.mem_filter.1 hp).2) hS1
      have hcq : coords S ⊆ q := fun x hx ↦ by
        rcases Finset.mem_union.1 hx with hx | hx <;>
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
        exacts [(Canon.mem_grid.1 (hSq hp)).1.1, (Canon.mem_grid.1 (hSq hp)).2.1]
      obtain ⟨p, hp⟩ := hne
      have hcu : coords S ⊆ u := face_subset_of_mem (K.down_closed (hQ q hq) hcq
        ⟨p.1, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)⟩) huK hzc hzu
      have hSu : S ⊆ grid (posVertices K P h.finite) u := fun p hp ↦ by
        obtain ⟨⟨-, ha⟩, -, hb⟩ := Canon.mem_grid.1 (hSq hp)
        exact Canon.mem_grid.2 ⟨⟨hcu (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)), ha⟩,
          hcu (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)), hb⟩
      obtain ⟨⟨hpu, hpA⟩, hpu', hpA'⟩ := Canon.mem_grid.1 (hSu hp)
      refine mem_biUnion ((h.mem_boundary_pieceSurface hK₀ ht).2 ⟨e, he, het, u, hu,
        ⟨⟨p.1, Finset.mem_inter.2 ⟨hpu, hpA⟩⟩, ⟨p.2, Finset.mem_sdiff.2 ⟨hpu', hpA'⟩⟩⟩, rfl⟩) ?_
      rw [← hSz]
      exact (convex_convexHull ℝ _).sum_mem (fun p hp ↦ (Finset.mem_filter.1 hp).2.le) hS1
        fun p hp ↦ subset_convexHull ℝ _ ⟨p, hSu hp, rfl⟩
  rw [h.pieceLevel_eq hK₀ ht, ← hrim]
  refine isPLCell_one_of_isDisc h.finite h.ne_zero (fun Y hY ↦ ?_) hD
  exact (h.mem_levelSurface_iff hK₀).2 ⟨t, ht, hY⟩

/-- A subdivided tetrahedron from the vertex in which the sides of the level are unions of
cells. -/
theorem exists_pieceSubdivision (ht : t ∈ baseTriangles K₀ v hK₀.finite) :
    ∃ L : SimplicialComplex ℝ E, L.faces.Finite ∧
      L.space = convexHull ℝ ((insert v t : Finset E) : Set E) ∧
      IsCellUnion L (nonposSet K P ∩ L.space) ∧ IsCellUnion L (nonnegSet K P ∩ L.space) ∧
      IsCellUnion L (levelSet K P ∩ L.space) ∧
      ∀ ρ ∈ K₀.faces, ρ ⊆ insert v t → IsCellUnion L (convexHull ℝ (ρ : Set E)) := by
  obtain ⟨K', hK', hsub, hn, hp, hl⟩ := exists_subdivision_sides h.finite P
  have hρ : ∀ ρ ∈ K₀.faces, IsCellUnion K' (convexHull ℝ (ρ : Set E)) := fun ρ hρ ↦ by
    have := h.subdivision.isCellUnion_biUnion (A := {ρ})
      fun q hq ↦ (Finset.mem_singleton.1 hq).symm ▸ hρ
    simp only [Finset.set_biUnion_singleton] at this
    exact this.of_isSubdivision hsub
  have hH := hρ _ (hK₀.tetrahedron ht).1
  obtain ⟨L, hL, hLs, hLf⟩ := exists_subcomplex_space hK' hH.subset hH.convexHull_subset
  have hres : ∀ A : Set E, A ⊆ L.space → IsCellUnion K' A → IsCellUnion L A := fun A hA hA' ↦
    ⟨hA, fun s hs ↦ hA'.convexHull_subset s ((hLf s).1 hs).1⟩
  exact ⟨L, hL, hLs, hres _ inter_subset_right (hLs.symm ▸ hn.inter hH),
    hres _ inter_subset_right (hLs.symm ▸ hp.inter hH),
    hres _ inter_subset_right (hLs.symm ▸ hl.inter hH),
    fun ρ hρK hρt ↦ hres _ (hLs.symm ▸ convexHull_mono (Finset.coe_subset.2 hρt)) (hρ ρ hρK)⟩

omit [FiniteDimensional ℝ E] [LinearOrder E] hK₀ in
/-- Values on the base are positive. -/
theorem vertexMap_pos_of_mem (hpos : pos) {ρ : Finset E} (hρ : ρ ∈ K₀.faces) (hv : v ∉ ρ)
    (hy : y ∈ convexHull ℝ (ρ : Set E)) : 0 < vertexMap K P y :=
  (h.vertexMap_pos_iff (mem_biUnion (show ρ ∈ {r ∈ K₀.faces | v ∉ r} from ⟨hρ, hv⟩) hy)).2 hpos

variable (hN : IsCrossingHeight h.finite v (baseTriangles K₀ v hK₀.finite)
  (posVertices K P h.finite) 1 N) (hpos : pos)
include hN hpos

/-- The inner part of a triangle from the vertex is a disc; its rim is the arc and the inner parts
of the two segments. -/
theorem isPLCell_innerSide (he : e ∈ edges (baseTriangles K₀ v hK₀.finite)) :
    IsPLCell 1 (nonposSet K P ∩ convexHull ℝ ((insert v e : Finset E) : Set E))
      ((levelSet K P ∩ convexHull ℝ ((insert v e : Finset E) : Set E)) ∪
        ⋃ w ∈ e, nonposSet K P ∩ segment ℝ v w) := by
  classical
  obtain ⟨-, t, ht, het⟩ := mem_edges.1 he
  obtain ⟨hs, hsc, hvt, htc⟩ := hK₀.tetrahedron ht
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 (mem_edges.1 he).1
  obtain ⟨hσ, hσc, hve, -⟩ := hK₀.sideTriangle he
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (show (t \ {a, b}).card = 1 by
    rw [Finset.card_sdiff_of_subset het, Finset.card_pair hab, htc])
  obtain ⟨hxt, hxe⟩ := Finset.mem_sdiff.1 (hx.symm ▸ Finset.mem_singleton_self x : x ∈ t \ {a, b})
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hve hxe
  have hat : a ∈ t := het (by simp)
  have hbt : b ∈ t := het (by simp)
  have hav : a ≠ v := fun h' ↦ hve.1 h'.symm
  have hbv : b ≠ v := fun h' ↦ hve.2 h'.symm
  have hxv : x ≠ v := fun h' ↦ hvt (h' ▸ hxt)
  set σ := insert v ({a, b} : Finset E) with hσdef
  set q := insert v t
  obtain ⟨L, hL, hLs, hn, hp, hl, hcells⟩ := h.exists_pieceSubdivision hK₀ ht
  have hσq : σ ⊆ q := Finset.insert_subset_insert v het
  have hind := K₀.indep hs
  obtain ⟨hbd, hpre, hχ⟩ := plBoundary_convexHull hind hsc
  rw [← hLs] at hbd hpre hχ
  set rest := ⋃ j ∈ ({a, b, v} : Finset E), convexHull ℝ ((q.erase j : Finset E) : Set E)
  set A := nonposSet K P ∩ convexHull ℝ (σ : Set E)
  set D := (nonnegSet K P ∩ convexHull ℝ (σ : Set E)) ∪ rest
  have hσx : q.erase x = σ := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_erase.2 ⟨hσq, ?_⟩) ?_).symm
    · simp [σ, hxe.1, hxe.2, hxv]
    · rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hxt), hsc, hσc]
  have hq4 : q = insert x ({a, b, v} : Finset E) := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [q, Finset.insert_subset_iff, hxt, hat, hbt]
    · rw [hsc, Finset.card_insert_of_notMem (by simp [hxe.1, hxe.2, hxv]),
        Finset.card_insert_of_notMem (by simp [hab, hav]), Finset.card_pair hbv]
  have hAD : A ∪ D = plBoundary 3 L.space := by
    rw [hbd, hq4, Finset.set_biUnion_insert, ← hq4, hσx]
    have : (nonposSet K P ∩ convexHull ℝ (σ : Set E)) ∪
        (nonnegSet K P ∩ convexHull ℝ (σ : Set E)) = convexHull ℝ (σ : Set E) := by
      ext y
      refine ⟨fun hy ↦ hy.elim (·.2) (·.2), fun hy ↦ ?_⟩
      have hyK : y ∈ K.space :=
        h.subdivision.space_eq ▸ K₀.convexHull_subset_space hσ hy
      exact (le_total (vertexMap K P y) 0).imp (⟨⟨hyK, ·⟩, hy⟩) (⟨⟨hyK, ·⟩, hy⟩)
    rw [← union_assoc, this]
  have hσL : convexHull ℝ (σ : Set E) ⊆ L.space :=
    hLs ▸ convexHull_mono (Finset.coe_subset.2 hσq)
  have hcellσ := hcells σ hσ hσq
  have hA : IsCellUnion L A := by
    have := hn.inter hcellσ
    rwa [inter_assoc, inter_eq_self_of_subset_right hσL] at this
  have hfacet : ∀ j ∈ q, IsCellUnion L (convexHull ℝ ((q.erase j : Finset E) : Set E)) :=
    fun j hj ↦ hcells _ (K₀.down_closed hs (Finset.erase_subset j q)
      (Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj, hsc]; norm_num)))
      (Finset.erase_subset j q)
  have hrest : IsCellUnion L rest := by
    simp only [rest, Finset.set_biUnion_insert, Finset.set_biUnion_singleton]
    exact (hfacet a (by simp [q, hat])).union
      ((hfacet b (by simp [q, hbt])).union (hfacet v (by simp [q])))
  have hD : IsCellUnion L D := by
    have := hp.inter hcellσ
    rw [inter_assoc, inter_eq_self_of_subset_right hσL] at this
    exact this.union hrest
  -- the common part
  have hvert : ∀ w ∈ ({a, b} : Finset E), w ∈ vertices (baseTriangles K₀ v hK₀.finite) :=
    fun w hw ↦ vertices_edges_subset (mem_vertices.2 ⟨_, he, hw⟩)
  obtain ⟨ca, hcav, hca, hla, hna⟩ := h.exists_crossing_point hK₀ hN hpos (hvert a (by simp))
  obtain ⟨cb, hcbv, hcb, hlb, hnb⟩ := h.exists_crossing_point hK₀ hN hpos (hvert b (by simp))
  have hsegσ : ∀ w ∈ ({a, b} : Finset E), segment ℝ v w ⊆ convexHull ℝ (σ : Set E) := fun w hw ↦
    segment_subset_convexHull (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      (Finset.mem_coe.2 (Finset.mem_insert_of_mem hw))
  have hfaces : ∀ {ρ}, ρ ⊆ q → ρ.Nonempty → ρ ∈ K₀.faces := fun hρ hne ↦
    K₀.down_closed hs hρ hne
  have hinterq : ∀ {ρ ρ' : Finset E}, ρ ⊆ q → ρ' ⊆ q →
      convexHull ℝ (ρ : Set E) ∩ convexHull ℝ (ρ' : Set E) =
        convexHull ℝ ((ρ ∩ ρ' : Finset E) : Set E) := fun {ρ ρ'} hρ hρ' ↦ by
    rw [Finset.coe_inter, (hind.mono (Finset.coe_subset.2
      (Finset.union_subset hρ hρ'))).convexHull_inter']
  have hR : A ∩ D = (levelSet K P ∩ convexHull ℝ (σ : Set E)) ∪
      ⋃ w ∈ ({a, b} : Finset E), nonposSet K P ∩ segment ℝ v w := by
    ext y
    constructor
    · rintro ⟨⟨hy, hyσ⟩, ⟨hy', -⟩ | hyr⟩
      · exact .inl ⟨⟨hy.1, le_antisymm hy.2 hy'.2⟩, hyσ⟩
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyr
      have hy2 := (hinterq hσq (Finset.erase_subset j q)).subset ⟨hyσ, hyj⟩
      rw [Finset.inter_erase, Finset.inter_eq_left.2 hσq] at hy2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      have hseg : ∀ {w j}, w ∈ ({a, b} : Finset E) → σ.erase j ⊆ {v, w} →
          y ∈ convexHull ℝ ((σ.erase j : Finset E) : Set E) →
            y ∈ ⋃ w ∈ ({a, b} : Finset E), nonposSet K P ∩ segment ℝ v w := by
        intro w j hw hsub hyw
        refine mem_biUnion hw ⟨hy, ?_⟩
        rw [← convexHull_pair, ← Finset.coe_pair]
        exact convexHull_mono (Finset.coe_subset.2 hsub) hyw
      rcases hj with hj | hj | hj <;> rw [hj] at hy2
      · exact .inr (hseg (w := b) (by simp) (fun z hz ↦ by
          simp only [σ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto) hy2)
      · exact .inr (hseg (w := a) (by simp) (fun z hz ↦ by
          simp only [σ, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          tauto) hy2)
      · refine absurd hy.2 (not_le.2 (h.vertexMap_pos_of_mem hpos ?_
          (Finset.notMem_erase v σ) hy2))
        exact hfaces ((Finset.erase_subset _ σ).trans hσq) ⟨a, by simp [σ, hav]⟩
    · rintro (⟨hy, hyσ⟩ | hy)
      · exact ⟨⟨⟨hy.1, hy.2.le⟩, hyσ⟩, .inl ⟨⟨hy.1, hy.2.ge⟩, hyσ⟩⟩
      obtain ⟨w, hw, hy, hyw⟩ := mem_iUnion₂.1 hy
      refine ⟨⟨hy, hsegσ w hw hyw⟩, .inr ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · refine mem_biUnion (show b ∈ ({w, b, v} : Finset E) by simp) (segment_subset_convexHull
          (Finset.mem_coe.2 ?_) (Finset.mem_coe.2 ?_) hyw) <;>
          simp [q, hat, hab, hbv.symm]
      · refine mem_biUnion (show a ∈ ({a, w, v} : Finset E) by simp) (segment_subset_convexHull
          (Finset.mem_coe.2 ?_) (Finset.mem_coe.2 ?_) hyw) <;>
          simp [q, hbt, hab.symm, hav.symm]
  obtain ⟨harc, harc2⟩ := h.isConnected_arc hK₀ hN hpos he
  simp only [Finset.set_biUnion_insert, Finset.set_biUnion_singleton, hna, hnb] at hR ⊢
  set arc := levelSet K P ∩ convexHull ℝ (σ : Set E)
  have hcaarc : ca ∈ arc := ⟨(hla.superset rfl).1, hsegσ a (by simp) hca⟩
  have hcbarc : cb ∈ arc := ⟨(hlb.superset rfl).1, hsegσ b (by simp) hcb⟩
  have hsa : segment ℝ v ca ⊆ nonposSet K P ∩ segment ℝ v a := hna.superset
  have hsb : segment ℝ v cb ⊆ nonposSet K P ∩ segment ℝ v b := hnb.superset
  have hcellarc : IsCellUnion L arc := by
    have := hl.inter hcellσ
    rwa [inter_assoc, inter_eq_self_of_subset_right hσL] at this
  have hcellseg : ∀ w ∈ ({a, b} : Finset E), IsCellUnion L (nonposSet K P ∩ segment ℝ v w) := by
    intro w hw
    have hsub : {v, w} ⊆ σ :=
      Finset.insert_subset_insert v (Finset.singleton_subset_iff.2 hw)
    have := hn.inter (hcells {v, w} (hfaces (hsub.trans hσq) (by simp)) (hsub.trans hσq))
    rwa [Finset.coe_pair, convexHull_pair, inter_assoc,
      inter_eq_self_of_subset_right ((hsegσ w hw).trans hσL)] at this
  have hca' : IsCellUnion L (segment ℝ v ca) := hna ▸ hcellseg a (by simp)
  have hcb' : IsCellUnion L (segment ℝ v cb) := hnb ▸ hcellseg b (by simp)
  have hab' : segment ℝ v ca ∩ segment ℝ v cb = {v} := by
    refine subset_antisymm (fun y ⟨hy, hy'⟩ ↦ ?_)
      (singleton_subset_iff.2 ⟨left_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩)
    have := (hinterq (ρ := {v, a}) (ρ' := {v, b}) (by simp [q, Finset.insert_subset_iff, hat])
      (by simp [q, Finset.insert_subset_iff, hbt])).subset
      (show y ∈ convexHull ℝ (({v, a} : Finset E) : Set E) ∩
          convexHull ℝ (({v, b} : Finset E) : Set E) from
        ⟨by rw [Finset.coe_pair, convexHull_pair]; exact (hsa hy).2,
          by rw [Finset.coe_pair, convexHull_pair]; exact (hsb hy').2⟩)
    rw [← Finset.insert_inter_distrib, Finset.singleton_inter_of_notMem (by simpa using hab),
      insert_empty_eq, Finset.coe_singleton,
      convexHull_singleton] at this
    exact this
  have hvarc : v ∉ arc := fun h' ↦ (h.notMem_levelSet hK₀.vertex_mem).1 h'.1
  have harca : arc ∩ segment ℝ v ca = {ca} := subset_antisymm
    (fun y hy ↦ hla.subset ⟨hy.1.1, (hsa hy.2).2⟩)
    (singleton_subset_iff.2 ⟨hcaarc, right_mem_segment ℝ _ _⟩)
  have harcb : (arc ∪ segment ℝ v ca) ∩ segment ℝ v cb = {cb, v} := by
    rw [union_inter_distrib_right, hab', subset_antisymm
      (fun y (hy : y ∈ arc ∩ segment ℝ v cb) ↦ hlb.subset ⟨hy.1.1, (hsb hy.2).2⟩)
      (singleton_subset_iff.2 (show cb ∈ arc ∩ segment ℝ v cb from
        ⟨hcbarc, right_mem_segment ℝ _ _⟩))]
    rfl
  have hsegχ : ∀ {c}, c ≠ v → IsCellUnion L (segment ℝ v c) →
      cellEulerSum hL (segment ℝ v c) = 1 := fun {c} hc hcell ↦ by
    refine (hcell.hasPLEulerChar hL).unique ?_
    rw [← convexHull_pair, ← Finset.coe_pair]
    have hind := (affineIndependent_of_ne ℝ hc.symm).range
    rw [Matrix.range_cons_cons_empty, ← Finset.coe_pair] at hind
    exact hasPLEulerChar_convexHull hind (by simp)
  have hR0 : cellEulerSum hL (A ∩ D) = 0 := by
    rw [hR, ← union_assoc]
    have h1 := (hcellarc.cellEulerSum_union_add_inter hca' hL)
    have h2 := ((hcellarc.union hca').cellEulerSum_union_add_inter hcb' hL)
    rw [harca] at h1
    rw [harcb] at h2
    have h3 : cellEulerSum hL {ca} = 1 := by
      rw [cellEulerSum_of_finite hL (harca ▸ hcellarc.inter hca') (finite_singleton ca)]
      simp
    have h4 : cellEulerSum hL {cb, v} = 2 := by
      rw [cellEulerSum_of_finite hL (harcb ▸ (hcellarc.union hca').inter hcb') (toFinite _)]
      simp [Finset.card_pair hcbv]
    have h5 := (hcellarc.hasPLEulerChar hL).unique (h.hasPLEulerChar_arc hK₀ hN he)
    have h6 := hsegχ hcav hca'
    have h7 := hsegχ hcbv hcb'
    omega
  have hRconn : _root_.IsConnected (A ∩ D) := by
    rw [hR, ← union_assoc]
    have hseg : ∀ c : E, _root_.IsConnected (segment ℝ v c) := fun c ↦
      ⟨⟨v, left_mem_segment ℝ _ _⟩, (convex_segment v c).isPreconnected⟩
    exact (harc.union ⟨ca, hcaarc, right_mem_segment ℝ _ _⟩ (hseg ca)).union
      ⟨v, .inr (left_mem_segment ℝ _ _), left_mem_segment ℝ _ _⟩ (hseg cb)
  -- density from the two sides
  have hopen : ∀ {ρ ρ'}, ρ ⊆ q → ρ' ⊆ q → ρ.Nonempty → ¬ρ ⊆ ρ' → ∀ {z}, z ∈ openFace ρ →
      z ∉ convexHull ℝ (ρ' : Set E) := fun {ρ ρ'} hρ hρ' hne hnot z hz hz' ↦
    hnot (face_subset_of_mem (hfaces hρ hne) (hfaces hρ' (by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hz')) hz hz')
  have hAcl : A ∩ D ⊆ closure (A \ D) := fun y hy ↦ by
    refine closure_mono ?_ (mem_closure_openFace_neg h.finite h.subdivision h.ne_zero hσ hy.1.2
      hy.1.1.2)
    rintro z ⟨hzσ, hz⟩
    refine ⟨⟨⟨h.subdivision.space_eq ▸ openFace_subset_space hσ hzσ, le_of_lt hz⟩,
      openFace_subset_convexHull σ hzσ⟩, ?_⟩
    rintro (⟨hz', -⟩ | hzr)
    · exact not_lt.2 hz'.2 hz
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hzr
    refine hopen hσq (Finset.erase_subset j q) (Finset.insert_nonempty _ _) (fun h' ↦ ?_) hzσ hzj
    exact (Finset.mem_erase.1 (h' (show j ∈ σ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl <;> simp [σ]))).1 rfl
  have hDcl : A ∩ D ⊆ closure (D \ A) := by
    rw [hR]
    rintro y (hy | hy)
    · refine closure_mono ?_ (mem_closure_openFace_pos h.finite h.subdivision h.ne_zero hσ hy.2
        hy.1.2.ge)
      rintro z ⟨hzσ, hz⟩
      exact ⟨.inl ⟨⟨h.subdivision.space_eq ▸ openFace_subset_space hσ hzσ, le_of_lt hz⟩,
        openFace_subset_convexHull σ hzσ⟩, fun hzA ↦ not_lt.2 hzA.1.2 hz⟩
    · obtain ⟨j, hj, hjσ, hyj⟩ : ∃ j ∈ ({a, b, v} : Finset E), j ∈ σ ∧
          y ∈ convexHull ℝ ((q.erase j : Finset E) : Set E) := by
        rcases hy with hy | hy
        · exact ⟨b, by simp, by simp [σ], segment_subset_convexHull
            (Finset.mem_coe.2 (by simp [q, hbv.symm])) (Finset.mem_coe.2 (by simp [q, hab, hat]))
            (hsa hy).2⟩
        · exact ⟨a, by simp, by simp [σ], segment_subset_convexHull
            (Finset.mem_coe.2 (by simp [q, hav.symm]))
            (Finset.mem_coe.2 (by simp [q, hab.symm, hbt])) (hsb hy).2⟩
      have hne : (q.erase j).Nonempty :=
        ⟨x, Finset.mem_erase.2 ⟨fun h' ↦ by grind, Finset.mem_insert_of_mem hxt⟩⟩
      have hopen_sub : openFace (q.erase j) ⊆ D \ A := fun z hz ↦
        ⟨.inr (mem_biUnion hj (openFace_subset_convexHull _ hz)), fun hzA ↦
          hopen (Finset.erase_subset j q) hσq hne
            (fun h' ↦ by
              have := h' (Finset.mem_erase.2 ⟨fun h' ↦ by grind, Finset.mem_insert_of_mem hxt⟩ :
                x ∈ q.erase j)
              grind) hz hzA.2⟩
      refine closure_mono hopen_sub (mem_closure_iff.2 fun U hU hyU ↦ ?_)
      obtain ⟨z, hz, hzU⟩ := exists_mem_openFace_inter hyj hU hyU
      exact ⟨z, hzU, hz⟩
  have hXL : IsPLManifoldSet 3 L.space := hLs ▸ isPLManifoldSet_convexHull hind hsc
  have hχL := (isCellUnion_plBoundary hL hXL).hasPLEulerChar hL |>.unique hχ
  have hR2 : (A ∩ D).Nontrivial := hR ▸ harc2.mono subset_union_left
  have := (isPLCell_sphereParts hL hXL hA hD hAD hpre hχL hRconn hR2 hR0 hAcl hDcl).1
  rwa [hR] at this

omit hN in
/-- The rim of the level divides the boundary of the tetrahedron into two discs, one of them the
inner parts of the three triangles from the vertex. -/
theorem isPLCell_boundaryParts (ht : t ∈ baseTriangles K₀ v hK₀.finite)
    (hD : IsDisc (pieceSurface h.finite P v t)) :
    IsPLCell 1 (nonposSet K P ∩ sideUnion v t) (levelSet K P ∩ sideUnion v t) ∧
      IsPLCell 1 (nonnegSet K P ∩ plBoundary 3 (convexHull ℝ ((insert v t : Finset E) : Set E)))
        (levelSet K P ∩ sideUnion v t) := by
  classical
  obtain ⟨hs, hsc, hvt, htc⟩ := hK₀.tetrahedron ht
  obtain ⟨hRc, hR2, hRχ⟩ := (h.isPLCell_pieceLevel hK₀ ht hD).rim
  obtain ⟨L, hL, hLs, hn, hp, hl, hcells⟩ := h.exists_pieceSubdivision hK₀ ht
  set q := insert v t
  obtain ⟨hbd, hpre, hχ⟩ := plBoundary_convexHull (K₀.indep hs) hsc
  rw [← hLs] at hbd hpre hχ
  have hXL : IsPLManifoldSet 3 L.space := hLs ▸ isPLManifoldSet_convexHull (K₀.indep hs) hsc
  have hcb := isCellUnion_plBoundary hL hXL
  have hside : sideUnion v t ⊆ L.space := hLs ▸ sideUnion_subset v t
  have hbd' : plBoundary 3 L.space = convexHull ℝ (t : Set E) ∪ sideUnion v t := by
    rw [hbd, Finset.set_biUnion_insert, Finset.erase_insert hvt]
    congr 1
    refine iUnion₂_congr fun j hj ↦ ?_
    rw [Finset.erase_insert_of_ne fun h' : v = j ↦ hvt (h' ▸ hj)]
  set A := nonposSet K P ∩ sideUnion v t
  set D := nonnegSet K P ∩ plBoundary 3 L.space
  have hbase : ∀ y ∈ convexHull ℝ (t : Set E), 0 < vertexMap K P y := fun y hy ↦
    h.vertexMap_pos_of_mem hpos (K₀.down_closed hs (Finset.subset_insert v t)
      (Finset.card_pos.1 (by rw [htc]; norm_num))) hvt hy
  have hAD : A ∪ D = plBoundary 3 L.space := by
    ext y
    refine ⟨fun hy ↦ hy.elim (fun hy ↦ hbd'.superset (.inr hy.2)) (·.2), fun hy ↦ ?_⟩
    have hyK : y ∈ K.space := by
      rw [h.subdivision.space_eq]
      exact K₀.convexHull_subset_space hs (hLs ▸ hy.1)
    rcases lt_or_ge (vertexMap K P y) 0 with hlt | hge
    · refine .inl ⟨⟨hyK, hlt.le⟩, (hbd'.subset hy).resolve_left fun hyt ↦ ?_⟩
      exact (hbase y hyt).not_gt hlt
    · exact .inr ⟨⟨hyK, hge⟩, hy⟩
  have hsideCell : IsCellUnion L (sideUnion v t) := by
    refine ⟨hside, fun s hs' ⟨y, hys, hy⟩ ↦ ?_⟩
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
    have hsub : insert v (t.erase j) ⊆ q :=
      Finset.insert_subset_insert v (Finset.erase_subset j t)
    exact ((hcells _ (K₀.down_closed hs hsub (Finset.insert_nonempty _ _)) hsub).convexHull_subset
      s hs' ⟨y, hys, hyj⟩).trans (subset_biUnion_of_mem
        (u := fun j ↦ convexHull ℝ ((insert v (t.erase j) : Finset E) : Set E)) hj)
  have hA : IsCellUnion L A := by
    have := hn.inter hsideCell
    rwa [inter_assoc, inter_eq_self_of_subset_right hside] at this
  have hD' : IsCellUnion L D := by
    have := hp.inter hcb
    rwa [inter_assoc, inter_eq_self_of_subset_right
      (show plBoundary 3 L.space ⊆ L.space from fun _ hy ↦ hy.1)] at this
  have hR : A ∩ D = levelSet K P ∩ sideUnion v t := by
    ext y
    exact ⟨fun hy ↦ ⟨⟨hy.1.1.1, le_antisymm hy.1.1.2 hy.2.1.2⟩, hy.1.2⟩,
      fun hy ↦ ⟨⟨⟨hy.1.1, hy.1.2.le⟩, hy.2⟩, ⟨hy.1.1, hy.1.2.ge⟩, hbd'.superset (.inr hy.2)⟩⟩
  have hdense : ∀ y ∈ A ∩ D, y ∈ closure (A \ D) ∧ y ∈ closure (D \ A) := by
    intro y hy
    have hy0 := (hR.subset hy).1.2
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 (hR.subset hy).2
    have hσ : insert v (t.erase j) ∈ K₀.faces := K₀.down_closed hs
      (Finset.insert_subset_insert v (Finset.erase_subset j t)) (Finset.insert_nonempty _ _)
    have hmem : ∀ z ∈ openFace (insert v (t.erase j)), z ∈ K.space ∧ z ∈ sideUnion v t := fun z hz ↦
      ⟨h.subdivision.space_eq ▸ openFace_subset_space hσ hz,
        mem_biUnion hj (openFace_subset_convexHull _ hz)⟩
    constructor
    · refine closure_mono ?_ (mem_closure_openFace_neg h.finite h.subdivision h.ne_zero hσ hyj
        hy0.le)
      rintro z ⟨hzσ, hz⟩
      exact ⟨⟨⟨(hmem z hzσ).1, le_of_lt hz⟩, (hmem z hzσ).2⟩, fun hzD ↦ not_lt.2 hzD.1.2 hz⟩
    · refine closure_mono ?_ (mem_closure_openFace_pos h.finite h.subdivision h.ne_zero hσ hyj
        hy0.ge)
      rintro z ⟨hzσ, hz⟩
      exact ⟨⟨⟨(hmem z hzσ).1, le_of_lt hz⟩, hbd'.superset (.inr (hmem z hzσ).2)⟩,
        fun hzA ↦ not_lt.2 hzA.1.2 hz⟩
  have hχL := hcb.hasPLEulerChar hL |>.unique hχ
  have hR0 : cellEulerSum hL (A ∩ D) = 0 :=
    ((hA.inter hD').hasPLEulerChar hL).unique (hR.symm ▸ hRχ)
  have := (isPLCell_sphereParts hL hXL hA hD' hAD hpre hχL (hR.symm ▸ hRc) (hR.symm ▸ hR2) hR0
    (fun y hy ↦ (hdense y hy).1) fun y hy ↦ (hdense y hy).2)
  rwa [hR, show D = _ ∩ plBoundary 3 _ from rfl, hLs] at this

end IsSignedSubdivision

end Canon.Ends
