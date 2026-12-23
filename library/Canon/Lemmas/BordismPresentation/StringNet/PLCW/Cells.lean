/-
The cells of a cell decomposition are a PLCW decomposition.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Numbering
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Corners

/-!
# The cells of a cell decomposition

The points, the open edges and the open 2-cells of a cell decomposition drawn on a surface are a
PLCW decomposition.

## Main definitions

* `BordismPresentation.StringNets.toPolygons`: the polygons of a cell decomposition.
* `BordismPresentation.StringNets.sideDart`: the darts of their sides.

## Main results

* `BordismPresentation.StringNets.isPLCWDecomposition`: the PLCW decomposition of a cell
  decomposition.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} (Δ : CellDecomposition σ M base)

/-- The path of a dart runs along an open edge. -/
theorem isEdgePath_arc (d : D) :
    IsEdgePath (range Δ.point) (Δ.arc d '' Ioo (0 : ℝ) 1) (Δ.arc d) where
  isPLPath := Δ.isPLPath d
  injOn := Δ.arc_injOn d
  image_eq := rfl
  zero_mem := ⟨_, (Δ.arc_zero d).symm⟩
  one_mem := by
    have := Δ.arc_flip d 0 ⟨le_rfl, zero_le_one⟩
    rw [sub_zero] at this
    exact ⟨_, ((Δ.arc_zero _).symm.trans this)⟩

/-- The two darts of an edge run along one open edge. -/
theorem image_arc_flip (d : D) :
    Δ.arc (M.flip d) '' Ioo (0 : ℝ) 1 = Δ.arc d '' Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm ?_ ?_
  · rintro - ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩,
      (Δ.arc_flip d t (Ioo_subset_Icc_self ht)).symm⟩
  · rintro - ⟨t, ht, rfl⟩
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    rw [Δ.arc_flip d _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel]

/-- The polygon of a face. -/
theorem isCellMap_cell (f : F) : IsCellMap (range Δ.point) (range fun d => Δ.arc d '' Ioo (0 : ℝ) 1)
    (Δ.cell f '' openUnitSquare) (_root_.StringNet.walk M (base.1 f)).length (Δ.cell f) where
  pos := length_walk_pos (base := base) f
  isPLMap := Δ.isPLMap_cell f
  injOn := Δ.cell_injOn f
  image_eq := rfl
  exists_edge j := ⟨_, mem_range_self _, (isEdgePath_arc Δ _).congr fun t ht => Δ.cell_rim f j t ht⟩

/-- **The cells of a cell decomposition** are a PLCW decomposition. -/
theorem isPLCWDecomposition : IsPLCWDecomposition (range Δ.point)
    (range fun d => Δ.arc d '' Ioo (0 : ℝ) 1) (range fun f => Δ.cell f '' openUnitSquare) where
  finite_vertices := by
    have : Finite V := Finite.of_surjective _ M.vert_surjective
    exact finite_range _
  finite_edges := finite_range _
  finite_cells := by
    have : Finite F := Finite.of_surjective _ M.face_surjective
    exact finite_range _
  exists_path := by
    rintro - ⟨d, rfl⟩
    exact ⟨_, isEdgePath_arc Δ d⟩
  exists_map := by
    rintro - ⟨f, rfl⟩
    exact ⟨_, _, isCellMap_cell Δ f⟩
  existsUnique x := by
    have hpa : ∀ v d, ∀ t ∈ Ioo (0 : ℝ) 1, Δ.point v ≠ Δ.arc d t := fun v d t ht e =>
      Δ.arc_notMem d t ht ⟨v, e⟩
    have hpc : ∀ v f, ∀ z ∈ openUnitSquare, Δ.point v ≠ Δ.cell f z := fun v f z hz e =>
      Δ.cell_notMem f z hz (.inl ⟨v, e⟩)
    have hac : ∀ d, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ f, ∀ z ∈ openUnitSquare, Δ.arc d t ≠ Δ.cell f z :=
      fun d t ht f z hz e => Δ.cell_notMem f z hz
        (.inr (mem_iUnion.2 ⟨d, t, Ioo_subset_Icc_self ht, e⟩))
    refine existsUnique_of_exists_of_unique ?_ ?_
    · rcases Δ.cover x with (h | h) | h
      · exact ⟨.inl ⟨x, h⟩, rfl⟩
      · obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
        rcases ht.1.eq_or_lt with rfl | h0
        · exact ⟨.inl ⟨_, (isEdgePath_arc Δ d).zero_mem⟩, rfl⟩
        rcases ht.2.eq_or_lt with rfl | h1
        · exact ⟨.inl ⟨_, (isEdgePath_arc Δ d).one_mem⟩, rfl⟩
        · exact ⟨.inr (.inl ⟨_, mem_range_self d⟩), mem_image_of_mem _ ⟨h0, h1⟩⟩
      · obtain ⟨f, h⟩ := mem_iUnion.1 h
        exact ⟨.inr (.inr ⟨_, mem_range_self f⟩), h⟩
    · rintro (⟨-, v, rfl⟩ | ⟨-, d, rfl⟩ | ⟨-, f, rfl⟩)
        (⟨-, v', rfl⟩ | ⟨-, d', rfl⟩ | ⟨-, f', rfl⟩) h h'
      · exact congrArg Sum.inl (Subtype.ext (h.symm.trans h'))
      · obtain ⟨t, ht, rfl⟩ := h'
        exact absurd h.symm (hpa _ _ t ht)
      · obtain ⟨z, hz, rfl⟩ := h'
        exact absurd h.symm (hpc _ _ z hz)
      · obtain ⟨t, ht, rfl⟩ := h
        exact absurd h'.symm (hpa _ _ t ht)
      · obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨t', ht', e⟩ := h'
        refine congrArg (Sum.inr ∘ Sum.inl) (Subtype.ext ?_)
        have he : M.edge d = M.edge d' := by
          by_contra hne
          exact Δ.arc_disjoint d d' hne t ht t' ht' e.symm
        rcases (M.edge_eq_iff d d').1 he with rfl | rfl
        · rfl
        · exact (image_arc_flip Δ d).symm
      · obtain ⟨t, ht, rfl⟩ := h
        obtain ⟨z, hz, e⟩ := h'
        exact absurd e.symm (hac d t ht f' z hz)
      · obtain ⟨z, hz, rfl⟩ := h
        exact absurd h'.symm (hpc _ _ z hz)
      · obtain ⟨t, ht, rfl⟩ := h'
        obtain ⟨z, hz, e⟩ := h
        exact absurd e.symm (hac d' t ht f z hz)
      · obtain ⟨z, hz, rfl⟩ := h
        obtain ⟨z', hz', e⟩ := h'
        refine congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext ?_)
        by_contra hne
        exact Δ.cell_disjoint f f' (fun h => hne (by rw [h])) z hz z' hz' e.symm

/-- The polygons of a cell decomposition. -/
noncomputable def toPolygons : Polygons σ (range Δ.point)
    (range fun d => Δ.arc d '' Ioo (0 : ℝ) 1) (range fun f => Δ.cell f '' openUnitSquare) where
  isPLCW := isPLCWDecomposition Δ
  sides c := (_root_.StringNet.walk M (base.1 c.2.choose)).length
  map c := Δ.cell c.2.choose
  isCellMap c := by
    have := isCellMap_cell Δ c.2.choose
    rwa [show Δ.cell c.2.choose '' openUnitSquare = c.1 from c.2.choose_spec] at this
  positive c := Δ.cell_positive _

/-- The dart of a side. -/
noncomputable def sideDart (s : (toPolygons Δ).Side) : D :=
  (_root_.StringNet.walk M (base.1 s.1.2.choose)).get s.2

theorem path_toPolygons (s : (toPolygons Δ).Side) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (toPolygons Δ).path s t = Δ.arc (sideDart Δ s) t :=
  Δ.cell_rim s.1.2.choose s.2 t ht

theorem face_sideDart (s : (toPolygons Δ).Side) : M.face (sideDart Δ s) = s.1.2.choose :=
  face_side (base := base) _ s.2

theorem bijective_sideDart : Function.Bijective (sideDart Δ) := by
  constructor
  · rintro ⟨c, j⟩ ⟨c', j'⟩ h
    have h1 : c.2.choose = c'.2.choose := by
      have := congrArg M.face h
      rwa [face_sideDart, face_sideDart] at this
    obtain rfl : c = c' := Subtype.ext (c.2.choose_spec.symm.trans
      ((congrArg (fun f => Δ.cell f '' openUnitSquare) h1).trans c'.2.choose_spec))
    exact congrArg (Sigma.mk c) (side_injective (base := base) _ h)
  · intro d
    let c : range fun f => Δ.cell f '' openUnitSquare := ⟨_, mem_range_self (M.face d)⟩
    have hc : M.face d = c.2.choose := by
      by_contra hne
      have hz : (⟨1 / 2, 1 / 2⟩ : ℂ) ∈ openUnitSquare := by constructor <;> constructor <;> norm_num
      have h : Δ.cell c.2.choose '' openUnitSquare = Δ.cell (M.face d) '' openUnitSquare :=
        c.2.choose_spec
      obtain ⟨z', hz', e⟩ := h.subset (mem_image_of_mem _ hz)
      exact Δ.cell_disjoint _ _ hne z' hz' _ hz e
    obtain ⟨j, hj⟩ := List.mem_iff_get.1
      ((_root_.StringNet.mem_walk_base_iff M base.2 c.2.choose d).2 hc)
    exact ⟨⟨c, j⟩, hj⟩

theorem sideDart_next (s : (toPolygons Δ).Side) :
    sideDart Δ ((toPolygons Δ).next s) = nextDart M (sideDart Δ s) := by
  have h : ∀ (x : D) (i : Fin (_root_.StringNet.walk M x).length),
      (_root_.StringNet.walk M x).get i = (⇑(M.rot⁻¹ * M.flip))^[i] x := fun x i => by
    simp [List.getElem_iterate]
  obtain ⟨c, j⟩ := s
  refine (h _ _).trans (Eq.trans ?_ (congrArg (nextDart M) (h _ _)).symm)
  have h1 : ((finRotate ((toPolygons Δ).sides c) j : ℕ)) =
      (j + 1) % Function.minimalPeriod (M.rot⁻¹ * M.flip) (base.1 c.2.choose) :=
    (val_finRotate j).trans (by simp [toPolygons])
  change (⇑(M.rot⁻¹ * M.flip))^[(finRotate ((toPolygons Δ).sides c) j : ℕ)] _ = _
  rw [h1]
  exact Function.iterate_mod_minimalPeriod_eq.trans (Function.iterate_succ_apply' _ _ _)

/-- The sides along one edge are its two darts. -/
theorem sideDart_of_edge_eq {s s' : (toPolygons Δ).Side}
    (h : (toPolygons Δ).edge s' = (toPolygons Δ).edge s) :
    s' = s ∨ sideDart Δ s' = M.flip (sideDart Δ s) := by
  have h1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h2 := ((toPolygons Δ).map_rim_mem s' (Ioo_subset_Icc_self h1)).2 h1
  rw [h, Polygons.edge_eq, path_toPolygons Δ s' (Ioo_subset_Icc_self h1)] at h2
  obtain ⟨t, ht, e⟩ := h2
  rw [path_toPolygons Δ s (Ioo_subset_Icc_self ht)] at e
  have he : M.edge (sideDart Δ s) = M.edge (sideDart Δ s') := by
    by_contra hne
    exact Δ.arc_disjoint _ _ hne t ht _ h1 e
  exact ((M.edge_eq_iff _ _).1 he).imp_left fun h => (bijective_sideDart Δ).1 h

theorem isMatched_toPolygons : (toPolygons Δ).IsMatched := fun s s' h =>
  (sideDart_of_edge_eq Δ h).imp_right fun h t ht => by
    rw [path_toPolygons Δ s' ht, h, Δ.arc_flip _ t ht,
      path_toPolygons Δ s ⟨by linarith [ht.2], by linarith [ht.1]⟩]

theorem sideDart_flip [T2Space S] (s : (toPolygons Δ).Side) :
    sideDart Δ ((toPolygons Δ).flip s) = M.flip (sideDart Δ s) :=
  (sideDart_of_edge_eq Δ ((toPolygons Δ).edge_flip s)).resolve_left ((toPolygons Δ).flip_ne s)

end BordismPresentation.StringNets
