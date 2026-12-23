/-
Decompositions of a surface with the cells of a triangulation.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Refinement
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Rigid
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Cells
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Transition
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Triangulation

/-!
# Simplicial decompositions of a surface

A cell decomposition of an oriented surface is simplicial when its cells are the simplices of a
triangulation.  Its darts are then the ordered edges of the triangulation, and three of them run
around every triangle.

## Main definitions

* `BordismPresentation.StringNets.IsSimplicial`
* `BordismPresentation.StringNets.IsSimplicial.vertex`: the vertex of the triangulation at which a
  dart starts.

## Main results

* `BordismPresentation.StringNets.IsSimplicial.eq_of_vertex_eq`,
  `BordismPresentation.StringNets.IsSimplicial.exists_dart`: the darts are the ordered edges.
* `BordismPresentation.StringNets.IsSimplicial.next_next_next`: the sides of a triangle.
-/

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- The cells of the decomposition `Δ` are the simplices of the triangulation `Q`. -/
structure IsSimplicial (Q : TriangulationB S) (Δ : CellDecomposition σ M base) : Prop where
  isPLMap : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph
  exists_vertex : ∀ v, ∃ i, Δ.point v ∈ Q.inside {i}
  exists_edge : ∀ d, ∃ s ∈ Q.faces, s.card = 2 ∧ Δ.arc d '' Ioo (0 : ℝ) 1 = Q.inside s
  exists_triangle : ∀ f, ∃ s ∈ Q.faces, s.card = 3 ∧ Δ.cell f '' openUnitSquare = Q.inside s

namespace IsSimplicial

variable {Q : TriangulationB S} {Δ : CellDecomposition σ M base} (h : IsSimplicial Q Δ)

/-- The vertex of the triangulation at which a dart starts. -/
noncomputable def vertex (d : D) : Fin Q.numVertices :=
  (h.exists_vertex (M.vert d)).choose

theorem point_mem_inside (d : D) : Δ.point (M.vert d) ∈ Q.inside {h.vertex d} :=
  (h.exists_vertex (M.vert d)).choose_spec

theorem vertex_eq_iff {d d' : D} : h.vertex d = h.vertex d' ↔ M.vert d = M.vert d' := by
  refine ⟨fun e => Δ.point_injective ?_, fun e => Finset.singleton_injective
    (TriangulationB.eq_of_mem_inside (h.point_mem_inside d) (e ▸ h.point_mem_inside d'))⟩
  exact TriangulationB.subsingleton_inside_singleton _ (h.point_mem_inside d)
    (e ▸ h.point_mem_inside d')

theorem vertex_eq {d : D} {i : Fin Q.numVertices} (hi : Δ.point (M.vert d) ∈ Q.inside {i}) :
    h.vertex d = i :=
  Finset.singleton_injective (TriangulationB.eq_of_mem_inside (h.point_mem_inside d) hi)

theorem vertex_next (d : D) : h.vertex (nextDart M d) = h.vertex (M.flip d) :=
  h.vertex_eq_iff.2 (vert_nextDart M d)

variable [T2Space S]

/-- A dart runs along the edge between two different vertices. -/
theorem arc_image_eq (d : D) : h.vertex d ≠ h.vertex (M.flip d) ∧
    {h.vertex d, h.vertex (M.flip d)} ∈ Q.faces ∧
      Δ.arc d '' Ioo (0 : ℝ) 1 = Q.inside {h.vertex d, h.vertex (M.flip d)} := by
  obtain ⟨s, hs, hcard, he⟩ := h.exists_edge d
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hcard
  obtain ⟨c, hc⟩ := TriangulationB.exists_isTriangle hab hs
  have hP v : Δ.point v ∈ ⋃ i, Q.inside {i} := mem_iUnion.2 (h.exists_vertex v)
  have hδ : IsEdgePath (⋃ i, Q.inside {i}) (Q.inside {a, b}) (Δ.arc d) :=
    ⟨Δ.isPLPath d, Δ.arc_injOn d, he, Δ.arc_zero d ▸ hP _, arc_one Δ d ▸ hP _⟩
  have hd := (TriangulationB.isPLCWDecomposition h.isPLMap).disjoint_edge
    (mem_image_of_mem _ ⟨hs, hcard⟩)
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨θ, hθ, e | e⟩ := IsEdgePath.exists_isPLTimeChange hd
    (TriangulationB.isEdgePath_triangleMap h.isPLMap hc) hδ
  · have h0 := e 0 hI0
    have h1 := e 1 hI1
    rw [Δ.arc_zero, hθ.zero] at h0
    rw [arc_one, hθ.one] at h1
    rw [h.vertex_eq (h0 ▸ TriangulationB.triangleMap_zero_mem hc),
      h.vertex_eq (h1 ▸ TriangulationB.triangleMap_one_mem hc)]
    exact ⟨hab, hs, he⟩
  · have h0 := e 0 hI0
    have h1 := e 1 hI1
    rw [Δ.arc_zero, hθ.zero, sub_zero] at h0
    rw [arc_one, hθ.one, sub_self] at h1
    rw [h.vertex_eq (h0 ▸ TriangulationB.triangleMap_one_mem hc),
      h.vertex_eq (h1 ▸ TriangulationB.triangleMap_zero_mem hc), Finset.pair_comm]
    exact ⟨hab.symm, hs, he⟩

theorem vertex_ne (d : D) : h.vertex d ≠ h.vertex (M.flip d) :=
  (h.arc_image_eq d).1

/-- A dart is determined by its ends. -/
theorem eq_of_vertex_eq {d d' : D} (h₀ : h.vertex d = h.vertex d')
    (h₁ : h.vertex (M.flip d) = h.vertex (M.flip d')) : d = d' := by
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have he : Δ.arc d '' Ioo 0 1 = Δ.arc d' '' Ioo 0 1 := by
    rw [(h.arc_image_eq d).2.2, (h.arc_image_eq d').2.2, h₀, h₁]
  obtain ⟨t, ht, e⟩ := he.subset (mem_image_of_mem _ hm)
  by_contra hne
  rcases (M.edge_eq_iff d d').1 (by_contra fun hne => Δ.arc_disjoint d d' hne _ hm t ht e.symm)
    with h₂ | h₂
  · exact hne h₂.symm
  · exact h.vertex_ne d (h₀.trans (congrArg h.vertex h₂))

/-- The point `x` inside a simplex of the triangulation is in the cell of the same dimension. -/
theorem mem_of_card {s : Finset (Fin Q.numVertices)} {x : S} (hx : x ∈ Q.inside s) :
    s.card = 1 ∨ (∃ d, s = {h.vertex d, h.vertex (M.flip d)}) ∨
      ∃ f, s.card = 3 ∧ Δ.cell f '' openUnitSquare = Q.inside s := by
  rcases (isPLCWDecomposition Δ).mem_or x with ⟨v, rfl⟩ | ⟨_, ⟨d, rfl⟩, hd⟩ | ⟨_, ⟨f, rfl⟩, hf⟩
  · obtain ⟨i, hi⟩ := h.exists_vertex v
    exact .inl (TriangulationB.eq_of_mem_inside hx hi ▸ Finset.card_singleton i)
  · exact .inr (.inl ⟨d, TriangulationB.eq_of_mem_inside hx ((h.arc_image_eq d).2.2 ▸ hd)⟩)
  · obtain ⟨t, -, ht, e⟩ := h.exists_triangle f
    obtain rfl := TriangulationB.eq_of_mem_inside hx (e.subset hf)
    exact .inr (.inr ⟨f, ht, e⟩)

/-- Every ordered edge of the triangulation is a dart. -/
theorem exists_dart {i j : Fin Q.numVertices} (hij : i ≠ j) (he : {i, j} ∈ Q.faces) :
    ∃ d, h.vertex d = i ∧ h.vertex (M.flip d) = j := by
  obtain ⟨c, hc⟩ := TriangulationB.exists_isTriangle hij he
  have hm : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hcard := Finset.card_pair hij
  obtain h1 | ⟨d, hd⟩ | ⟨f, h3, -⟩ := h.mem_of_card
    ((TriangulationB.isEdgePath_triangleMap h.isPLMap hc).image_eq.subset (mem_image_of_mem _ hm))
  · omega
  · have h₀ := hd.superset (Finset.mem_insert_self _ _)
    have h₁ := hd.superset (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hne := h.vertex_ne d
    rw [Finset.mem_insert, Finset.mem_singleton] at h₀ h₁
    rcases h₀ with h₀ | h₀
    · exact ⟨d, h₀, h₁.resolve_left fun e => hne (h₀.trans e.symm)⟩
    · exact ⟨M.flip d, h₁.resolve_right fun e => hne (h₀.trans e.symm), by rw [M.flip_flip, h₀]⟩
  · omega

/-- The corners of the triangle to the left of a dart. -/
theorem vertex_mem {f : F} {s : Finset (Fin Q.numVertices)}
    (hs : Δ.cell f '' openUnitSquare = Q.inside s) {d : D} (hd : M.face d = f) :
    h.vertex d ∈ s := by
  have hc : IsClosed {x | ∀ i, i ∉ s → Q.coord x i = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq (Q.continuous_coord i) continuous_const
  have hx := arc_mem_cell Δ d (left_mem_Icc.2 zero_le_one)
  rw [Δ.arc_zero, hd, cell_image_eq_closure, hs] at hx
  have hsub : Q.inside s ⊆ {x | ∀ i, i ∉ s → Q.coord x i = 0} := fun x hx i hi =>
    by_contra fun h0 => hi ((hx i).1 h0)
  have h0 := closure_minimal hsub hc hx
  by_contra hi
  exact (h.point_mem_inside d _).2 (Finset.mem_singleton_self _) (h0 _ hi)

/-- The next side of a triangle does not run back. -/
theorem vertex_flip_next_ne (d : D) : h.vertex (M.flip (nextDart M d)) ≠ h.vertex d := by
  intro e
  have hfix : M.rot (M.flip d) = M.flip d := by
    have : nextDart M d = M.flip d := h.eq_of_vertex_eq (h.vertex_next d) (by rw [M.flip_flip, e])
    rwa [nextDart, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, eq_comm] at this
  obtain ⟨s, hs, hcard, hf⟩ := h.exists_triangle (M.face d)
  have h₁ := h.vertex_mem hf (face_nextDart M d)
  rw [h.vertex_next] at h₁
  obtain ⟨w, hw, hw'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({h.vertex d, h.vertex (M.flip d)} : Finset _).card < s.card by
      rw [hcard, Finset.card_pair (h.vertex_ne d)]; norm_num)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
  obtain ⟨x, hx, hx'⟩ := h.exists_dart (Ne.symm hw'.2) (Q.down_closed s hs _
    (Finset.insert_subset h₁ (Finset.singleton_subset_iff.2 hw)) (Finset.insert_nonempty _ _))
  have hxd : M.flip d = x :=
    ((M.vert_eq_iff _ _).1 (h.vertex_eq_iff.1 hx.symm)).eq_of_left hfix
  exact hw'.1 (by rw [← hx', ← hxd, M.flip_flip])

/-- The triangle to the left of a dart. -/
theorem cell_image_eq (d : D) :
    Q.IsTriangle (h.vertex d) (h.vertex (M.flip d)) (h.vertex (M.flip (nextDart M d))) ∧
      Δ.cell (M.face d) '' openUnitSquare =
        Q.inside {h.vertex d, h.vertex (M.flip d), h.vertex (M.flip (nextDart M d))} := by
  obtain ⟨s, hs, hcard, hf⟩ := h.exists_triangle (M.face d)
  have h₀ := h.vertex_ne d
  have h₁ := h.vertex_ne (nextDart M d)
  rw [h.vertex_next] at h₁
  have h₂ := h.vertex_flip_next_ne d
  have hsub : {h.vertex d, h.vertex (M.flip d), h.vertex (M.flip (nextDart M d))} ⊆ s := by
    refine Finset.insert_subset (h.vertex_mem hf rfl) (Finset.insert_subset ?_
      (Finset.singleton_subset_iff.2 ?_))
    · exact h.vertex_next d ▸ h.vertex_mem hf (face_nextDart M d)
    · rw [← h.vertex_next]
      exact h.vertex_mem hf ((face_nextDart M _).trans (face_nextDart M d))
  have he := Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard, Finset.card_eq_three.2 ⟨_, _, _, h₀, h₂.symm, h₁, rfl⟩])
  exact ⟨⟨h₀, h₂.symm, h₁, he ▸ hs⟩, he ▸ hf⟩

/-- The triangle of the triangulation determines the 2-cell. -/
theorem face_eq_iff {d d' : D} : M.face d = M.face d' ↔
    ({h.vertex d, h.vertex (M.flip d), h.vertex (M.flip (nextDart M d))} : Finset _) =
      {h.vertex d', h.vertex (M.flip d'), h.vertex (M.flip (nextDart M d'))} := by
  have hz : (1 / 2 + 1 / 2 * Complex.I : ℂ) ∈ openUnitSquare := by
    constructor <;> norm_num
  have h₀ := (h.cell_image_eq d).2
  have h₁ := (h.cell_image_eq d').2
  refine ⟨fun e => ?_, fun e => by_contra fun hne => ?_⟩
  · rw [← e, h₀] at h₁
    exact TriangulationB.eq_of_mem_inside (h₀.subset (mem_image_of_mem _ hz))
      (h₁.subset (h₀.subset (mem_image_of_mem _ hz)))
  · obtain ⟨z, hz', e'⟩ := (h₀.trans ((congrArg Q.inside e).trans h₁.symm)).subset
      (mem_image_of_mem _ hz)
    exact Δ.cell_disjoint _ _ hne _ hz _ hz' e'.symm

/-- Three darts run around a triangle. -/
theorem vertex_flip_next_next (d : D) :
    h.vertex (M.flip (nextDart M (nextDart M d))) = h.vertex d := by
  have hs := (h.cell_image_eq d).2
  have hm := h.vertex_mem hs ((face_nextDart M (nextDart M (nextDart M d))).trans
    ((face_nextDart M _).trans (face_nextDart M d)))
  rw [h.vertex_next] at hm
  have h₁ := h.vertex_ne (nextDart M (nextDart M d))
  have h₂ := h.vertex_flip_next_ne (nextDart M d)
  rw [h.vertex_next] at h₁ h₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  exact hm.resolve_right fun hm => hm.elim h₂ (Ne.symm h₁)

include h in
theorem next_next_next (d : D) : nextDart M (nextDart M (nextDart M d)) = d := by
  refine h.eq_of_vertex_eq ?_ ?_
  · rw [h.vertex_next, h.vertex_flip_next_next]
  · rw [h.vertex_flip_next_next, h.vertex_next]

/-- Every triangle of the triangulation lies to the left of a dart. -/
theorem exists_walk {a b c : Fin Q.numVertices} (ht : Q.IsTriangle a b c) :
    (∃ d, h.vertex d = a ∧ h.vertex (M.flip d) = b ∧ h.vertex (M.flip (nextDart M d)) = c) ∨
      ∃ d, h.vertex d = c ∧ h.vertex (M.flip d) = b ∧ h.vertex (M.flip (nextDart M d)) = a := by
  have hq : (!₂[1 / 4, 1 / 4] : EuclideanSpace ℝ (Fin 2)) ∈ TriangulationB.cornerTriangle := by
    refine ⟨?_, ?_, ?_⟩ <;> simp
    norm_num
  have hx : Q.triangleMap a b c !₂[1 / 4, 1 / 4] ∈ Q.inside {a, b, c} := by
    refine (TriangulationB.triangleMap_mem_inside_iff ht hq subset_rfl).2 ⟨?_, ?_, ?_⟩ <;> simp
    norm_num
  have hcard : ({a, b, c} : Finset (Fin Q.numVertices)).card = 3 :=
    Finset.card_eq_three.2 ⟨a, b, c, ht.ne_ab, ht.ne_ac, ht.ne_bc, rfl⟩
  obtain h1 | ⟨d, hd⟩ | ⟨f, -, hf⟩ := h.mem_of_card hx
  · omega
  · have := Finset.card_pair (h.vertex_ne d)
    rw [← hd] at this
    omega
  obtain ⟨d, rfl⟩ := M.face_surjective f
  have key (d' : D) (hd' : M.face d' = M.face d) :
      ({a, b, c} : Finset (Fin Q.numVertices)) =
        {h.vertex d', h.vertex (M.flip d'), h.vertex (M.flip (nextDart M d'))} :=
    TriangulationB.eq_of_mem_inside hx ((h.cell_image_eq d').2.subset (hd' ▸ hf.superset hx))
  -- the dart that starts at the first corner
  obtain ⟨e, he, hea⟩ : ∃ e, M.face e = M.face d ∧ h.vertex e = a := by
    have ha := (key d rfl).subset (Finset.mem_insert_self _ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha | ha
    · exact ⟨d, rfl, ha.symm⟩
    · exact ⟨nextDart M d, face_nextDart M d, by rw [h.vertex_next, ha]⟩
    · exact ⟨nextDart M (nextDart M d), (face_nextDart M _).trans (face_nextDart M d), by
        rw [h.vertex_next, ha]⟩
  have hb := (key e he).subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hc := (key e he).subset (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  simp only [Finset.mem_insert, Finset.mem_singleton, hea] at hb hc
  have h₁ := ht.ne_ab
  have h₂ := ht.ne_ac
  have h₃ := ht.ne_bc
  rcases hb with hb | hb | hb
  · exact absurd hb.symm h₁
  · exact .inl ⟨e, hea, hb.symm, ((hc.resolve_left h₂.symm).resolve_left fun hc =>
      h₃ (hb.trans hc.symm)).symm⟩
  · refine .inr ⟨nextDart M e, ?_, hb.symm, by rw [h.vertex_flip_next_next, hea]⟩
    rw [h.vertex_next]
    exact ((hc.resolve_left h₂.symm).resolve_right fun hc => h₃ (hb.trans hc.symm)).symm

end IsSimplicial

end BordismPresentation.StringNets
