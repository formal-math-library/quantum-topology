/-
Decompositions of a surface whose 2-cells lie in the triangles of a triangulation.
-/
import Canon.Lemmas.BordismPresentation.StringNet.PLCW.Simplicial

/-!
# Decompositions carried by a triangulation

A cell decomposition of an oriented surface is simplicial as soon as every 2-cell lies in the closed
triangle to which it belongs combinatorially: nothing need be known about the way in which the cell
is drawn there.

## Main definitions

* `BordismPresentation.StringNets.IsTriangleMap`: the combinatorial map of a triangulation.

## Main results

* `BordismPresentation.StringNets.IsTriangleMap.isSimplicial`
-/

namespace TriangulationB

open Set

variable {X : Type*} [TopologicalSpace X] {Q : TriangulationB X}

/-- A point is in a closed simplex when its coordinates vanish at the other vertices. -/
theorem mem_simplex_iff_coord {s : Finset (Fin Q.numVertices)} {x : X} :
    x ∈ Q.simplex s ↔ ∀ i, i ∉ s → Q.coord x i = 0 := by
  obtain ⟨y, rfl⟩ := Q.toHomeomorph.surjective x
  rw [simplex, Q.toHomeomorph.injective.mem_set_image]
  simp only [coord, Q.toHomeomorph.symm_apply_apply]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 y.2
  exact hy.1

/-- A point whose coordinates vanish at all the other vertices is a vertex. -/
theorem mem_inside_singleton {i : Fin Q.numVertices} {x : X} (h : ∀ j, j ≠ i → Q.coord x j = 0) :
    x ∈ Q.inside {i} := by
  intro j
  rw [Finset.mem_singleton]
  refine ⟨fun h0 => by_contra fun hj => h0 (h j hj), ?_⟩
  rintro rfl h0
  refine zero_ne_one ((Finset.sum_eq_zero fun i _ => ?_).symm.trans (Q.sum_coord x))
  by_cases hi : i = j
  · exact hi ▸ h0
  · exact h i hi

/-- Two vertices at which one point has nonzero coordinates span a simplex with an inner point. -/
theorem nonempty_inside_pair {i j : Fin Q.numVertices} {x : X} (hi : Q.coord x i ≠ 0)
    (hj : Q.coord x j ≠ 0) : (Q.inside {i, j}).Nonempty := by
  have hc : ∀ z k, Q.coord (Q.toHomeomorph z) k = z.1 k := fun z k => by
    simp only [coord, Q.toHomeomorph.symm_apply_apply]
  obtain ⟨y, rfl⟩ := Q.toHomeomorph.surjective x
  rw [hc] at hi hj
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 y.2
  obtain ⟨w, hw⟩ : ∃ w : Fin Q.numVertices → ℝ, ∀ k, w k =
      (if k = i then (1 / 2 : ℝ) else 0) + (if k = j then (1 / 2 : ℝ) else 0) :=
    ⟨_, fun _ => rfl⟩
  have h0 : ∀ k, 0 ≤ w k := fun k => by
    rw [hw]
    split_ifs <;> norm_num
  have h1 : ∑ k, w k = 1 := by
    simp only [hw, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num
  have h2 : ∀ k, k ∉ t → w k = 0 := fun k hk => by
    have hy0 := hy.2 k hk
    have hki : k ≠ i := by
      rintro rfl
      exact hi hy0
    have hkj : k ≠ j := by
      rintro rfl
      exact hj hy0
    rw [hw, if_neg hki, if_neg hkj, add_zero]
  have h3 : ∀ k, w k ≠ 0 ↔ k ∈ ({i, j} : Finset (Fin Q.numVertices)) := fun k => by
    rw [hw, Finset.mem_insert, Finset.mem_singleton]
    split_ifs with e₁ e₂ e₂ <;> norm_num [e₁, e₂]
  refine ⟨Q.toHomeomorph ⟨w, mem_iUnion₂.2 ⟨t, ht, ⟨h0, h1⟩, h2⟩⟩, ?_⟩
  intro k
  change Q.coord _ k ≠ 0 ↔ _
  rw [hc]
  exact h3 k

/-- Every vertex of a triangulated surface is on an edge, as it is not an isolated point. -/
theorem exists_inside_pair [ChartedSpace ℂ X] {i : Fin Q.numVertices} {x : X}
    (hx : x ∈ Q.inside {i}) : ∃ j, i ≠ j ∧ (Q.inside {i, j}).Nonempty := by
  have hv := Q.toHomeomorph.symm.continuous.subtype_val
  have hcont : Continuous fun y => Q.coord y i := continuous_pi_iff.1 hv i
  have hU : ∀ᶠ y in nhds x, Q.coord y i ≠ 0 :=
    hcont.continuousAt.eventually_ne ((hx i).2 (Finset.mem_singleton_self i))
  obtain ⟨y, hy, hyx⟩ : ∃ y, Q.coord y i ≠ 0 ∧ y ≠ x := by
    by_contra! hno
    have h0 : ∀ᶠ y in nhds x, y = x := hU.mono hno
    have h1 : ∀ᶠ w in nhds (chartAt ℂ x x), w = chartAt ℂ x x := by
      rw [← (chartAt ℂ x).map_nhds_eq (mem_chart_source ℂ x), Filter.eventually_map]
      exact h0.mono fun y hy => by rw [hy]
    have h2 : ∀ᶠ w in nhdsWithin (chartAt ℂ x x) {chartAt ℂ x x}ᶜ, w = chartAt ℂ x x :=
      h1.filter_mono nhdsWithin_le_nhds
    obtain ⟨w, hw, hw'⟩ := (h2.and eventually_mem_nhdsWithin).exists
    exact mem_compl_singleton_iff.1 hw' hw
  obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ Q.coord y j ≠ 0 := by
    by_contra! hno
    exact hyx (subsingleton_inside_singleton _ (mem_inside_singleton hno) hx)
  exact ⟨j, hji.symm, nonempty_inside_pair hy hj⟩

end TriangulationB

namespace BordismPresentation.StringNets

open Set BordismPresentation.StringNet
open scoped Manifold

universe s t

section Combinatorial

variable {S : Type s} [TopologicalSpace S] {D V E F : Type t} [Finite D]
  {M : CombinatorialMapB D V E F} {Q : TriangulationB S} {a c : D → Fin Q.numVertices}

/-- The darts of the combinatorial map `M` are the ordered edges of the triangulation `Q`, and its
faces are the triangles.  The dart `x` starts at `a x`, and `c x` is the third corner of the
triangle on its left. -/
structure IsTriangleMap (M : CombinatorialMapB D V E F) (Q : TriangulationB S)
    (a c : D → Fin Q.numVertices) : Prop where
  isTriangle : ∀ x, Q.IsTriangle (a x) (a (M.flip x)) (c x)
  next : ∀ x, a (nextDart M x) = a (M.flip x)
  flip_next : ∀ x, a (M.flip (nextDart M x)) = c x
  third_next : ∀ x, c (nextDart M x) = a x
  third_flip : ∀ x, c (M.flip x) ≠ c x
  eq_of_ends : ∀ x y, a x = a y → a (M.flip x) = a (M.flip y) → x = y
  exists_dart : ∀ i j, i ≠ j → {i, j} ∈ Q.faces → ∃ x, a x = i ∧ a (M.flip x) = j

namespace IsTriangleMap

variable (h : IsTriangleMap M Q a c)
include h

theorem next_next_next (x : D) : nextDart M (nextDart M (nextDart M x)) = x := by
  refine h.eq_of_ends _ _ ?_ ?_
  · rw [h.next, h.flip_next, h.third_next]
  · rw [h.flip_next, h.third_next, h.next]

theorem corners_next (x : D) :
    ({a (nextDart M x), a (M.flip (nextDart M x)), c (nextDart M x)} : Finset _) =
      {a x, a (M.flip x), c x} := by
  rw [h.next, h.flip_next, h.third_next]
  ext i
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The triangles determine the faces. -/
theorem face_eq {x y : D} (e : ({a x, a (M.flip x), c x} : Finset _) = {a y, a (M.flip y), c y}) :
    M.face x = M.face y := by
  have key (y : D) (e : ({a x, a (M.flip x), c x} : Finset _) = {a y, a (M.flip y), c y})
      (ha : a x = a y) : x = y := by
    refine h.eq_of_ends x y ha ?_
    have h₁ := h.isTriangle x
    have hm := e.subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hn := e.subset (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_singleton_self _)))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm hn
    refine (hm.resolve_left fun h' => h₁.ne_ab (ha.trans h'.symm)).resolve_right fun hm => ?_
    replace hn := (hn.resolve_left fun h' => h₁.ne_ac (ha.trans h'.symm)).resolve_right
      fun h' => h₁.ne_bc (hm.trans h'.symm)
    -- the dart `x` would run back along the previous side of the triangle of `y`
    have hx : x = M.flip (nextDart M (nextDart M y)) := by
      refine h.eq_of_ends _ _ ?_ ?_
      · rw [h.flip_next, h.third_next, ha]
      · rw [M.flip_flip, h.next, h.flip_next, hm]
    refine h.third_flip (nextDart M (nextDart M y)) ?_
    rw [← hx, hn, h.third_next, h.next]
  have hm := e.subset (Finset.mem_insert_self _ _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with hm | hm | hm
  · exact congrArg M.face (key y e hm)
  · exact (congrArg M.face (key _ (e.trans (h.corners_next y).symm)
      (hm.trans (h.next y).symm))).trans (face_nextDart M y)
  · exact (congrArg M.face (key _ (e.trans ((h.corners_next _).trans (h.corners_next y)).symm)
      (hm.trans ((h.next _).trans (h.flip_next y)).symm))).trans
      ((face_nextDart M _).trans (face_nextDart M y))

end IsTriangleMap

end Combinatorial

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Q : TriangulationB S}
  {Δ : CellDecomposition σ M base}

namespace IsTriangleMap

variable {a c : D → Fin Q.numVertices} (h : IsTriangleMap M Q a c)
  (hc : ∀ x, Δ.cell (M.face x) '' unitSquare ⊆ Q.simplex {a x, a (M.flip x), c x})
include h hc

/-- An edge lies on both sides of it. -/
theorem coord_arc (x : D) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {i : Fin Q.numVertices}
    (hi : i ∉ ({a x, a (M.flip x)} : Finset _)) : Q.coord (Δ.arc x t) i = 0 := by
  have h₁ := TriangulationB.mem_simplex_iff_coord.1 (hc x (arc_mem_cell Δ x ht)) i
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have h₂ := TriangulationB.mem_simplex_iff_coord.1 (hc _ (arc_mem_cell Δ (M.flip x) ht')) i
  rw [Δ.arc_flip x _ ht', sub_sub_cancel, M.flip_flip] at h₂
  have h₃ := h.third_flip x
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi h₁ h₂
  by_cases hi' : i = c x
  · exact h₂ ⟨hi.2, hi.1, fun e => h₃ (e.symm.trans hi')⟩
  · exact h₁ ⟨hi.1, hi.2, hi'⟩

theorem point_mem_inside (x : D) : Δ.point (M.vert x) ∈ Q.inside {a x} := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  refine TriangulationB.mem_inside_singleton fun i hi => ?_
  by_cases hi' : i = a (M.flip x)
  · -- the dart that runs back along the previous side starts at the same vertex
    have e₁ : M.vert (M.flip (nextDart M (nextDart M x))) = M.vert x := by
      rw [← vert_nextDart, h.next_next_next]
    rw [← e₁, ← Δ.arc_zero]
    refine h.coord_arc hc _ hI0 ?_
    rw [M.flip_flip, h.flip_next, h.third_next, h.next, h.flip_next]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hi, hi' ▸ (h.isTriangle x).ne_bc⟩
  · rw [← Δ.arc_zero]
    exact h.coord_arc hc _ hI0 (by simp [hi, hi'])

/-- A dart runs along the edge between its two vertices. -/
theorem arc_image_eq (x : D) :
    Δ.arc x '' Ioo (0 : ℝ) 1 = Q.inside {a x, a (M.flip x)} := by
  have hne := (h.isTriangle x).ne_ab
  have h0 := h.point_mem_inside hc x
  have h1 := h.point_mem_inside hc (M.flip x)
  have hsum {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      Q.coord (Δ.arc x t) (a x) + Q.coord (Δ.arc x t) (a (M.flip x)) = 1 := by
    rw [← Q.sum_coord (Δ.arc x t), ← Finset.sum_pair hne]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => h.coord_arc hc x ht hi
  refine subset_antisymm ?_ fun p hp => ?_
  · rintro _ ⟨t, ht, rfl⟩ i
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨fun hi => by_contra fun hi' => hi (h.coord_arc hc x ht' hi'), fun hi hi' => ?_⟩
    have key (y : D) (hy : ∀ j, j ≠ a y → Q.coord (Δ.arc x t) j = 0) : False :=
      Δ.arc_notMem x t ht ⟨_, TriangulationB.subsingleton_inside_singleton _
        (h.point_mem_inside hc y) (TriangulationB.mem_inside_singleton hy)⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · refine key (M.flip x) fun j hj => ?_
      by_cases hj' : j = a x
      · exact hj' ▸ hi'
      · exact h.coord_arc hc x ht' (by simp [hj, hj'])
    · refine key x fun j hj => ?_
      by_cases hj' : j = a (M.flip x)
      · exact hj' ▸ hi'
      · exact h.coord_arc hc x ht' (by simp [hj, hj'])
  · have hv : Q.coord p (a x) + Q.coord p (a (M.flip x)) = 1 := by
      rw [← Q.sum_coord p, ← Finset.sum_pair hne]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by_contra fun hi' =>
        hi ((hp i).1 hi')
    have e0 : Q.coord (Δ.arc x 0) (a (M.flip x)) = 0 := by
      rw [Δ.arc_zero]
      exact by_contra fun hi => hne (Finset.mem_singleton.1 ((h0 _).1 hi)).symm
    have e1 : Q.coord (Δ.arc x 1) (a (M.flip x)) = 1 := by
      have hi : Q.coord (Δ.arc x 1) (a x) = 0 := by
        rw [arc_one]
        exact by_contra fun hi => hne (Finset.mem_singleton.1 ((h1 _).1 hi))
      simpa [hi] using hsum (right_mem_Icc.2 zero_le_one)
    have hle : Q.coord p (a (M.flip x)) ≤ 1 := by linarith [Q.coord_nonneg p (a x)]
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one
      ((Q.continuous_coord (a (M.flip x))).comp_continuousOn
        (continuousOn_iff_continuous_domRestrict.2 (Δ.isPLPath x).1))
      (show Q.coord p (a (M.flip x)) ∈ _ from
        ⟨e0.trans_le (Q.coord_nonneg _ _), hle.trans_eq e1.symm⟩)
    have he : Δ.arc x t = p := Q.ext_coord fun i => by
      by_cases hi : i ∈ ({a x, a (M.flip x)} : Finset _)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · have := hsum ht
          simp only [Function.comp_apply] at e
          linarith
        · exact e
      · have hi' : Q.coord p i = 0 := by_contra fun hi' => hi ((hp i).1 hi')
        rw [h.coord_arc hc x ht hi, hi']
    have hcard := Finset.card_pair hne
    refine ⟨t, ⟨ht.1.lt_of_ne' ?_, ht.2.lt_of_ne ?_⟩, he⟩ <;> rintro rfl
    · rw [TriangulationB.eq_of_mem_inside hp (he ▸ Δ.arc_zero x ▸ h0),
        Finset.card_singleton] at hcard
      omega
    · rw [TriangulationB.eq_of_mem_inside hp (he ▸ arc_one Δ x ▸ h1),
        Finset.card_singleton] at hcard
      omega

/-- A 2-cell fills its triangle. -/
theorem cell_image_eq (x : D) :
    Δ.cell (M.face x) '' openUnitSquare = Q.inside {a x, a (M.flip x), c x} := by
  have hT (x : D) : ({a x, a (M.flip x), c x} : Finset _).card = 3 :=
    Finset.card_eq_three.2 ⟨_, _, _, (h.isTriangle x).ne_ab, (h.isTriangle x).ne_ac,
      (h.isTriangle x).ne_bc, rfl⟩
  have key (x : D) : Δ.cell (M.face x) '' openUnitSquare ⊆ Q.inside {a x, a (M.flip x), c x} := by
    rintro _ ⟨z, hz, rfl⟩
    have hn := Δ.cell_notMem (M.face x) z hz
    obtain ⟨s, hs, hp⟩ := Q.exists_mem_inside (Δ.cell (M.face x) z)
    have hsub : s ⊆ {a x, a (M.flip x), c x} := fun i hi => by_contra fun hi' => (hp i).2 hi
      (TriangulationB.mem_simplex_iff_coord.1 (hc x ⟨z, openUnitSquare_subset hz, rfl⟩) i hi')
    have h3 : 3 ≤ s.card := by
      by_contra hlt
      have hpos := (Q.nonempty_of_mem s hs).card_pos
      obtain hs1 | hs2 : s.card = 1 ∨ s.card = 2 := by omega
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hs1
        obtain ⟨j, hij, q, hq⟩ := TriangulationB.exists_inside_pair hp
        obtain ⟨e, he, hq'⟩ := Q.exists_mem_inside q
        obtain rfl := TriangulationB.eq_of_mem_inside hq hq'
        obtain ⟨y, rfl, -⟩ := h.exists_dart i j hij he
        exact hn (.inl ⟨_, TriangulationB.subsingleton_inside_singleton _
          (h.point_mem_inside hc y) hp⟩)
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 hs2
        obtain ⟨y, rfl, rfl⟩ := h.exists_dart i j hij hs
        exact hn (.inr (mem_iUnion.2 ⟨y, image_mono Ioo_subset_Icc_self
          ((h.arc_image_eq hc y).superset hp)⟩))
    exact Finset.eq_of_subset_of_card_le hsub ((hT x).trans_le h3) ▸ hp
  refine (key x).antisymm fun p hp => ?_
  rcases (isPLCWDecomposition Δ).mem_or p with ⟨v, rfl⟩ | ⟨_, ⟨y, rfl⟩, hy⟩ | ⟨_, ⟨f, rfl⟩, hf⟩
  · obtain ⟨y, rfl⟩ := M.vert_surjective v
    have := hT x
    rw [TriangulationB.eq_of_mem_inside hp (h.point_mem_inside hc y), Finset.card_singleton] at this
    omega
  · have := hT x
    rw [TriangulationB.eq_of_mem_inside hp ((h.arc_image_eq hc y).subset hy),
      Finset.card_pair (h.isTriangle y).ne_ab] at this
    omega
  · obtain ⟨y, rfl⟩ := M.face_surjective f
    exact h.face_eq (TriangulationB.eq_of_mem_inside hp (key y hf)) ▸ hf

/-- **A decomposition is simplicial as soon as its 2-cells lie in the triangles** to which they
belong combinatorially. -/
theorem isSimplicial (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph) : IsSimplicial Q Δ where
  isPLMap := hQ
  exists_vertex v := by
    obtain ⟨x, rfl⟩ := M.vert_surjective v
    exact ⟨_, h.point_mem_inside hc x⟩
  exists_edge x := ⟨_, Q.down_closed _ (h.isTriangle x).mem _ (by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi ⊢
      tauto) (Finset.insert_nonempty _ _), Finset.card_pair (h.isTriangle x).ne_ab,
    h.arc_image_eq hc x⟩
  exists_triangle f := by
    obtain ⟨x, rfl⟩ := M.face_surjective f
    exact ⟨_, (h.isTriangle x).mem, Finset.card_eq_three.2 ⟨_, _, _, (h.isTriangle x).ne_ab,
      (h.isTriangle x).ne_ac, (h.isTriangle x).ne_bc, rfl⟩, h.cell_image_eq hc x⟩

theorem vertex_eq (hQ : PL.IsPLMap 𝓘(ℝ, ℂ) Q.toHomeomorph) (x : D) :
    (h.isSimplicial hc hQ).vertex x = a x :=
  (h.isSimplicial hc hQ).vertex_eq (h.point_mem_inside hc x)

end IsTriangleMap

end BordismPresentation.StringNets
