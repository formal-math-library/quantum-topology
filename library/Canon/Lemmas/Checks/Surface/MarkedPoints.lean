/-
Ideal vertices as the marked points of a compact surface.
-/
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.UnionDisc
import Canon.Surface.IdealTriangulation.Vertex

/-!
# Marked points and ideal vertices

In the sources a marked surface is a compact surface `K` with a finite set `P` of marked points,
some of them on the boundary of `K` and the others, the punctures, inside.  A triangulation of it is
an ideal triangulation of `K ∖ P`.  Its ideal vertices are defined by the gluing of the triangles
alone.  Here they are identified with the points of `P`, the ends of the triangles: a vertex lies on
the boundary in the sense of `Surface.IdealTriangulation.IsBoundaryVertex` exactly when the marked
point lies on the boundary of `K`.

## Main results

* `Checks.MarkedPoints.existsUnique_equiv`
-/

open Filter Topology Set Surface Surface.IdealRealization
open scoped Manifold

noncomputable section

namespace Checks.MarkedPoints

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [ChartedSpace (EuclideanHalfSpace 2) K] {P : Set K} {F E : Type*}

section Limit

variable {side : F → Fin 3 → E} {j : IdealRealization side → K}

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- A point that is the limit of neither end of a side is not a limit of points of the side. -/
theorem exists_nhds_forall_notMem (hP : P.Finite) (hj : IsOpenEmbedding j) (hr : range j = Pᶜ)
    {p : K} (hp : p ∈ P) (f : F) (k : Fin 3) (h0 : cornerLimit hP hj hr (f, k) ≠ p)
    (h1 : cornerLimit hP hj hr (f, k + 1) ≠ p) :
    ∃ W ∈ 𝓝 p, ∀ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 → j (mk side f x) ∉ W := by
  have key : ∀ l, cornerLimit hP hj hr (f, l) ≠ p → ∃ ε > 0, ∃ W ∈ 𝓝 p, ∀ x : idealTriangle,
      1 - ε < (x : Fin 3 → ℝ) l → j (mk side f x) ∉ W := fun l hl => by
    obtain ⟨u, v, hu, hv, hcu, hpv, huv⟩ := t2_separation hl
    obtain ⟨ε, hε, hεu⟩ := exists_pos_forall_mem_of_mem_nhds hP hj hr (f, l) (hu.mem_nhds hcu)
    exact ⟨ε, hε, v, hv.mem_nhds hpv, fun x hx hxv => disjoint_left.1 huv (hεu x hx) hxv⟩
  obtain ⟨ε, hε, W, hW, h⟩ := key k h0
  obtain ⟨ε', hε', W', hW', h'⟩ := key (k + 1) h1
  set δ := min 1 (min ε ε') with hδ
  have hδ0 : 0 < δ := lt_min one_pos (lt_min hε hε')
  have hC := ((isCompact_truncated hδ0).image (continuous_mk side f)).image hj.continuous
  have hpC : p ∉ j '' (mk side f '' {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ}) := by
    rintro ⟨z, -, rfl⟩
    exact (hr ▸ mem_range_self z : j z ∈ Pᶜ) hp
  refine ⟨W ∩ W' ∩ (j '' (mk side f '' {x : idealTriangle | ∀ i, (x : Fin 3 → ℝ) i ≤ 1 - δ}))ᶜ,
    inter_mem (inter_mem hW hW') (hC.isClosed.isOpen_compl.mem_nhds hpC), fun x hx hxW => ?_⟩
  refine hxW.2 ⟨_, ⟨x, fun i => ?_, rfl⟩, rfl⟩
  by_contra hi
  rw [not_le] at hi
  have hi1 : 1 - ε < (x : Fin 3 → ℝ) i := by
    have : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hi2 : 1 - ε' < (x : Fin 3 → ℝ) i := by
    have : δ ≤ ε' := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hi3 : i = k ∨ i = k + 1 ∨ i = k + 2 := by
    fin_cases i <;> fin_cases k <;> simp
  obtain rfl | rfl | rfl := hi3
  · exact h x hi1 hxW.1.1
  · exact h' x hi2 hxW.1.2
  · have : δ ≤ 1 := min_le_left _ _
    linarith

omit [CompactSpace K] [T2Space K] in
/-- A point of a triangle lies on the boundary of `K` exactly when it lies on a side that is glued
to no other side. -/
theorem mem_boundary_iff [Fact (SideLeTwo side)] (hj : IsOpenEmbedding j) (f : F)
    (x : idealTriangle) : j (mk side f x) ∈ (𝓡∂ 2).boundary K ↔
      ∃ k, (x : Fin 3 → ℝ) (k + 2) = 0 ∧ IsBoundarySide side f k := by
  rw [← mk_mem_boundary_iff, boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin,
    boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin]
  exact not_congr (isPlanarAt_iff_of_isOpenEmbedding hj)

/-- The ends of a side that is glued to no other side lie on the boundary of `K`. -/
theorem cornerLimit_mem_boundary [Fact (SideLeTwo side)] (hP : P.Finite) (hj : IsOpenEmbedding j)
    (hr : range j = Pᶜ) {f : F} {k l : Fin 3} (hb : IsBoundarySide side f k)
    (hl : l = k ∨ l = k + 1) : cornerLimit hP hj hr (f, l) ∈ (𝓡∂ 2).boundary K := by
  rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin]
  intro hp
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_mem_of_mem_nhds hP hj hr (f, l)
    (isOpen_setOf_isPlanarAt.mem_nhds hp)
  set t := min (ε / 2) (1 / 2) with ht
  have ht0 : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht1 : t ≤ 1 / 2 := min_le_right _ _
  have ht2 : t ≤ ε / 2 := min_le_left _ _
  obtain ⟨x, hx0, hxl⟩ : ∃ x : idealTriangle, (x : Fin 3 → ℝ) (k + 2) = 0 ∧
      (x : Fin 3 → ℝ) l = 1 - t := by
    rcases hl with rfl | rfl
    · exact ⟨⟨sideAt l t, sideAt_mem l ht0 (by linarith)⟩, sideAt_add_two l _, sideAt_self l _⟩
    · exact ⟨⟨sideAt k (1 - t), sideAt_mem k (by linarith) (by linarith)⟩, sideAt_add_two k _,
        sideAt_add_one k _⟩
  have hx := (mem_boundary_iff hj f x).2 ⟨k, hx0, hb⟩
  rw [boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at hx
  exact hx (h x (by rw [hxl]; linarith))

end Limit

/-- **The ideal vertices are the marked points.**  For an ideal triangulation of a compact surface
`K` less a finite set `P` there is exactly one bijection from its ideal vertices to `P` such that
the points of a triangle near one of its missing vertices tend to the corresponding point of `P`,
and a vertex lies on the boundary exactly when this point lies on the boundary of `K`. -/
theorem existsUnique_equiv (hP : P.Finite) (T : IdealTriangulation ↥Pᶜ F E) :
    ∃! φ : T.Vertex ≃ P, (∀ f k, Tendsto (fun x : idealTriangle => (T.faceMap f x : K))
        (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) k) (𝓝 1)) (𝓝 (φ (T.vertex f k)))) ∧
      ∀ v, T.IsBoundaryVertex v ↔ (φ v : K) ∈ (𝓡∂ 2).boundary K := by
  have := T.finite_faces
  have hs : SideLeTwo T.side := T.side_le_two
  have : Fact (SideLeTwo T.side) := ⟨hs⟩
  let j : IdealRealization T.side → K := fun z => T.toHomeomorph z
  have hj : IsOpenEmbedding j :=
    hP.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp T.toHomeomorph.isOpenEmbedding
  have hr : range j = Pᶜ := by
    rw [show j = Subtype.val ∘ T.toHomeomorph from rfl, range_comp, T.toHomeomorph.range_coe,
      image_univ, Subtype.range_coe]
  have hd : Dense (range j) := by
    rw [hr]
    exact dense_compl_of_finite hP
  let c : T.Vertex → P :=
    Quot.lift (fun q => (⟨cornerLimit hP hj hr q, cornerLimit_mem hP hj hr q⟩ : P))
      fun a b hab => Subtype.ext (cornerLimit_eq_of_cornerGlued hP hj hr hab)
  have hc : Function.Bijective c := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact quot_eq_of_cornerLimit_eq hs hP hj hr (congrArg Subtype.val hab)
    · rintro ⟨p, hp⟩
      obtain ⟨q, hq⟩ := exists_cornerLimit_eq hP hj hr hd hp
      exact ⟨Quot.mk _ q, Subtype.ext hq⟩
  have hne : ∀ k : Fin 3, (comap (fun x : idealTriangle => (x : Fin 3 → ℝ) k) (𝓝 1)).NeBot :=
    fun k => (hasBasis_comap_apply_idealTriangle k).neBot_iff.2 fun {ε} hε => by
      have h0 : 0 < min (ε / 2) (1 / 2) := lt_min (half_pos hε) (by norm_num)
      have h1 : min (ε / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      have h2 : min (ε / 2) (1 / 2) ≤ ε / 2 := min_le_left _ _
      refine ⟨⟨sideAt k _, sideAt_mem k h0 (by linarith)⟩, ?_⟩
      change 1 - ε < sideAt k _ k
      rw [sideAt_self]
      linarith
  refine ⟨Equiv.ofBijective c hc, ⟨fun f k => tendsto_cornerLimit hP hj hr (f, k), fun v => ?_⟩,
    fun φ hφ => Equiv.ext fun v => ?_⟩
  rotate_left
  · obtain ⟨⟨f, k⟩, rfl⟩ := Quot.exists_rep v
    have := hne k
    exact Subtype.ext (tendsto_nhds_unique (hφ.1 f k) (tendsto_cornerLimit hP hj hr (f, k)))
  have hside : ∀ f k, IsBoundarySide T.side f k ↔ T.IsBoundaryEdge (T.side f k) := fun f k =>
    ⟨fun h => ⟨(f, k), rfl, h⟩, fun ⟨q, _, hu⟩ r hr => (hu r hr).trans (hu (f, k) rfl).symm⟩
  constructor
  · rintro ⟨f, k, hb, rfl | rfl⟩
    · exact cornerLimit_mem_boundary hP hj hr ((hside f k).2 hb) (Or.inl rfl)
    · exact cornerLimit_mem_boundary hP hj hr ((hside f k).2 hb) (Or.inr rfl)
  · intro hv
    by_contra hno
    set p : K := (c v).1 with hp
    have hW : ∀ q : F × Fin 3, ∃ W ∈ 𝓝 p, IsBoundarySide T.side q.1 q.2 → ∀ x : idealTriangle,
        (x : Fin 3 → ℝ) (q.2 + 2) = 0 → j (IdealRealization.mk T.side q.1 x) ∉ W := fun q => by
      by_cases hq : IsBoundarySide T.side q.1 q.2
      · obtain ⟨W, hW, h⟩ := exists_nhds_forall_notMem hP hj hr (c v).2 q.1 q.2
          (fun h => hno ⟨q.1, q.2, (hside _ _).1 hq, Or.inl (hc.1 (Subtype.ext h))⟩)
          (fun h => hno ⟨q.1, q.2, (hside _ _).1 hq, Or.inr (hc.1 (Subtype.ext h))⟩)
        exact ⟨W, hW, fun _ => h⟩
      · exact ⟨univ, univ_mem, fun h => absurd h hq⟩
    choose W hWp hW using hW
    have hfin : (P \ {p}).Finite := hP.subset sdiff_subset
    obtain ⟨y, ⟨hyW, hyP⟩, hyp, hy⟩ := exists_mem_ne_and_mem_boundary_iff p
      (inter_mem (Filter.iInter_mem.2 hWp) (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
    obtain ⟨z, rfl⟩ : y ∈ range j := by
      rw [hr]
      exact fun h => hyP ⟨h, hyp⟩
    obtain ⟨f, x, rfl⟩ := exists_rep z
    obtain ⟨k, hk, hb⟩ := (mem_boundary_iff hj f x).1 (hy.2 hv)
    exact hW (f, k) hb x hk (mem_iInter.1 hyW (f, k))

end Checks.MarkedPoints
