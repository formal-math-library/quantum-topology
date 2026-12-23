import Canon.AlgebraicTopology.FundamentalGroupoid.PolyhedralComplex
import Canon.Lemmas.Analysis.Convex.PolytopeFace
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Tests for the fundamental groupoid of a polyhedral complex

The objects of the fundamental groupoid of a polyhedral complex `K` are its vertices: they are
the vertices of the cells, each cell is the convex hull of the finitely many of them that it
contains, and a vertex of the complex that lies in a cell is a vertex of that cell.  The
vertices do not accumulate, the family of cells being locally finite: every point of the
ambient space has a neighbourhood that contains only finitely many of them.  The
morphisms are the classes of the paths in the space of the complex, composed by concatenation,
and the endomorphisms of a vertex form the fundamental group of the space at that vertex.  The
groupoid is computed for a point, for two points, between which there is no morphism, for a
segment with its two end points, between which there is exactly one morphism, for the
segment together with a further point, which no morphism joins to the segment, and for the
integer points of the line, a complex with infinitely many cells.
-/

namespace Topology.IsPolyhedralComplex

open CategoryTheory Set

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (Set E)}

section objects

/-- Distinct objects are distinct vertices. -/
theorem fundamentalGroupoid.vertex_injective (hK : IsPolyhedralComplex K) :
    Function.Injective fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- The objects are exactly the points `x` such that `{x}` is a cell. -/
theorem fundamentalGroupoid.range_vertex (hK : IsPolyhedralComplex K) :
    (range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E)) =
      {x | {x} ∈ K} := by
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact (show ({v | {(v : E)} ∈ K} : Set (⋃₀ K : Set E)) from v).2
  · intro hx
    exact ⟨(⟨⟨x, {x}, hx, rfl⟩, hx⟩ : ({v | {(v : E)} ∈ K} : Set (⋃₀ K : Set E))), rfl⟩

/-- The vertices of a cell, its extreme points, are vertices of the complex. -/
theorem fundamentalGroupoid.exists_vertex_eq_of_mem_extremePoints (hK : IsPolyhedralComplex K)
    {c : Set E} (hc : c ∈ K) {x : E} (hx : x ∈ c.extremePoints ℝ) :
    ∃ v : hK.fundamentalGroupoid, (fundamentalGroupoid.vertex v : E) = x := by
  obtain ⟨s, -, rfl⟩ := hK.1 c hc
  have h : x ∈ range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E) := by
    rw [fundamentalGroupoid.range_vertex]
    exact hK.2.1 _ hc _ (singleton_nonempty x)
      (isExposed_singleton_of_mem_extremePoints_convexHull s.finite_toSet hx)
  exact h

/-- A vertex of the complex that lies in a cell is a vertex of that cell, one of its extreme
points. -/
theorem fundamentalGroupoid.vertex_mem_extremePoints (hK : IsPolyhedralComplex K)
    (v : hK.fundamentalGroupoid) {c : Set E} (hc : c ∈ K)
    (hv : (fundamentalGroupoid.vertex v : E) ∈ c) :
    (fundamentalGroupoid.vertex v : E) ∈ c.extremePoints ℝ := by
  have hv' : {(fundamentalGroupoid.vertex v : E)} ∈ K :=
    (show ({v | {(v : E)} ∈ K} : Set (⋃₀ K : Set E)) from v).2
  have h := (hK.2.2.1 c hc _ hv').1
  rw [inter_singleton_of_mem hv] at h
  exact exposedPoints_subset_extremePoints (mem_exposedPoints_iff_exposed_singleton.2 h)

/-- The vertices of the complex that lie in a cell are the extreme points of the cell. -/
theorem fundamentalGroupoid.inter_range_vertex (hK : IsPolyhedralComplex K) {c : Set E}
    (hc : c ∈ K) :
    (c ∩ range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E)) =
      c.extremePoints ℝ := by
  refine Subset.antisymm ?_ fun x hx => ⟨hx.1, ?_⟩
  · rintro _ ⟨hv, v, rfl⟩
    exact fundamentalGroupoid.vertex_mem_extremePoints hK v hc hv
  · exact fundamentalGroupoid.exists_vertex_eq_of_mem_extremePoints hK hc hx

/-- Every cell is the convex hull of the vertices of the complex that it contains. -/
theorem fundamentalGroupoid.convexHull_inter_range_vertex (hK : IsPolyhedralComplex K)
    {c : Set E} (hc : c ∈ K) :
    convexHull ℝ
      (c ∩ range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E)) = c := by
  rw [fundamentalGroupoid.inter_range_vertex hK hc]
  obtain ⟨s, -, rfl⟩ := hK.1 c hc
  exact convexHull_extremePoints_convexHull s.finite_toSet

/-- Every cell contains finitely many vertices of the complex. -/
theorem fundamentalGroupoid.finite_inter_range_vertex (hK : IsPolyhedralComplex K) {c : Set E}
    (hc : c ∈ K) :
    (c ∩ range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E)).Finite := by
  rw [fundamentalGroupoid.inter_range_vertex hK hc]
  obtain ⟨s, -, rfl⟩ := hK.1 c hc
  exact s.finite_toSet.subset extremePoints_convexHull_subset

/-- A complex with a cell has a vertex. -/
theorem fundamentalGroupoid.nonempty_of_nonempty (hK : IsPolyhedralComplex K)
    (h : K.Nonempty) : Nonempty hK.fundamentalGroupoid := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨s, hs, hcs⟩ := hK.1 c hc
  have hne : (convexHull ℝ (c ∩ range fun v : hK.fundamentalGroupoid =>
      (fundamentalGroupoid.vertex v : E))).Nonempty := by
    rw [fundamentalGroupoid.convexHull_inter_range_vertex hK hc, hcs]
    exact convexHull_nonempty_iff.2 (Finset.coe_nonempty.2 hs)
  obtain ⟨_, -, v, -⟩ := convexHull_nonempty_iff.1 hne
  exact ⟨v⟩

/-- The vertices of a polyhedral complex do not accumulate: every point of the ambient space
has a neighbourhood that contains only finitely many vertices of the complex.  This is what
the local finiteness of the family of cells gives for the objects of the groupoid. -/
theorem fundamentalGroupoid.exists_mem_nhds_finite_vertex (hK : IsPolyhedralComplex K) (x : E) :
    ∃ U ∈ nhds x, {v : hK.fundamentalGroupoid | (fundamentalGroupoid.vertex v : E) ∈ U}.Finite := by
  obtain ⟨U, hU, hfin⟩ := hK.2.2.2 x
  refine ⟨U, hU, ?_⟩
  -- a vertex in `U` is a cell that meets `U`
  have hcell : ∀ v : hK.fundamentalGroupoid, {(fundamentalGroupoid.vertex v : E)} ∈ K := fun v =>
    (show ({v | {(v : E)} ∈ K} : Set (⋃₀ K : Set E)) from v).2
  refine Finite.of_finite_image (f := fun v : hK.fundamentalGroupoid =>
    (⟨{(fundamentalGroupoid.vertex v : E)}, hcell v⟩ : K)) (hfin.subset ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, rfl, hv⟩
  · intro v _ w _ h
    exact fundamentalGroupoid.vertex_injective hK
      (singleton_eq_singleton_iff.1 (congrArg Subtype.val h))

end objects

section morphisms

variable {hK : IsPolyhedralComplex K}

/-- Every morphism between two vertices is the class of a path between them in the space of the
complex. -/
theorem fundamentalGroupoid.hom_exists_homOfPath {v w : hK.fundamentalGroupoid} (p : v ⟶ w) :
    ∃ f : Path (fundamentalGroupoid.vertex v) (fundamentalGroupoid.vertex w),
      p = fundamentalGroupoid.homOfPath f := by
  obtain ⟨q⟩ := p
  induction q using Quotient.inductionOn with | h f => exact ⟨f, rfl⟩

/-- Two paths between vertices give the same morphism exactly when they are homotopic with fixed
end points. -/
theorem fundamentalGroupoid.homOfPath_eq_iff {v w : hK.fundamentalGroupoid}
    (f g : Path (fundamentalGroupoid.vertex v) (fundamentalGroupoid.vertex w)) :
    (fundamentalGroupoid.homOfPath f : v ⟶ w) = fundamentalGroupoid.homOfPath g ↔
      f.Homotopic g :=
  ⟨fun h => Path.Homotopic.Quotient.eq.1 (congrArg InducedCategory.Hom.hom h),
    fun h => congrArg InducedCategory.homMk (Path.Homotopic.Quotient.eq.2 h)⟩

/-- The composite of the classes of two paths is the class of their concatenation. -/
theorem fundamentalGroupoid.homOfPath_comp {v w z : hK.fundamentalGroupoid}
    (f : Path (fundamentalGroupoid.vertex v) (fundamentalGroupoid.vertex w))
    (g : Path (fundamentalGroupoid.vertex w) (fundamentalGroupoid.vertex z)) :
    (fundamentalGroupoid.homOfPath f : v ⟶ w) ≫ fundamentalGroupoid.homOfPath g =
      fundamentalGroupoid.homOfPath (f.trans g) :=
  rfl

/-- The identity of a vertex is the class of the constant path. -/
theorem fundamentalGroupoid.id_eq_homOfPath (v : hK.fundamentalGroupoid) :
    𝟙 v = fundamentalGroupoid.homOfPath (Path.refl (fundamentalGroupoid.vertex v)) :=
  rfl

/-- The inverse of the class of a path is the class of the reversed path. -/
theorem fundamentalGroupoid.inv_homOfPath {v w : hK.fundamentalGroupoid}
    (f : Path (fundamentalGroupoid.vertex v) (fundamentalGroupoid.vertex w)) :
    Groupoid.inv (fundamentalGroupoid.homOfPath f : v ⟶ w) =
      fundamentalGroupoid.homOfPath f.symm :=
  rfl

/-- The endomorphisms of a vertex are the elements of the fundamental group of the space of the
complex at that vertex; the composite of two classes of loops corresponds to the product, in the
group, of the second with the first. -/
theorem fundamentalGroupoid.exists_equiv_end (v : hK.fundamentalGroupoid) :
    ∃ e : (v ⟶ v) ≃ FundamentalGroup (⋃₀ K : Set E) (fundamentalGroupoid.vertex v),
      (∀ f : Path (fundamentalGroupoid.vertex v) (fundamentalGroupoid.vertex v),
        e (fundamentalGroupoid.homOfPath f) =
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk f)) ∧
      ∀ p q : v ⟶ v, e (p ≫ q) = e q * e p :=
  ⟨{ toFun := fun p => FundamentalGroup.fromPath p.hom
     invFun := fun a => InducedCategory.homMk (FundamentalGroup.toPath a)
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ => rfl, fun _ _ => rfl⟩

/-- When the space of the complex is convex, there is exactly one morphism between any two
vertices. -/
theorem fundamentalGroupoid.nonempty_unique_hom_of_convex (hK : IsPolyhedralComplex K)
    (h : Convex ℝ (⋃₀ K)) (v w : hK.fundamentalGroupoid) : Nonempty (Unique (v ⟶ w)) := by
  have : ContractibleSpace (⋃₀ K : Set E) :=
    h.contractibleSpace ⟨_, (fundamentalGroupoid.vertex v).2⟩
  exact ⟨{ default := fundamentalGroupoid.homOfPath (PathConnectedSpace.somePath _ _)
           uniq := fun p => by
             obtain ⟨f, rfl⟩ := fundamentalGroupoid.hom_exists_homOfPath p
             exact (fundamentalGroupoid.homOfPath_eq_iff _ _).2
               (SimplyConnectedSpace.paths_homotopic _ _) }⟩

end morphisms

section examples

/-- A point is a polyhedral complex. -/
theorem isPolyhedralComplex_singleton (x : E) : IsPolyhedralComplex ({{x}} : Set (Set E)) := by
  refine ⟨?_, ?_, ?_, locallyFinite_of_finite _⟩
  · rintro _ rfl
    exact ⟨{x}, Finset.singleton_nonempty x, by simp⟩
  · rintro _ rfl f hf h
    exact (subset_singleton_iff_eq.1 h.subset).resolve_left hf.ne_empty
  · rintro _ rfl _ rfl
    rw [inter_self]
    exact ⟨IsExposed.refl _, IsExposed.refl _⟩

/-- A point is a polyhedral complex, and its fundamental groupoid has one object and one
morphism. -/
theorem fundamentalGroupoid.nonempty_unique_of_singleton (x : E) :
    ∃ hK : IsPolyhedralComplex ({{x}} : Set (Set E)),
      Nonempty (Unique hK.fundamentalGroupoid) ∧
        ∀ v w : hK.fundamentalGroupoid, Nonempty (Unique (v ⟶ w)) := by
  have hK := isPolyhedralComplex_singleton x
  refine ⟨hK, ?_⟩
  have hx : ∀ v : hK.fundamentalGroupoid, (fundamentalGroupoid.vertex v : E) = x := fun v => by
    have h : (fundamentalGroupoid.vertex v : E) ∈
        range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E) := ⟨v, rfl⟩
    rw [fundamentalGroupoid.range_vertex] at h
    exact singleton_eq_singleton_iff.1 (mem_singleton_iff.1 h)
  obtain ⟨v₀⟩ := fundamentalGroupoid.nonempty_of_nonempty hK (singleton_nonempty _)
  refine ⟨⟨{ default := v₀
             uniq := fun v =>
               fundamentalGroupoid.vertex_injective hK ((hx v).trans (hx v₀).symm) }⟩,
    fundamentalGroupoid.nonempty_unique_hom_of_convex hK ?_⟩
  rw [sUnion_singleton]
  exact convex_singleton x

/-- Two points form a polyhedral complex. -/
theorem isPolyhedralComplex_pair (x y : E) :
    IsPolyhedralComplex ({{x}, {y}} : Set (Set E)) := by
  have hface : ∀ z : E, ∀ f : Set E, f.Nonempty → IsExposed ℝ {z} f → f = {z} := fun z f hf h =>
    (subset_singleton_iff_eq.1 h.subset).resolve_left hf.ne_empty
  have hinter : ∀ a b : E, IsExposed ℝ ({a} : Set E) ({a} ∩ {b}) := fun a b => by
    by_cases hab : a = b
    · rw [hab, inter_self]
    · rw [singleton_inter_eq_empty.2 (fun h => hab (mem_singleton_iff.1 h))]
      exact isExposed_empty
  refine ⟨?_, ?_, ?_, locallyFinite_of_finite _⟩
  · rintro _ (rfl | rfl)
    · exact ⟨{x}, Finset.singleton_nonempty x, by simp⟩
    · exact ⟨{y}, Finset.singleton_nonempty y, by simp⟩
  · rintro _ (rfl | rfl) f hf h
    · exact Or.inl (hface x f hf h)
    · exact Or.inr (hface y f hf h)
  · rintro _ (rfl | rfl) _ (rfl | rfl)
    · exact ⟨hinter x x, hinter x x⟩
    · exact ⟨hinter x y, inter_comm _ _ ▸ hinter y x⟩
    · exact ⟨hinter y x, inter_comm _ _ ▸ hinter x y⟩
    · exact ⟨hinter y y, hinter y y⟩

/-- In the fundamental groupoid of two points there is no morphism from one point to the
other. -/
theorem fundamentalGroupoid.isEmpty_hom_of_pair (x y : E)
    (hK : IsPolyhedralComplex ({{x}, {y}} : Set (Set E))) (v w : hK.fundamentalGroupoid)
    (hvw : v ≠ w) : IsEmpty (v ⟶ w) := by
  refine ⟨fun p => ?_⟩
  have hfin : (⋃₀ ({{x}, {y}} : Set (Set E))).Finite := by
    rw [sUnion_pair]
    exact (finite_singleton x).union (finite_singleton y)
  have := hfin.to_subtype
  obtain ⟨f, -⟩ := fundamentalGroupoid.hom_exists_homOfPath p
  have h := PreconnectedSpace.constant inferInstance f.continuous (x := 0) (y := 1)
  rw [f.source, f.target] at h
  exact hvw (Subtype.ext h)

/-- Two distinct points form a polyhedral complex whose vertices are the two points, and in
its fundamental groupoid there is no morphism from one to the other. -/
theorem fundamentalGroupoid.exists_isEmpty_hom_pair {x y : E} (hxy : x ≠ y) :
    ∃ (hK : IsPolyhedralComplex ({{x}, {y}} : Set (Set E))) (v w : hK.fundamentalGroupoid),
      (fundamentalGroupoid.vertex v : E) = x ∧ (fundamentalGroupoid.vertex w : E) = y ∧
        IsEmpty (v ⟶ w) := by
  have hK := isPolyhedralComplex_pair x y
  have hx : x ∈ range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E) := by
    rw [fundamentalGroupoid.range_vertex]
    exact Or.inl rfl
  have hy : y ∈ range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : E) := by
    rw [fundamentalGroupoid.range_vertex]
    exact Or.inr rfl
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := hy
  exact ⟨hK, v, w, hv, hw, fundamentalGroupoid.isEmpty_hom_of_pair x y hK v w fun h =>
    hxy (hv.symm.trans ((congrArg (fun v : hK.fundamentalGroupoid =>
      (fundamentalGroupoid.vertex v : E)) h).trans hw))⟩

/-- A segment of the real line with its two end points is a polyhedral complex. -/
theorem isPolyhedralComplex_segment :
    IsPolyhedralComplex ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ)) := by
  have hface : ∀ z : ℝ, ∀ f : Set ℝ, f.Nonempty → IsExposed ℝ {z} f → f = {z} := fun z f hf h =>
    (subset_singleton_iff_eq.1 h.subset).resolve_left hf.ne_empty
  have h0 : Icc (0 : ℝ) 1 ∩ {0} = {0} := inter_singleton_of_mem (by norm_num)
  have h1 : Icc (0 : ℝ) 1 ∩ {1} = {1} := inter_singleton_of_mem (by norm_num)
  have h01 : ({0} : Set ℝ) ∩ {1} = ∅ := singleton_inter_eq_empty.2 (by norm_num)
  have e0 : IsExposed ℝ (Icc (0 : ℝ) 1) {0} := isExposed_Icc_left zero_le_one
  have e1 : IsExposed ℝ (Icc (0 : ℝ) 1) {1} := isExposed_Icc_right zero_le_one
  refine ⟨?_, ?_, ?_, locallyFinite_of_finite _⟩
  · rintro _ (rfl | rfl | rfl)
    · exact ⟨{0, 1}, ⟨0, by simp⟩, by
        rw [Finset.coe_pair, convexHull_pair, segment_eq_Icc zero_le_one]⟩
    · exact ⟨{0}, Finset.singleton_nonempty 0, by simp⟩
    · exact ⟨{1}, Finset.singleton_nonempty 1, by simp⟩
  · rintro _ (rfl | rfl | rfl) f hf h
    · rcases h.eq_of_Icc hf zero_le_one with rfl | rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    · exact Or.inr (Or.inl (hface 0 f hf h))
    · exact Or.inr (Or.inr (hface 1 f hf h))
  · rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl)
    · rw [inter_self]
      exact ⟨IsExposed.refl _, IsExposed.refl _⟩
    · rw [h0]
      exact ⟨e0, IsExposed.refl _⟩
    · rw [h1]
      exact ⟨e1, IsExposed.refl _⟩
    · rw [inter_comm, h0]
      exact ⟨IsExposed.refl _, e0⟩
    · rw [inter_self]
      exact ⟨IsExposed.refl _, IsExposed.refl _⟩
    · rw [h01]
      exact ⟨isExposed_empty, isExposed_empty⟩
    · rw [inter_comm, h1]
      exact ⟨IsExposed.refl _, e1⟩
    · rw [inter_comm, h01]
      exact ⟨isExposed_empty, isExposed_empty⟩
    · rw [inter_self]
      exact ⟨IsExposed.refl _, IsExposed.refl _⟩

/-- A segment of the real line with its two end points is a polyhedral complex, and the
vertices of its fundamental groupoid are the two end points. -/
theorem fundamentalGroupoid.range_vertex_segment :
    ∃ hK : IsPolyhedralComplex ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ)),
      (range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : ℝ)) = {0, 1} := by
  have hK := isPolyhedralComplex_segment
  refine ⟨hK, ?_⟩
  rw [fundamentalGroupoid.range_vertex]
  ext x
  constructor
  · rintro (h | h | h)
    · have h0 : (0 : ℝ) ∈ ({x} : Set ℝ) := h ▸ left_mem_Icc.2 zero_le_one
      have h1 : (1 : ℝ) ∈ ({x} : Set ℝ) := h ▸ right_mem_Icc.2 zero_le_one
      exact absurd ((mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm) zero_ne_one
    · exact Or.inl (singleton_eq_singleton_iff.1 h)
    · exact Or.inr (singleton_eq_singleton_iff.1 (mem_singleton_iff.1 h))
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

/-- In the fundamental groupoid of the segment with its two end points there is exactly one
morphism between any two vertices. -/
theorem fundamentalGroupoid.nonempty_unique_hom_segment :
    ∃ hK : IsPolyhedralComplex ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ)),
      ∀ v w : hK.fundamentalGroupoid, Nonempty (Unique (v ⟶ w)) := by
  have hK := isPolyhedralComplex_segment
  refine ⟨hK, fundamentalGroupoid.nonempty_unique_hom_of_convex hK ?_⟩
  have h : ⋃₀ ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ)) = Icc 0 1 := by
    rw [sUnion_insert, sUnion_pair]
    exact union_eq_left.2 (union_subset (singleton_subset_iff.2 (left_mem_Icc.2 zero_le_one))
      (singleton_subset_iff.2 (right_mem_Icc.2 zero_le_one)))
  rw [h]
  exact convex_Icc 0 1

/-- A point outside the space of a polyhedral complex can be added to the complex as a cell. -/
theorem isPolyhedralComplex_insert_singleton (hK : IsPolyhedralComplex K) {x : E}
    (hx : x ∉ ⋃₀ K) : IsPolyhedralComplex (insert {x} K) := by
  have hdisj : ∀ c ∈ K, c ∩ {x} = ∅ := fun c hc => by
    rw [inter_singleton_eq_empty]
    exact fun h => hx ⟨c, hc, h⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro c (rfl | hc)
    · exact ⟨{x}, Finset.singleton_nonempty x, by simp⟩
    · exact hK.1 c hc
  · rintro c (rfl | hc) f hf h
    · exact Or.inl ((subset_singleton_iff_eq.1 h.subset).resolve_left hf.ne_empty)
    · exact Or.inr (hK.2.1 c hc f hf h)
  · rintro c (rfl | hc) d (rfl | hd)
    · rw [inter_self]
      exact ⟨IsExposed.refl _, IsExposed.refl _⟩
    · rw [inter_comm, hdisj d hd]
      exact ⟨isExposed_empty, isExposed_empty⟩
    · rw [hdisj c hc]
      exact ⟨isExposed_empty, isExposed_empty⟩
    · exact hK.2.2.1 c hc d hd
  · -- a neighbourhood that meets finitely many cells of `K` meets at most one cell more
    intro p
    obtain ⟨U, hU, hfin⟩ := hK.2.2.2 p
    refine ⟨U, hU, ?_⟩
    refine ((hfin.image fun c : K => (⟨c, Or.inr c.2⟩ : ↥(insert {x} K))).insert
      ⟨{x}, Or.inl rfl⟩).subset ?_
    rintro ⟨c, rfl | hc⟩ hcU
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨c, hc⟩, hcU, rfl⟩

/-- The segment `[0, 1]` with its two end points and the further point `2` form a polyhedral
complex with three vertices.  In its fundamental groupoid the end points of the segment are
joined by a morphism, and there is no morphism from an end point to the further point: the
groupoid has a morphism between distinct objects, and not between all of them. -/
theorem fundamentalGroupoid.exists_hom_segment_point :
    ∃ (hK : IsPolyhedralComplex (insert {2} ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ))))
      (a b c : hK.fundamentalGroupoid), (fundamentalGroupoid.vertex a : ℝ) = 0 ∧
        (fundamentalGroupoid.vertex b : ℝ) = 1 ∧ (fundamentalGroupoid.vertex c : ℝ) = 2 ∧
          Nonempty (a ⟶ b) ∧ IsEmpty (a ⟶ c) := by
  have h2 : (2 : ℝ) ∉ ⋃₀ ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ)) := by
    rintro ⟨c, rfl | rfl | rfl, hc⟩
    · exact absurd hc.2 (by norm_num)
    · exact absurd (mem_singleton_iff.1 hc) (by norm_num)
    · exact absurd (mem_singleton_iff.1 hc) (by norm_num)
  have hK := isPolyhedralComplex_insert_singleton isPolyhedralComplex_segment h2
  have hmem : ∀ x : ℝ, {x} ∈ insert {2} ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ)) →
      ∃ v : hK.fundamentalGroupoid, (fundamentalGroupoid.vertex v : ℝ) = x := fun x hx => by
    have h : x ∈ range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : ℝ) := by
      rw [fundamentalGroupoid.range_vertex]
      exact hx
    exact h
  obtain ⟨a, ha⟩ := hmem 0 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨b, hb⟩ := hmem 1 (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨c, hc⟩ := hmem 2 (Or.inl rfl)
  refine ⟨hK, a, b, c, ha, hb, hc, ⟨fundamentalGroupoid.homOfPath
    { toFun := fun t => ⟨(t : ℝ), Icc (0 : ℝ) 1, Or.inr (Or.inl rfl), t.2⟩
      continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
      source' := Subtype.ext ha.symm
      target' := Subtype.ext hb.symm }⟩, ⟨fun p => ?_⟩⟩
  obtain ⟨f, -⟩ := fundamentalGroupoid.hom_exists_homOfPath p
  have hg : Continuous fun t : unitInterval => ((f t : ⋃₀ _) : ℝ) :=
    continuous_subtype_val.comp f.continuous
  have hsub := intermediate_value_univ (0 : unitInterval) 1 hg
  rw [f.source, f.target, ha, hc] at hsub
  obtain ⟨t, ht⟩ := hsub (show (3 / 2 : ℝ) ∈ Icc (0 : ℝ) 2 by constructor <;> norm_num)
  have ht' : (3 / 2 : ℝ) ∈ ⋃₀ (insert {2} ({Icc (0 : ℝ) 1, {0}, {1}} : Set (Set ℝ))) := by
    rw [← ht]
    exact (f t).2
  obtain ⟨d, rfl | rfl | rfl | rfl, hd⟩ := ht'
  · exact absurd (mem_singleton_iff.1 hd) (by norm_num)
  · exact absurd hd.2 (by norm_num)
  · exact absurd (mem_singleton_iff.1 hd) (by norm_num)
  · exact absurd (mem_singleton_iff.1 hd) (by norm_num)

/-- The integer points of the real line form a polyhedral complex with infinitely many cells. -/
theorem isPolyhedralComplex_range_intCast :
    IsPolyhedralComplex (range fun n : ℤ => ({(n : ℝ)} : Set ℝ)) := by
  have hinter : ∀ a b : ℝ, IsExposed ℝ ({a} : Set ℝ) ({a} ∩ {b}) := fun a b => by
    by_cases hab : a = b
    · rw [hab, inter_self]
    · rw [singleton_inter_eq_empty.2 (fun h => hab (mem_singleton_iff.1 h))]
      exact isExposed_empty
  refine ⟨?_, ?_, ?_, fun x => ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds x (by norm_num), ?_⟩⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨{(n : ℝ)}, Finset.singleton_nonempty _, by simp⟩
  · rintro _ ⟨n, rfl⟩ f hf h
    exact ⟨n, ((subset_singleton_iff_eq.1 h.subset).resolve_left hf.ne_empty).symm⟩
  · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨hinter _ _, inter_comm _ _ ▸ hinter _ _⟩
  · -- a ball of radius `1 / 2` contains at most one integer point
    refine Set.Subsingleton.finite ?_
    rintro ⟨_, n, rfl⟩ ⟨y, hy, hyx⟩ ⟨_, m, rfl⟩ ⟨z, hz, hzx⟩
    have hy' : y = (n : ℝ) := mem_singleton_iff.1 hy
    have hz' : z = (m : ℝ) := mem_singleton_iff.1 hz
    rw [hy', Metric.mem_ball, Real.dist_eq] at hyx
    rw [hz', Metric.mem_ball, Real.dist_eq] at hzx
    have hnm : |(n : ℝ) - m| < 1 := by
      have := abs_sub_le (n : ℝ) x m
      rw [abs_sub_comm x (m : ℝ)] at this
      linarith
    have h1 : |n - m| < 1 := by exact_mod_cast hnm
    have h2 : n = m := by
      have := Int.abs_lt_one_iff.1 h1
      omega
    subst h2
    rfl

/-- **An infinite complex.** The integer points of the real line form a polyhedral complex with
infinitely many cells.  The objects of its fundamental groupoid are the integer points, and
there is no morphism between two distinct objects. -/
theorem fundamentalGroupoid.exists_infinite_isEmpty_hom :
    ∃ hK : IsPolyhedralComplex (range fun n : ℤ => ({(n : ℝ)} : Set ℝ)),
      (range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : ℝ)) =
          range ((↑) : ℤ → ℝ) ∧
        Infinite hK.fundamentalGroupoid ∧
          ∀ v w : hK.fundamentalGroupoid, v ≠ w → IsEmpty (v ⟶ w) := by
  have hK := isPolyhedralComplex_range_intCast
  have hrange : (range fun v : hK.fundamentalGroupoid => (fundamentalGroupoid.vertex v : ℝ)) =
      range ((↑) : ℤ → ℝ) := by
    rw [fundamentalGroupoid.range_vertex]
    ext x
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨n, (singleton_eq_singleton_iff.1 hn)⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, rfl⟩
  have hspace : ∀ p : (⋃₀ (range fun n : ℤ => ({(n : ℝ)} : Set ℝ)) : Set ℝ),
      ∃ n : ℤ, (p : ℝ) = n := by
    rintro ⟨p, _, ⟨n, rfl⟩, hp⟩
    exact ⟨n, mem_singleton_iff.1 hp⟩
  refine ⟨hK, hrange, ?_, fun v w hvw => ⟨fun p => ?_⟩⟩
  · refine not_finite_iff_infinite.1 fun hfin => ?_
    exact (hrange ▸ infinite_range_of_injective Int.cast_injective) (finite_range _)
  · -- a path between two distinct integer points would pass through a point that is not one
    obtain ⟨f, -⟩ := fundamentalGroupoid.hom_exists_homOfPath p
    have hg : Continuous fun t : unitInterval => ((f t : ⋃₀ _) : ℝ) :=
      continuous_subtype_val.comp f.continuous
    obtain ⟨n, hn⟩ := hspace (fundamentalGroupoid.vertex v)
    obtain ⟨m, hm⟩ := hspace (fundamentalGroupoid.vertex w)
    have hnm : n ≠ m := fun h => hvw (fundamentalGroupoid.vertex_injective hK
      (hn.trans ((congrArg _ h).trans hm.symm)))
    have hno : ∀ a b : ℤ, a < b →
        ¬ Icc (a : ℝ) b ⊆ range fun t : unitInterval => ((f t : ⋃₀ _) : ℝ) := by
      intro a b hab hsub
      have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast Int.add_one_le_iff.2 hab
      obtain ⟨t, ht⟩ := hsub (show (a : ℝ) + 1 / 2 ∈ Icc (a : ℝ) b from
        ⟨by linarith, by linarith⟩)
      obtain ⟨k, hk⟩ := hspace (f t)
      have h1 : (2 * k : ℝ) = 2 * a + 1 := by
        have ht' : ((f t : ⋃₀ _) : ℝ) = (a : ℝ) + 1 / 2 := ht
        rw [hk] at ht'
        linarith
      have h2 : 2 * k = 2 * a + 1 := by exact_mod_cast h1
      omega
    rcases lt_or_gt_of_ne hnm with h | h
    · have hsub := intermediate_value_univ (0 : unitInterval) 1 hg
      rw [f.source, f.target, hn, hm] at hsub
      exact hno n m h hsub
    · have hsub := intermediate_value_univ (1 : unitInterval) 0 hg
      rw [f.source, f.target, hn, hm] at hsub
      exact hno m n h hsub

end examples

end Topology.IsPolyhedralComplex
