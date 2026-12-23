/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Lattice
import Canon.Lemmas.CWComplex.Circle
import Canon.Lemmas.CWComplex.Sum
import Canon.Lemmas.HQFT.TwoCopies

/-!
# Trivializations of the circle and of two copies of a curve

A map from the circle `ℝ / ℤ` to a pointed space makes the circle a curve over that space.  The CW
structure with one vertex and one edge and the holonomy of the map along the edge trivialize it.  A
trivialization of a curve gives one of two copies of the curve, and this is compatible with the
decomposition of the two copies as a disjoint union.

The CW structures are definitions and not instances: declare them local instances where they are
used.

## Main definitions

* `ComplementaryLemmas.CircleDouble.circleCW`, `ComplementaryLemmas.CircleDouble.doubleCW`: the CW structures of
  the circle and of two copies of a curve.
* `ComplementaryLemmas.CircleDouble.doubleUnion`: two copies of a curve as a disjoint union.
* `ComplementaryLemmas.CircleDouble.doubleTrivialization`: the trivialization of two copies.
* `ComplementaryLemmas.CircleDouble.circleTrivialization`: the trivialization of the circle.

## Main results

* `ComplementaryLemmas.CircleDouble.isDisjointUnion_doubleTrivialization`: the trivialization of two copies
  is compatible with the disjoint union.
-/

open HQFT Set Topology Topology.CWComplex
open scoped Manifold ContDiff unitInterval

universe v

noncomputable section

namespace ComplementaryLemmas.CircleDouble

variable {X : Type v} [TopologicalSpace X] {x : X}

/-- Two copies of an X-manifold are its disjoint union with itself. -/
def doubleUnion {n : ℕ} (M : XManifold.{0} X x n) : M.DisjointUnion M M.double where
  i := Sum.inl
  j := Sum.inr
  isLocalDiffeomorph_i := isLocalDiffeomorph_inl
  isLocalDiffeomorph_j := isLocalDiffeomorph_inr
  injective_i := Sum.inl_injective
  injective_j := Sum.inr_injective
  isPreserving_i := M.orientation.isPreserving_inl M.orientation
  isPreserving_j := M.orientation.isPreserving_inr M.orientation
  isCompl_range := isCompl_range_inl_range_inr
  basepoints := rfl
  charMap_i _ := rfl
  charMap_j _ := rfl

variable {M : XManifold.{0} X x 1} [CWComplex (univ : Set M.M)]

variable (M) in
/-- The CW structure of two copies of a curve. -/
@[reducible] def doubleCW : CWComplex (univ : Set M.double.M) :=
  (CWComplex.sum : CWComplex (univ : Set (M.M ⊕ M.M)))

attribute [local instance] doubleCW

/-- The system of two copies of a trivialized curve. -/
def doubleSystem (t : M.Trivialization) [IsEmpty (cell (univ : Set M.M) 2)] :
    PiSystem (univ : Set M.double.M) (FundamentalGroup X x)ᵐᵒᵖ where
  toFun ε := Sum.elim (fun e => t.system (e, ε.2)) (fun e => t.system (e, ε.2)) ε.1
  map_rev := by
    rintro ⟨e | e, b⟩ <;> exact t.system.map_rev (e, b)
  prod_boundary Δ := by
    rcases Δ with Δ | Δ <;> exact isEmptyElim (Δ : cell (univ : Set M.M) 2)

/-- An edge of the first copy is traversed like the edge of the curve. -/
theorem path_inl (e : cell (univ : Set M.M) 1) (b : Bool) (s : I) :
    (OrientedEdge.path ((Sum.inl e, b) : OrientedEdge (univ : Set M.double.M)) s : M.double.M) =
      Sum.inl (OrientedEdge.path ((e, b) : OrientedEdge (univ : Set M.M)) s) := by
  cases b <;> rfl

/-- An edge of the second copy is traversed like the edge of the curve. -/
theorem path_inr (e : cell (univ : Set M.M) 1) (b : Bool) (s : I) :
    (OrientedEdge.path ((Sum.inr e, b) : OrientedEdge (univ : Set M.double.M)) s : M.double.M) =
      Sum.inr (OrientedEdge.path ((e, b) : OrientedEdge (univ : Set M.M)) s) := by
  cases b <;> rfl

/-- The vertices of two copies in the first copy are the vertices of the curve. -/
theorem mem_vertices_inl {m : M.M} :
    (Sum.inl m : M.double.M) ∈ vertices (univ : Set M.double.M) ↔
      m ∈ vertices (univ : Set M.M) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v | v, hv⟩ := mem_iUnion.1 h
    · obtain ⟨m', hm', h⟩ := (closedCell_sum_inl (X := M.M) (Y := M.M) 0 v).subset hv
      exact mem_iUnion.2 ⟨v, Sum.inl_injective h ▸ hm'⟩
    · obtain ⟨m', -, h⟩ := (closedCell_sum_inr (X := M.M) (Y := M.M) 0 v).subset hv
      exact (Sum.inr_ne_inl h).elim
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inl v,
      (closedCell_sum_inl (X := M.M) (Y := M.M) 0 v).superset ⟨m, hv, rfl⟩⟩

/-- The vertices of two copies in the second copy are the vertices of the curve. -/
theorem mem_vertices_inr {m : M.M} :
    (Sum.inr m : M.double.M) ∈ vertices (univ : Set M.double.M) ↔
      m ∈ vertices (univ : Set M.M) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨v | v, hv⟩ := mem_iUnion.1 h
    · obtain ⟨m', -, h⟩ := (closedCell_sum_inl (X := M.M) (Y := M.M) 0 v).subset hv
      exact (Sum.inl_ne_inr h).elim
    · obtain ⟨m', hm', h⟩ := (closedCell_sum_inr (X := M.M) (Y := M.M) 0 v).subset hv
      exact mem_iUnion.2 ⟨v, Sum.inr_injective h ▸ hm'⟩
  · obtain ⟨v, hv⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨Sum.inr v,
      (closedCell_sum_inr (X := M.M) (Y := M.M) 0 v).superset ⟨m, hv, rfl⟩⟩

/-- The system of two copies of a trivialized curve is characteristic. -/
theorem isCharacteristic_doubleSystem (t : M.Trivialization) [IsEmpty (cell (univ : Set M.M) 2)] :
    M.double.IsCharacteristic (doubleSystem t) := by
  obtain ⟨f, ⟨hv, hf⟩, ⟨F⟩⟩ := t.isCharacteristic
  refine ⟨⟨Sum.elim f f, f.continuous.sumElim f.continuous⟩, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · rintro ⟨m | m, hm⟩
    · exact hv ⟨m, mem_vertices_inl.1 hm⟩
    · exact hv ⟨m, mem_vertices_inr.1 hm⟩
  · rintro ⟨e | e, b⟩ <;> refine (hf (e, b)).trans (congrArg (fun γ : Path x x =>
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))
        (Path.ext (funext fun s => ?_)))
    · exact (congrArg (Sum.elim f f) (path_inl e b s)).symm
    · exact (congrArg (Sum.elim f f) (path_inr e b s)).symm
  · let G : M.M → C(I, X) := fun m => ⟨fun s => F (s, m), by fun_prop⟩
    have hG : Continuous G := ContinuousMap.continuous_of_continuous_uncurry _
      (F.continuous.comp continuous_swap)
    exact
      { toFun := fun q => Sum.elim G G q.2 q.1
        continuous_toFun := by
          have : Continuous (Sum.elim G G : M.M ⊕ M.M → C(I, X)) := hG.sumElim hG
          exact continuous_eval.comp ((this.comp continuous_snd).prodMk continuous_fst)
        map_zero_left := by rintro (m | m) <;> exact F.map_zero_left m
        map_one_left := by rintro (m | m) <;> exact F.map_one_left m
        prop' := by
          rintro s _ (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩) <;> exact F.prop' s m hm }

/-- Two copies of a trivialized curve, trivialized. -/
def doubleTrivialization (t : M.Trivialization) [IsEmpty (cell (univ : Set M.M) 2)] :
    M.double.Trivialization where
  isCWDecomposition :=
    { hasRegularFaces := by
        rintro (Δ | Δ) <;> exact isEmptyElim (Δ : cell (univ : Set M.M) 2)
      basepoints_subset := by
        rintro _ (⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩)
        · exact mem_vertices_inl.2 (t.isCWDecomposition.basepoints_subset hm)
        · exact mem_vertices_inr.2 (t.isCWDecomposition.basepoints_subset hm) }
  system := doubleSystem t
  isCharacteristic := isCharacteristic_doubleSystem t
  k := t.k + t.k
  edge := finSumFinEquiv.symm.trans (Equiv.sumCongr t.edge t.edge)
  positive := Sum.elim t.positive t.positive
  isPositive := by
    rintro (e | e) s h0 h1
    · have h (p q : M.M) : extChartAt (𝓡 1) (Sum.inl p : M.M ⊕ M.M) (Sum.inl q) =
          extChartAt (𝓡 1) p q := extChartAt_inl_apply
      filter_upwards [t.isPositive e s h0 h1] with r hr
      rw [path_inl, path_inl]
      exact hr.trans_eq (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) => _ * (a 0 - b 0))
        (h _ _).symm (h _ _).symm)
    · have h (p q : M.M) : extChartAt (𝓡 1) (Sum.inr p : M.M ⊕ M.M) (Sum.inr q) =
          extChartAt (𝓡 1) p q := extChartAt_inr_apply
      filter_upwards [t.isPositive e s h0 h1] with r hr
      rw [path_inr, path_inr]
      exact hr.trans_eq (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin 1) => _ * (a 0 - b 0))
        (h _ _).symm (h _ _).symm)

/-- The trivialization of two copies is the disjoint union of the trivialization with itself. -/
theorem isDisjointUnion_doubleTrivialization (t : M.Trivialization)
    [IsEmpty (cell (univ : Set M.M) 2)] :
    XManifold.Trivialization.IsDisjointUnion (doubleUnion M) t t (doubleTrivialization t) := by
  refine ⟨Equiv.refl _, ?_, ?_⟩
  · rintro _ b rfl
    exact ⟨⟨ContinuousMap.id _, monotone_id, rfl, rfl, fun s => path_inl b _ s⟩, rfl⟩
  · rintro _ b rfl
    exact ⟨⟨ContinuousMap.id _, monotone_id, rfl, rfl, fun s => path_inr b _ s⟩, rfl⟩

/-! ### The circle -/

section Circle

open Canon.Models.Annulus HQFT.Model

variable (g : C(Circ, X)) (hg : g 0 = x)

/-- The circle with one vertex, the base point, and one edge. -/
@[reducible] def circleCW : CWComplex (univ : Set (circleX g hg).M) := UnitAddCircle.cwComplex

attribute [local instance] circleCW

/-- The circle has no faces. -/
theorem isEmpty_faces : IsEmpty (cell (univ : Set (circleX g hg).M) 2) :=
  UnitAddCircle.isEmpty_cell_add_two 0

attribute [local instance] isEmpty_faces

/-- The edge of the circle is traversed once in the positive direction. -/
theorem path_edge (e : cell (univ : Set (circleX g hg).M) 1) (s : I) :
    (OrientedEdge.path ((e, true) : OrientedEdge (univ : Set (circleX g hg).M)) s : Circ) =
      ((s : ℝ) : Circ) := by
  refine (UnitAddCircle.map_edge e _).trans (congrArg _ ?_)
  ring

/-- The map `g` sends every vertex of the circle to the base point. -/
theorem map_vertex (v : vertices (univ : Set (circleX g hg).M)) : (circleX g hg).charMap v = x := by
  obtain ⟨w, hw⟩ := mem_iUnion.1 v.2
  exact (congrArg g (UnitAddCircle.image_single_subset _ hw)).trans hg

/-- The holonomy of the map `g` along an edge of the circle. -/
def holonomy (ε : OrientedEdge (univ : Set (circleX g hg).M)) : (FundamentalGroup X x)ᵐᵒᵖ :=
  MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((ε.path.map (circleX g hg).charMap.continuous).cast (map_vertex g hg ε.src).symm
      (map_vertex g hg ε.tgt).symm)))

/-- The holonomies of the map `g` along the edge of the circle form a system. -/
def circleSystem : PiSystem (univ : Set (circleX g hg).M) (FundamentalGroup X x)ᵐᵒᵖ where
  toFun := holonomy g hg
  map_rev := by
    rintro ⟨e, _ | _⟩
    · exact (inv_inv (holonomy g hg (e, true))).symm
    · rfl
  prod_boundary Δ := isEmptyElim Δ

/-- The circle with its map `g`, trivialized. -/
def circleTrivialization : (circleX g hg).Trivialization where
  isCWDecomposition :=
    { hasRegularFaces := fun Δ => isEmptyElim Δ
      basepoints_subset := by
        rintro _ rfl
        exact mem_iUnion.2 ⟨UnitAddCircle.vertex, 0, by simp, rfl⟩ }
  system := circleSystem g hg
  isCharacteristic := ⟨(circleX g hg).charMap, ⟨map_vertex g hg, fun _ => rfl⟩, .refl _⟩
  k := 1
  edge := Equiv.ofUnique (Fin 1) Unit
  positive _ := true
  isPositive e t _ _ := by
    obtain ⟨k, hk⟩ := L_eventually (ne_base ((t : ℝ) : Circ))
    have h := (continuous_subtype_val.tendsto t).eventually hk
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h] with s hs hs'
    rw [path_edge, path_edge]
    change 0 < (((1 : ℤˣ) : ℤ) : ℝ) * (L (base ((t : ℝ) : Circ)) ((s : ℝ) : Circ) -
      L (base ((t : ℝ) : Circ)) ((t : ℝ) : Circ))
    rw [hs', hk.self_of_nhds]
    norm_num
    exact hs

end Circle

end ComplementaryLemmas.CircleDouble
