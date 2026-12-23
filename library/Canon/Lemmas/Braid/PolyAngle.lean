/-
The braid of a polygonal link that winds around the vertical axis.
-/
import Canon.Lemmas.Braid.ConfLoop.AngularPath
import Canon.Lemmas.PLMarkov.Defs
import Mathlib.Data.List.GetD
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The braid of a polygonal link

A polygonal link in 3-space all of whose edges run counterclockwise around the vertical axis
winds around the axis like a closed braid: every half-plane bounded by the axis meets it in the
same number of points, and as the half-plane turns once around the axis these points move in the
half-plane and braid.  This file defines the braid of such a link directly from its point set and
shows that it is well defined.

## Main definitions

* `Braid.polyCurve p`: the polygon through the points `p j`, `j : ℤ`, as a curve; the vertex `p j`
  is met at the parameter `j`.
* `Braid.vertexSeq l`, `Braid.polyPath P`: the vertices of a closed polygon as a periodic
  sequence, and the closed paths of period `2π` along the components of a polygonal link.
* `Braid.IsStrands S r z`: the continuous strands `r`, `z` are the sections of the point set `S`
  by the half-planes bounded by the vertical axis.
* `Braid.Braids P x`: the braid `x` is the holonomy of the strands of the polygonal link `P`.

## Main results

* `Braid.continuous_polyCurve`: a polygon depends continuously on its vertices and the parameter.
* `Braid.isWinding_polyPath`: the paths along an embedded polygonal link with counterclockwise
  edges wind around the axis; `Braid.iUnion_range_polyPath`: they sweep out its point set.
* `Braid.IsStrands.exists_perm`: the strands of a point set are unique up to their numbering.
* `Braid.Braids.unique`: a polygonal link has at most one braid.
* `Braid.IsHolonomyOf.braids`: the braid of a polygonal link is the holonomy of any winding system
  of curves that sweeps out its point set.
* `Braid.IsStrands.isConj_of_holonomy`: the holonomies of the strands of a point set over a full
  turn from any two base angles are conjugate.
* `Braid.IsStrands.exists_strand`, `Braid.IsStrands.exists_edge`: a continuous curve in the point
  set that crosses the half-planes in the order of their angles runs along one strand; so does
  every edge that runs counterclockwise, with the explicit coordinates `Braid.edgeRadius` and
  `Braid.edgeHeight`; `Braid.eq_edge_of_mem_segment`: these are the only points of the edge in
  the half-planes.
* `Braid.exists_strands_of_tooth`: the strands of a polygonal link in which an edge `A B` is
  replaced by three edges `A C`, `C D`, `D B` that run once more around the axis, in terms of the
  strands of the link itself; `Braid.card_strands_of_tooth`: there is one strand more;
  `Braid.exists_cyl_of_cross2_pos`: the polar angles of the points of a counterclockwise edge.
-/

open PolyLink Real Set

namespace Braid

/-! ### Polygons as curves -/
/-- The closed unit intervals between consecutive integers form a locally finite family. -/
theorem locallyFinite_Icc_intCast : LocallyFinite fun j : ℤ => Set.Icc (j : ℝ) (j + 1) := by
  intro t
  refine ⟨Set.Ioo (t - 1) (t + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  refine (Set.finite_Icc (⌊t⌋ - 2) (⌊t⌋ + 2)).subset ?_
  rintro j ⟨s, hs1, hs2⟩
  have h1 := Int.floor_le t
  have h2 := Int.lt_floor_add_one t
  constructor
  · have h3 : ((⌊t⌋ - 2 : ℤ) : ℝ) < (j : ℝ) + 1 := by
      push_cast
      linarith [hs1.2, hs2.1]
    have h4 : (⌊t⌋ - 2 : ℤ) < j + 1 := by exact_mod_cast h3
    omega
  · have h3 : (j : ℝ) < ((⌊t⌋ + 2 : ℤ) : ℝ) := by
      push_cast
      linarith [hs1.1, hs2.2]
    have h4 : j < ⌊t⌋ + 2 := by exact_mod_cast h3
    omega

/-- A function of a parameter and a real number that agrees, on every strip between two
consecutive integers, with a function that is continuous on this strip, is continuous. -/
theorem continuous_of_eqOn_strips {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X × ℝ → Y} (G : ℤ → X × ℝ → Y)
    (hG : ∀ j : ℤ, ContinuousOn (G j) {q | (j : ℝ) ≤ q.2 ∧ q.2 ≤ j + 1})
    (h : ∀ (j : ℤ) (q : X × ℝ), (j : ℝ) ≤ q.2 → q.2 ≤ j + 1 → g q = G j q) : Continuous g := by
  have hlf : LocallyFinite fun j : ℤ => {q : X × ℝ | (j : ℝ) ≤ q.2 ∧ q.2 ≤ j + 1} :=
    locallyFinite_Icc_intCast.preimage_continuous continuous_snd
  refine hlf.continuous ?_ (fun j => ?_) (fun j => ?_)
  · refine Set.eq_univ_of_forall fun q => Set.mem_iUnion.2 ⟨⌊q.2⌋, Int.floor_le _, ?_⟩
    exact (Int.lt_floor_add_one _).le
  · exact isClosed_le (continuous_const) continuous_snd |>.inter
      (isClosed_le continuous_snd continuous_const)
  · exact (hG j).congr fun q hq => h j q hq.1 hq.2

/-- The closed polygon through the points of a sequence: the vertex `p j` is met at the
parameter `j`, and between two consecutive integers the curve runs along the straight edge. -/
noncomputable def polyCurve (p : ℤ → R3) (t : ℝ) : R3 :=
  AffineMap.lineMap (p ⌊t⌋) (p (⌊t⌋ + 1)) (Int.fract t)

/-- Between the integers `j` and `j + 1` the polygon runs along the edge from `p j` to
`p (j + 1)`. -/
theorem polyCurve_of_mem (p : ℤ → R3) {j : ℤ} {t : ℝ} (h1 : (j : ℝ) ≤ t) (h2 : t ≤ j + 1) :
    polyCurve p t = AffineMap.lineMap (p j) (p (j + 1)) (t - j) := by
  rcases h2.lt_or_eq with h2 | rfl
  · have hfl : ⌊t⌋ = j := Int.floor_eq_iff.2 ⟨h1, h2⟩
    rw [polyCurve, hfl, Int.fract, hfl]
  · have hfl : ⌊(j : ℝ) + 1⌋ = j + 1 := by
      have : ((j : ℝ) + 1) = ((j + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_intCast]
    have hfr : Int.fract ((j : ℝ) + 1) = 0 := by
      have : ((j : ℝ) + 1) = ((j + 1 : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.fract_intCast]
    rw [polyCurve, hfl, hfr]
    simp

/-- A polygon through a periodic sequence of points is a periodic curve. -/
theorem polyCurve_add_intCast {p : ℤ → R3} {k : ℤ} (hper : ∀ j, p (j + k) = p j) (t : ℝ) :
    polyCurve p (t + k) = polyCurve p t := by
  rw [polyCurve, polyCurve, Int.floor_add_intCast, Int.fract_add_intCast, hper,
    show ⌊t⌋ + k + 1 = ⌊t⌋ + 1 + k by ring, hper]

/-- The polygon through a sequence of points depends continuously on the points and on the
parameter. -/
theorem continuous_polyCurve {X : Type*} [TopologicalSpace X] {p : X → ℤ → R3}
    (hp : ∀ j, Continuous fun x => p x j) :
    Continuous fun q : X × ℝ => polyCurve (p q.1) q.2 := by
  refine continuous_of_eqOn_strips
    (fun j q => AffineMap.lineMap (p q.1 j) (p q.1 (j + 1)) (q.2 - j)) (fun j => ?_)
    (fun j q h1 h2 => polyCurve_of_mem _ h1 h2)
  have h1 : Continuous fun q : X × ℝ => p q.1 j := (hp j).comp continuous_fst
  have h2 : Continuous fun q : X × ℝ => p q.1 (j + 1) := (hp (j + 1)).comp continuous_fst
  have h3 : Continuous fun q : X × ℝ => q.2 - (j : ℝ) := continuous_snd.sub continuous_const
  have : Continuous fun q : X × ℝ => AffineMap.lineMap (p q.1 j) (p q.1 (j + 1)) (q.2 - j) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
    exact (h3.smul (h2.sub h1)).add h1
  exact this.continuousOn




/-- On the line through `a` and `b`, the signed area of the points with parameters `s` and `t`
is `t - s` times the signed area of `a` and `b`. -/
theorem cross2_lineMap_lineMap (a b : R3) (s t : ℝ) :
    cross2 (AffineMap.lineMap a b s) (AffineMap.lineMap a b t) = (t - s) * cross2 a b := by
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, cross2, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- On a polygon all of whose edges run counterclockwise around the axis, of two points of one
edge the later one lies counterclockwise from the earlier one. -/
theorem cross2_polyCurve_pos {p : ℤ → R3} (hpos : ∀ j, 0 < cross2 (p j) (p (j + 1))) {j : ℤ}
    {s t : ℝ} (hs : (j : ℝ) ≤ s) (hst : s < t) (ht : t ≤ j + 1) :
    0 < cross2 (polyCurve p s) (polyCurve p t) := by
  rw [polyCurve_of_mem p hs (hst.le.trans ht), polyCurve_of_mem p (hs.trans hst.le) ht,
    cross2_lineMap_lineMap]
  exact mul_pos (by linarith) (hpos j)

/-! ### The path of a polygonal link -/

/-- The vertices of the closed polygon with vertex list `l` as a periodic sequence: the vertex
number `j` modulo the number of vertices. -/
noncomputable def vertexSeq (l : List R3) (j : ℤ) : R3 :=
  l.getD (j % (l.length : ℤ)).toNat 0

/-- The periodic sequence of the vertices of a list has the length of the list as a period. -/
theorem vertexSeq_add_length (l : List R3) (j : ℤ) :
    vertexSeq l (j + l.length) = vertexSeq l j := by
  rw [vertexSeq, vertexSeq, Int.add_emod_right]

/-- The residue of an integer modulo the length of a nonempty list is an index of the list. -/
theorem toNat_emod_lt {l : List R3} (hl : l ≠ []) (j : ℤ) :
    (j % (l.length : ℤ)).toNat < l.length := by
  have h0 : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have h1 := Int.emod_nonneg j h0.ne'
  have h2 := Int.emod_lt_of_pos j h0
  omega

/-- The periodic sequence of the vertices of a nonempty list takes the entry of the list at the
residue of the index modulo the length. -/
theorem vertexSeq_eq_getElem {l : List R3} (hl : l ≠ []) (j : ℤ) :
    vertexSeq l j = l[(j % (l.length : ℤ)).toNat]'(toNat_emod_lt hl j) := by
  rw [vertexSeq, List.getD_eq_getElem _ _ (toNat_emod_lt hl j)]

/-- Every term of the periodic sequence of the vertices of a nonempty list is in the list. -/
theorem vertexSeq_mem {l : List R3} (hl : l ≠ []) (j : ℤ) : vertexSeq l j ∈ l := by
  rw [vertexSeq_eq_getElem hl]
  exact List.getElem_mem _

/-- At an index of the list, the periodic sequence of its vertices is the entry at this index. -/
theorem vertexSeq_natCast {l : List R3} {i : ℕ} (hi : i < l.length) :
    vertexSeq l i = l[i] := by
  have hl : l ≠ [] := List.length_pos_iff.1 (by omega)
  rw [vertexSeq_eq_getElem hl]
  congr 1
  rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt hi]

/-- The `i`-th edge of a vertex list joins its `i`-th vertex to the cyclically next one. -/
theorem getElem_edgeList (l : List R3) {i : ℕ} (hi : i < l.length) :
    (edgeList l)[i]'(by rwa [length_edgeList]) =
      (l[i], l[(i + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  simp [edgeList, List.getElem_rotate]

/-- Consecutive vertices of the periodic sequence span an edge of the closed polygon. -/
theorem vertexSeq_mem_edgeList {l : List R3} (hl : l ≠ []) (j : ℤ) :
    (vertexSeq l j, vertexSeq l (j + 1)) ∈ edgeList l := by
  have h0 : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have hi := toNat_emod_lt hl j
  have hi' : (j % (l.length : ℤ)).toNat < (edgeList l).length := by rwa [length_edgeList]
  have hget : (edgeList l)[(j % (l.length : ℤ)).toNat]'hi' =
      (vertexSeq l j, vertexSeq l (j + 1)) := by
    rw [getElem_edgeList l hi, vertexSeq_eq_getElem hl, vertexSeq_eq_getElem hl]
    congr 2
    have h1 := Int.emod_nonneg j h0.ne'
    have h2 : ((j + 1) % (l.length : ℤ)) = ((j % (l.length : ℤ)) + 1) % (l.length : ℤ) := by
      rw [Int.emod_add_emod]
    rw [h2]
    have h3 : ((j % (l.length : ℤ)).toNat : ℤ) = j % (l.length : ℤ) := Int.toNat_of_nonneg h1
    rw [← h3, ← Int.natCast_one, ← Int.natCast_add, ← Int.natCast_mod, Int.toNat_natCast,
      Int.toNat_natCast]
  rw [← hget]
  exact List.getElem_mem _

/-- Every edge of the closed polygon is spanned by two consecutive vertices of the periodic
sequence. -/
theorem exists_vertexSeq_of_mem_edgeList {l : List R3} {e : R3 × R3} (he : e ∈ edgeList l) :
    ∃ j : ℤ, e = (vertexSeq l j, vertexSeq l (j + 1)) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have hi' : i < l.length := by rwa [length_edgeList] at hi
  have hl : l ≠ [] := List.length_pos_iff.1 (by omega)
  refine ⟨i, ?_⟩
  rw [getElem_edgeList l hi', vertexSeq_natCast hi', vertexSeq_eq_getElem hl]
  congr 2

/-- In a closed polygon without repeated vertices the periodic sequence takes the same value
only at indices that differ by a multiple of the number of vertices. -/
theorem exists_eq_mul_of_vertexSeq_eq {l : List R3} (hnd : l.Nodup) (hl : l ≠ []) {j j' : ℤ}
    (h : vertexSeq l j = vertexSeq l j') : ∃ q : ℤ, j - j' = q * l.length := by
  rw [vertexSeq_eq_getElem hl, vertexSeq_eq_getElem hl] at h
  have h1 := (List.Nodup.getElem_inj_iff hnd).1 h
  have h0 : (0 : ℤ) < l.length := by exact_mod_cast List.length_pos_iff.2 hl
  have h2 : j % (l.length : ℤ) = j' % (l.length : ℤ) := by
    have := Int.emod_nonneg j h0.ne'
    have := Int.emod_nonneg j' h0.ne'
    omega
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h2)
  exact ⟨q, by rw [hq]; ring⟩

variable {n : ℕ}

/-- The polygon through the vertices of a component of a polygonal link runs in its point
set. -/
theorem polyCurve_vertexSeq_mem_carrier {P : PolyLink n} {i : Fin n} (hne : P i ≠ []) (t : ℝ) :
    polyCurve (vertexSeq (P i)) t ∈ P.carrier :=
  ⟨(vertexSeq (P i) ⌊t⌋, vertexSeq (P i) (⌊t⌋ + 1)), ⟨i, vertexSeq_mem_edgeList hne _⟩,
    lineMap_mem_segment ℝ _ _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩⟩

/-- Every point of a polygonal link is met by the polygon through the vertices of one of its
components. -/
theorem exists_polyCurve_vertexSeq_eq {P : PolyLink n} {x : R3} (hx : x ∈ P.carrier) :
    ∃ i t, polyCurve (vertexSeq (P i)) t = x := by
  obtain ⟨e, ⟨i, he⟩, hxe⟩ := hx
  obtain ⟨j, rfl⟩ := exists_vertexSeq_of_mem_edgeList he
  rw [segment_eq_image_lineMap] at hxe
  obtain ⟨s, hs, rfl⟩ := hxe
  refine ⟨i, j + s, ?_⟩
  rw [polyCurve_of_mem _ (j := j) (by linarith [hs.1]) (by linarith [hs.2]), add_sub_cancel_left]

/-- The polygons through the vertices of the components of an embedded polygonal link are simple
closed and pairwise disjoint. -/
theorem eq_of_polyCurve_vertexSeq_eq {P : PolyLink n} (hP : P.Embedded) {i i' : Fin n}
    {t t' : ℝ} (h : polyCurve (vertexSeq (P i)) t = polyCurve (vertexSeq (P i')) t') :
    i = i' ∧ ∃ q : ℤ, t - t' = q * (P i).length := by
  have hne : ∀ c, P c ≠ [] := fun c => List.length_pos_iff.1 (by have := hP.three_le c; omega)
  set j := ⌊t⌋ with hj
  set j' := ⌊t'⌋ with hj'
  have he : (vertexSeq (P i) j, vertexSeq (P i) (j + 1)) ∈ P.edges :=
    ⟨i, vertexSeq_mem_edgeList (hne i) j⟩
  have he' : (vertexSeq (P i') j', vertexSeq (P i') (j' + 1)) ∈ P.edges :=
    ⟨i', vertexSeq_mem_edgeList (hne i') j'⟩
  have hAB := hP.fst_ne_snd he
  have hAB' := hP.fst_ne_snd he'
  have hτ := Int.fract_lt_one t
  have hτ' := Int.fract_lt_one t'
  have hx : polyCurve (vertexSeq (P i)) t ∈
      segment ℝ (vertexSeq (P i) j) (vertexSeq (P i) (j + 1)) :=
    lineMap_mem_segment ℝ _ _ ⟨Int.fract_nonneg t, hτ.le⟩
  have hx' : polyCurve (vertexSeq (P i)) t ∈
      segment ℝ (vertexSeq (P i') j') (vertexSeq (P i') (j' + 1)) := by
    rw [h]
    exact lineMap_mem_segment ℝ _ _ ⟨Int.fract_nonneg t', hτ'.le⟩
  -- the two points are at the same place of edges with the same starting point
  have key : vertexSeq (P i) j = vertexSeq (P i') j' ∧ Int.fract t = Int.fract t' := by
    by_cases hee : (vertexSeq (P i) j, vertexSeq (P i) (j + 1)) =
        (vertexSeq (P i') j', vertexSeq (P i') (j' + 1))
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hee
      refine ⟨h1, ?_⟩
      have h3 : AffineMap.lineMap (vertexSeq (P i) j) (vertexSeq (P i) (j + 1)) (Int.fract t) =
          AffineMap.lineMap (vertexSeq (P i) j) (vertexSeq (P i) (j + 1)) (Int.fract t') := by
        have h4 : polyCurve (vertexSeq (P i')) t' = AffineMap.lineMap (vertexSeq (P i) j)
            (vertexSeq (P i) (j + 1)) (Int.fract t') := by
          rw [h1, h2, polyCurve]
        rw [← h4, ← h, polyCurve]
      exact (AffineMap.lineMap_eq_lineMap_iff.1 h3).resolve_left hAB
    · obtain ⟨h1, h2⟩ := hP.inter _ he _ he' hee _ hx hx'
      have h3 : Int.fract t = 0 := by
        rcases h1 with h1 | h1
        · exact (AffineMap.lineMap_eq_left_iff.1 h1).resolve_left hAB
        · have := (AffineMap.lineMap_eq_right_iff.1 h1).resolve_left hAB
          linarith
      have h4 : Int.fract t' = 0 := by
        rw [h] at h2
        rcases h2 with h2 | h2
        · exact (AffineMap.lineMap_eq_left_iff.1 h2).resolve_left hAB'
        · have := (AffineMap.lineMap_eq_right_iff.1 h2).resolve_left hAB'
          linarith
      refine ⟨?_, h3.trans h4.symm⟩
      have h5 : polyCurve (vertexSeq (P i)) t = vertexSeq (P i) j := by
        rw [polyCurve, h3, AffineMap.lineMap_apply_zero]
      have h6 : polyCurve (vertexSeq (P i')) t' = vertexSeq (P i') j' := by
        rw [polyCurve, h4, AffineMap.lineMap_apply_zero]
      rw [← h5, ← h6, h]
  obtain ⟨hv, hfr⟩ := key
  have hii : i = i' := by
    by_contra hne'
    exact hP.disjoint i i' hne' _ (vertexSeq_mem (hne i) j) (hv ▸ vertexSeq_mem (hne i') j')
  subst hii
  obtain ⟨q, hq⟩ := exists_eq_mul_of_vertexSeq_eq (hP.nodup i) (hne i) hv
  refine ⟨rfl, q, ?_⟩
  have h1 := Int.floor_add_fract t
  have h2 := Int.floor_add_fract t'
  have h3 : ((j - j' : ℤ) : ℝ) = ((q * (P i).length : ℤ) : ℝ) := by rw [hq]
  push_cast at h3
  rw [← h1, ← h2, hfr, ← h3]
  ring

/-- The closed path of period `2π` along the component `i` of the polygonal link `P`: it runs
through the vertices in the order of the list and along every edge with a constant speed. -/
noncomputable def polyPath (P : PolyLink n) (i : Fin n) (t : ℝ) : R3 :=
  polyCurve (vertexSeq (P i)) ((P i).length / (2 * π) * t)

/-- The paths along the components of a polygonal link sweep out its point set. -/
theorem iUnion_range_polyPath {P : PolyLink n} (hne : ∀ i, P i ≠ []) :
    (⋃ i, range (polyPath P i)) = P.carrier := by
  apply Set.Subset.antisymm
  · rintro x hx
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
    exact polyCurve_vertexSeq_mem_carrier (hne i) _
  · intro x hx
    obtain ⟨i, t, rfl⟩ := exists_polyCurve_vertexSeq_eq hx
    have hk : (0 : ℝ) < (P i).length := by exact_mod_cast List.length_pos_iff.2 (hne i)
    refine mem_iUnion.2 ⟨i, t * (2 * π) / (P i).length, ?_⟩
    have hpi : (2 * π) ≠ 0 := by positivity
    simp only [polyPath]
    congr 1
    field_simp

/-- **The paths along the components of an embedded polygonal link all of whose edges run
counterclockwise around the vertical axis wind around the axis.** -/
theorem isWinding_polyPath {P : PolyLink n} (hP : P.Embedded)
    (hpos : ∀ e ∈ P.edges, 0 < cross2 e.1 e.2) : IsWinding (polyPath P) := by
  have hne : ∀ c, P c ≠ [] := fun c => List.length_pos_iff.1 (by have := hP.three_le c; omega)
  have hT : ∀ c, (0 : ℝ) < ((P c).length : ℝ) := fun c =>
    Nat.cast_pos.2 (List.length_pos_iff.2 (hne c))
  have hγ : ∀ c, Continuous (polyCurve (vertexSeq (P c))) := by
    intro c
    have h1 : Continuous fun q : Unit × ℝ => polyCurve (vertexSeq (P c)) q.2 :=
      continuous_polyCurve (X := Unit) (p := fun _ => vertexSeq (P c)) fun j => continuous_const
    have h2 : Continuous fun t : ℝ => ((), t) := by fun_prop
    have h3 := h1.comp h2
    rw [continuous_iff_continuousAt] at h3 ⊢
    exact fun t => h3 t
  have hper : ∀ c, Function.Periodic (polyCurve (vertexSeq (P c))) ((P c).length : ℝ) := by
    intro c t
    have h1 := polyCurve_add_intCast (p := vertexSeq (P c)) (k := ((P c).length : ℤ))
      (fun j => vertexSeq_add_length (P c) j) t
    rw [Int.cast_natCast] at h1
    exact h1
  have hchord : ∀ c t, ∃ ε > 0, ∀ s, t < s → s < t + ε →
      0 < polyCurve (vertexSeq (P c)) t 0 * polyCurve (vertexSeq (P c)) s 1 -
        polyCurve (vertexSeq (P c)) t 1 * polyCurve (vertexSeq (P c)) s 0 := by
    intro c t
    refine ⟨⌊t⌋ + 1 - t, by linarith [Int.lt_floor_add_one t], fun s hts hs => ?_⟩
    exact cross2_polyCurve_pos (fun j => hpos _ ⟨c, vertexSeq_mem_edgeList (hne c) j⟩)
      (Int.floor_le t) hts (by linarith)
  exact isWinding_comp_mul hT hγ hper hchord fun c c' t t' h => eq_of_polyCurve_vertexSeq_eq hP h

/-! ### Strands of a point set -/

/-- The `m + 1` strands `r`, `z` are the sections of the point set `S` by the half-planes
bounded by the vertical axis: `r a θ` and `z a θ` are the distance from the axis and the height
of the strand `a` at the angle `θ`; the strands are continuous, and at every angle `θ` they pass
through pairwise distinct points, which are exactly the points of `S` in the open half-plane
at the angle `θ`. -/
structure IsStrands {m : ℕ} (S : Set R3) (r z : Fin (m + 1) → ℝ → ℝ) : Prop where
  /-- The distances from the axis are continuous. -/
  continuous_radius : ∀ a, Continuous (r a)
  /-- The heights are continuous. -/
  continuous_height : ∀ a, Continuous (z a)
  /-- The strands do not meet the axis. -/
  radius_pos : ∀ a θ, 0 < r a θ
  /-- At every angle distinct strands are at distinct points. -/
  injective : ∀ θ a b, r a θ = r b θ → z a θ = z b θ → a = b
  /-- At every angle the strands pass through the points of `S` in the half-plane. -/
  mem_iff : ∀ θ ρ ζ, 0 < ρ → (ClosedBraid.cyl (ρ, ζ) θ ∈ S ↔ ∃ a, r a θ = ρ ∧ z a θ = ζ)

namespace IsStrands

variable {m m' : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ} {r' z' : Fin (m' + 1) → ℝ → ℝ}

/-- Every strand of one system of strands of a point set is, at a given angle, at the place of
a strand of any other system. -/
theorem exists_eq (h : IsStrands S r z) (h' : IsStrands S r' z') (θ : ℝ) (b : Fin (m' + 1)) :
    ∃ a, r a θ = r' b θ ∧ z a θ = z' b θ :=
  (h.mem_iff θ _ _ (h'.radius_pos b θ)).1 ((h'.mem_iff θ _ _ (h'.radius_pos b θ)).2 ⟨b, rfl, rfl⟩)

/-- Two systems of strands of the same point set have the same number of strands. -/
theorem card_eq (h : IsStrands S r z) (h' : IsStrands S r' z') : m = m' := by
  have key : ∀ {k k' : ℕ} {ρ ζ : Fin (k + 1) → ℝ → ℝ} {ρ' ζ' : Fin (k' + 1) → ℝ → ℝ},
      IsStrands S ρ ζ → IsStrands S ρ' ζ' → k' ≤ k := by
    intro k k' ρ ζ ρ' ζ' h h'
    choose f hf using h.exists_eq h' 0
    have hinj : Function.Injective f := by
      intro b b' hbb
      refine h'.injective 0 b b' ?_ ?_
      · rw [← (hf b).1, ← (hf b').1, hbb]
      · rw [← (hf b).2, ← (hf b').2, hbb]
    have := Fintype.card_le_of_injective f hinj
    simpa using this
  exact le_antisymm (key h' h) (key h h')

/-- **The strands of a point set are unique up to their numbering.** -/
theorem exists_perm {r' z' : Fin (m + 1) → ℝ → ℝ} (h : IsStrands S r z) (h' : IsStrands S r' z') :
    ∃ τ : Equiv.Perm (Fin (m + 1)), ∀ a θ, r' a θ = r (τ a) θ ∧ z' a θ = z (τ a) θ := by
  choose f hf using h.exists_eq h'
  -- the strand of the first system at the place of a given strand of the second system does
  -- not depend on the angle
  have hloc : ∀ b, IsLocallyConstant fun θ => f θ b := by
    intro b
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ₀
    have hev : ∀ a, a ≠ f θ₀ b → ∀ᶠ θ in nhds θ₀, (r a θ, z a θ) ≠ (r' b θ, z' b θ) := by
      intro a ha
      have hc : Continuous fun θ => ((r a θ, z a θ), (r' b θ, z' b θ)) :=
        ((h.continuous_radius a).prodMk (h.continuous_height a)).prodMk
          ((h'.continuous_radius b).prodMk (h'.continuous_height b))
      have hopen : IsOpen {θ | (r a θ, z a θ) ≠ (r' b θ, z' b θ)} :=
        isOpen_ne_fun hc.fst hc.snd
      refine hopen.mem_nhds ?_
      intro heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      exact ha (h.injective θ₀ a (f θ₀ b) (h1.trans (hf θ₀ b).1.symm) (h2.trans (hf θ₀ b).2.symm))
    have hall : ∀ᶠ θ in nhds θ₀, ∀ a, a ≠ f θ₀ b → (r a θ, z a θ) ≠ (r' b θ, z' b θ) := by
      rw [Filter.eventually_all]
      intro a
      by_cases ha : a = f θ₀ b
      · exact Filter.Eventually.of_forall fun θ hne => absurd ha hne
      · exact (hev a ha).mono fun θ hθ _ => hθ
    refine hall.mono fun θ hθ => ?_
    by_contra hne
    exact hθ (f θ b) hne (Prod.ext (hf θ b).1 (hf θ b).2)
  have hconst : ∀ θ b, f θ b = f 0 b := fun θ b =>
    (hloc b).apply_eq_of_preconnectedSpace θ 0
  have hinj : Function.Injective (f 0) := by
    intro b b' hbb
    refine h'.injective 0 b b' ?_ ?_
    · rw [← (hf 0 b).1, ← (hf 0 b').1, hbb]
    · rw [← (hf 0 b).2, ← (hf 0 b').2, hbb]
  refine ⟨Equiv.ofBijective (f 0) (Finite.injective_iff_bijective.1 hinj), fun a θ => ?_⟩
  rw [Equiv.ofBijective_apply, ← hconst θ a]
  exact ⟨(hf θ a).1.symm, (hf θ a).2.symm⟩

end IsStrands

/-- **The strands of a winding system of curves are strands of the point set that the curves
sweep out.** -/
theorem IsAngle.isStrands {C : Type*} {γ : C → ℝ → R3} {d : C → ℕ} {Θ : C → ℝ → ℝ}
    (hΘ : IsAngle γ d Θ) (hw : IsWinding γ) {m : ℕ} (e : (Σ c, Fin (d c)) ≃ Fin (m + 1)) :
    IsStrands (⋃ c, range (γ c)) (fun a => strandRadius γ d Θ (e.symm a))
      (fun a => strandHeight γ d Θ (e.symm a)) where
  continuous_radius a := hΘ.continuous_strandRadius hw.continuous _
  continuous_height a := hΘ.continuous_strandHeight hw.continuous _
  radius_pos a θ := hΘ.strandRadius_pos _ θ
  injective θ a b hr hz := e.symm.injective (hΘ.strand_injective hw.injective θ hr hz)
  mem_iff θ ρ ζ hρ := by
    constructor
    · intro hx
      obtain ⟨c, t, ht⟩ := mem_iUnion.1 hx
      have hdist : axisDist (γ c t) = ρ := by rw [ht, axisDist_cyl (p := (ρ, ζ)) hρ.le]
      have h0 := hΘ.coord_zero c t
      have h1 := hΘ.coord_one c t
      rw [hdist, ht, show ClosedBraid.cyl (ρ, ζ) θ 0 = ρ * cos θ from rfl] at h0
      rw [hdist, ht, show ClosedBraid.cyl (ρ, ζ) θ 1 = ρ * sin θ from rfl] at h1
      obtain ⟨k, hk⟩ := exists_int_of_cos_eq_of_sin_eq
        (mul_left_cancel₀ hρ.ne' h0).symm (mul_left_cancel₀ hρ.ne' h1).symm
      have hd : (0 : ℤ) < d c := by exact_mod_cast hΘ.winding_pos c
      have hk0 := Int.emod_nonneg k hd.ne'
      have hk1 := Int.emod_lt_of_pos k hd
      have hkdiv := Int.emod_add_mul_ediv k (d c)
      set q := k / (d c : ℤ) with hq
      set k₀ : Fin (d c) := ⟨(k % (d c : ℤ)).toNat, by omega⟩ with hk₀
      have hk₀R : ((k₀.val : ℕ) : ℝ) = (k : ℝ) - (d c : ℝ) * q := by
        have h2 : ((k₀.val : ℕ) : ℤ) = k - (d c : ℤ) * q := by
          simp only [hk₀]
          omega
        exact_mod_cast h2
      have hΘ' : Θ c (t + ((-q : ℤ) : ℝ) * (2 * π)) = θ + 2 * π * (k₀.val : ℕ) := by
        rw [hΘ.add_int_mul, hk₀R]
        push_cast
        linear_combination hk
      have hparam : strandParam d Θ ⟨c, k₀⟩ θ = t + ((-q : ℤ) : ℝ) * (2 * π) := by
        simp only [strandParam]
        rw [← hΘ', hΘ.invFun_apply]
      have hpt : γ c (t + ((-q : ℤ) : ℝ) * (2 * π)) = γ c t := (hw.periodic c).int_mul (-q) t
      refine ⟨e ⟨c, k₀⟩, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply, strandRadius]
        rw [hparam, hpt, hdist]
      · simp only [Equiv.symm_apply_apply, strandHeight]
        rw [hparam, hpt, ht]
        rfl
    · rintro ⟨a, hr, hz⟩
      have h1 := hΘ.apply_strandParam_eq (e.symm a) θ
      rw [hr, hz] at h1
      exact mem_iUnion.2 ⟨_, _, h1⟩

/-! ### The braid of a polygonal link -/

/-- `Braids P x` says that `x`, a braid `g` on `m + 1` strands, is the braid of the polygonal
link `P` around the vertical axis: the point set of `P` is cut by the half-planes bounded by the
axis into `m + 1` continuous strands, and `g` is the holonomy over a full turn of the path of
configurations that these strands form. -/
def Braids (P : PolyLink n) (x : Σ N, BraidGroup N) : Prop :=
  ∃ (m : ℕ) (r z : Fin (m + 1) → ℝ → ℝ) (g : BraidGroup (m + 1)),
    IsStrands P.carrier r z ∧ Holonomy r z 0 (2 * π) g ∧ x = ⟨m + 1, g⟩

/-- **A polygonal link has at most one braid.** -/
theorem Braids.unique {P : PolyLink n} {x y : Σ N, BraidGroup N} (hx : Braids P x)
    (hy : Braids P y) : x = y := by
  obtain ⟨m, r, z, g, hS, hg, rfl⟩ := hx
  obtain ⟨m', r', z', g', hS', hg', rfl⟩ := hy
  obtain rfl := hS.card_eq hS'
  obtain ⟨τ, hτ⟩ := hS.exists_perm hS'
  have h2 := hg.relabel τ
  have hr : r' = fun a => r (τ a) := funext fun a => funext fun θ => (hτ a θ).1
  have hz : z' = fun a => z (τ a) := funext fun a => funext fun θ => (hτ a θ).2
  rw [hr, hz] at hg'
  rw [h2.unique hg']

/-- **The holonomy of a winding system of curves that sweep out the point set of a polygonal
link is the braid of the polygonal link.** -/
theorem IsHolonomyOf.braids {C : Type*} {γ : C → ℝ → R3} {m : ℕ} {g : BraidGroup (m + 1)}
    (hg : IsHolonomyOf γ g) (hw : IsWinding γ) {P : PolyLink n}
    (hP : (⋃ c, range (γ c)) = P.carrier) : Braids P ⟨m + 1, g⟩ := by
  obtain ⟨d, Θ, e, hΘ, hg⟩ := hg
  exact ⟨m, _, _, g, hP ▸ hΘ.isStrands hw e, hg, rfl⟩

/-! ### Moves of polygonal links through winding links -/

/-- The polygon through a sequence of points that depends continuously on a parameter, at a
parameter value that depends continuously on the parameter. -/
theorem continuous_polyCurve_comp {X : Type*} [TopologicalSpace X] {p : X → ℤ → R3}
    (hp : ∀ j, Continuous fun x => p x j) {f : X → ℝ} (hf : Continuous f) :
    Continuous fun x => polyCurve (p x) (f x) := by
  have h1 := continuous_polyCurve hp
  have h2 : Continuous fun x => (x, f x) := by fun_prop
  have h3 := h1.comp h2
  rw [continuous_iff_continuousAt] at h3 ⊢
  exact fun x => h3 x

/-- The edges of a polygonal link after one vertex is moved: the two edges at the vertex in its
new position, and edges of the old link. -/
theorem mem_edges_update_cons_cons_cons {P : PolyLink n} {i : Fin n} {A V B : R3} {l : List R3}
    (h : (P i).IsRotated (A :: V :: B :: l)) (W : R3) {e : R3 × R3}
    (he : e ∈ edges (Function.update P i (A :: W :: B :: l))) :
    e = (A, W) ∨ e = (W, B) ∨ e ∈ P.edges := by
  obtain ⟨j, hj⟩ := he
  by_cases hji : j = i
  · subst hji
    rw [Function.update_self, edgeList_cons_cons_cons] at hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact Or.inl rfl
    rcases List.mem_cons.1 hj with rfl | hj
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨j, (mem_edgeList_of_isRotated h).2 ?_⟩)
      rw [edgeList_cons_cons_cons]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)
  · rw [Function.update_of_ne hji] at hj
    exact Or.inr (Or.inr ⟨j, hj⟩)

/-- The signed area `cross2` is affine in its second argument along a line. -/
theorem cross2_lineMap_right (A V V' : R3) (τ : ℝ) :
    cross2 A (AffineMap.lineMap V V' τ) = (1 - τ) * cross2 A V + τ * cross2 A V' := by
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, cross2, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The signed area `cross2` is affine in its first argument along a line. -/
theorem cross2_lineMap_left (V V' B : R3) (τ : ℝ) :
    cross2 (AffineMap.lineMap V V' τ) B = (1 - τ) * cross2 V B + τ * cross2 V' B := by
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, cross2, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The periodic sequence of vertices of a closed polygon depends continuously on its second
vertex. -/
theorem continuous_vertexSeq_cons_cons_cons {X : Type*} [TopologicalSpace X] {W : X → R3}
    (hW : Continuous W) (A B : R3) (l : List R3) (j : ℤ) :
    Continuous fun x => vertexSeq (A :: W x :: B :: l) j := by
  simp only [vertexSeq, List.length_cons]
  generalize (j % ((l.length + 1 + 1 + 1 : ℕ) : ℤ)).toNat = k
  rcases k with _ | _ | k
  · simpa using continuous_const
  · simpa using hW
  · simpa using continuous_const

/-- The paths along the components of a polygonal link depend continuously on the position of
one vertex and on the parameter. -/
theorem continuous_polyPath_update (P : PolyLink n) (i : Fin n) (A B : R3) (l : List R3)
    {X : Type*} [TopologicalSpace X] {W : X → R3} (hW : Continuous W) (c : Fin n) {f : X → ℝ}
    (hf : Continuous f) :
    Continuous fun x => polyPath (Function.update P i (A :: W x :: B :: l)) c (f x) := by
  unfold polyPath
  by_cases hci : c = i
  · subst hci
    simp only [Function.update_self, List.length_cons]
    exact continuous_polyCurve_comp (p := fun x => vertexSeq (A :: W x :: B :: l))
      (f := fun x => ((l.length + 1 + 1 + 1 : ℕ) : ℝ) / (2 * π) * f x)
      (fun j => continuous_vertexSeq_cons_cons_cons hW A B l j) (by fun_prop)
  · simp only [Function.update_of_ne hci]
    exact continuous_polyCurve_comp (p := fun _ => vertexSeq (P c))
      (f := fun x => ((P c).length : ℝ) / (2 * π) * f x) (fun j => continuous_const)
      (by fun_prop)

/-! ### Curves in the point set are strands -/

/-- **A continuous curve in a point set that lies, at every angle of an interval, in the
half-plane at this angle, runs along one strand.** -/
theorem IsStrands.exists_strand {m : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ}
    (h : IsStrands S r z) {α β : ℝ} (hαβ : α ≤ β) {ρ ζ : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc α β)) (hζ : ContinuousOn ζ (Icc α β))
    (hpos : ∀ θ ∈ Icc α β, 0 < ρ θ)
    (hmem : ∀ θ ∈ Icc α β, ClosedBraid.cyl (ρ θ, ζ θ) θ ∈ S) :
    ∃ a, ∀ θ ∈ Icc α β, r a θ = ρ θ ∧ z a θ = ζ θ := by
  have hex : ∀ θ : Icc α β, ∃ a, r a θ = ρ θ ∧ z a θ = ζ θ := fun θ =>
    (h.mem_iff θ _ _ (hpos θ θ.2)).1 (hmem θ θ.2)
  choose f hf using hex
  have : PreconnectedSpace (Icc α β) := Subtype.preconnectedSpace isPreconnected_Icc
  have hloc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ₀
    have hρ' : Continuous fun θ : Icc α β => ρ θ := continuousOn_iff_continuous_domRestrict.1 hρ
    have hζ' : Continuous fun θ : Icc α β => ζ θ := continuousOn_iff_continuous_domRestrict.1 hζ
    have hall : ∀ᶠ θ : Icc α β in nhds θ₀, ∀ a, a ≠ f θ₀ → (r a θ, z a θ) ≠ (ρ θ, ζ θ) := by
      rw [Filter.eventually_all]
      intro a
      by_cases ha : a = f θ₀
      · exact Filter.Eventually.of_forall fun θ hne => absurd ha hne
      · have hr' : Continuous fun θ : Icc α β => r a θ :=
          (h.continuous_radius a).comp continuous_subtype_val
        have hz' : Continuous fun θ : Icc α β => z a θ :=
          (h.continuous_height a).comp continuous_subtype_val
        have hopen : IsOpen {θ : Icc α β | (r a θ, z a θ) ≠ (ρ θ, ζ θ)} :=
          isOpen_ne_fun (hr'.prodMk hz') (hρ'.prodMk hζ')
        have hmem0 : θ₀ ∈ {θ : Icc α β | (r a θ, z a θ) ≠ (ρ θ, ζ θ)} := by
          intro heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj heq
          exact ha (h.injective θ₀ a (f θ₀) (h1.trans (hf θ₀).1.symm) (h2.trans (hf θ₀).2.symm))
        exact (hopen.eventually_mem hmem0).mono fun θ hθ _ => hθ
    refine hall.mono fun θ hθ => ?_
    by_contra hne
    exact hθ (f θ) hne (Prod.ext (hf θ).1 (hf θ).2)
  refine ⟨f ⟨α, le_rfl, hαβ⟩, fun θ hθ => ?_⟩
  have h1 := hloc.apply_eq_of_preconnectedSpace ⟨θ, hθ⟩ ⟨α, le_rfl, hαβ⟩
  rw [← h1]
  exact hf ⟨θ, hθ⟩


/-! ### The strands along the edges -/

/-- The signed distance of the point `A` from the vertical plane through the axis at the angle
`θ`; it is positive when the half-plane at the angle `θ` lies counterclockwise from `A`, by less
than a half turn. -/
noncomputable def turn (A : R3) (θ : ℝ) : ℝ := A 0 * sin θ - A 1 * cos θ

/-- The coordinate of the point `A` along the horizontal direction at the angle `θ`. -/
noncomputable def along (A : R3) (θ : ℝ) : ℝ := A 0 * cos θ + A 1 * sin θ

/-- The signed distance of a point from the vertical plane at the angle `θ` is continuous in
`θ`. -/
theorem continuous_turn (A : R3) : Continuous (turn A) := by
  unfold turn
  fun_prop

/-- The signed distance from the vertical plane at the angle `θ` of the point at distance `p.1`
from the axis and angle `φ` is `p.1 * sin (θ - φ)`. -/
theorem turn_cyl (p : ℝ × ℝ) (φ θ : ℝ) : turn (ClosedBraid.cyl p φ) θ = p.1 * sin (θ - φ) := by
  have h0 : ClosedBraid.cyl p φ 0 = p.1 * cos φ := rfl
  have h1 : ClosedBraid.cyl p φ 1 = p.1 * sin φ := rfl
  rw [turn, h0, h1, sin_sub]
  ring

/-- The coordinate along the direction at the angle `θ` of the point at distance `p.1` from the
axis and angle `φ` is `p.1 * cos (θ - φ)`. -/
theorem along_cyl (p : ℝ × ℝ) (φ θ : ℝ) : along (ClosedBraid.cyl p φ) θ = p.1 * cos (θ - φ) := by
  have h0 : ClosedBraid.cyl p φ 0 = p.1 * cos φ := rfl
  have h1 : ClosedBraid.cyl p φ 1 = p.1 * sin φ := rfl
  rw [along, h0, h1, cos_sub]
  ring

/-- The signed distance from a vertical plane through the axis is affine along a line. -/
theorem turn_lineMap (A B : R3) (s θ : ℝ) :
    turn (AffineMap.lineMap A B s) θ = (1 - s) * turn A θ + s * turn B θ := by
  simp only [turn, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The coordinate along a horizontal direction is affine along a line. -/
theorem along_lineMap (A B : R3) (s θ : ℝ) :
    along (AffineMap.lineMap A B s) θ = (1 - s) * along A θ + s * along B θ := by
  simp only [along, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The planar cross product in the coordinates with respect to the direction at the angle
`θ`. -/
theorem cross2_eq_turn_along (A B : R3) (θ : ℝ) :
    cross2 A B = turn A θ * along B θ - along A θ * turn B θ := by
  have h := cos_sq_add_sin_sq θ
  simp only [cross2, turn, along]
  linear_combination (-(A 0 * B 1 - A 1 * B 0)) * h

/-- A point in the vertical plane through the axis at the angle `θ`, in cylindrical
coordinates. -/
theorem eq_cyl_of_turn_eq_zero {X : R3} {θ : ℝ} (h : turn X θ = 0) :
    X = ClosedBraid.cyl (along X θ, X 2) θ := by
  have hcs := cos_sq_add_sin_sq θ
  refine ext3 ?_ ?_ rfl
  · show X 0 = along X θ * cos θ
    simp only [turn, along] at h ⊢
    linear_combination (-X 0) * hcs + sin θ * h
  · show X 1 = along X θ * sin θ
    simp only [turn, along] at h ⊢
    linear_combination (-X 1) * hcs - cos θ * h

/-- The parameter, on the line from `A` to `B`, of the point in the vertical plane through the
axis at the angle `θ`. -/
noncomputable def edgeParam (A B : R3) (θ : ℝ) : ℝ := turn A θ / (turn A θ - turn B θ)

/-- The distance from the axis of the point of the edge `A B` at the angle `θ`. -/
noncomputable def edgeRadius (A B : R3) (θ : ℝ) : ℝ := cross2 A B / (turn A θ - turn B θ)

/-- The height of the point of the edge `A B` at the angle `θ`. -/
noncomputable def edgeHeight (A B : R3) (θ : ℝ) : ℝ := A 2 + edgeParam A B θ * (B 2 - A 2)

/-- The point of the line through `A` and `B` in the vertical plane at the angle `θ`, in
cylindrical coordinates. -/
theorem lineMap_edgeParam {A B : R3} {θ : ℝ} (h : turn A θ - turn B θ ≠ 0) :
    AffineMap.lineMap A B (edgeParam A B θ) =
      ClosedBraid.cyl (edgeRadius A B θ, edgeHeight A B θ) θ := by
  have ht : turn (AffineMap.lineMap A B (edgeParam A B θ)) θ = 0 := by
    rw [turn_lineMap, edgeParam]
    field_simp
    ring
  have ha : along (AffineMap.lineMap A B (edgeParam A B θ)) θ = edgeRadius A B θ := by
    rw [along_lineMap, edgeParam, edgeRadius, cross2_eq_turn_along A B θ]
    field_simp
    ring
  have h2 : AffineMap.lineMap A B (edgeParam A B θ) 2 = edgeHeight A B θ := by
    simp only [edgeHeight, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  have h3 := eq_cyl_of_turn_eq_zero ht
  rw [ha, h2] at h3
  exact h3

/-- On the angular range of an edge that runs counterclockwise, the two end points are on
different sides of the vertical plane at the angle, or one of them is in it. -/
theorem turn_sub_pos {A B : R3} (hAB : 0 < cross2 A B) {θ : ℝ} (hA : 0 ≤ turn A θ)
    (hB : turn B θ ≤ 0) : 0 < turn A θ - turn B θ := by
  rcases hA.eq_or_lt with hA0 | hA0
  · rcases hB.eq_or_lt with hB0 | hB0
    · rw [cross2_eq_turn_along A B θ, ← hA0, hB0] at hAB
      simp at hAB
    · linarith
  · linarith

/-- For an edge that runs counterclockwise and whose ends lie on the two sides of the vertical
plane at the angle `θ`, the parameter of its point in this plane lies between `0` and `1`. -/
theorem edgeParam_mem_Icc {A B : R3} (hAB : 0 < cross2 A B) {θ : ℝ} (hA : 0 ≤ turn A θ)
    (hB : turn B θ ≤ 0) : edgeParam A B θ ∈ Icc (0 : ℝ) 1 := by
  have h := turn_sub_pos hAB hA hB
  exact ⟨div_nonneg hA h.le, (div_le_one h).2 (by linarith)⟩

/-- For an edge that runs counterclockwise and whose ends lie on the two sides of the vertical
plane at the angle `θ`, its point in this plane lies at a positive distance from the axis. -/
theorem edgeRadius_pos {A B : R3} (hAB : 0 < cross2 A B) {θ : ℝ} (hA : 0 ≤ turn A θ)
    (hB : turn B θ ≤ 0) : 0 < edgeRadius A B θ :=
  div_pos hAB (turn_sub_pos hAB hA hB)

/-- The point of an edge at an angle of its angular range lies on the edge. -/
theorem cyl_edge_mem_segment {A B : R3} (hAB : 0 < cross2 A B) {θ : ℝ} (hA : 0 ≤ turn A θ)
    (hB : turn B θ ≤ 0) :
    ClosedBraid.cyl (edgeRadius A B θ, edgeHeight A B θ) θ ∈ segment ℝ A B := by
  rw [← lineMap_edgeParam (turn_sub_pos hAB hA hB).ne']
  exact lineMap_mem_segment ℝ A B (edgeParam_mem_Icc hAB hA hB)

/-- **The only point of an edge in a half-plane**: a point of an edge that runs counterclockwise,
given in cylindrical coordinates, is the point of the edge at its angle, and the angle is in the
angular range of the edge. -/
theorem eq_edge_of_mem_segment {A B : R3} (hAB : 0 < cross2 A B) {ρ ζ θ : ℝ} (hρ : 0 < ρ)
    (h : ClosedBraid.cyl (ρ, ζ) θ ∈ segment ℝ A B) :
    0 ≤ turn A θ ∧ turn B θ ≤ 0 ∧ ρ = edgeRadius A B θ ∧ ζ = edgeHeight A B θ := by
  rw [segment_eq_image_lineMap] at h
  obtain ⟨s, hs, hX⟩ := h
  have ht : turn (AffineMap.lineMap A B s) θ = 0 := by
    rw [hX, turn_cyl]
    simp
  have ha : along (AffineMap.lineMap A B s) θ = ρ := by
    rw [hX, along_cyl]
    simp
  -- the cross products with the two end points
  have hself : ∀ Y : R3, cross2 Y Y = 0 := fun Y => by simp [cross2, mul_comm]
  have h1 : cross2 A (AffineMap.lineMap A B s) = s * cross2 A B := by
    rw [cross2_lineMap_right, hself]
    ring
  have h2 : cross2 (AffineMap.lineMap A B s) B = (1 - s) * cross2 A B := by
    rw [cross2_lineMap_left, hself]
    ring
  rw [cross2_eq_turn_along _ _ θ, ht, ha] at h1 h2
  have hA : turn A θ = s * cross2 A B / ρ := by
    field_simp
    linarith
  have hB : turn B θ = -((1 - s) * cross2 A B / ρ) := by
    field_simp
    linarith
  have hsub : turn A θ - turn B θ = cross2 A B / ρ := by
    rw [hA, hB]
    field_simp
    ring
  have hAn : 0 ≤ turn A θ := by
    rw [hA]
    exact div_nonneg (mul_nonneg hs.1 hAB.le) hρ.le
  have hBn : turn B θ ≤ 0 := by
    rw [hB]
    exact neg_nonpos.2 (div_nonneg (mul_nonneg (by linarith [hs.2]) hAB.le) hρ.le)
  have hρ' : ρ = edgeRadius A B θ := by
    rw [edgeRadius, hsub]
    field_simp
  have hs' : s = edgeParam A B θ := by
    rw [edgeParam, hsub, hA]
    field_simp
  refine ⟨hAn, hBn, hρ', ?_⟩
  have h3 : AffineMap.lineMap A B s 2 = ζ := by
    rw [hX]
    rfl
  rw [edgeHeight, ← hs', ← h3]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
  ring

/-- The distance from the axis of the point of an edge at the angle `θ` is continuous in `θ`
on a set of angles at which the two ends have different signed distances from the vertical plane. -/
theorem continuousOn_edgeRadius (A B : R3) {s : Set ℝ} (h : ∀ θ ∈ s, turn A θ - turn B θ ≠ 0) :
    ContinuousOn (edgeRadius A B) s :=
  continuousOn_const.div ((continuous_turn A).sub (continuous_turn B)).continuousOn h

/-- The height of the point of an edge at the angle `θ` is continuous in `θ` on a set of
angles at which the two ends have different signed distances from the vertical plane. -/
theorem continuousOn_edgeHeight (A B : R3) {s : Set ℝ} (h : ∀ θ ∈ s, turn A θ - turn B θ ≠ 0) :
    ContinuousOn (edgeHeight A B) s :=
  continuousOn_const.add
    (((continuous_turn A).continuousOn.div
      ((continuous_turn A).sub (continuous_turn B)).continuousOn h).mul continuousOn_const)

/-- The point of an edge at an angle at which its starting point lies is the starting point. -/
theorem cyl_edge_of_turn_left {A B : R3} {θ : ℝ} (hA : turn A θ = 0) (hB : turn B θ ≠ 0) :
    ClosedBraid.cyl (edgeRadius A B θ, edgeHeight A B θ) θ = A := by
  rw [← lineMap_edgeParam (by rw [hA, zero_sub]; exact neg_ne_zero.2 hB), edgeParam, hA,
    zero_div, AffineMap.lineMap_apply_zero]

/-- The point of an edge at an angle at which its end point lies is the end point. -/
theorem cyl_edge_of_turn_right {A B : R3} {θ : ℝ} (hA : turn A θ ≠ 0) (hB : turn B θ = 0) :
    ClosedBraid.cyl (edgeRadius A B θ, edgeHeight A B θ) θ = B := by
  rw [← lineMap_edgeParam (by rw [hB, sub_zero]; exact hA), edgeParam, hB, sub_zero,
    div_self hA, AffineMap.lineMap_apply_one]

/-- **One strand runs along an edge.** Over an interval of angles in the angular range of an
edge that runs counterclockwise and lies in the point set, one of the strands of the point set
passes through the points of the edge. -/
theorem IsStrands.exists_edge {m : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ}
    (h : IsStrands S r z) {A B : R3} (hAB : 0 < cross2 A B) (hS : segment ℝ A B ⊆ S) {α β : ℝ}
    (hαβ : α ≤ β) (hrange : ∀ θ ∈ Icc α β, 0 ≤ turn A θ ∧ turn B θ ≤ 0) :
    ∃ a, ∀ θ ∈ Icc α β, r a θ = edgeRadius A B θ ∧ z a θ = edgeHeight A B θ := by
  have hne : ∀ θ ∈ Icc α β, turn A θ - turn B θ ≠ 0 := fun θ hθ =>
    (turn_sub_pos hAB (hrange θ hθ).1 (hrange θ hθ).2).ne'
  exact h.exists_strand hαβ (continuousOn_edgeRadius A B hne) (continuousOn_edgeHeight A B hne)
    (fun θ hθ => edgeRadius_pos hAB (hrange θ hθ).1 (hrange θ hθ).2)
    (fun θ hθ => hS (cyl_edge_mem_segment hAB (hrange θ hθ).1 (hrange θ hθ).2))


/-! ### The base angle -/

/-- Translating the angle of a path of configurations translates the interval of its
holonomy. -/
theorem Holonomy.comp_add {m : ℕ} {r z : Fin (m + 1) → ℝ → ℝ} {α β : ℝ} {g : BraidGroup (m + 1)}
    (h : Holonomy r z α β g) (φ : ℝ) :
    Holonomy (fun a θ => r a (θ + φ)) (fun a θ => z a (θ + φ)) (α - φ) (β - φ) g := by
  induction h with
  | @piece α β hαβ hp =>
    have hp' : PatternOn (fun a θ => r a (θ + φ)) (fun a θ => z a (θ + φ)) (α - φ) (β - φ) :=
      fun θ hθ θ' hθ' => hp (θ + φ) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ (θ' + φ)
        ⟨by linarith [hθ'.1], by linarith [hθ'.2]⟩
    have h1 := Holonomy.piece (sub_le_sub_right hαβ φ) hp'
    have h2 : transportAt (fun a θ => r a (θ + φ)) (fun a θ => z a (θ + φ)) (α - φ) (β - φ) =
        transportAt r z α β := by
      simp only [transportAt, sub_add_cancel]
    rwa [h2] at h1
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The point at a given distance from the axis and height does not change when the angle grows
by a full turn. -/
theorem cyl_add_two_pi (p : ℝ × ℝ) (θ : ℝ) :
    ClosedBraid.cyl p (θ + 2 * π) = ClosedBraid.cyl p θ := by
  simp only [ClosedBraid.cyl, cos_add_two_pi, sin_add_two_pi]

namespace IsStrands

variable {m : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ}

/-- **After a full turn the strands of a point set continue as the same strands, numbered
differently.** -/
theorem exists_perm_add_two_pi (h : IsStrands S r z) :
    ∃ τ : Equiv.Perm (Fin (m + 1)), ∀ a θ,
      r a (θ + 2 * π) = r (τ a) θ ∧ z a (θ + 2 * π) = z (τ a) θ := by
  have h' : IsStrands S (fun a θ => r a (θ + 2 * π)) (fun a θ => z a (θ + 2 * π)) :=
    { continuous_radius := fun a =>
        (h.continuous_radius a).comp (continuous_id.add continuous_const)
      continuous_height := fun a =>
        (h.continuous_height a).comp (continuous_id.add continuous_const)
      radius_pos := fun a θ => h.radius_pos a _
      injective := fun θ a b => h.injective _ a b
      mem_iff := fun θ ρ ζ hρ => by
        rw [← cyl_add_two_pi]
        exact h.mem_iff (θ + 2 * π) ρ ζ hρ }
  exact h.exists_perm h'

/-- The holonomy of the strands of a point set over an interval of angles does not change when
the interval is moved by a full turn. -/
theorem holonomy_add_two_pi (h : IsStrands S r z) {α β : ℝ} {g : BraidGroup (m + 1)}
    (hg : Holonomy r z α β g) : Holonomy r z (α + 2 * π) (β + 2 * π) g := by
  obtain ⟨τ, hτ⟩ := h.exists_perm_add_two_pi
  have h1 := (hg.relabel τ).comp_add (-(2 * π))
  have hr : (fun a θ => r (τ a) (θ + -(2 * π))) = r := by
    funext a θ
    rw [← (hτ a _).1]
    congr 1
    ring
  have hz : (fun a θ => z (τ a) (θ + -(2 * π))) = z := by
    funext a θ
    rw [← (hτ a _).2]
    congr 1
    ring
  rw [hr, hz, sub_neg_eq_add, sub_neg_eq_add] at h1
  exact h1

/-- The holonomy of the strands of a point set over an interval of angles does not change when
the interval is moved back by a full turn. -/
theorem holonomy_sub_two_pi (h : IsStrands S r z) {α β : ℝ} {g : BraidGroup (m + 1)}
    (hg : Holonomy r z α β g) : Holonomy r z (α - 2 * π) (β - 2 * π) g := by
  obtain ⟨τ, hτ⟩ := h.exists_perm_add_two_pi
  have h1 := (hg.relabel τ.symm).comp_add (2 * π)
  have hr : (fun a θ => r (τ.symm a) (θ + 2 * π)) = r := by
    funext a θ
    rw [(hτ (τ.symm a) θ).1, Equiv.apply_symm_apply]
  have hz : (fun a θ => z (τ.symm a) (θ + 2 * π)) = z := by
    funext a θ
    rw [(hτ (τ.symm a) θ).2, Equiv.apply_symm_apply]
  rw [hr, hz] at h1
  exact h1

/-- The holonomy of the strands of a point set over an interval of angles does not change when
the interval is moved by full turns. -/
theorem holonomy_add_int_mul (h : IsStrands S r z) {α β : ℝ} {g : BraidGroup (m + 1)}
    (hg : Holonomy r z α β g) (k : ℤ) :
    Holonomy r z (α + k * (2 * π)) (β + k * (2 * π)) g := by
  induction k using Int.induction_on with
  | zero => simpa using hg
  | succ k ih =>
    have h1 := h.holonomy_add_two_pi ih
    have e1 : α + ((k : ℤ) + 1 : ℤ) * (2 * π) = α + k * (2 * π) + 2 * π := by
      push_cast; ring
    have e2 : β + ((k : ℤ) + 1 : ℤ) * (2 * π) = β + k * (2 * π) + 2 * π := by
      push_cast; ring
    rw [e1, e2]
    exact h1
  | pred k ih =>
    have h1 := h.holonomy_sub_two_pi ih
    have e1 : α + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) =
        α + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π) - 2 * π := by
      push_cast; ring
    have e2 : β + ((-(k : ℤ) - 1 : ℤ) : ℝ) * (2 * π) =
        β + ((-(k : ℤ) : ℤ) : ℝ) * (2 * π) - 2 * π := by
      push_cast; ring
    rw [e1, e2]
    exact h1

/-- **The braid of the strands of a point set does not depend on the base angle, up to
conjugacy**: the holonomies over a full turn from the angle `0` and from any angle `φ` are
conjugate. -/
theorem isConj_of_holonomy (h : IsStrands S r z) {g g' : BraidGroup (m + 1)} {φ : ℝ}
    (hg : Holonomy r z 0 (2 * π) g) (hg' : Holonomy r z φ (φ + 2 * π) g') : IsConj g g' := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  -- reduce to a base angle in the first turn
  set k : ℤ := ⌊φ / (2 * π)⌋ with hk
  set φ₀ : ℝ := φ + ((-k : ℤ) : ℝ) * (2 * π) with hφ₀
  have h0 : 0 ≤ φ₀ := by
    have h2 := (le_div_iff₀ hpi).1 (Int.floor_le (φ / (2 * π)))
    rw [hφ₀]
    push_cast
    linarith
  have h1 : φ₀ ≤ 2 * π := by
    have h2 := (div_lt_iff₀ hpi).1 (Int.lt_floor_add_one (φ / (2 * π)))
    rw [hφ₀]
    push_cast
    linarith
  have hg₀ : Holonomy r z φ₀ (φ₀ + 2 * π) g' := by
    have h2 := h.holonomy_add_int_mul hg' (-k)
    have e : φ + 2 * π + ((-k : ℤ) : ℝ) * (2 * π) = φ₀ + 2 * π := by rw [hφ₀]; ring
    rwa [e] at h2
  obtain ⟨g₁, g₂, hg₁, hg₂, rfl⟩ := hg.split (γ := φ₀) ⟨h0, h1⟩
  obtain ⟨g₂', g₃, hg₂', hg₃, rfl⟩ := hg₀.split (γ := 2 * π) ⟨h1, by linarith⟩
  have e2 : g₂' = g₂ := hg₂'.unique hg₂
  have e3 : g₃ = g₁ := by
    have h3 := h.holonomy_add_two_pi hg₁
    rw [zero_add] at h3
    exact hg₃.unique h3
  rw [e2, e3]
  exact isConj_iff.2 ⟨g₁⁻¹, by group⟩

end IsStrands

/-! ### Polar angles -/

/-- A point at the angle `φ` has a nonnegative signed distance from the vertical plane at an
angle between `φ` and `φ + π`. -/
theorem turn_nonneg_of_mem {p : ℝ × ℝ} (hp : 0 ≤ p.1) {φ θ : ℝ} (h1 : φ ≤ θ) (h2 : θ ≤ φ + π) :
    0 ≤ turn (ClosedBraid.cyl p φ) θ := by
  rw [turn_cyl]
  exact mul_nonneg hp (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

/-- A point at the angle `φ` has a nonpositive signed distance from the vertical plane at an
angle between `φ - π` and `φ`. -/
theorem turn_nonpos_of_mem {p : ℝ × ℝ} (hp : 0 ≤ p.1) {φ θ : ℝ} (h1 : φ - π ≤ θ) (h2 : θ ≤ φ) :
    turn (ClosedBraid.cyl p φ) θ ≤ 0 := by
  rw [turn_cyl]
  exact mul_nonpos_of_nonneg_of_nonpos hp
    (sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))

/-- A point off the axis at the angle `φ` has a positive signed distance from the vertical
plane at an angle strictly between `φ` and `φ + π`. -/
theorem turn_pos_of_mem {p : ℝ × ℝ} (hp : 0 < p.1) {φ θ : ℝ} (h1 : φ < θ) (h2 : θ < φ + π) :
    0 < turn (ClosedBraid.cyl p φ) θ := by
  rw [turn_cyl]
  exact mul_pos hp (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

/-- A point off the axis at the angle `φ` has a negative signed distance from the vertical
plane at an angle strictly between `φ - π` and `φ`. -/
theorem turn_neg_of_mem {p : ℝ × ℝ} (hp : 0 < p.1) {φ θ : ℝ} (h1 : φ - π < θ) (h2 : θ < φ) :
    turn (ClosedBraid.cyl p φ) θ < 0 := by
  rw [turn_cyl]
  exact mul_neg_of_pos_of_neg hp (sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- The signed distance from the vertical plane at the angle `θ` has the period `2 * π` in `θ`. -/
theorem turn_add_two_pi (A : R3) (θ : ℝ) : turn A (θ + 2 * π) = turn A θ := by
  simp only [turn, sin_add_two_pi, cos_add_two_pi]

/-- The signed distance from the vertical plane at the angle `θ` does not change when `2 * π`
is subtracted from `θ`. -/
theorem turn_sub_two_pi (A : R3) (θ : ℝ) : turn A (θ - 2 * π) = turn A θ := by
  simp only [turn, sin_sub_two_pi, cos_sub_two_pi]

/-- The distance from the axis of the point of an edge at the angle `θ` has the period
`2 * π` in `θ`. -/
theorem edgeRadius_add_two_pi (A B : R3) (θ : ℝ) :
    edgeRadius A B (θ + 2 * π) = edgeRadius A B θ := by
  simp only [edgeRadius, turn_add_two_pi]

/-- The height of the point of an edge at the angle `θ` has the period `2 * π` in `θ`. -/
theorem edgeHeight_add_two_pi (A B : R3) (θ : ℝ) :
    edgeHeight A B (θ + 2 * π) = edgeHeight A B θ := by
  simp only [edgeHeight, edgeParam, turn_add_two_pi]

/-- The distance from the axis and the height of a point at a given angle are determined by the
point. -/
theorem cyl_injective (θ : ℝ) : Function.Injective fun p : ℝ × ℝ => ClosedBraid.cyl p θ := by
  intro p p' h
  have h1 := congrArg (fun X : R3 => along X θ) h
  have h2 := congrArg (fun X : R3 => X 2) h
  simp only [along_cyl, sub_self, cos_zero, mul_one] at h1
  exact Prod.ext h1 h2

/-- Within less than a full turn, a point off the axis has only one polar angle. -/
theorem eq_of_cyl_eq_cyl {p p' : ℝ × ℝ} (hp : 0 < p.1) (hp' : 0 < p'.1) {θ θ' : ℝ}
    (h : ClosedBraid.cyl p θ = ClosedBraid.cyl p' θ') (h1 : θ' - 2 * π < θ)
    (h2 : θ < θ' + 2 * π) : θ = θ' := by
  have ht := congrArg (fun X : R3 => turn X θ) h
  have ha := congrArg (fun X : R3 => along X θ) h
  simp only [turn_cyl, along_cyl, sub_self, sin_zero, cos_zero, mul_zero, mul_one] at ht ha
  have hsin : sin (θ - θ') = 0 := by
    rcases mul_eq_zero.1 ht.symm with h3 | h3
    · exact absurd h3 hp'.ne'
    · exact h3
  have hcos : 0 < cos (θ - θ') := by
    have h3 : 0 < p'.1 * cos (θ - θ') := ha ▸ hp
    exact pos_of_mul_pos_right h3 hp'.le
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hsin
  have hpi := pi_pos
  have hk1 : (-2 : ℝ) < k := by
    by_contra hcon
    have : (k : ℝ) * π ≤ -2 * π := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi.le
    linarith
  have hk2 : (k : ℝ) < 2 := by
    by_contra hcon
    have : 2 * π ≤ (k : ℝ) * π := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hpi.le
    linarith
  have hk1' : (-2 : ℤ) < k := by exact_mod_cast hk1
  have hk2' : k < 2 := by exact_mod_cast hk2
  have hk0 : k = 0 := by
    by_contra hne
    have hk3 : k = 1 ∨ k = -1 := by omega
    rcases hk3 with rfl | rfl
    · rw [← hk] at hcos
      simp at hcos
      linarith
    · rw [← hk] at hcos
      simp at hcos
      linarith
  rw [hk0] at hk
  simp at hk
  linarith

/-- The signed area of two points given in cylindrical coordinates is the product of their
distances from the axis times the sine of the difference of their angles. -/
theorem cross2_cyl (p p' : ℝ × ℝ) (θ θ' : ℝ) :
    cross2 (ClosedBraid.cyl p θ) (ClosedBraid.cyl p' θ') = p.1 * p'.1 * sin (θ' - θ) := by
  have h0 : ∀ (q : ℝ × ℝ) (φ : ℝ), ClosedBraid.cyl q φ 0 = q.1 * cos φ := fun _ _ => rfl
  have h1 : ∀ (q : ℝ × ℝ) (φ : ℝ), ClosedBraid.cyl q φ 1 = q.1 * sin φ := fun _ _ => rfl
  rw [cross2, h0, h1, h0, h1, sin_sub]
  ring

/-- In a window of less than a full turn on either side, the angular range of an edge between
two points with polar angles less than a half turn apart is the interval between the angles. -/
theorem mem_Icc_of_turn {pA pB : ℝ × ℝ} (hpA : 0 < pA.1) (hpB : 0 < pB.1) {θA θB θ : ℝ}
    (hAB : θA < θB) (h1 : θB - 2 * π < θ) (h2 : θ < θA + 2 * π)
    (hA : 0 ≤ turn (ClosedBraid.cyl pA θA) θ) (hB : turn (ClosedBraid.cyl pB θB) θ ≤ 0) :
    θ ∈ Icc θA θB := by
  have hpi := pi_pos
  constructor
  · by_contra hcon
    rw [not_le] at hcon
    rcases lt_or_ge (θA - π) θ with h3 | h3
    · exact absurd hA (not_le.2 (turn_neg_of_mem hpA h3 hcon))
    · have h4 : 0 < turn (ClosedBraid.cyl pB θB) θ := by
        rw [← turn_add_two_pi]
        exact turn_pos_of_mem hpB (by linarith) (by linarith)
      exact absurd hB (not_le.2 h4)
  · by_contra hcon
    rw [not_le] at hcon
    rcases lt_or_ge θ (θB + π) with h3 | h3
    · exact absurd hB (not_le.2 (turn_pos_of_mem hpB hcon h3))
    · have h4 : turn (ClosedBraid.cyl pA θA) θ < 0 := by
        rw [← turn_sub_two_pi]
        exact turn_neg_of_mem hpA (by linarith) (by linarith)
      exact absurd hA (not_le.2 h4)

/-- Two strands of a point set that pass through the same point are the same strand. -/
theorem IsStrands.eq_of_cyl_eq {m : ℕ} {S : Set R3} {r z : Fin (m + 1) → ℝ → ℝ}
    (h : IsStrands S r z) {a b : Fin (m + 1)} {θ : ℝ}
    (hab : ClosedBraid.cyl (r a θ, z a θ) θ = ClosedBraid.cyl (r b θ, z b θ) θ) : a = b := by
  have h1 := cyl_injective θ hab
  exact h.injective θ a b (congrArg Prod.fst h1) (congrArg Prod.snd h1)

/-- A point off the vertical axis has a positive distance from the axis and a polar angle. -/
theorem exists_cyl {X : R3} (h : X 0 ≠ 0 ∨ X 1 ≠ 0) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ X = ClosedBraid.cyl (ρ, X 2) θ := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = ⟨X 0, X 1⟩ := ⟨_, rfl⟩
  have hre : w.re = X 0 := by rw [hw]
  have him : w.im = X 1 := by rw [hw]
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0] at hre him
    rcases h with h | h
    · exact h hre.symm
    · exact h him.symm
  refine ⟨‖w‖, Complex.arg w, norm_pos_iff.2 hw0, ext3 ?_ ?_ rfl⟩
  · show X 0 = ‖w‖ * cos (Complex.arg w)
    rw [Complex.norm_mul_cos_arg, hre]
  · show X 1 = ‖w‖ * sin (Complex.arg w)
    rw [Complex.norm_mul_sin_arg, him]

/-- If the turn from a point `X` off the axis to a point `Y` is counterclockwise, then `Y` has
a polar angle less than a half turn after that of `X`. -/
theorem exists_cyl_of_cross2_pos {X Y : R3} {pX : ℝ × ℝ} {θX : ℝ} (hp : 0 < pX.1)
    (hX : X = ClosedBraid.cyl pX θX) (h : 0 < cross2 X Y) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ Y = ClosedBraid.cyl (ρ, Y 2) θ ∧ θX < θ ∧ θ < θX + π := by
  have hY : Y 0 ≠ 0 ∨ Y 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [cross2, hcon.1, hcon.2] at h
    simp at h
  obtain ⟨ρ, ψ, hρ, hψ⟩ := exists_cyl hY
  have hsin : 0 < sin (ψ - θX) := by
    rw [hX, hψ, cross2_cyl] at h
    exact pos_of_mul_pos_right h (mul_pos hp hρ).le
  -- move the angle into the turn after the angle of `X`
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = toIcoMod h2pi θX ψ := ⟨_, rfl⟩
  have hmem := toIcoMod_mem_Ico h2pi θX ψ
  rw [← hθ] at hmem
  have hk : θ = ψ - toIcoDiv h2pi θX ψ • (2 * π) := by
    rw [hθ, toIcoMod]
  have hsin' : sin (θ - θX) = sin (ψ - θX) := by
    rw [hk]
    have e : ψ - toIcoDiv h2pi θX ψ • (2 * π) - θX
        = ψ - θX - (toIcoDiv h2pi θX ψ : ℝ) * (2 * π) := by
      rw [zsmul_eq_mul]
      ring
    rw [e, sin_sub_int_mul_two_pi]
  have hcos' : cos θ = cos ψ := by
    rw [hk, zsmul_eq_mul, cos_sub_int_mul_two_pi]
  have hsin'' : sin θ = sin ψ := by
    rw [hk, zsmul_eq_mul, sin_sub_int_mul_two_pi]
  rw [← hsin'] at hsin
  refine ⟨ρ, θ, hρ, ?_, ?_, ?_⟩
  · rw [hψ]
    refine ext3 ?_ ?_ rfl
    · show ρ * cos ψ = ρ * cos θ
      rw [hcos']
    · show ρ * sin ψ = ρ * sin θ
      rw [hsin'']
  · rcases hmem.1.eq_or_lt with h1 | h1
    · rw [← h1, sub_self, sin_zero] at hsin
      exact absurd hsin (lt_irrefl 0)
    · exact h1
  · by_contra hcon
    rw [not_lt] at hcon
    have h3 : sin (θ - θX) ≤ 0 := by
      have h4 : sin (θ - θX - 2 * π) ≤ 0 :=
        sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hmem.2]) (by linarith)
      rwa [sin_sub_two_pi] at h4
    exact absurd hsin (not_lt.2 h3)

/-- If the turn between two points off the axis is counterclockwise and their polar angles are
less than a full turn apart, then the angles are less than a half turn apart. -/
theorem lt_add_pi_of_cross2_pos {pX pY : ℝ × ℝ} {θX θY : ℝ} (hpX : 0 < pX.1) (hpY : 0 < pY.1)
    (h : 0 < cross2 (ClosedBraid.cyl pX θX) (ClosedBraid.cyl pY θY))
    (h2 : θY < θX + 2 * π) : θY < θX + π := by
  by_contra hcon
  rw [not_lt] at hcon
  rw [cross2_cyl] at h
  have h3 : sin (θY - θX) ≤ 0 := by
    have h4 : sin (θY - θX - 2 * π) ≤ 0 :=
      sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
    rwa [sin_sub_two_pi] at h4
  exact absurd h (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (mul_pos hpX hpY).le h3))

/-- The polar angle of the apex `D` of a tooth on an edge from `C` back to `B`: the path from
`C` over `D` to `B` runs once around the axis. -/
theorem exists_cyl_of_tooth {B C D : R3} {pB pC : ℝ × ℝ} {θB θC : ℝ} (hpB : 0 < pB.1)
    (hpC : 0 < pC.1) (hB : B = ClosedBraid.cyl pB θB) (hC : C = ClosedBraid.cyl pC θC)
    (hBC : θB < θC) (hCB : θC < θB + π) (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ D = ClosedBraid.cyl (ρ, D 2) θ ∧ θC < θ ∧ θ < θC + π ∧
      θ < θB + 2 * π ∧ θB + 2 * π < θ + π := by
  obtain ⟨ρ, θ, hρ, hD, h1, h2⟩ := exists_cyl_of_cross2_pos hpC hC hCD
  refine ⟨ρ, θ, hρ, hD, h1, h2, by linarith, ?_⟩
  have hB' : B = ClosedBraid.cyl pB (θB + 2 * π) := by rw [cyl_add_two_pi, hB]
  have h3 : 0 < cross2 (ClosedBraid.cyl (ρ, D 2) θ) (ClosedBraid.cyl pB (θB + 2 * π)) := by
    rw [← hD, ← hB']
    exact hDB
  exact lt_add_pi_of_cross2_pos (pX := (ρ, D 2)) hρ hpB h3 (by linarith)

/-! ### The strands of a link with a tooth -/

/-- The edges of a vertex list that begins with `A`, `C`, `D`, `B`: the three edges between
these four vertices, then the edges from `B` on, the last one back to `A`. -/
theorem edgeList_cons₄ (A C D B : R3) (l : List R3) :
    edgeList (A :: C :: D :: B :: l) = (A, C) :: (C, D) :: (D, B) :: (B :: l).zip (l ++ [A]) := by
  simp [edgeList, List.rotate_cons_succ]

/-- The edges of a polygonal link after two new vertices `C`, `D` are put in between the end
points of the edge `A B`. -/
theorem mem_edges_update_cons₄ {P : PolyLink n} {i : Fin n} {A B : R3} {l : List R3}
    (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l)) (C D : R3) {e : R3 × R3} :
    e ∈ edges (Function.update P i (A :: C :: D :: B :: l)) ↔
      e = (A, C) ∨ e = (C, D) ∨ e = (D, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) := by
  have hnd : (A :: B :: l).Nodup := h.nodup_iff.1 (hP.nodup i)
  have hA : A ∈ P i := h.mem_iff.2 (by simp)
  have hT : ∀ e ∈ (B :: l).zip (l ++ [A]), e ≠ (A, B) := by
    rintro e he rfl
    have h1 := (List.of_mem_zip he).1
    exact (List.nodup_cons.1 hnd).1 h1
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, edgeList_cons₄] at hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inl rfl
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inr (Or.inl rfl)
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inr (Or.inr (Or.inl rfl))
      · refine Or.inr (Or.inr (Or.inr ⟨⟨j, (mem_edgeList_of_isRotated h).2 ?_⟩, hT e hj⟩))
        rw [edgeList_cons_cons]
        exact List.mem_cons_of_mem _ hj
    · rw [Function.update_of_ne hji] at hj
      refine Or.inr (Or.inr (Or.inr ⟨⟨j, hj⟩, ?_⟩))
      rintro rfl
      exact hP.disjoint j i hji A (fst_mem_of_mem_edgeList hj) hA
  · rintro (rfl | rfl | rfl | ⟨⟨j, hj⟩, hne⟩)
    · exact ⟨i, by rw [Function.update_self, edgeList_cons₄]; simp⟩
    · exact ⟨i, by rw [Function.update_self, edgeList_cons₄]; simp⟩
    · exact ⟨i, by rw [Function.update_self, edgeList_cons₄]; simp⟩
    · by_cases hji : j = i
      · subst hji
        rw [mem_edgeList_of_isRotated h, edgeList_cons_cons] at hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd rfl hne
        · refine ⟨j, ?_⟩
          rw [Function.update_self, edgeList_cons₄]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))
      · exact ⟨j, by rwa [Function.update_of_ne hji]⟩

/-- **The strands of a polygonal link with a tooth, in terms of the strands of the link without
it.** Let the edge `A B` of the polygonal link `P` be replaced by the three edges `A C`, `C D`,
`D B`, where the polar angles of `A`, `B`, `C` increase in this order within less than a half
turn and the path from `C` over `D` to `B` runs once around the axis, back to the angle of `B`.
Over a full turn from a base angle `φ` before the angle of `A` and after that of `C`, the new
link has one strand more than `P`. The strands of `P` but one are strands of the new link. The
remaining strand `k₀` of `P`, which runs along the edge `A B`, is the strand `X` of the new link
up to the angle of `A`, and its strand `Y` from the angle of `B` on; `X` goes on along `A C`,
`C D` and `D B`, and `Y` is `X` a full turn later. -/
theorem exists_strands_of_tooth {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}
    (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l))
    (hP₂ : Embedded (Function.update P i (A :: C :: D :: B :: l)))
    {pA pB pC pD : ℝ × ℝ} {θA θB θC θD φ : ℝ}
    (hA : A = ClosedBraid.cyl pA θA) (hB : B = ClosedBraid.cyl pB θB)
    (hC : C = ClosedBraid.cyl pC θC) (hD : D = ClosedBraid.cyl pD θD)
    (hpA : 0 < pA.1) (hpB : 0 < pB.1) (hpC : 0 < pC.1) (hpD : 0 < pD.1)
    (hAB : θA < θB) (hBC : θB < θC) (hCA : θC < θA + π) (hCD : θC < θD) (hDC : θD < θC + π)
    (hDB : θD < θB + 2 * π) (hBD : θB + 2 * π < θD + π) (hφA : φ < θA) (hCφ : θC < φ + 2 * π)
    {m m₂ : ℕ} {r z : Fin (m + 1) → ℝ → ℝ} {r₂ z₂ : Fin (m₂ + 1) → ℝ → ℝ}
    (h : IsStrands P.carrier r z)
    (h₂ : IsStrands (carrier (Function.update P i (A :: C :: D :: B :: l))) r₂ z₂) :
    m₂ = m + 1 ∧ ∃ (k₀ : Fin (m + 1)) (X Y : Fin (m₂ + 1)) (e : Fin (m + 1) → Fin (m₂ + 1)),
      Function.Injective e ∧ e k₀ = X ∧ (∀ j, e j ≠ Y) ∧
      (∀ j, j ≠ k₀ → ∀ θ ∈ Icc φ (φ + 2 * π), r₂ (e j) θ = r j θ ∧ z₂ (e j) θ = z j θ) ∧
      (∀ θ ∈ Icc φ θA, r₂ X θ = r k₀ θ ∧ z₂ X θ = z k₀ θ) ∧
      (∀ θ ∈ Icc θA θB, r k₀ θ = edgeRadius A B θ ∧ z k₀ θ = edgeHeight A B θ) ∧
      (∀ θ ∈ Icc θB (φ + 2 * π), r₂ Y θ = r k₀ θ ∧ z₂ Y θ = z k₀ θ) ∧
      (∀ θ ∈ Icc θA θC, r₂ X θ = edgeRadius A C θ ∧ z₂ X θ = edgeHeight A C θ) ∧
      (∀ θ ∈ Icc θC θD, r₂ X θ = edgeRadius C D θ ∧ z₂ X θ = edgeHeight C D θ) ∧
      (∀ θ ∈ Icc θD (θB + 2 * π), r₂ X θ = edgeRadius D B θ ∧ z₂ X θ = edgeHeight D B θ) ∧
      ∀ θ, r₂ Y θ = r₂ X (θ + 2 * π) ∧ z₂ Y θ = z₂ X (θ + 2 * π) := by
  have hpi := pi_pos
  obtain ⟨P₂, hP₂def⟩ : ∃ Q : PolyLink n, Q = Function.update P i (A :: C :: D :: B :: l) :=
    ⟨_, rfl⟩
  rw [← hP₂def] at hP₂ h₂
  have hcls : ∀ {e : R3 × R3}, e ∈ P₂.edges ↔
      e = (A, C) ∨ e = (C, D) ∨ e = (D, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) := by
    intro e
    rw [hP₂def]
    exact mem_edges_update_cons₄ hP hrot C D
  -- the signs of the edges
  have hAB' : 0 < cross2 A B := by
    rw [hA, hB, cross2_cyl]
    exact mul_pos (mul_pos hpA hpB) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hAC' : 0 < cross2 A C := by
    rw [hA, hC, cross2_cyl]
    exact mul_pos (mul_pos hpA hpC) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hCD' : 0 < cross2 C D := by
    rw [hC, hD, cross2_cyl]
    exact mul_pos (mul_pos hpC hpD) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hB' : B = ClosedBraid.cyl pB (θB + 2 * π) := by rw [cyl_add_two_pi, hB]
  have hDB' : 0 < cross2 D B := by
    rw [hD, hB', cross2_cyl]
    exact mul_pos (mul_pos hpD hpB) (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  -- the edges lie in the point sets
  have hsAB : segment ℝ A B ⊆ P.carrier :=
    segment_subset_carrier (e := (A, B)) (mem_edges_of_isRotated hrot)
  have hsAC : segment ℝ A C ⊆ P₂.carrier :=
    segment_subset_carrier (e := (A, C)) (hcls.2 (Or.inl rfl))
  have hsCD : segment ℝ C D ⊆ P₂.carrier :=
    segment_subset_carrier (e := (C, D)) (hcls.2 (Or.inr (Or.inl rfl)))
  have hsDB : segment ℝ D B ⊆ P₂.carrier :=
    segment_subset_carrier (e := (D, B)) (hcls.2 (Or.inr (Or.inr (Or.inl rfl))))
  -- the strands along the edges
  obtain ⟨k₀, hk₀⟩ := h.exists_edge hAB' hsAB hAB.le (fun θ hθ =>
    ⟨hA ▸ turn_nonneg_of_mem hpA.le hθ.1 (by linarith [hθ.2]),
      hB ▸ turn_nonpos_of_mem hpB.le (by linarith [hθ.1]) hθ.2⟩)
  obtain ⟨X, hX₁⟩ := h₂.exists_edge hAC' hsAC (hAB.trans hBC).le (fun θ hθ =>
    ⟨hA ▸ turn_nonneg_of_mem hpA.le hθ.1 (by linarith [hθ.2]),
      hC ▸ turn_nonpos_of_mem hpC.le (by linarith [hθ.1]) hθ.2⟩)
  obtain ⟨X₂, hX₂⟩ := h₂.exists_edge hCD' hsCD hCD.le (fun θ hθ =>
    ⟨hC ▸ turn_nonneg_of_mem hpC.le hθ.1 (by linarith [hθ.2]),
      hD ▸ turn_nonpos_of_mem hpD.le (by linarith [hθ.1]) hθ.2⟩)
  obtain ⟨X₃, hX₃⟩ := h₂.exists_edge hDB' hsDB hDB.le (fun θ hθ =>
    ⟨hD ▸ turn_nonneg_of_mem hpD.le hθ.1 (by linarith [hθ.2]),
      hB' ▸ turn_nonpos_of_mem hpB.le (by linarith [hθ.1]) hθ.2⟩)
  -- the angles of the vertices
  have tA : turn A θA = 0 := by rw [hA, turn_cyl]; simp
  have tB : turn B θB = 0 := by rw [hB, turn_cyl]; simp
  have tC : turn C θC = 0 := by rw [hC, turn_cyl]; simp
  have tD : turn D θD = 0 := by rw [hD, turn_cyl]; simp
  have tB2 : turn B (θB + 2 * π) = 0 := by rw [turn_add_two_pi, tB]
  have tBA : turn B θA ≠ 0 :=
    (hB ▸ turn_neg_of_mem hpB (by linarith) hAB).ne
  have tAB : turn A θB ≠ 0 :=
    (hA ▸ turn_pos_of_mem hpA hAB (by linarith)).ne'
  have tCA : turn C θA ≠ 0 :=
    (hC ▸ turn_neg_of_mem hpC (by linarith) (hAB.trans hBC)).ne
  have tAC : turn A θC ≠ 0 :=
    (hA ▸ turn_pos_of_mem hpA (hAB.trans hBC) hCA).ne'
  have tDC : turn D θC ≠ 0 :=
    (hD ▸ turn_neg_of_mem hpD (by linarith) hCD).ne
  have tCD : turn C θD ≠ 0 :=
    (hC ▸ turn_pos_of_mem hpC hCD hDC).ne'
  have tBD : turn B θD ≠ 0 :=
    (hB' ▸ turn_neg_of_mem hpB (by linarith) hDB).ne
  have tDB : turn D (θB + 2 * π) ≠ 0 :=
    (hD ▸ turn_pos_of_mem hpD hDB hBD).ne'
  -- one strand runs along the three new edges
  have hXX₂ : X = X₂ := by
    apply h₂.eq_of_cyl_eq (θ := θC)
    rw [(hX₁ θC ⟨(hAB.trans hBC).le, le_rfl⟩).1, (hX₁ θC ⟨(hAB.trans hBC).le, le_rfl⟩).2,
      (hX₂ θC ⟨le_rfl, hCD.le⟩).1, (hX₂ θC ⟨le_rfl, hCD.le⟩).2,
      cyl_edge_of_turn_right tAC tC, cyl_edge_of_turn_left tC tDC]
  have hX₂X₃ : X₂ = X₃ := by
    apply h₂.eq_of_cyl_eq (θ := θD)
    rw [(hX₂ θD ⟨hCD.le, le_rfl⟩).1, (hX₂ θD ⟨hCD.le, le_rfl⟩).2,
      (hX₃ θD ⟨le_rfl, hDB.le⟩).1, (hX₃ θD ⟨le_rfl, hDB.le⟩).2,
      cyl_edge_of_turn_right tCD tD, cyl_edge_of_turn_left tD tBD]
  rw [← hXX₂] at hX₂
  rw [← hX₂X₃, ← hXX₂] at hX₃
  -- the strand a full turn later
  obtain ⟨τ₂, hτ₂⟩ := h₂.exists_perm_add_two_pi
  have hY : ∀ θ, r₂ (τ₂ X) θ = r₂ X (θ + 2 * π) ∧ z₂ (τ₂ X) θ = z₂ X (θ + 2 * π) :=
    fun θ => ⟨(hτ₂ X θ).1.symm, (hτ₂ X θ).2.symm⟩
  -- points of the old link off the old edge are points of the new link
  have hin : ∀ x ∈ P.carrier, x ∉ segment ℝ A B → x ∈ P₂.carrier := by
    rintro x ⟨e₀, he₀, hx⟩ hnot
    have hne : e₀ ≠ (A, B) := by
      rintro rfl
      exact hnot hx
    exact ⟨e₀, hcls.2 (Or.inr (Or.inr (Or.inr ⟨he₀, hne⟩))), hx⟩
  have hmemP : ∀ j θ, ClosedBraid.cyl (r j θ, z j θ) θ ∈ P.carrier := fun j θ =>
    (h.mem_iff θ _ _ (h.radius_pos j θ)).2 ⟨j, rfl, rfl⟩
  have hedge : ∀ j θ, θ ∈ Icc φ (φ + 2 * π) →
      ClosedBraid.cyl (r j θ, z j θ) θ ∈ segment ℝ A B → θ ∈ Icc θA θB ∧ j = k₀ := by
    intro j θ hθ hseg
    obtain ⟨h1, h2, h3, h4⟩ := eq_edge_of_mem_segment hAB' (h.radius_pos j θ) hseg
    have hθ' : θ ∈ Icc θA θB :=
      mem_Icc_of_turn hpA hpB hAB (by linarith [hθ.1]) (by linarith [hθ.2]) (hA ▸ h1) (hB ▸ h2)
    exact ⟨hθ', h.injective θ j k₀ (h3.trans (hk₀ θ hθ').1.symm) (h4.trans (hk₀ θ hθ').2.symm)⟩
  have htr : ∀ (j : Fin (m + 1)) {α β : ℝ}, α ≤ β →
      (∀ θ ∈ Icc α β, ClosedBraid.cyl (r j θ, z j θ) θ ∈ P₂.carrier) →
      ∃ a, ∀ θ ∈ Icc α β, r₂ a θ = r j θ ∧ z₂ a θ = z j θ := fun j α β hαβ hmem =>
    h₂.exists_strand hαβ (h.continuous_radius j).continuousOn
      (h.continuous_height j).continuousOn (fun θ _ => h.radius_pos j θ) hmem
  -- the strand of the old edge before the edge
  obtain ⟨X', hX'⟩ := htr k₀ hφA.le (fun θ hθ => by
    by_cases hseg : ClosedBraid.cyl (r k₀ θ, z k₀ θ) θ ∈ segment ℝ A B
    · have h1 := (hedge k₀ θ ⟨hθ.1, by linarith [hθ.2]⟩ hseg).1
      have h2 : θ = θA := le_antisymm hθ.2 h1.1
      rw [h2, (hk₀ θA ⟨le_rfl, hAB.le⟩).1, (hk₀ θA ⟨le_rfl, hAB.le⟩).2,
        cyl_edge_of_turn_left tA tBA]
      exact hsAC (left_mem_segment ℝ A C)
    · exact hin _ (hmemP k₀ θ) hseg)
  have hX'X : X' = X := by
    apply h₂.eq_of_cyl_eq (θ := θA)
    rw [(hX' θA ⟨hφA.le, le_rfl⟩).1, (hX' θA ⟨hφA.le, le_rfl⟩).2,
      (hk₀ θA ⟨le_rfl, hAB.le⟩).1, (hk₀ θA ⟨le_rfl, hAB.le⟩).2,
      (hX₁ θA ⟨le_rfl, (hAB.trans hBC).le⟩).1, (hX₁ θA ⟨le_rfl, (hAB.trans hBC).le⟩).2,
      cyl_edge_of_turn_left tA tBA, cyl_edge_of_turn_left tA tCA]
  rw [hX'X] at hX'
  -- the strand of the old edge after the edge
  have hBφ : θB ≤ φ + 2 * π := by linarith
  obtain ⟨Y', hY'⟩ := htr k₀ hBφ (fun θ hθ => by
    by_cases hseg : ClosedBraid.cyl (r k₀ θ, z k₀ θ) θ ∈ segment ℝ A B
    · have h1 := (hedge k₀ θ ⟨by linarith [hθ.1], hθ.2⟩ hseg).1
      have h2 : θ = θB := le_antisymm h1.2 hθ.1
      rw [h2, (hk₀ θB ⟨hAB.le, le_rfl⟩).1, (hk₀ θB ⟨hAB.le, le_rfl⟩).2,
        cyl_edge_of_turn_right tAB tB]
      exact hsDB (right_mem_segment ℝ D B)
    · exact hin _ (hmemP k₀ θ) hseg)
  have hY'Y : Y' = τ₂ X := by
    apply h₂.eq_of_cyl_eq (θ := θB)
    rw [(hY' θB ⟨le_rfl, hBφ⟩).1, (hY' θB ⟨le_rfl, hBφ⟩).2,
      (hk₀ θB ⟨hAB.le, le_rfl⟩).1, (hk₀ θB ⟨hAB.le, le_rfl⟩).2, (hY θB).1, (hY θB).2,
      (hX₃ (θB + 2 * π) ⟨hDB.le, le_rfl⟩).1, (hX₃ (θB + 2 * π) ⟨hDB.le, le_rfl⟩).2,
      cyl_edge_of_turn_right tAB tB, ← cyl_add_two_pi, cyl_edge_of_turn_right tDB tB2]
  rw [hY'Y] at hY'
  -- the other strands of the old link
  have he' : ∀ j, ∃ a, j ≠ k₀ →
      ∀ θ ∈ Icc φ (φ + 2 * π), r₂ a θ = r j θ ∧ z₂ a θ = z j θ := by
    intro j
    by_cases hj : j = k₀
    · exact ⟨X, fun hne => absurd hj hne⟩
    · obtain ⟨a, ha⟩ := htr j (by linarith : φ ≤ φ + 2 * π) (fun θ hθ =>
        hin _ (hmemP j θ) (fun hseg => hj (hedge j θ hθ hseg).2))
      exact ⟨a, fun _ => ha⟩
  choose e' he' using he'
  obtain ⟨e, he⟩ : ∃ e : Fin (m + 1) → Fin (m₂ + 1), e = fun j => if j = k₀ then X else e' j :=
    ⟨_, rfl⟩
  have hek : e k₀ = X := by rw [he]; exact if_pos rfl
  have heo : ∀ j, j ≠ k₀ → e j = e' j := fun j hj => by rw [he]; exact if_neg hj
  have hφ : φ ∈ Icc φ (φ + 2 * π) := ⟨le_rfl, by linarith⟩
  have heφ : ∀ j, r₂ (e j) φ = r j φ ∧ z₂ (e j) φ = z j φ := by
    intro j
    by_cases hj : j = k₀
    · rw [hj, hek]
      exact hX' φ ⟨le_rfl, hφA.le⟩
    · rw [heo j hj]
      exact he' j hj φ hφ
  have hinj : Function.Injective e := by
    intro j j' hjj
    have h1 := heφ j
    have h2 := heφ j'
    rw [hjj] at h1
    exact h.injective φ j j' (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
  -- the vertices of the new link are distinct
  have hnd : (A :: C :: D :: B :: l).Nodup := by
    have h1 := hP₂.nodup i
    rwa [hP₂def, Function.update_self] at h1
  have hneBA : B ≠ A := by
    rintro rfl
    simp at hnd
  have hneBC : B ≠ C := by
    rintro rfl
    simp at hnd
  have hneAD : A ≠ D := by
    rintro rfl
    simp at hnd
  -- the second new strand is not a strand of the old link
  have hθB : θB ∈ Icc φ (φ + 2 * π) := ⟨by linarith, hBφ⟩
  have hne : ∀ j, e j ≠ τ₂ X := by
    intro j hj
    by_cases hjk : j = k₀
    · rw [hjk, hek] at hj
      have h1 := hX₁ θB ⟨hAB.le, hBC.le⟩
      have h2 := hY' θB ⟨le_rfl, hBφ⟩
      have h3 := hk₀ θB ⟨hAB.le, le_rfl⟩
      rw [← hj, h1.1, h3.1] at h2
      have h4 : ClosedBraid.cyl (edgeRadius A C θB, edgeHeight A C θB) θB = B := by
        have h5 := (hY' θB ⟨le_rfl, hBφ⟩)
        rw [← hj, h1.1, h1.2, h3.1, h3.2] at h5
        rw [h5.1, h5.2, cyl_edge_of_turn_right tAB tB]
      have h6 : B ∈ segment ℝ A C := by
        rw [← h4]
        exact cyl_edge_mem_segment hAC'
          (hA ▸ turn_nonneg_of_mem hpA.le hAB.le (by linarith))
          (hC ▸ turn_nonpos_of_mem hpC.le (by linarith) hBC.le)
      have h7 := hP₂.inter (A, C) (hcls.2 (Or.inl rfl)) (D, B)
        (hcls.2 (Or.inr (Or.inr (Or.inl rfl)))) (fun h8 => hneAD (congrArg Prod.fst h8)) B h6
        (right_mem_segment ℝ D B)
      rcases h7.1 with h8 | h8
      · exact hneBA h8
      · exact hneBC h8
    · have h1 := he' j hjk θB hθB
      have h2 := hY' θB ⟨le_rfl, hBφ⟩
      rw [← heo j hjk, hj] at h1
      exact hjk (h.injective θB j k₀ (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  -- every strand of the new link is one of these
  have hsurj : ∀ c, c = τ₂ X ∨ ∃ j, c = e j := by
    intro c
    obtain ⟨e₀, he₀, hx⟩ :=
      (h₂.mem_iff φ _ _ (h₂.radius_pos c φ)).2 ⟨c, rfl, rfl⟩
    rcases hcls.1 he₀ with rfl | rfl | rfl | ⟨he₁, -⟩
    · obtain ⟨h1, h2, -, -⟩ := eq_edge_of_mem_segment hAC' (h₂.radius_pos c φ) hx
      have h3 := mem_Icc_of_turn hpA hpC (hAB.trans hBC) (by linarith) (by linarith)
        (hA ▸ h1) (hC ▸ h2)
      exact absurd h3.1 (not_le.2 hφA)
    · obtain ⟨h1, h2, h3, h4⟩ := eq_edge_of_mem_segment hCD' (h₂.radius_pos c φ) hx
      rw [← turn_add_two_pi] at h1 h2
      have h5 := mem_Icc_of_turn hpC hpD hCD (by linarith) (by linarith) (hC ▸ h1) (hD ▸ h2)
      refine Or.inl (h₂.injective φ _ _ ?_ ?_)
      · rw [h3, (hY φ).1, (hX₂ _ h5).1, edgeRadius_add_two_pi]
      · rw [h4, (hY φ).2, (hX₂ _ h5).2, edgeHeight_add_two_pi]
    · obtain ⟨h1, h2, h3, h4⟩ := eq_edge_of_mem_segment hDB' (h₂.radius_pos c φ) hx
      rw [← turn_add_two_pi] at h1 h2
      have h5 := mem_Icc_of_turn hpD hpB hDB (by linarith) (by linarith) (hD ▸ h1) (hB' ▸ h2)
      refine Or.inl (h₂.injective φ _ _ ?_ ?_)
      · rw [h3, (hY φ).1, (hX₃ _ h5).1, edgeRadius_add_two_pi]
      · rw [h4, (hY φ).2, (hX₃ _ h5).2, edgeHeight_add_two_pi]
    · obtain ⟨j, hj1, hj2⟩ := (h.mem_iff φ _ _ (h₂.radius_pos c φ)).1 ⟨e₀, he₁, hx⟩
      exact Or.inr ⟨j, h₂.injective φ _ _ (hj1.symm.trans (heφ j).1.symm)
        (hj2.symm.trans (heφ j).2.symm)⟩
  -- the number of strands
  have hm : m₂ = m + 1 := by
    have hbij : Function.Bijective
        (fun o : Option (Fin (m + 1)) => o.elim (τ₂ X) e) := by
      constructor
      · rintro (_ | j) (_ | j') hjj
        · rfl
        · exact absurd hjj.symm (hne j')
        · exact absurd hjj (hne j)
        · exact congrArg some (hinj hjj)
      · intro c
        rcases hsurj c with rfl | ⟨j, rfl⟩
        · exact ⟨none, rfl⟩
        · exact ⟨some j, rfl⟩
    have hcard := Fintype.card_of_bijective hbij
    simp only [Fintype.card_option, Fintype.card_fin] at hcard
    omega
  refine ⟨hm, k₀, X, τ₂ X, e, hinj, hek, hne, ?_, hX', hk₀, hY', hX₁, hX₂, hX₃, hY⟩
  intro j hj θ hθ
  rw [heo j hj]
  exact he' j hj θ hθ

/-- **A tooth adds one strand.** If the edge `A B` of an embedded polygonal link is replaced by
the three edges `A C`, `C D`, `D B`, where the turns from `A` to `B`, from `A` to `C`, from `B`
to `C`, from `C` to `D` and from `D` to `B` are counterclockwise, then the new link has one
strand more. -/
theorem card_strands_of_tooth {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}
    (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l))
    (hP₂ : Embedded (Function.update P i (A :: C :: D :: B :: l)))
    (hAB : 0 < cross2 A B) (hAC : 0 < cross2 A C) (hCB : cross2 C B < 0)
    (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B)
    {m m₂ : ℕ} {r z : Fin (m + 1) → ℝ → ℝ} {r₂ z₂ : Fin (m₂ + 1) → ℝ → ℝ}
    (h : IsStrands P.carrier r z)
    (h₂ : IsStrands (carrier (Function.update P i (A :: C :: D :: B :: l))) r₂ z₂) :
    m₂ = m + 1 := by
  have hA0 : A 0 ≠ 0 ∨ A 1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    rw [cross2, hcon.1, hcon.2] at hAB
    simp at hAB
  obtain ⟨ρA, θA, hρA, hA⟩ := exists_cyl hA0
  obtain ⟨ρB, θB, hρB, hB, hAB1, hAB2⟩ :=
    exists_cyl_of_cross2_pos (pX := (ρA, A 2)) hρA hA hAB
  have hBC : 0 < cross2 B C := by
    rw [cross2_antisymm]
    linarith
  obtain ⟨ρC, θC, hρC, hC, hBC1, hBC2⟩ :=
    exists_cyl_of_cross2_pos (pX := (ρB, B 2)) hρB hB hBC
  have hCA : θC < θA + π := by
    have h3 : 0 < cross2 (ClosedBraid.cyl (ρA, A 2) θA) (ClosedBraid.cyl (ρC, C 2) θC) := by
      rw [← hA, ← hC]
      exact hAC
    exact lt_add_pi_of_cross2_pos (pX := (ρA, A 2)) (pY := (ρC, C 2)) hρA hρC h3
      (by linarith)
  obtain ⟨ρD, θD, hρD, hD, hD1, hD2, hD3, hD4⟩ :=
    exists_cyl_of_tooth (pB := (ρB, B 2)) (pC := (ρC, C 2)) hρB hρC hB hC hBC1 hBC2 hCD hDB
  have hpi := pi_pos
  exact (exists_strands_of_tooth hP hrot hP₂ (pA := (ρA, A 2)) (pB := (ρB, B 2))
    (pC := (ρC, C 2)) (pD := (ρD, D 2)) (φ := (θA + θC) / 2 - π) hA hB hC hD hρA hρB hρC hρD
    hAB1 hBC1 hCA hD1 hD2 hD3 hD4 (by linarith) (by linarith) h h₂).1

/-- **The strands of a polygonal link with a tooth**, with the apex of the tooth given by the
signs of its two edges. Let the edge `A B` of the polygonal link `P` be replaced by the three
edges `A C`, `C D`, `D B`, where the polar angles of `A`, `B`, `C` increase in this order within
less than a half turn and the turns from `C` to `D` and from `D` to `B` are counterclockwise.
Over a full turn from a base angle `φ` before the angle of `A` and after that of `C`, the strands
of `P` but one are strands of the new link. The remaining strand `k` of `P`, which runs along
the edge `A B`, is the strand `X` of the new link up to the angle of `A`, and its strand `Y`
from the angle of `B` on; `X` goes on along `A C` and then along the two edges of the tooth, on
which it arrives, at the end of the turn, at the place where `Y` starts. -/
theorem exists_strands_of_tooth' {P : PolyLink n} {i : Fin n} {A B C D : R3} {l : List R3}
    (hP : P.Embedded) (hrot : (P i).IsRotated (A :: B :: l)) (hCD : 0 < cross2 C D)
    (hDB : 0 < cross2 D B) (hP₂ : Embedded (Function.update P i (A :: C :: D :: B :: l)))
    {m : ℕ} {r z : Fin (m + 1) → ℝ → ℝ} {r₂ z₂ : Fin (m + 2) → ℝ → ℝ}
    (hS : IsStrands P.carrier r z)
    (hS₂ : IsStrands (carrier (Function.update P i (A :: C :: D :: B :: l))) r₂ z₂)
    {ρA θA ρB θB ρC θC φ : ℝ} (hρA : 0 < ρA) (hρB : 0 < ρB) (hρC : 0 < ρC)
    (hA : A = ClosedBraid.cyl (ρA, A 2) θA) (hB : B = ClosedBraid.cyl (ρB, B 2) θB)
    (hC : C = ClosedBraid.cyl (ρC, C 2) θC) (h1 : φ < θA) (h2 : θA < θB) (h3 : θB < θC)
    (h4 : θC < φ + 2 * π) (h5 : θC < θA + π) :
    ∃ (k : Fin (m + 1)) (X Y : Fin (m + 2)) (e : Fin (m + 1) → Fin (m + 2)),
      Function.Injective e ∧ e k = X ∧ (∀ j, e j ≠ Y) ∧
      (∀ j, j ≠ k → ∀ θ ∈ Icc φ (φ + 2 * π), r j θ = r₂ (e j) θ ∧ z j θ = z₂ (e j) θ) ∧
      (∀ θ ∈ Icc φ θA, r k θ = r₂ X θ ∧ z k θ = z₂ X θ) ∧
      (∀ θ ∈ Icc θA θB, r k θ = edgeRadius A B θ ∧ z k θ = edgeHeight A B θ) ∧
      (∀ θ ∈ Icc θB (φ + 2 * π), r k θ = r₂ Y θ ∧ z k θ = z₂ Y θ) ∧
      (∀ θ ∈ Icc θA θC, r₂ X θ = edgeRadius A C θ ∧ z₂ X θ = edgeHeight A C θ) ∧
      (∀ θ ∈ Icc θC (φ + 2 * π),
        ClosedBraid.cyl (r₂ X θ, z₂ X θ) θ ∈ segment ℝ C D ∪ segment ℝ D B) ∧
      (∀ θ ∈ Icc φ θB, ClosedBraid.cyl (r₂ Y θ, z₂ Y θ) θ ∈ segment ℝ C D ∪ segment ℝ D B) ∧
      r₂ X (φ + 2 * π) = r₂ Y φ ∧ z₂ X (φ + 2 * π) = z₂ Y φ := by
  have hpi := pi_pos
  obtain ⟨ρD, θD, hρD, hD, hD1, hD2, hD3, hD4⟩ :=
    exists_cyl_of_tooth (pB := (ρB, B 2)) (pC := (ρC, C 2)) hρB hρC hB hC h3 (by linarith)
      hCD hDB
  obtain ⟨-, k, X, Y, e, he, hek, hne, hoth, hX', hk, hY', hX₁, hX₂, hX₃, hY⟩ :=
    exists_strands_of_tooth (m₂ := m + 1) hP hrot hP₂ (pA := (ρA, A 2)) (pB := (ρB, B 2))
      (pC := (ρC, C 2)) (pD := (ρD, D 2)) hA hB hC hD hρA hρB hρC hρD h2 h3 h5 hD1 hD2 hD3 hD4
      h1 h4 hS hS₂
  have hB' : B = ClosedBraid.cyl (ρB, B 2) (θB + 2 * π) := by
    rw [cyl_add_two_pi]
    exact hB
  -- the strand `X` on the tooth
  have htooth : ∀ θ ∈ Icc θC (θB + 2 * π),
      ClosedBraid.cyl (r₂ X θ, z₂ X θ) θ ∈ segment ℝ C D ∪ segment ℝ D B := by
    intro θ hθ
    rcases le_total θ θD with hθD | hθD
    · rw [(hX₂ θ ⟨hθ.1, hθD⟩).1, (hX₂ θ ⟨hθ.1, hθD⟩).2]
      refine Or.inl (cyl_edge_mem_segment hCD ?_ ?_)
      · rw [hC]
        exact turn_nonneg_of_mem hρC.le hθ.1 (by linarith)
      · rw [hD]
        exact turn_nonpos_of_mem hρD.le (by linarith [hθ.1]) hθD
    · rw [(hX₃ θ ⟨hθD, hθ.2⟩).1, (hX₃ θ ⟨hθD, hθ.2⟩).2]
      refine Or.inr (cyl_edge_mem_segment hDB ?_ ?_)
      · rw [hD]
        exact turn_nonneg_of_mem hρD.le hθD (by linarith [hθ.2])
      · rw [hB']
        exact turn_nonpos_of_mem hρB.le (by linarith) hθ.2
  refine ⟨k, X, Y, e, he, hek, hne, fun j hj θ hθ => ⟨(hoth j hj θ hθ).1.symm,
    (hoth j hj θ hθ).2.symm⟩, fun θ hθ => ⟨(hX' θ hθ).1.symm, (hX' θ hθ).2.symm⟩, hk,
    fun θ hθ => ⟨(hY' θ hθ).1.symm, (hY' θ hθ).2.symm⟩, hX₁,
    fun θ hθ => htooth θ ⟨hθ.1, by linarith [hθ.2]⟩, ?_, (hY φ).1.symm, (hY φ).2.symm⟩
  intro θ hθ
  rw [(hY θ).1, (hY θ).2, ← cyl_add_two_pi]
  exact htooth (θ + 2 * π) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

end Braid
