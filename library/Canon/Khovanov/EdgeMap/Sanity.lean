/-
Tests for the maps along the edges of the Khovanov cube.
-/
import Canon.Khovanov.EdgeMap
import Canon.Khovanov.Basic.Sanity
import Canon.Khovanov.LabelAt
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.EdgeMapCommute

/-!
# Tests for the edge maps of the Khovanov cube

The edge maps are computed on basis vectors: the multiplication `m` on the diagram `kink`, the
comultiplication `Δ` on the diagram `kinkNeg`, and the maps `m₁₂`, `Δ₁₃` and the map of the edge
`1⋆1` of Bar-Natan's run of his program on the trefoil `X[1,5,2,4] X[5,3,6,2] X[3,1,4,6]`
(arXiv:math/0201043, Section 4.1), where a third circle keeps its label.  They carry no signs: on
the Hopf link diagram and on the trefoil the differential has the coefficient `-1` where the edge
map has `+1`.  In general an edge map vanishes on the chains over the states with the
1-smoothing at its crossing and keeps the labels of the circles away from the crossing; for a
planar diagram it is of degree `0` for the bigrading of the chains, and the edge maps at two
crossings commute; the Khovanov differential is the sum of the edge maps with the signs of the
edges.
-/

namespace KhovanovB

namespace EdgeMapSanity

open Diagram Diagram.Example BasicSanity

/-! ### Basis vectors -/

/-- The coefficients of the image of the basis vector of `x` are the row of `x` in the matrix of
the edges that change `c`. -/
theorem edgeMap_single (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (x y : EnhancedState D) :
    edgeMap R D c (Pi.single x 1) y = (edgeIncidence mulCoeff comulCoeff D c x y : R) := by
  rw [edgeMap_apply, Finset.sum_eq_single x]
  · rw [Pi.single_eq_same, one_mul]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ x) h

/-- The image of the basis vector of `x`, from the row of `x` in the matrix of the edges that
change `c`. -/
theorem edgeMap_single_eq_sum (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (x : EnhancedState D) (l : List (EnhancedState D × ℤ)) (h : IsEdgeImage D c x l) :
    edgeMap R D c (Pi.single x 1) = (l.map fun p => (p.2 : R) • Pi.single p.1 (1 : R)).sum := by
  funext y
  rw [edgeMap_single, h y]
  clear h
  induction l with
  | nil => simp
  | cons p l ih =>
    by_cases hp : p.1 = y
    · simp [hp, ih]
    · simp [hp, ih]

/-! ### The multiplication and the comultiplication -/

/-- Value (Bar-Natan's (4)). The edge of the cube of the diagram `kink` merges two circles, and
its map is the multiplication `m`: it sends `1 ⊗ 1` to `1`. -/
theorem edgeMap_kink_one_one :
    edgeMap ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst false) [] []) 1) =
      Pi.single (mk kink (kst true) [] []) 1 := by
  refine (edgeMap_single_eq_sum ℤ kink (0 : Fin 1) _ [(mk kink (kst true) [] [], 1)]
    ?_).trans ?_
  · unfold IsEdgeImage
    decide +kernel
  · simp

/-- Value (Bar-Natan's (4)). On the diagram `kink` the edge map sends `x ⊗ 1` and `1 ⊗ x` to `x`,
and `x ⊗ x` to `0`. -/
theorem edgeMap_kink :
    edgeMap ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst false) [kd 0] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      edgeMap ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst false) [kd 2] []) 1) =
        Pi.single (mk kink (kst true) [kd 0] []) 1 ∧
      edgeMap ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst false) [kd 0, kd 2] []) 1) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · refine (edgeMap_single_eq_sum ℤ kink (0 : Fin 1) _ [(mk kink (kst true) [kd 0] [], 1)]
      ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp
  · refine (edgeMap_single_eq_sum ℤ kink (0 : Fin 1) _ [(mk kink (kst true) [kd 0] [], 1)]
      ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp
  · refine (edgeMap_single_eq_sum ℤ kink (0 : Fin 1) _ [] ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp

/-- Value (Bar-Natan's (5)). The edge of the cube of the diagram `kinkNeg` splits a circle, and
its map is the comultiplication `Δ`: it sends `1` to `1 ⊗ x + x ⊗ 1` and `x` to `x ⊗ x`. -/
theorem edgeMap_kinkNeg :
    edgeMap ℤ kinkNeg (0 : Fin 1) (Pi.single (mk kinkNeg (nst false) [] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 2] []) 1 +
          Pi.single (mk kinkNeg (nst true) [nd 0] []) 1 ∧
      edgeMap ℤ kinkNeg (0 : Fin 1) (Pi.single (mk kinkNeg (nst false) [nd 0] []) 1) =
        Pi.single (mk kinkNeg (nst true) [nd 0, nd 2] []) 1 := by
  refine ⟨?_, ?_⟩
  · refine (edgeMap_single_eq_sum ℤ kinkNeg (0 : Fin 1) _
      [(mk kinkNeg (nst true) [nd 2] [], 1), (mk kinkNeg (nst true) [nd 0] [], 1)]
      ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp
  · refine (edgeMap_single_eq_sum ℤ kinkNeg (0 : Fin 1) _
      [(mk kinkNeg (nst true) [nd 0, nd 2] [], 1)] ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp

/-! ### Bar-Natan's trefoil -/

/-- Value (`Out[6]`). The edge `00⋆` of the cube of the trefoil merges the circles `1` and `2`;
the edge map at the third crossing is `m₁₂` there: `v₊¹v₊² ↦ v₊¹`, `v₋²v₊¹ ↦ v₋¹`,
`v₋¹v₊² ↦ v₋¹` and `v₋¹v₋² ↦ 0`. -/
theorem edgeMap_trefoil_00x :
    edgeMap ℤ trefoil (2 : Fin 3) (Pi.single (gen (st false false false) []) 1) =
        Pi.single (gen (st false false true) []) 1 ∧
      edgeMap ℤ trefoil (2 : Fin 3) (Pi.single (gen (st false false false) [arc2]) 1) =
        Pi.single (gen (st false false true) [arc1]) 1 ∧
      edgeMap ℤ trefoil (2 : Fin 3) (Pi.single (gen (st false false false) [arc1]) 1) =
        Pi.single (gen (st false false true) [arc1]) 1 ∧
      edgeMap ℤ trefoil (2 : Fin 3) (Pi.single (gen (st false false false) [arc1, arc2]) 1) =
        0 := by
  obtain ⟨h1, h2, h3, h4⟩ := edge_trefoil_00x
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h1).trans (by simp)
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h2).trans (by simp)
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h3).trans (by simp)
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h4).trans (by simp)

/-- Value (`Out[7]`). The edge `0⋆1` splits the circle `1` into the circles `1` and `3`; the edge
map at the second crossing is `Δ₁₃` there: `v₊¹ ↦ v₋³v₊¹ + v₋¹v₊³` and `v₋¹ ↦ v₋¹v₋³`. -/
theorem edgeMap_trefoil_0x1 :
    edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st false false true) []) 1) =
        Pi.single (gen (st false true true) [arc3]) 1 +
          Pi.single (gen (st false true true) [arc1]) 1 ∧
      edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st false false true) [arc1]) 1) =
        Pi.single (gen (st false true true) [arc1, arc3]) 1 := by
  obtain ⟨h1, h2⟩ := edge_trefoil_0x1
  refine ⟨?_, ?_⟩
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h1).trans (by simp)
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h2).trans (by simp)

/-- Value (`Out[8]`). The edge `1⋆1` splits the circle `2` into the circles `2` and `3`, and the
circle `1` does not take part: it keeps its label, `v₋¹v₋² ↦ v₋¹v₋²v₋³`,
`v₋¹v₊² ↦ v₋¹(v₋³v₊² + v₋²v₊³)` and `v₊¹v₊² ↦ v₊¹(v₋³v₊² + v₋²v₊³)`. -/
theorem edgeMap_trefoil_1x1 :
    edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st true false true) [arc1, arc2]) 1) =
        Pi.single (gen (st true true true) [arc1, arc2, arc3]) 1 ∧
      edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st true false true) [arc1]) 1) =
        Pi.single (gen (st true true true) [arc1, arc3]) 1 +
          Pi.single (gen (st true true true) [arc1, arc2]) 1 ∧
      edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st true false true) []) 1) =
        Pi.single (gen (st true true true) [arc3]) 1 +
          Pi.single (gen (st true true true) [arc2]) 1 := by
  obtain ⟨h1, -, h3, h4⟩ := edge_trefoil_1x1
  refine ⟨?_, ?_, ?_⟩
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h1).trans (by simp)
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h3).trans (by simp)
  · exact (edgeMap_single_eq_sum ℤ trefoil _ _ _ h4).trans (by simp)

/-! ### The head and the tail of an edge -/

/-- Property. A chain over enhanced states with the 1-smoothing at `c` is sent to zero: the map
of an edge is taken on the chains over its tail. -/
theorem edgeMap_eq_zero (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (f : EnhancedState D → R) (hf : ∀ x, f x ≠ 0 → x.state c = true) : edgeMap R D c f = 0 := by
  funext y
  rw [edgeMap_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h0 : f x = 0
  · rw [h0, zero_mul]
  · have h1 : edgeIncidence mulCoeff comulCoeff D c x y = 0 := by
      by_contra h
      have h2 := (edgeIncidence_ne_zero h).1
      rw [hf x h0] at h2
      exact Bool.noConfusion h2
    rw [h1, Int.cast_zero, mul_zero]

/-- Value. On the diagram `kink` the basis vector of `1` over the 1-smoothing is sent to zero. -/
theorem edgeMap_kink_head :
    edgeMap ℤ kink (0 : Fin 1) (Pi.single (mk kink (kst true) [] []) 1) = 0 := by
  refine edgeMap_eq_zero ℤ kink _ _ fun x hx => ?_
  by_cases h : x = mk kink (kst true) [] []
  · rw [h]
    rfl
  · rw [Pi.single_eq_of_ne h] at hx
    exact absurd rfl hx

/-- Property. A nonzero coefficient of the image of a chain sits at the head of an edge that
changes `c`: it comes from an enhanced state of the chain with the 0-smoothing at `c` whose state
differs from the state at the head exactly by the 1-smoothing at `c`. -/
theorem exists_of_edgeMap_ne_zero (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (f : EnhancedState D → R) (y : EnhancedState D) (h : edgeMap R D c f y ≠ 0) :
    ∃ x, f x ≠ 0 ∧ x.state c = false ∧ y.state = Function.update x.state c true := by
  rw [edgeMap_apply] at h
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have h2 : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0 :=
    fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  exact ⟨x, h1, edgeIncidence_ne_zero h2⟩

/-- Property. The edge maps are the identity on the circles that do not take part: if the basis
vector of `y` occurs in the image of the basis vector of `x`, then `y` has the labels of `x` at
the darts whose circle does not pass through `c`, and on the components without crossings. -/
theorem labelAt_of_edgeMap_single_ne_zero (R : Type) [CommRing R] (D : PD) (c : D.Crossing)
    (x y : EnhancedState D) (h : edgeMap R D c (Pi.single x 1) y ≠ 0) :
    (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.labelAt (.inl d) = x.labelAt (.inl d)) ∧
      ∀ l : Fin D.loops, y.labelAt (.inr l) = x.labelAt (.inr l) := by
  rw [edgeMap_single] at h
  have h1 : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0 :=
    fun h0 => h (by rw [h0, Int.cast_zero])
  unfold edgeIncidence at h1
  by_cases h2 : x.state c = false ∧ y.state = Function.update x.state c true ∧
      (∀ d : D.Dart, D.dartCircle x.state d ≠ D.dartCircle x.state (c, 0) →
        D.dartCircle x.state d ≠ D.dartCircle x.state (c, 2) →
        y.label (D.dartCircle y.state d) = x.label (D.dartCircle x.state d)) ∧
      ∀ l : Fin D.loops,
        y.label (D.loopCircle y.state l) = x.label (D.loopCircle x.state l)
  · exact ⟨h2.2.2.1, h2.2.2.2⟩
  · rw [if_neg h2] at h1
    exact absurd rfl h1

/-- Property (the edge maps are of degree `0`). For a planar diagram the edge maps send the
chains of height `i` and degree `j` to chains of height `i + 1` and the same degree `j`. -/
theorem edgeMap_mem_bracketPiece (R : Type) [CommRing R] (D : PD) (h : D.IsPlanar)
    (c : D.Crossing) (i j : ℤ) (f : EnhancedState D → R) (hf : f ∈ bracketPiece R D i j) :
    edgeMap R D c f ∈ bracketPiece R D (i + 1) j := by
  intro y hy
  rw [edgeMap_apply] at hy
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  have h1 : f x ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  have h2 : edgeIncidence mulCoeff comulCoeff D c x y ≠ 0 :=
    fun h0 => hx (by rw [h0, Int.cast_zero, mul_zero])
  obtain ⟨h3, h4⟩ := edgeIncidence_ne_zero h2
  have h5 : y.state c = true := by rw [h4, Function.update_self]
  have h6 : incidence D x y ≠ 0 := by
    rw [incidence_eq_edgeSign_mul c x y h3 h5]
    refine mul_ne_zero ?_ h2
    rcases edgeSign_eq_one_or x.state c with h | h <;> rw [h] <;> decide
  obtain ⟨h7, h8⟩ := incidence_ne_zero h h6
  obtain ⟨h9, h10⟩ := hf x h1
  exact ⟨by rw [h7, h9], by rw [h8, h10]⟩

/-- Property (the edge maps are of degree `0`). Every diagram is planar, so the edge maps of a
diagram send the chains of height `i` and degree `j` to chains of height `i + 1` and the same
degree `j`. -/
theorem edgeMap_mem_bracketPiece_diagram (R : Type) [CommRing R] (D : PD)
    (c : D.Crossing) (i j : ℤ) (f : EnhancedState D → R) (hf : f ∈ bracketPiece R D i j) :
    edgeMap R D c f ∈ bracketPiece R D (i + 1) j :=
  EdgeMapSanity.edgeMap_mem_bracketPiece R D D.isPlanar c i j f hf

/-! ### The differential -/

/-- Property (`d = ∑ (-1)^ξ d_ξ`). The Khovanov differential of a chain is the sum over the
crossings of the edge maps, applied to the chain with the signs of the edges. -/
theorem differential_eq_sum (R : Type) [CommRing R] (D : PD) (f : EnhancedState D → R) :
    differential R D f = ∑ c, edgeMap R D c fun x => (edgeSign x.state c : R) * f x :=
  differential_eq_sum_edgeMap R f

/-- Property. The Khovanov differential of a basis vector is the sum of its images under the edge
maps, each with the sign of the edge that starts at its state. -/
theorem differential_single (R : Type) [CommRing R] (D : PD) (x : EnhancedState D) :
    differential R D (Pi.single x 1) =
      ∑ c, (edgeSign x.state c : R) • edgeMap R D c (Pi.single x 1) := by
  rw [differential_eq_sum_edgeMap]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : (fun y : EnhancedState D => (edgeSign y.state c : R) * (Pi.single x 1 : _ → R) y) =
      (edgeSign x.state c : R) • Pi.single x 1 := by
    funext y
    by_cases hy : y = x
    · rw [hy]
      simp
    · simp [Pi.single_eq_of_ne hy]
  rw [h, map_smul]

/-- Property. On a diagram with one crossing the differential is the edge map. -/
theorem differential_kink (R : Type) [CommRing R] :
    differential R kink = edgeMap R kink (0 : Fin 1) ∧
      differential R kinkNeg = edgeMap R kinkNeg (0 : Fin 1) := by
  have h1 : ∀ s : kink.State, edgeSign s (0 : Fin 1) = 1 := by decide
  have h2 : ∀ s : kinkNeg.State, edgeSign s (0 : Fin 1) = 1 := by decide
  refine ⟨LinearMap.ext fun f => ?_, LinearMap.ext fun f => ?_⟩
  · rw [differential_eq_sum_edgeMap]
    show ∑ c : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    simp [h1]
  · rw [differential_eq_sum_edgeMap]
    show ∑ c : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    simp [h2]

/-- Value. The edge `1⋆` of the cube of the Hopf link diagram splits the circle of the vertex
`10`; the edge map has the coefficients `+1`, and no sign. -/
theorem edgeMap_hopf :
    edgeMap ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) =
      Pi.single (mk hopf (hst true true) [hd 1 0] []) 1 +
        Pi.single (mk hopf (hst true true) [hd 1 2] []) 1 := by
  refine (edgeMap_single_eq_sum ℤ hopf (1 : Fin 2) _
    [(mk hopf (hst true true) [hd 1 0] [], 1), (mk hopf (hst true true) [hd 1 2] [], 1)]
    ?_).trans ?_
  · unfold IsEdgeImage
    decide +kernel
  · simp

/-- Non-example. The edge maps are not the components of the differential: the edge `1⋆` of the
cube of the Hopf link diagram has the sign `-1`, and on the basis vector of its tail the
differential is the negative of the edge map, which is not zero. -/
theorem differential_hopf :
    differential ℤ hopf (Pi.single (mk hopf (hst true false) [] []) 1) =
        -edgeMap ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) ∧
      differential ℤ hopf (Pi.single (mk hopf (hst true false) [] []) 1) ≠
        edgeMap ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) := by
  have h0 : edgeMap ℤ hopf (0 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) = 0 := by
    refine edgeMap_eq_zero ℤ hopf _ _ fun x hx => ?_
    by_cases h : x = mk hopf (hst true false) [] []
    · rw [h]
      rfl
    · rw [Pi.single_eq_of_ne h] at hx
      exact absurd rfl hx
  have h1 : differential ℤ hopf (Pi.single (mk hopf (hst true false) [] []) 1) =
      -edgeMap ℤ hopf (1 : Fin 2) (Pi.single (mk hopf (hst true false) [] []) 1) := by
    rw [differential_single]
    show ∑ c : Fin 2, _ = _
    rw [Fin.sum_univ_two, h0, smul_zero, zero_add]
    have h2 : edgeSign (mk hopf (hst true false) [] []).state (1 : Fin 2) = -1 :=
      edgeSign_hopf.2.2.1
    rw [h2]
    simp
  refine ⟨h1, fun h => ?_⟩
  rw [h1, edgeMap_hopf] at h
  have h3 := congrFun h (mk hopf (hst true true) [hd 1 0] [])
  have h4 : mk hopf (hst true true) [hd 1 2] [] ≠ mk hopf (hst true true) [hd 1 0] [] := by
    decide
  simp [Pi.single_eq_of_ne h4.symm] at h3

/-- Value. On the trefoil the edge `01⋆` has the sign `-1`: the edge map at the third crossing
sends `v₋¹` at the vertex `010` to `v₋¹v₋³` at the vertex `011`, with the coefficient `+1`, and
the differential of `v₋¹` has the coefficient `-1` there. -/
theorem edgeMap_trefoil_01x :
    edgeMap ℤ trefoil (2 : Fin 3) (Pi.single (gen (st false true false) [arc1]) 1) =
        Pi.single (gen (st false true true) [arc1, arc3]) 1 ∧
      differential ℤ trefoil (Pi.single (gen (st false true false) [arc1]) 1)
        (gen (st false true true) [arc1, arc3]) = -1 := by
  refine ⟨?_, ?_⟩
  · refine (edgeMap_single_eq_sum ℤ trefoil (2 : Fin 3) _
      [(gen (st false true true) [arc1, arc3], 1)] ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp
  · rw [differential_apply, Finset.sum_eq_single (gen (st false true false) [arc1])]
    · rw [Pi.single_eq_same, one_mul, Int.cast_id]
      decide +kernel
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn

/-! ### The square faces of the cube -/

/-- Property (the cube is commutative when the maps are taken with no signs). For a planar
diagram the edge maps at two crossings commute. -/
theorem edgeMap_comp_comm (R : Type) [CommRing R] (D : PD) (h : D.IsPlanar) (c c' : D.Crossing) :
    edgeMap R D c' ∘ₗ edgeMap R D c = edgeMap R D c ∘ₗ edgeMap R D c' :=
  KhovanovB.edgeMap_comp_comm R h c c'

/-- Property. Every diagram is planar (`Diagram.PD.isPlanar`), so the edge maps of a diagram at
two crossings commute. -/
theorem edgeMap_comp_comm_diagram (R : Type) [CommRing R] (D : PD) (c c' : D.Crossing) :
    edgeMap R D c' ∘ₗ edgeMap R D c = edgeMap R D c ∘ₗ edgeMap R D c' :=
  edgeMap_comp_comm R D D.isPlanar c c'

/-- Property. Every edge of the cube of a diagram merges two circles or splits one, so the zero
map of the remaining case is never used: at a state with the `0`-smoothing at `c`, the darts
`(c, 0)` and `(c, 2)` lie on two circles before the smoothing at `c` is changed and on one circle
after, or on one circle before and on two after. -/
theorem merge_or_split_diagram (D : PD) (s : D.State) (c : D.Crossing) (hs : s c = false) :
    (D.dartCircle s (c, 0) ≠ D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) =
          D.dartCircle (Function.update s c true) (c, 2)) ∨
      (D.dartCircle s (c, 0) = D.dartCircle s (c, 2) ∧
        D.dartCircle (Function.update s c true) (c, 0) ≠
          D.dartCircle (Function.update s c true) (c, 2)) :=
  merge_or_split_of_isPlanar D D.isPlanar s c hs

/-- Property. No edge of the cube of a diagram has the zero map of the remaining case: at every
state `s` with the 0-smoothing at the crossing `c`, the map of the edges that change `c` sends the
basis vector of some enhanced state over `s` to a chain with the coefficient `1` at some enhanced
state over the state with the 1-smoothing at `c` (all circles labelled `1` if the edge merges two
circles, all labelled `x` if it splits one). -/
theorem exists_edgeMap_single_eq_one (R : Type) [CommRing R] (D : PD) (s : D.State)
    (c : D.Crossing) (hs : s c = false) :
    ∃ x y : EnhancedState D, x.state = s ∧ y.state = Function.update s c true ∧
      edgeMap R D c (Pi.single x 1) y = 1 := by
  rcases merge_or_split_diagram D s c hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨⟨s, fun _ => false⟩, ⟨Function.update s c true, fun _ => false⟩, rfl, rfl, ?_⟩
    rw [edgeMap_single]
    unfold edgeIncidence
    rw [if_pos ⟨hs, rfl, fun _ _ _ => rfl, fun _ => rfl⟩, if_pos ⟨h1, h2⟩]
    show ((mulCoeff false false false : ℤ) : R) = 1
    rw [show mulCoeff false false false = 1 from by decide, Int.cast_one]
  · refine ⟨⟨s, fun _ => true⟩, ⟨Function.update s c true, fun _ => true⟩, rfl, rfl, ?_⟩
    rw [edgeMap_single]
    unfold edgeIncidence
    rw [if_pos ⟨hs, rfl, fun _ _ _ => rfl, fun _ => rfl⟩, if_neg (fun hh => hh.1 h1),
      if_pos ⟨h1, h2⟩]
    show ((comulCoeff true true true : ℤ) : R) = 1
    rw [show comulCoeff true true true = 1 from by decide, Int.cast_one]

/-! ### The two edges that the source names -/

/-- Value (the edge `0⋆0`, the source's example of a merge). The edge `0⋆0` of the cube of the
trefoil merges the circles `1` and `2` into the one circle of the vertex `010`; the edge map at
the second crossing is `m` there: `v₊¹v₊² ↦ v₊`, `v₋²v₊¹ ↦ v₋`, `v₋¹v₊² ↦ v₋` and
`v₋¹v₋² ↦ 0`. -/
theorem edgeMap_trefoil_0x0 :
    edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st false false false) []) 1) =
        Pi.single (gen (st false true false) []) 1 ∧
      edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st false false false) [arc2]) 1) =
        Pi.single (gen (st false true false) [arc1]) 1 ∧
      edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st false false false) [arc1]) 1) =
        Pi.single (gen (st false true false) [arc1]) 1 ∧
      edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st false false false) [arc1, arc2]) 1) =
        0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (edgeMap_single_eq_sum ℤ trefoil (1 : Fin 3) _
      [(gen (st false true false) [], 1)] ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp
  · refine (edgeMap_single_eq_sum ℤ trefoil (1 : Fin 3) _
      [(gen (st false true false) [arc1], 1)] ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp
  · refine (edgeMap_single_eq_sum ℤ trefoil (1 : Fin 3) _
      [(gen (st false true false) [arc1], 1)] ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp
  · refine (edgeMap_single_eq_sum ℤ trefoil (1 : Fin 3) _ [] ?_).trans ?_
    · unfold IsEdgeImage
      decide +kernel
    · simp

/-- Value (the edge `1⋆1`, the source's example of a split, has the sign `-1`). On the trefoil
the edge map at the second crossing sends `v₊¹v₊²` at the vertex `101` to a sum in which
`v₊¹v₊²v₋³` at the vertex `111` has the coefficient `+1`, and the differential of `v₊¹v₊²` has
the coefficient `-1` there: one crossing before the second one carries the 1-smoothing. -/
theorem edgeMap_trefoil_1x1_sign :
    edgeMap ℤ trefoil (1 : Fin 3) (Pi.single (gen (st true false true) []) 1)
        (gen (st true true true) [arc3]) = 1 ∧
      differential ℤ trefoil (Pi.single (gen (st true false true) []) 1)
        (gen (st true true true) [arc3]) = -1 := by
  refine ⟨?_, ?_⟩
  · refine (edgeMap_single ℤ trefoil (1 : Fin 3) _ _).trans ?_
    rw [Int.cast_id]
    decide +kernel
  · rw [differential_apply, Finset.sum_eq_single (gen (st true false true) [])]
    · rw [Pi.single_eq_same, one_mul, Int.cast_id]
      decide +kernel
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_mul]
    · intro hn
      exact absurd (Finset.mem_univ _) hn

end EdgeMapSanity

end KhovanovB
