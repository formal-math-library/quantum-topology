import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.PuncturedPolygon
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Interval

/-!
# The once-punctured digon

A disc with one puncture and two marked points on its boundary is cut into two triangles by the
two arcs from the marked points to the puncture. The square around one of these arcs has the
other arc as two adjacent sides, so the diagonal exchange in it produces a self-folded triangle:
this is the simplest diagonal exchange that is not embedded, Case 3 in the list of Bonahon and
Liu.

## Main definitions and results

* `FareySet.PuncturedPolygon.digon`: the triangulation; the boundary arcs have indices `0` and
  `1`, the arcs to the puncture have indices `2` and `3`.
* `FareySet.PuncturedPolygon.digon_isLiftedSquare`,
  `FareySet.PuncturedPolygon.digon_label_square`: the square around a lift of the arc `3`; two
  adjacent sides are lifts of the arc `2`.
* `FareySet.PuncturedPolygon.digon_exists_sbtw_of_label`,
  `FareySet.PuncturedPolygon.digon_exists_label_forall_not_sbtw`: the arcs to the puncture have
  cusps on both sides of each lift, the boundary arcs do not.
-/

namespace FareySet

namespace PuncturedPolygon

open IdealTriangulation

/-- The labelling of the pairs of cusps of the once-punctured digon cut by the two arcs from the
marked points to the puncture: two consecutive lifts of marked points span a lift of a boundary
arc, of index `0` if the first has even index and `1` if not, and a lift of a marked point and
the lift of the puncture span a lift of an arc to the puncture, of index `2` if the lift of the
marked point has even index and `3` if not. -/
def digonLabel (x y : Cusp 2) : Option (Fin 4) :=
  match (x : Option ℤ), (y : Option ℤ) with
  | some a, some b =>
    if b = a + 1 then (if a % 2 = 0 then some 0 else some 1)
    else if a = b + 1 then (if b % 2 = 0 then some 0 else some 1) else none
  | some a, none => if a % 2 = 0 then some 2 else some 3
  | none, some a => if a % 2 = 0 then some 2 else some 3
  | none, none => none

/-- The index of a pair of lifts of marked points. -/
theorem digonLabel_vertex_vertex (a b : ℤ) :
    digonLabel (vertex 2 a) (vertex 2 b) =
      if b = a + 1 then (if a % 2 = 0 then some 0 else some 1)
      else if a = b + 1 then (if b % 2 = 0 then some 0 else some 1) else none :=
  rfl

/-- A lift of a marked point and the lift of the puncture span a lift of an arc. -/
theorem digonLabel_vertex_puncture (a : ℤ) :
    digonLabel (vertex 2 a) (puncture 2) = if a % 2 = 0 then some 2 else some 3 :=
  rfl

/-- A lift of a marked point and the lift of the puncture span a lift of an arc. -/
theorem digonLabel_puncture_vertex (a : ℤ) :
    digonLabel (puncture 2) (vertex 2 a) = if a % 2 = 0 then some 2 else some 3 :=
  rfl

/-- The lift of the puncture spans no edge with itself. -/
theorem digonLabel_puncture_puncture : digonLabel (puncture 2) (puncture 2) = none :=
  rfl

/-- The labelling is symmetric. -/
theorem digonLabel_symm (x y : Cusp 2) : digonLabel x y = digonLabel y x := by
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => rfl
    | hv b => rfl
  | hv a =>
    induction y using cusp_cases with
    | hp => rfl
    | hv b =>
      rw [digonLabel_vertex_vertex, digonLabel_vertex_vertex]
      split_ifs <;> first | rfl | omega

/-- The labelling is invariant under the translations. -/
theorem digonLabel_smul (g : Multiplicative ℤ) (x y : Cusp 2) :
    digonLabel (g • x) (g • y) = digonLabel x y := by
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => rfl
    | hv b =>
      rw [smul_puncture, smul_vertex, digonLabel_puncture_vertex, digonLabel_puncture_vertex]
      push_cast
      split_ifs <;> first | rfl | omega
  | hv a =>
    induction y using cusp_cases with
    | hp =>
      rw [smul_puncture, smul_vertex, digonLabel_vertex_puncture, digonLabel_vertex_puncture]
      push_cast
      split_ifs <;> first | rfl | omega
    | hv b =>
      rw [smul_vertex, smul_vertex, digonLabel_vertex_vertex, digonLabel_vertex_vertex]
      push_cast
      split_ifs <;> first | rfl | omega

/-- Two lifts of marked points span an edge exactly when they are consecutive. -/
theorem isSome_digonLabel_vertex_vertex (a b : ℤ) :
    (digonLabel (vertex 2 a) (vertex 2 b)).isSome = true ↔ b = a + 1 ∨ a = b + 1 := by
  rw [digonLabel_vertex_vertex]
  split_ifs <;> simp <;> omega

/-- A lift of a marked point and the lift of the puncture span an edge. -/
theorem isSome_digonLabel_vertex_puncture (a : ℤ) :
    (digonLabel (vertex 2 a) (puncture 2)).isSome = true := by
  rw [digonLabel_vertex_puncture]
  split_ifs <;> rfl

/-- A lift of a marked point and the lift of the puncture span an edge. -/
theorem isSome_digonLabel_puncture_vertex (a : ℤ) :
    (digonLabel (puncture 2) (vertex 2 a)).isSome = true := by
  rw [digonLabel_puncture_vertex]
  split_ifs <;> rfl

/-- Indexed pairs of cusps do not cross. -/
theorem digonLabel_not_crossing (x y z w : Cusp 2) (h1 : (digonLabel x y).isSome)
    (h2 : (digonLabel z w).isSome) (h3 : sbtw x z y) (h4 : sbtw y w x) : False := by
  rw [sbtw_iff] at h3 h4
  induction x using cusp_cases <;> induction y using cusp_cases <;>
    induction z using cusp_cases <;> induction w using cusp_cases <;>
    simp only [isSome_digonLabel_vertex_vertex, isSome_digonLabel_vertex_puncture,
      isSome_digonLabel_puncture_vertex, digonLabel_puncture_puncture, vertex_lt_vertex,
      vertex_lt_puncture, not_puncture_lt, lt_irrefl, Option.isSome_none, and_true, and_false,
      false_and, or_false, false_or, Bool.false_eq_true] at h1 h2 h3 h4 <;>
    omega

/-- A translation by an even number of steps, between two lifts of marked points. -/
theorem ofAdd_smul_vertex (a c : ℤ) (h : (c - a) % 2 = 0) :
    (Multiplicative.ofAdd ((c - a) / 2) : Multiplicative ℤ) • vertex 2 a = vertex 2 c := by
  rw [smul_vertex]
  congr 1
  simp only [toAdd_ofAdd, Nat.cast_ofNat]
  omega

/-- Two pairs of cusps with the same index are translates of each other. -/
theorem digonLabel_orbit (x y z w : Cusp 2) (i : Fin 4) (h1 : digonLabel x y = some i)
    (h2 : digonLabel z w = some i) :
    ∃ g : Multiplicative ℤ, s(g • x, g • y) = s(z, w) := by
  have h12 : digonLabel x y = digonLabel z w := h1.trans h2.symm
  have hs : (digonLabel x y).isSome = true := by rw [h1]; rfl
  have hs' : (digonLabel z w).isSome = true := by rw [h2]; rfl
  clear h1 h2
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => simp [digonLabel_puncture_puncture] at hs
    | hv b =>
      induction z using cusp_cases with
      | hp =>
        induction w using cusp_cases with
        | hp => simp [digonLabel_puncture_puncture] at hs'
        | hv d =>
          rw [digonLabel_puncture_vertex, digonLabel_puncture_vertex] at h12
          refine ⟨Multiplicative.ofAdd ((d - b) / 2), ?_⟩
          rw [ofAdd_smul_vertex b d (by split_ifs at h12 <;> first | omega | simp at h12),
            smul_puncture]
      | hv c =>
        induction w using cusp_cases with
        | hp =>
          rw [digonLabel_puncture_vertex, digonLabel_vertex_puncture] at h12
          refine ⟨Multiplicative.ofAdd ((c - b) / 2), ?_⟩
          rw [ofAdd_smul_vertex b c (by split_ifs at h12 <;> first | omega | simp at h12),
            smul_puncture, Sym2.eq_swap]
        | hv d =>
          rw [digonLabel_puncture_vertex, digonLabel_vertex_vertex] at h12
          split_ifs at h12 <;> simp at h12
  | hv a =>
    induction y using cusp_cases with
    | hp =>
      induction z using cusp_cases with
      | hp =>
        induction w using cusp_cases with
        | hp => simp [digonLabel_puncture_puncture] at hs'
        | hv d =>
          rw [digonLabel_vertex_puncture, digonLabel_puncture_vertex] at h12
          refine ⟨Multiplicative.ofAdd ((d - a) / 2), ?_⟩
          rw [ofAdd_smul_vertex a d (by split_ifs at h12 <;> first | omega | simp at h12),
            smul_puncture, Sym2.eq_swap]
      | hv c =>
        induction w using cusp_cases with
        | hp =>
          rw [digonLabel_vertex_puncture, digonLabel_vertex_puncture] at h12
          refine ⟨Multiplicative.ofAdd ((c - a) / 2), ?_⟩
          rw [ofAdd_smul_vertex a c (by split_ifs at h12 <;> first | omega | simp at h12),
            smul_puncture]
        | hv d =>
          rw [digonLabel_vertex_puncture, digonLabel_vertex_vertex] at h12
          split_ifs at h12 <;> simp at h12
    | hv b =>
      induction z using cusp_cases with
      | hp =>
        induction w using cusp_cases with
        | hp => simp [digonLabel_puncture_puncture] at hs'
        | hv d =>
          rw [digonLabel_vertex_vertex, digonLabel_puncture_vertex] at h12
          split_ifs at h12 <;> simp at h12
      | hv c =>
        induction w using cusp_cases with
        | hp =>
          rw [digonLabel_vertex_vertex, digonLabel_vertex_puncture] at h12
          split_ifs at h12 <;> simp at h12
        | hv d =>
          rw [isSome_digonLabel_vertex_vertex] at hs hs'
          rw [digonLabel_vertex_vertex, digonLabel_vertex_vertex] at h12
          rcases hs with rfl | rfl
          · rcases hs' with rfl | rfl
            · have e : (c - a) % 2 = 0 := by
                split_ifs at h12 <;> first | omega | simp at h12
              refine ⟨Multiplicative.ofAdd ((c - a) / 2), ?_⟩
              rw [ofAdd_smul_vertex a c e, smul_vertex]
              congr 2
              simp only [toAdd_ofAdd, Nat.cast_ofNat]
              omega
            · have e : (d - a) % 2 = 0 := by
                split_ifs at h12 <;> first | omega | simp at h12
              refine ⟨Multiplicative.ofAdd ((d - a) / 2), ?_⟩
              rw [ofAdd_smul_vertex a d e, smul_vertex, Sym2.eq_swap]
              congr 2
              simp only [toAdd_ofAdd, Nat.cast_ofNat]
              omega
          · rcases hs' with rfl | rfl
            · have e : (c - b) % 2 = 0 := by
                split_ifs at h12 <;> first | omega | simp at h12
              refine ⟨Multiplicative.ofAdd ((c - b) / 2), ?_⟩
              rw [ofAdd_smul_vertex b c e, smul_vertex, Sym2.eq_swap]
              congr 2
              simp only [toAdd_ofAdd, Nat.cast_ofNat]
              omega
            · have e : (d - b) % 2 = 0 := by
                split_ifs at h12 <;> first | omega | simp at h12
              refine ⟨Multiplicative.ofAdd ((d - b) / 2), ?_⟩
              rw [ofAdd_smul_vertex b d e, smul_vertex]
              congr 2
              simp only [toAdd_ofAdd, Nat.cast_ofNat]
              omega

/-- A pair of cusps crosses finitely many indexed pairs. -/
theorem digonLabel_finite_crossing (x y : Cusp 2) :
    {p : Cusp 2 × Cusp 2 | (digonLabel p.1 p.2).isSome ∧ sbtw x p.1 y ∧ sbtw y p.2 x}.Finite := by
  by_cases h : (digonLabel x y).isSome
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro ⟨z, w⟩ ⟨h2, h3, h4⟩
    exact digonLabel_not_crossing x y z w h h2 h3 h4
  · induction x using cusp_cases with
    | hp =>
      induction y using cusp_cases with
      | hp =>
        refine Set.Finite.subset Set.finite_empty ?_
        rintro ⟨z, w⟩ ⟨-, h3, -⟩
        exact sbtw_irrefl_left_right h3
      | hv b => exact absurd (isSome_digonLabel_puncture_vertex b) h
    | hv a =>
      induction y using cusp_cases with
      | hp => exact absurd (isSome_digonLabel_vertex_puncture a) h
      | hv b =>
        have hS : ({z : Cusp 2 | z = puncture 2 ∨
            ∃ n ∈ Finset.Icc (min a b - 1) (max a b + 1), z = vertex 2 n}).Finite := by
          refine Set.Finite.subset ((Set.finite_singleton (puncture 2)).union
            ((Finset.Icc (min a b - 1) (max a b + 1)).finite_toSet.image (vertex 2))) ?_
          rintro z (rfl | ⟨n, hn, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨n, hn, rfl⟩
        refine Set.Finite.subset (hS.prod hS) ?_
        rintro ⟨z, w⟩ ⟨h2, h3, h4⟩
        rw [sbtw_iff] at h3 h4
        simp only [Set.mem_prod, Set.mem_ofPred_eq, Finset.mem_Icc]
        induction z using cusp_cases <;> induction w using cusp_cases <;>
          simp only [isSome_digonLabel_vertex_vertex, isSome_digonLabel_vertex_puncture,
            isSome_digonLabel_puncture_vertex, digonLabel_puncture_puncture, vertex_lt_vertex,
            vertex_lt_puncture, not_puncture_lt, Option.isSome_none, and_true, true_and,
            and_false, false_and, false_or, Bool.false_eq_true, true_or,
            (vertex_injective 2).eq_iff, vertex_ne_puncture, exists_eq_right'] at h2 h3 h4 ⊢ <;>
          omega

/-- A pair of distinct cusps without index crosses an indexed pair. -/
theorem digonLabel_maximal (x y : Cusp 2) (hxy : x ≠ y) (h : digonLabel x y = none) :
    ∃ z w : Cusp 2, (digonLabel z w).isSome ∧ sbtw x z y ∧ sbtw y w x := by
  have hs : ¬ (digonLabel x y).isSome = true := by rw [h]; simp
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => exact absurd rfl hxy
    | hv b => exact absurd (isSome_digonLabel_puncture_vertex b) hs
  | hv a =>
    induction y using cusp_cases with
    | hp => exact absurd (isSome_digonLabel_vertex_puncture a) hs
    | hv b =>
      rw [isSome_digonLabel_vertex_vertex] at hs
      have hne : a ≠ b := fun e => hxy (by rw [e])
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨vertex 2 (a + 1), puncture 2, isSome_digonLabel_vertex_puncture _, ?_, ?_⟩
        · rw [sbtw_iff, vertex_lt_vertex, vertex_lt_vertex]
          exact Or.inl ⟨by omega, by omega⟩
        · rw [sbtw_iff, vertex_lt_vertex]
          exact Or.inr (Or.inr ⟨hlt, vertex_lt_puncture b⟩)
      · refine ⟨puncture 2, vertex 2 (b + 1), isSome_digonLabel_puncture_vertex _, ?_, ?_⟩
        · rw [sbtw_iff, vertex_lt_vertex]
          exact Or.inr (Or.inr ⟨hlt, vertex_lt_puncture a⟩)
        · rw [sbtw_iff, vertex_lt_vertex, vertex_lt_vertex]
          exact Or.inl ⟨by omega, by omega⟩

/-- The ideal triangulation of the once-punctured digon by the two arcs from the marked points
to the puncture: the boundary arcs have indices `0` and `1`, the arcs to the puncture have
indices `2` and `3`. -/
noncomputable def digon :
    ModelTriangulation (Multiplicative ℤ)
      (Cusp 2) (Fin 4) :=
  ofPairs digonLabel digonLabel_symm digonLabel_smul digonLabel_orbit
    (fun i => by
      fin_cases i
      · exact ⟨vertex 2 0, vertex 2 1, rfl⟩
      · exact ⟨vertex 2 1, vertex 2 2, rfl⟩
      · exact ⟨vertex 2 0, puncture 2, rfl⟩
      · exact ⟨vertex 2 1, puncture 2, rfl⟩)
    (fun x => by
      induction x using cusp_cases with
      | hp => rfl
      | hv a =>
        rw [digonLabel_vertex_vertex, if_neg (by omega), if_neg (by omega)])
    digonLabel_not_crossing digonLabel_finite_crossing digonLabel_maximal
    ⟨vertex 2 0, vertex 2 1, vertex 2 2,
      fun h => by have := vertex_injective 2 h; omega,
      fun h => by have := vertex_injective 2 h; omega,
      fun h => by have := vertex_injective 2 h; omega⟩

/-- The indices of the pairs of cusps in the triangulation of the once-punctured digon. -/
theorem digon_label (x y : Cusp 2) : digon.label s(x, y) = digonLabel x y :=
  rfl

/-- The square of the once-punctured digon around the lift `(1, ∞)` of the arc of index `3`:
its vertices are the lifts `0`, `1`, `2` of the marked points and the lift of the puncture. -/
theorem digon_isLiftedSquare :
    digon.IsLiftedSquare (vertex 2 0) (vertex 2 1) (vertex 2 2) (puncture 2) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · rw [sbtw_iff, vertex_lt_vertex, vertex_lt_vertex]
    exact Or.inl ⟨by omega, by omega⟩
  · rw [sbtw_iff, vertex_lt_vertex]
    exact Or.inr (Or.inr ⟨by omega, vertex_lt_puncture 2⟩)

/-- The diagonal of the square is a lift of the arc of index `3`, and its sides are lifts of the
boundary arcs `0` and `1` and, twice, of the arc of index `2`. -/
theorem digon_label_square :
    digon.label s(vertex 2 1, puncture 2) = some 3 ∧
      digon.label s(vertex 2 0, vertex 2 1) = some 0 ∧
      digon.label s(vertex 2 1, vertex 2 2) = some 1 ∧
      digon.label s(vertex 2 2, puncture 2) = some 2 ∧
      digon.label s(puncture 2, vertex 2 0) = some 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The arcs to the puncture are inner edges: each of their lifts has cusps on both sides. -/
theorem digon_exists_sbtw_of_label {i : Fin 4} (hi : i = 2 ∨ i = 3) {x y : Cusp 2}
    (h : digon.label s(x, y) = some i) : ∃ z : Cusp 2, sbtw x z y := by
  rw [digon_label] at h
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => simp [digonLabel_puncture_puncture] at h
    | hv b =>
      refine ⟨vertex 2 (b - 1), ?_⟩
      rw [sbtw_iff, vertex_lt_vertex]
      exact Or.inr (Or.inl ⟨by omega, vertex_lt_puncture b⟩)
  | hv a =>
    induction y using cusp_cases with
    | hp =>
      refine ⟨vertex 2 (a + 1), ?_⟩
      rw [sbtw_iff, vertex_lt_vertex]
      exact Or.inl ⟨by omega, vertex_lt_puncture _⟩
    | hv b =>
      rw [digonLabel_vertex_vertex] at h
      rcases hi with rfl | rfl <;> split_ifs at h <;> simp at h

/-- The boundary arcs are boundary edges: each has a lift with no cusp on one side. -/
theorem digon_exists_label_forall_not_sbtw {i : Fin 4} (hi : i = 0 ∨ i = 1) :
    ∃ x y : Cusp 2, digon.label s(x, y) = some i ∧ ∀ z : Cusp 2, ¬ sbtw x z y := by
  have key : ∀ a : ℤ, ∀ z : Cusp 2, ¬ sbtw (vertex 2 a) z (vertex 2 (a + 1)) := by
    intro a z
    rw [sbtw_iff]
    induction z using cusp_cases with
    | hp =>
      simp only [vertex_lt_vertex, vertex_lt_puncture, not_puncture_lt, and_false, false_and,
        false_or, and_true]
      omega
    | hv c =>
      simp only [vertex_lt_vertex]
      omega
  rcases hi with rfl | rfl
  · exact ⟨vertex 2 0, vertex 2 (0 + 1), rfl, key 0⟩
  · exact ⟨vertex 2 1, vertex 2 (1 + 1), rfl, key 1⟩

end PuncturedPolygon

end FareySet
