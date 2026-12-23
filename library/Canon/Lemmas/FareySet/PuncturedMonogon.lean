import Canon.Lemmas.FareySet.Polygon
import Canon.Lemmas.FareySet.PuncturedPolygon
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Int.Interval

/-!
# The once-punctured monogon

A disc with one puncture and one marked point on its boundary has one ideal triangulation: its
edges are the boundary circle and the arc from the marked point to the puncture, and its one face
is folded along that arc. This is the simplest surface with a self-folded triangle.

## Main definitions and results

* `FareySet.PuncturedPolygon.monogon`: the triangulation; the boundary circle has index `0` and
  the arc to the puncture has index `1`.
* `FareySet.PuncturedPolygon.monogon_label`, with
  `FareySet.PuncturedPolygon.monogonLabel_vertex_vertex` and
  `FareySet.PuncturedPolygon.monogonLabel_vertex_puncture`: the indices of the pairs of cusps.
-/

namespace FareySet

namespace PuncturedPolygon

open IdealTriangulation

/-- The labelling of the pairs of cusps of the once-punctured monogon: two consecutive lifts of
the marked point span a lift of the boundary circle, of index `0`, and a lift of the marked point
and the lift of the puncture span a lift of the arc to the puncture, of index `1`. -/
def monogonLabel (x y : Cusp 1) : Option (Fin 2) :=
  match (x : Option ℤ), (y : Option ℤ) with
  | some a, some b => if b = a + 1 ∨ a = b + 1 then some 0 else none
  | some _, none => some 1
  | none, some _ => some 1
  | none, none => none

/-- The index of a pair of lifts of the marked point. -/
theorem monogonLabel_vertex_vertex (a b : ℤ) :
    monogonLabel (vertex 1 a) (vertex 1 b) = if b = a + 1 ∨ a = b + 1 then some 0 else none :=
  rfl

/-- A lift of the marked point and the lift of the puncture span a lift of the arc. -/
theorem monogonLabel_vertex_puncture (a : ℤ) :
    monogonLabel (vertex 1 a) (puncture 1) = some 1 :=
  rfl

/-- A lift of the marked point and the lift of the puncture span a lift of the arc. -/
theorem monogonLabel_puncture_vertex (a : ℤ) :
    monogonLabel (puncture 1) (vertex 1 a) = some 1 :=
  rfl

/-- The lift of the puncture spans no edge with itself. -/
theorem monogonLabel_puncture_puncture : monogonLabel (puncture 1) (puncture 1) = none :=
  rfl

/-- The labelling is symmetric. -/
theorem monogonLabel_symm (x y : Cusp 1) : monogonLabel x y = monogonLabel y x := by
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => rfl
    | hv b => rfl
  | hv a =>
    induction y using cusp_cases with
    | hp => rfl
    | hv b =>
      rw [monogonLabel_vertex_vertex, monogonLabel_vertex_vertex]
      simp only [or_comm]

/-- The labelling is invariant under the translations. -/
theorem monogonLabel_smul (g : Multiplicative ℤ) (x y : Cusp 1) :
    monogonLabel (g • x) (g • y) = monogonLabel x y := by
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => rfl
    | hv b => rfl
  | hv a =>
    induction y using cusp_cases with
    | hp => rfl
    | hv b =>
      rw [smul_vertex, smul_vertex, monogonLabel_vertex_vertex, monogonLabel_vertex_vertex]
      have e1 : (b + ((1 : ℕ) : ℤ) * Multiplicative.toAdd g =
          a + ((1 : ℕ) : ℤ) * Multiplicative.toAdd g + 1) ↔ b = a + 1 := by
        constructor <;> intro h <;> omega
      have e2 : (a + ((1 : ℕ) : ℤ) * Multiplicative.toAdd g =
          b + ((1 : ℕ) : ℤ) * Multiplicative.toAdd g + 1) ↔ a = b + 1 := by
        constructor <;> intro h <;> omega
      simp only [e1, e2]

/-- Indexed pairs of cusps do not cross. -/
theorem monogonLabel_not_crossing (x y z w : Cusp 1) (h1 : (monogonLabel x y).isSome)
    (h2 : (monogonLabel z w).isSome) (h3 : sbtw x z y) (h4 : sbtw y w x) : False := by
  rw [sbtw_iff] at h3 h4
  induction x using cusp_cases <;> induction y using cusp_cases <;>
    induction z using cusp_cases <;> induction w using cusp_cases <;>
    simp only [monogonLabel_vertex_vertex, monogonLabel_vertex_puncture,
      monogonLabel_puncture_vertex, monogonLabel_puncture_puncture, vertex_lt_vertex,
      vertex_lt_puncture, not_puncture_lt, lt_irrefl, Option.isSome_some, Option.isSome_none,
      and_true, and_false, false_and, or_false, false_or, Bool.false_eq_true]
      at h1 h2 h3 h4 <;>
    (try split_ifs at h1 h2) <;> (try simp at h1 h2) <;> omega

/-- Two pairs of cusps with the same index are translates of each other. -/
theorem monogonLabel_orbit (x y z w : Cusp 1) (i : Fin 2) (h1 : monogonLabel x y = some i)
    (h2 : monogonLabel z w = some i) :
    ∃ g : Multiplicative ℤ, s(g • x, g • y) = s(z, w) := by
  have key : ∀ a c : ℤ, (Multiplicative.ofAdd (c - a) : Multiplicative ℤ) • vertex 1 a =
      vertex 1 c := by
    intro a c
    rw [smul_vertex]
    congr 1
    simp
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => simp [monogonLabel_puncture_puncture] at h1
    | hv b =>
      rw [monogonLabel_puncture_vertex] at h1
      induction z using cusp_cases with
      | hp =>
        induction w using cusp_cases with
        | hp => simp [monogonLabel_puncture_puncture] at h2
        | hv d => exact ⟨Multiplicative.ofAdd (d - b), by rw [key, smul_puncture]⟩
      | hv c =>
        induction w using cusp_cases with
        | hp => exact ⟨Multiplicative.ofAdd (c - b), by rw [key, smul_puncture, Sym2.eq_swap]⟩
        | hv d =>
          rw [monogonLabel_vertex_vertex] at h2
          split_ifs at h2
          · rw [← h1] at h2
            simp at h2
  | hv a =>
    induction y using cusp_cases with
    | hp =>
      rw [monogonLabel_vertex_puncture] at h1
      induction z using cusp_cases with
      | hp =>
        induction w using cusp_cases with
        | hp => simp [monogonLabel_puncture_puncture] at h2
        | hv d => exact ⟨Multiplicative.ofAdd (d - a), by rw [key, smul_puncture, Sym2.eq_swap]⟩
      | hv c =>
        induction w using cusp_cases with
        | hp => exact ⟨Multiplicative.ofAdd (c - a), by rw [key, smul_puncture]⟩
        | hv d =>
          rw [monogonLabel_vertex_vertex] at h2
          split_ifs at h2
          · rw [← h1] at h2
            simp at h2
    | hv b =>
      rw [monogonLabel_vertex_vertex] at h1
      split_ifs at h1 with hab
      induction z using cusp_cases with
      | hp =>
        induction w using cusp_cases with
        | hp => simp [monogonLabel_puncture_puncture] at h2
        | hv d =>
          rw [monogonLabel_puncture_vertex, ← h1] at h2
          simp at h2
      | hv c =>
        induction w using cusp_cases with
        | hp =>
          rw [monogonLabel_vertex_puncture, ← h1] at h2
          simp at h2
        | hv d =>
          rw [monogonLabel_vertex_vertex] at h2
          split_ifs at h2 with hcd
          rcases hab with rfl | rfl
          · rcases hcd with rfl | rfl
            · refine ⟨Multiplicative.ofAdd (c - a), ?_⟩
              rw [key, smul_vertex]
              congr 2
              simp
              ring
            · refine ⟨Multiplicative.ofAdd (d - a), ?_⟩
              rw [key, smul_vertex, Sym2.eq_swap]
              congr 2
              simp
              ring
          · rcases hcd with rfl | rfl
            · refine ⟨Multiplicative.ofAdd (c - b), ?_⟩
              rw [key, smul_vertex, Sym2.eq_swap]
              congr 2
              simp
              ring
            · refine ⟨Multiplicative.ofAdd (d - b), ?_⟩
              rw [key, smul_vertex]
              congr 2
              simp
              ring

/-- A pair of cusps crosses finitely many indexed pairs. -/
theorem monogonLabel_finite_crossing (x y : Cusp 1) :
    {p : Cusp 1 × Cusp 1 | (monogonLabel p.1 p.2).isSome ∧ sbtw x p.1 y ∧ sbtw y p.2 x}.Finite := by
  by_cases h : (monogonLabel x y).isSome
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro ⟨z, w⟩ ⟨h2, h3, h4⟩
    exact monogonLabel_not_crossing x y z w h h2 h3 h4
  · induction x using cusp_cases with
    | hp =>
      induction y using cusp_cases with
      | hp =>
        refine Set.Finite.subset Set.finite_empty ?_
        rintro ⟨z, w⟩ ⟨-, h3, -⟩
        exact sbtw_irrefl_left_right h3
      | hv b => exact absurd (by rw [monogonLabel_puncture_vertex]; rfl) h
    | hv a =>
      induction y using cusp_cases with
      | hp => exact absurd (by rw [monogonLabel_vertex_puncture]; rfl) h
      | hv b =>
        have hS : ({z : Cusp 1 | z = puncture 1 ∨
            ∃ n ∈ Finset.Icc (min a b - 1) (max a b + 1), z = vertex 1 n}).Finite := by
          refine Set.Finite.subset ((Set.finite_singleton (puncture 1)).union
            ((Finset.Icc (min a b - 1) (max a b + 1)).finite_toSet.image (vertex 1))) ?_
          rintro z (rfl | ⟨n, hn, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr ⟨n, hn, rfl⟩
        refine Set.Finite.subset (hS.prod hS) ?_
        rintro ⟨z, w⟩ ⟨h2, h3, h4⟩
        rw [sbtw_iff] at h3 h4
        simp only [Set.mem_prod, Set.mem_ofPred_eq, Finset.mem_Icc]
        induction z using cusp_cases <;> induction w using cusp_cases <;>
          simp only [monogonLabel_vertex_vertex, monogonLabel_vertex_puncture,
            monogonLabel_puncture_vertex, monogonLabel_puncture_puncture, vertex_lt_vertex,
            vertex_lt_puncture, not_puncture_lt, Option.isSome_some, Option.isSome_none,
            and_true, true_and, and_false, false_and, false_or, Bool.false_eq_true, true_or,
            (vertex_injective 1).eq_iff, vertex_ne_puncture, exists_eq_right'] at h2 h3 h4 ⊢ <;>
          (try split_ifs at h2) <;> (try simp at h2) <;> omega

/-- A pair of distinct cusps without index crosses an indexed pair. -/
theorem monogonLabel_maximal (x y : Cusp 1) (hxy : x ≠ y) (h : monogonLabel x y = none) :
    ∃ z w : Cusp 1, (monogonLabel z w).isSome ∧ sbtw x z y ∧ sbtw y w x := by
  induction x using cusp_cases with
  | hp =>
    induction y using cusp_cases with
    | hp => exact absurd rfl hxy
    | hv b => simp [monogonLabel_puncture_vertex] at h
  | hv a =>
    induction y using cusp_cases with
    | hp => simp [monogonLabel_vertex_puncture] at h
    | hv b =>
      rw [monogonLabel_vertex_vertex] at h
      split_ifs at h with hab
      have hne : a ≠ b := fun e => hxy (by rw [e])
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · refine ⟨vertex 1 (a + 1), puncture 1, rfl, ?_, ?_⟩
        · rw [sbtw_iff, vertex_lt_vertex, vertex_lt_vertex]
          exact Or.inl ⟨by omega, by omega⟩
        · rw [sbtw_iff, vertex_lt_vertex]
          exact Or.inr (Or.inr ⟨hlt, vertex_lt_puncture b⟩)
      · refine ⟨puncture 1, vertex 1 (b + 1), rfl, ?_, ?_⟩
        · rw [sbtw_iff, vertex_lt_vertex]
          exact Or.inr (Or.inr ⟨hlt, vertex_lt_puncture a⟩)
        · rw [sbtw_iff, vertex_lt_vertex, vertex_lt_vertex]
          exact Or.inl ⟨by omega, by omega⟩

/-- The ideal triangulation of the once-punctured monogon: the boundary circle has index `0`
and the arc from the marked point to the puncture has index `1`. Its one face is folded along
the arc. -/
noncomputable def monogon :
    ModelTriangulation (Multiplicative ℤ)
      (Cusp 1) (Fin 2) :=
  ofPairs monogonLabel monogonLabel_symm monogonLabel_smul monogonLabel_orbit
    (fun i => by
      revert i
      rw [Fin.forall_fin_two]
      exact ⟨⟨vertex 1 0, vertex 1 1, rfl⟩, ⟨vertex 1 0, puncture 1, rfl⟩⟩)
    (fun x => by
      induction x using cusp_cases with
      | hp => rfl
      | hv a =>
        rw [monogonLabel_vertex_vertex]
        exact if_neg (by omega))
    monogonLabel_not_crossing monogonLabel_finite_crossing monogonLabel_maximal
    ⟨vertex 1 0, vertex 1 1, vertex 1 2,
      fun h => by have := vertex_injective 1 h; omega,
      fun h => by have := vertex_injective 1 h; omega,
      fun h => by have := vertex_injective 1 h; omega⟩

/-- The indices of the pairs of cusps in the triangulation of the once-punctured monogon. -/
theorem monogon_label (x y : Cusp 1) : monogon.label s(x, y) = monogonLabel x y :=
  rfl

end PuncturedPolygon

end FareySet
