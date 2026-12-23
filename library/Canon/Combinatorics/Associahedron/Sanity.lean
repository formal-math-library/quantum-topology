import Canon.Combinatorics.Associahedron
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Associahedron.Sanity

open Associahedron

/-- Casting a two-entry vector of naturals into `ℝ` entrywise. -/
theorem cast_vec_two {v : Fin 2 → ℕ} {a b : ℕ} (h : v = ![a, b]) :
    (fun i => (v i : ℝ)) = ![(a : ℝ), (b : ℝ)] := by
  subst h
  funext i
  fin_cases i <;> simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- The diagonal `(0, 2)` of the square. -/
def sqd02 : Diagonal 3 := ⟨(0, 2), by decide⟩

/-- The diagonal `(1, 3)` of the square. -/
def sqd13 : Diagonal 3 := ⟨(1, 3), by decide⟩

/-- The diagonal `(0, 2)` of the pentagon. -/
def pd02 : Diagonal 4 := ⟨(0, 2), by decide⟩

/-- The diagonal `(0, 3)` of the pentagon. -/
def pd03 : Diagonal 4 := ⟨(0, 3), by decide⟩

/-- The diagonal `(2, 4)` of the pentagon. -/
def pd24 : Diagonal 4 := ⟨(2, 4), by decide⟩

/-- The triangulation of the square `0123` by the diagonal `(0, 2)`: the bracketing `(ab)c`. -/
def sq02 : Face 3 := ⟨{sqd02}, by decide⟩

/-- The triangulation of the square `0123` by the diagonal `(1, 3)`: the bracketing `a(bc)`. -/
def sq13 : Face 3 := ⟨{sqd13}, by decide⟩

/-- The left comb `((ab)c)d` of `K₄`: diagonals `(0, 2)`, `(0, 3)` of the pentagon. -/
def leftComb : Face 4 := ⟨{pd02, pd03}, by decide⟩

/-- The balanced bracketing `(ab)(cd)` of `K₄`: diagonals `(0, 2)`, `(2, 4)` of the pentagon. -/
def balanced : Face 4 := ⟨{pd02, pd24}, by decide⟩

/-- The pentagon has exactly 5 diagonals (the root side `(0, 4)` is not one of them). -/
theorem card_diagonal_four : Fintype.card (Diagonal 4) = 5 := by decide

/-- In the square the two diagonals cross; in the pentagon `(0, 2)` and `(0, 3)`, which
share the endpoint `0`, do not. -/
theorem crosses_test :
    sqd02.Crosses sqd13 ∧ ¬pd02.Crosses pd03 := by decide

/-- In the left comb `(0, 3)` and the root side `(0, 4)` are sides of cells, `(1, 3)` is
not. -/
theorem isSide_leftComb :
    leftComb.IsSide 0 3 ∧ leftComb.IsSide 0 4 ∧ ¬leftComb.IsSide 1 3 := by decide

/-- Test (`K₄` a pentagon): 11 non-empty faces, counting the polytope itself. -/
theorem card_face_four : Fintype.card (Face 4) = 11 := by decide +kernel

/-- Test (`K₄` a pentagon): exactly 5 vertices (minimal faces). -/
theorem card_vertex_four : (Finset.univ.filter (IsMin : Face 4 → Prop)).card = 5 := by
  decide +kernel

/-- Loday's coordinates of `((ab)c)d` are `(1, 2, 3)` and of `(ab)(cd)` are `(1, 4, 1)`. -/
theorem lodayVertex_four :
    lodayVertex leftComb = ![1, 2, 3] ∧ lodayVertex balanced = ![1, 4, 1] := by decide +kernel

/-- Characterisation (Loday): every vertex of `K₄` lies on the hyperplane `∑ xᵢ = 4 · 3 / 2`. -/
theorem sum_lodayVertex_four :
    ∀ F : Face 4, IsMin F → ∑ i, lodayVertex F i = 6 := by decide +kernel

/-- Test (`K₂` a point): one face, and the polytope is the single point `(1)` of `ℝ¹`. -/
theorem polytope_two : Fintype.card (Face 2) = 1 ∧ polytope 2 = {fun _ => 1} := by
  have hall : ∀ F : Face 2, IsMin F ∧ lodayVertex F = fun _ => 1 := by decide +kernel
  refine ⟨by decide +kernel, ?_⟩
  have hS : {x | ∃ F : Face 2, IsMin F ∧ x = fun i => (lodayVertex F i : ℝ)} =
      ({fun _ => 1} : Set (Fin (2 - 1) → ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨F, -, rfl⟩
      funext i
      simp only [(hall F).2, Nat.cast_one]
    · rintro rfl
      refine ⟨⟨∅, by decide⟩, (hall _).1, ?_⟩
      funext i
      simp only [(hall _).2, Nat.cast_one]
  rw [polytope, hS, convexHull_singleton]

/-- Test (`K₃` an interval): three faces, and the polytope is the segment from `(1, 2)` to
`(2, 1)` in `ℝ²`. -/
theorem polytope_three :
    Fintype.card (Face 3) = 3 ∧ polytope 3 = segment ℝ (![1, 2] : Fin 2 → ℝ) ![2, 1] := by
  have hv : ∀ F : Face 3, IsMin F ↔ F = sq02 ∨ F = sq13 := by decide +kernel
  have h02 : lodayVertex sq02 = ![1, 2] := by decide +kernel
  have h13 : lodayVertex sq13 = ![2, 1] := by decide +kernel
  have p02 : (fun i => (lodayVertex sq02 i : ℝ)) = ![1, 2] := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using cast_vec_two (v := lodayVertex sq02) h02
  have p13 : (fun i => (lodayVertex sq13 i : ℝ)) = ![2, 1] := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using cast_vec_two (v := lodayVertex sq13) h13
  refine ⟨by decide +kernel, ?_⟩
  have hS : {x | ∃ F : Face 3, IsMin F ∧ x = fun i => (lodayVertex F i : ℝ)} =
      ({![1, 2], ![2, 1]} : Set (Fin 2 → ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨F, hF, rfl⟩
      rcases (hv F).1 hF with rfl | rfl
      · exact Or.inl p02
      · exact Or.inr p13
    · rintro (rfl | rfl)
      · exact ⟨sq02, (hv _).2 (Or.inl rfl), p02.symm⟩
      · exact ⟨sq13, (hv _).2 (Or.inr rfl), p13.symm⟩
  rw [polytope, hS, convexHull_pair]

/-- Degenerate: for `n = 0` and `n = 1` the polygon has no diagonals, there
is exactly one face, and the polytope is the whole of `ℝ⁰`, a point. -/
theorem polytope_zero_one :
    Fintype.card (Face 0) = 1 ∧ Fintype.card (Face 1) = 1 ∧
      polytope 0 = Set.univ ∧ polytope 1 = Set.univ := by
  obtain ⟨F₀, hF₀⟩ : ∃ F : Face 0, IsMin F := by decide
  obtain ⟨F₁, hF₁⟩ : ∃ F : Face 1, IsMin F := by decide
  refine ⟨by decide, by decide, Set.eq_univ_of_forall fun x => ?_,
    Set.eq_univ_of_forall fun x => ?_⟩
  · rw [show x = fun i => (lodayVertex F₀ i : ℝ) from funext fun i => Fin.elim0 i]
    exact subset_convexHull ℝ _ ⟨F₀, hF₀, rfl⟩
  · rw [show x = fun i => (lodayVertex F₁ i : ℝ) from funext fun i => Fin.elim0 i]
    exact subset_convexHull ℝ _ ⟨F₁, hF₁, rfl⟩

end Associahedron.Sanity

namespace CombinatoricsAssociahedronFallback

open Associahedron

/-- Test (guard `1 ≤ 4` holds): Loday's point of the left comb `((ab)c)d` is `(1, 2, 3)`, not
the fallback `0`. -/
theorem lodayVertex_ne_fallback : lodayVertex Sanity.leftComb ≠ fun _ => 0 := by
  intro h
  have h0 := congrFun h 0
  rw [Sanity.lodayVertex_four.1] at h0
  exact absurd h0 (by decide)

/-- Test (guard `1 ≤ 2` holds): `K₂` is the single point `(1)` of `ℝ¹`, not the fallback
`Set.univ`; the origin is missing. -/
theorem polytope_ne_fallback : polytope 2 ≠ Set.univ := by
  intro h
  have h0 : (fun _ => (0 : ℝ)) ∈ polytope 2 := h ▸ Set.mem_univ _
  rw [Sanity.polytope_two.2, Set.mem_singleton_iff] at h0
  exact zero_ne_one (congrFun h0 0)

end CombinatoricsAssociahedronFallback

namespace Associahedron.Sanity

/-- The `(m + 3)`-gon (Fock–Goncharov's trees with `m + 3` ends) has `m (m + 3) / 2`
diagonals; counted by the larger endpoint `j`, which bounds `j − 1` diagonals, one fewer at
`j = m + 2` for the root side `(0, m + 2)`.
Catalogue: qt-con-stasheff-associahedron-polytope. -/
theorem card_diagonal (m : ℕ) : 2 * Fintype.card (Diagonal (m + 2)) = m * (m + 3) := by
  have hsum : ∀ N : ℕ, 2 * ∑ j ∈ Finset.range (N + 2), (j - 1) = (N + 1) * N := by
    intro N
    induction N with
    | zero => decide
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, show N + 2 - 1 = N + 1 by omega]
      ring
  have hin : ∀ j ∈ Finset.range (m + 2),
      (∑ i ∈ Finset.range (m + 3),
        if i + 2 ≤ j ∧ ¬(i = 0 ∧ j = m + 2) then 1 else 0) = j - 1 := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.sum_boole, Nat.cast_id]
    rw [show (Finset.range (m + 3)).filter (fun i => i + 2 ≤ j ∧ ¬(i = 0 ∧ j = m + 2)) =
        Finset.range (j - 1) by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega]
    exact Finset.card_range _
  have hlast : (∑ i ∈ Finset.range (m + 3),
      if i + 2 ≤ m + 2 ∧ ¬(i = 0 ∧ m + 2 = m + 2) then 1 else 0) = m := by
    rw [Finset.sum_boole, Nat.cast_id]
    rw [show (Finset.range (m + 3)).filter
        (fun i => i + 2 ≤ m + 2 ∧ ¬(i = 0 ∧ m + 2 = m + 2)) = Finset.Ico 1 (m + 1) by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, and_true]
      omega]
    simp
  rw [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type_right]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin (m + 2 + 1),
    if (i : ℕ) + 2 ≤ j ∧ ¬((i : ℕ) = 0 ∧ j = m + 2) then 1 else 0) (m + 2 + 1)]
  rw [Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun i =>
    if i + 2 ≤ j ∧ ¬(i = 0 ∧ j = m + 2) then 1 else 0) (m + 2 + 1)]
  rw [Finset.sum_range_succ, Finset.sum_congr rfl hin, hlast]
  rw [mul_add, hsum m]
  ring

/-- The square (Fock–Goncharov's `K₁`, trees with 4 ends) has exactly 2 diagonals.
Catalogue: qt-con-stasheff-associahedron-polytope. -/
theorem card_diagonal_three : Fintype.card (Diagonal 3) = 2 := by decide

/-- `K₄` is a pentagon (Fock–Goncharov index it differently): the extreme points of
`polytope 4` are exactly Loday's five points `(1, 2, 3)`, `(2, 1, 3)`, `(3, 1, 2)`, `(3, 2, 1)`
and `(1, 4, 1)`; none of the generators lies inside the hull. Each is cut off from the other four
by a linear form taking there a strict maximum.
Catalogue: qt-con-stasheff-associahedron-polytope. -/
theorem polytope_four :
    (polytope 4).extremePoints ℝ =
      {![1, 2, 3], ![2, 1, 3], ![3, 1, 2], ![3, 2, 1], (![1, 4, 1] : Fin 3 → ℝ)} := by
  have cast3 : ∀ {v : Fin 3 → ℕ} {a b c : ℕ}, v = ![a, b, c] →
      (fun i => (v i : ℝ)) = ![(a : ℝ), (b : ℝ), (c : ℝ)] := by
    intro v a b c h
    subst h
    funext i
    fin_cases i <;> simp
  have key : ∀ {s : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} (f : (Fin 3 → ℝ) →ₗ[ℝ] ℝ), x ∈ s →
      (∀ y ∈ s, y ≠ x → f y < f x) → x ∈ (convexHull ℝ s).extremePoints ℝ := by
    intro s x f hx hf
    have hT : Convex ℝ {y | f y < f x ∨ y = x} := by
      intro a ha b hb p q hp hq hpq
      by_cases hq0 : q = 0
      · subst hq0
        rw [add_zero] at hpq
        subst hpq
        simpa only [one_smul, zero_smul, add_zero] using ha
      by_cases hp0 : p = 0
      · subst hp0
        rw [zero_add] at hpq
        subst hpq
        simpa only [one_smul, zero_smul, zero_add] using hb
      have hp' : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
      have hq' : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
      have hsum : p * f x + q * f x = f x := by rw [← add_mul, hpq, one_mul]
      have hfb : f b ≤ f x := by
        rcases hb with h | h
        · exact h.le
        · rw [h]
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul]
      rcases ha with ha | rfl
      · left
        have h1 := mul_lt_mul_of_pos_left ha hp'
        have h2 := mul_le_mul_of_nonneg_left hfb hq
        exact (add_lt_add_of_lt_of_le h1 h2).trans_eq hsum
      · rcases hb with hb | rfl
        · left
          have h2 := mul_lt_mul_of_pos_left hb hq'
          exact (add_lt_add_of_le_of_lt le_rfl h2).trans_eq hsum
        · right
          rw [← add_smul, hpq, one_smul]
    have hsub : convexHull ℝ s ⊆ {y | f y < f x ∨ y = x} := by
      refine convexHull_min (fun y hy => ?_) hT
      by_cases hyx : y = x
      · exact Or.inr hyx
      · exact Or.inl (hf y hy hyx)
    rw [mem_extremePoints_iff_forall_segment]
    refine ⟨subset_convexHull ℝ s hx, fun x₁ h₁ x₂ h₂ hseg => ?_⟩
    by_contra! hne
    have k₁ : f x₁ < f x := (hsub h₁).resolve_right hne.1
    have k₂ : f x₂ < f x := (hsub h₂).resolve_right hne.2
    have k := (convex_halfSpace_lt f.isLinear (f x)).segment_subset k₁ k₂ hseg
    exact lt_irrefl (f x) k
  have hv : ∀ F : Face 4, IsMin F → lodayVertex F = ![1, 2, 3] ∨ lodayVertex F = ![2, 1, 3] ∨
      lodayVertex F = ![3, 1, 2] ∨ lodayVertex F = ![3, 2, 1] ∨ lodayVertex F = ![1, 4, 1] := by
    decide +kernel
  have e1 : ∃ F : Face 4, IsMin F ∧ lodayVertex F = ![1, 2, 3] := by decide +kernel
  have e2 : ∃ F : Face 4, IsMin F ∧ lodayVertex F = ![2, 1, 3] := by decide +kernel
  have e3 : ∃ F : Face 4, IsMin F ∧ lodayVertex F = ![3, 1, 2] := by decide +kernel
  have e4 : ∃ F : Face 4, IsMin F ∧ lodayVertex F = ![3, 2, 1] := by decide +kernel
  have e5 : ∃ F : Face 4, IsMin F ∧ lodayVertex F = ![1, 4, 1] := by decide +kernel
  have hS : {x | ∃ F : Face 4, IsMin F ∧ x = fun i => (lodayVertex F i : ℝ)} =
      ({![1, 2, 3], ![2, 1, 3], ![3, 1, 2], ![3, 2, 1], ![1, 4, 1]} : Set (Fin 3 → ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨F, hF, rfl⟩
      rcases hv F hF with h | h | h | h | h <;>
        simp only [cast3 h, Nat.cast_one, Nat.cast_ofNat, true_or, or_true]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · obtain ⟨F, hF, h⟩ := e1
        exact ⟨F, hF, by simpa only [Nat.cast_one, Nat.cast_ofNat] using (cast3 h).symm⟩
      · obtain ⟨F, hF, h⟩ := e2
        exact ⟨F, hF, by simpa only [Nat.cast_one, Nat.cast_ofNat] using (cast3 h).symm⟩
      · obtain ⟨F, hF, h⟩ := e3
        exact ⟨F, hF, by simpa only [Nat.cast_one, Nat.cast_ofNat] using (cast3 h).symm⟩
      · obtain ⟨F, hF, h⟩ := e4
        exact ⟨F, hF, by simpa only [Nat.cast_one, Nat.cast_ofNat] using (cast3 h).symm⟩
      · obtain ⟨F, hF, h⟩ := e5
        exact ⟨F, hF, by simpa only [Nat.cast_one, Nat.cast_ofNat] using (cast3 h).symm⟩
  rw [polytope, hS]
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · refine key
      (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (2 : Fin 3) -
        LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0 : Fin 3)) (by simp) ?_
    intro y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    all_goals norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · refine key
      (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (2 : Fin 3) -
        LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (1 : Fin 3)) (by simp) ?_
    intro y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · exact absurd rfl hne
    all_goals norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · refine key
      (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0 : Fin 3) -
        LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (1 : Fin 3)) (by simp) ?_
    intro y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · exact absurd rfl hne
    all_goals norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
  · refine key
      (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0 : Fin 3) -
        LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (2 : Fin 3)) (by simp) ?_
    intro y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
    · exact absurd rfl hne
    · norm_num [LinearMap.sub_apply, LinearMap.proj_apply, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
  · refine key
      (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (1 : Fin 3)) (by simp) ?_
    intro y hy hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl
    · norm_num [LinearMap.proj_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · norm_num [LinearMap.proj_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · norm_num [LinearMap.proj_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · norm_num [LinearMap.proj_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact absurd rfl hne

end Associahedron.Sanity

namespace Associahedron.Sanity

/-- The corolla (no diagonals) is the greatest face: it labels all of `K_n`, and every face lies in
it. -/
theorem le_corolla (n : ℕ) (F : Face n) :
    F ≤ (⟨∅, fun _ h => absurd h (Finset.notMem_empty _)⟩ : Face n) :=
  Finset.empty_subset _

/-- The faces of the pentagon `K₄` by the number of diagonals, that is, of internal edges of the
tree: a tree with `k` internal vertices has `k − 1` of them and labels a face of dimension
`4 − 1 − k`. There are `1` pentagon, `5` edges and `5` vertices. -/
theorem card_face_four_by_diagonals :
    (Finset.univ.filter fun F : Face 4 => F.diagonals.card = 0).card = 1 ∧
    (Finset.univ.filter fun F : Face 4 => F.diagonals.card = 1).card = 5 ∧
    (Finset.univ.filter fun F : Face 4 => F.diagonals.card = 2).card = 5 := by decide +kernel

/-- The three-dimensional associahedron `K₅` has `45` faces: the polytope itself, `9` faces of
dimension two, `21` edges and `14` vertices (so `14 − 21 + 9 − 1 = 1`, as for a closed ball). -/
theorem card_face_five_by_diagonals :
    Fintype.card (Face 5) = 45 ∧
    (Finset.univ.filter fun F : Face 5 => F.diagonals.card = 0).card = 1 ∧
    (Finset.univ.filter fun F : Face 5 => F.diagonals.card = 1).card = 9 ∧
    (Finset.univ.filter fun F : Face 5 => F.diagonals.card = 2).card = 21 ∧
    (Finset.univ.filter fun F : Face 5 => F.diagonals.card = 3).card = 14 := by decide +kernel

/-- The vertices of `K₅` are the triangulations of the hexagon, that is, the binary trees with
five leaves (the complete bracketings of a word of five letters): the faces with `3` diagonals. -/
theorem isMin_iff_card_diagonals_five :
    ∀ F : Face 5, IsMin F ↔ F.diagonals.card = 3 := by decide +kernel

end Associahedron.Sanity
