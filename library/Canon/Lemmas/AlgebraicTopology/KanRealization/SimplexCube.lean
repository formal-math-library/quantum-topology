/-
Parametrisations of the topological simplex by the cube.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# The topological simplex as a quotient of the cube

* `SimplexCube.coneFirst`, `SimplexCube.coneLast`: the simplex as a quotient of its product with
  the interval, the new vertex coming first or last.
* `SimplexCube.cubeSimplex`: the simplex as a quotient of the cube by iterated cones; the interior
  of the cube maps injectively to the interior of the simplex and the boundary onto the boundary.
* `SimplexCube.prismSimplex`: the join of a cube with a triangle, whose edges are `cubeSimplex` on
  the last three faces.
-/

noncomputable section

open scoped unitInterval Topology

namespace SimplexCube

variable {n : ℕ}

/-- The cone on a simplex, the apex being the first vertex. -/
def coneFirst : C(I × stdSimplex ℝ (Fin n), stdSimplex ℝ (Fin (n + 1))) where
  toFun p := ⟨Fin.cons (1 - (p.1 : ℝ)) fun j => (p.1 : ℝ) * p.2 j,
    fun i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using p.1.2.2
      · simpa using mul_nonneg p.1.2.1 (stdSimplex.zero_le p.2 j),
    by
      rw [Fin.sum_univ_succ]
      simp [← Finset.mul_sum]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      fun_prop
    · simp only [Fin.cons_succ]
      exact (continuous_subtype_val.comp continuous_fst).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

@[simp]
theorem coneFirst_zero (p : I × stdSimplex ℝ (Fin n)) : coneFirst p 0 = 1 - (p.1 : ℝ) :=
  rfl

@[simp]
theorem coneFirst_succ (p : I × stdSimplex ℝ (Fin n)) (j : Fin n) :
    coneFirst p j.succ = (p.1 : ℝ) * p.2 j :=
  rfl

/-- The cone on a simplex, the apex being the last vertex. -/
def coneLast : C(I × stdSimplex ℝ (Fin n), stdSimplex ℝ (Fin (n + 1))) where
  toFun p := ⟨Fin.snoc (fun j => (1 - (p.1 : ℝ)) * p.2 j) (p.1 : ℝ),
    fun i => by
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using p.1.2.1
      · simpa using mul_nonneg (sub_nonneg.2 p.1.2.2) (stdSimplex.zero_le p.2 j),
    by
      rw [Fin.sum_univ_castSucc]
      simp [← Finset.mul_sum]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      fun_prop
    · simp only [Fin.snoc_castSucc]
      exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))

@[simp]
theorem coneLast_last (p : I × stdSimplex ℝ (Fin n)) :
    coneLast p (Fin.last n) = (p.1 : ℝ) := by
  change Fin.snoc (α := fun _ => ℝ) (fun j => (1 - (p.1 : ℝ)) * p.2 j) (p.1 : ℝ) (Fin.last n) = _
  rw [Fin.snoc_last]

@[simp]
theorem coneLast_castSucc (p : I × stdSimplex ℝ (Fin n)) (j : Fin n) :
    coneLast p j.castSucc = (1 - (p.1 : ℝ)) * p.2 j := by
  change Fin.snoc (α := fun _ => ℝ) (fun j => (1 - (p.1 : ℝ)) * p.2 j) (p.1 : ℝ) j.castSucc = _
  rw [Fin.snoc_castSucc]

theorem coneLast_surjective :
    Function.Surjective (coneLast : I × stdSimplex ℝ (Fin (n + 1)) → _) := by
  intro x
  have hle := stdSimplex.le_one x (Fin.last (n + 1))
  have hnn := stdSimplex.zero_le x (Fin.last (n + 1))
  have hsum := stdSimplex.sum_eq_one x
  rw [Fin.sum_univ_castSucc] at hsum
  by_cases h : x (Fin.last (n + 1)) = 1
  · refine ⟨(1, stdSimplex.vertex 0), stdSimplex.ext (funext fun i => ?_)⟩
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [h]
    · have h0 : ∑ j : Fin (n + 1), x j.castSucc = 0 := by linarith
      rw [coneLast_castSucc,
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => stdSimplex.zero_le x _).1 h0 j (by simp)]
      simp
  · have hpos : (0 : ℝ) < 1 - x (Fin.last (n + 1)) := by
      rcases lt_or_eq_of_le hle with h' | h'
      · linarith
      · exact absurd h' h
    refine ⟨(⟨x (Fin.last (n + 1)), hnn, hle⟩,
      ⟨fun j => x j.castSucc / (1 - x (Fin.last (n + 1))),
        fun j => div_nonneg (stdSimplex.zero_le x _) hpos.le, ?_⟩),
      stdSimplex.ext (funext fun i => ?_)⟩
    · rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
      linarith
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · rw [coneLast_castSucc]
        exact mul_div_cancel₀ _ hpos.ne'

/-- The coordinate of a missed vertex vanishes. -/
theorem map_succAbove_self (p : Fin (n + 1)) (x : stdSimplex ℝ (Fin n)) :
    stdSimplex.map p.succAbove x p = 0 := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [Finset.mem_filter] at hj
  exact absurd hj.2 (Fin.succAbove_ne p j)

/-- The other coordinates are kept. -/
theorem map_succAbove_succAbove (p : Fin (n + 1)) (x : stdSimplex ℝ (Fin n)) (j : Fin n) :
    stdSimplex.map p.succAbove x (p.succAbove j) = x j := by
  rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single j]
  · intro i hi hij
    rw [Finset.mem_filter] at hi
    exact absurd (Fin.succAbove_right_injective hi.2) hij
  · simp

/-- A point whose coordinate at `p` vanishes lies on the face missing `p`. -/
theorem exists_map_succAbove_eq (p : Fin (n + 1)) (y : stdSimplex ℝ (Fin (n + 1)))
    (h : y p = 0) : ∃ x, stdSimplex.map p.succAbove x = y := by
  have hsum := stdSimplex.sum_eq_one y
  rw [Fin.sum_univ_succAbove _ p, h, zero_add] at hsum
  refine ⟨⟨fun j => y (p.succAbove j), fun j => stdSimplex.zero_le y _, hsum⟩,
    stdSimplex.ext (funext fun i => ?_)⟩
  refine Fin.succAboveCases p ?_ (fun j => ?_) i
  · rw [map_succAbove_self, h]
  · exact map_succAbove_succAbove p _ j

/-- The cone commutes with the inclusion of a face. -/
theorem coneFirst_map_succAbove (a : I) (p : Fin (n + 1)) (x : stdSimplex ℝ (Fin n)) :
    coneFirst (a, stdSimplex.map p.succAbove x) =
      stdSimplex.map p.succ.succAbove (coneFirst (a, x)) := by
  refine stdSimplex.ext (funext fun i => ?_)
  refine Fin.succAboveCases p.succ ?_ (fun j => ?_) i
  · rw [map_succAbove_self, coneFirst_succ, map_succAbove_self, mul_zero]
  · rw [map_succAbove_succAbove]
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.succ_succAbove_zero]
      rfl
    · rw [Fin.succ_succAbove_succ, coneFirst_succ, coneFirst_succ, map_succAbove_succAbove]

/-- The simplex as a quotient of the cube by iterated cones. -/
def cubeSimplex : ∀ n : ℕ, C((I^(Fin n)), stdSimplex ℝ (Fin (n + 1)))
  | 0 => ContinuousMap.const _ (stdSimplex.vertex 0)
  | n + 1 => coneFirst.comp
      ⟨fun c => (c 0, cubeSimplex n (Fin.tail c)), (continuous_apply 0).prodMk
        ((cubeSimplex n).continuous.comp (continuous_pi fun j => continuous_apply j.succ))⟩

theorem cubeSimplex_succ (c : I^(Fin (n + 1))) :
    cubeSimplex (n + 1) c = coneFirst (c 0, cubeSimplex n (Fin.tail c)) :=
  rfl

/-- The boundary of the cube goes to the boundary of the simplex. -/
theorem exists_cubeSimplex_eq_zero :
    ∀ {n : ℕ} {c : I^(Fin n)}, c ∈ Cube.boundary (Fin n) → ∃ i, cubeSimplex n c i = 0
  | 0, _, ⟨i, _⟩ => i.elim0
  | n + 1, c, ⟨i, hi⟩ => by
    rw [cubeSimplex_succ]
    by_cases h0 : c 0 = 0
    · refine ⟨Fin.succ 0, ?_⟩
      rw [coneFirst_succ, h0]
      simp
    by_cases h1 : c 0 = 1
    · exact ⟨0, by simp [h1]⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ := by
      refine Fin.cases (fun h => ?_) (fun j _ => ⟨j, rfl⟩) i hi
      exact absurd h (by simp [h0, h1])
    obtain ⟨l, hl⟩ := exists_cubeSimplex_eq_zero (c := Fin.tail c) ⟨j, hi⟩
    exact ⟨l.succ, by simp [hl]⟩

/-- The interior of the cube goes to the interior of the simplex. -/
theorem cubeSimplex_pos : ∀ {n : ℕ} {c : I^(Fin n)}, c ∉ Cube.boundary (Fin n) →
    ∀ i, 0 < cubeSimplex n c i
  | 0, c, _, i => by
    rw [(stdSimplex.eq_one_of_unique (X := Fin 1) (cubeSimplex 0 c) i :)]
    exact one_pos
  | n + 1, c, hc, i => by
    have h0 : c 0 ≠ 0 := fun h => hc ⟨0, .inl h⟩
    have h1 : c 0 ≠ 1 := fun h => hc ⟨0, .inr h⟩
    have ht : Fin.tail c ∉ Cube.boundary (Fin n) := fun ⟨j, hj⟩ => hc ⟨j.succ, hj⟩
    rw [cubeSimplex_succ]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [coneFirst_zero, sub_pos]
      exact lt_of_le_of_ne (c 0).2.2 fun h => h1 (Subtype.ext h)
    · rw [coneFirst_succ]
      exact mul_pos (lt_of_le_of_ne (c 0).2.1 fun h => h0 (Subtype.ext h.symm))
        (cubeSimplex_pos ht j)

theorem mem_boundary_of_cubeSimplex_eq_zero {c : I^(Fin n)} {i : Fin (n + 1)}
    (h : cubeSimplex n c i = 0) : c ∈ Cube.boundary (Fin n) := by
  by_contra hc
  exact (cubeSimplex_pos hc i).ne' h

/-- Two points of the cube with the same image are equal or both on the boundary. -/
theorem eq_or_mem_boundary_of_cubeSimplex_eq : ∀ {n : ℕ} {c c' : I^(Fin n)},
    cubeSimplex n c = cubeSimplex n c' →
      c = c' ∨ c ∈ Cube.boundary (Fin n) ∧ c' ∈ Cube.boundary (Fin n)
  | 0, c, c', _ => .inl (Subsingleton.elim c c')
  | n + 1, c, c', h => by
    have h0 : (c 0 : ℝ) = c' 0 := by
      have := DFunLike.congr_fun h 0
      simp only [cubeSimplex_succ, coneFirst_zero] at this
      linarith
    by_cases hz : c 0 = 0
    · exact .inr ⟨⟨0, .inl hz⟩, ⟨0, .inl (Subtype.ext (h0.symm.trans (congrArg Subtype.val hz)))⟩⟩
    have ht : cubeSimplex n (Fin.tail c) = cubeSimplex n (Fin.tail c') := by
      refine stdSimplex.ext (funext fun j => ?_)
      have := DFunLike.congr_fun h j.succ
      simp only [cubeSimplex_succ, coneFirst_succ, ← h0] at this
      exact mul_left_cancel₀ (fun h' => hz (Subtype.ext h')) this
    rcases eq_or_mem_boundary_of_cubeSimplex_eq ht with ht' | ⟨⟨j, hj⟩, ⟨j', hj'⟩⟩
    · left
      rw [← Fin.cons_self_tail c, ← Fin.cons_self_tail c', ht', Subtype.ext h0]
    · exact .inr ⟨⟨j.succ, hj⟩, ⟨j'.succ, hj'⟩⟩

theorem cubeSimplex_surjective : ∀ n, Function.Surjective (cubeSimplex n)
  | 0, x => ⟨fun i => i.elim0, @Subsingleton.elim (stdSimplex ℝ (Fin 1)) _ _ x⟩
  | n + 1, x => by
    have hle := stdSimplex.le_one x 0
    have hnn := stdSimplex.zero_le x 0
    have hsum := stdSimplex.sum_eq_one x
    rw [Fin.sum_univ_succ] at hsum
    by_cases h : x 0 = 1
    · refine ⟨Fin.cons 0 fun _ => 0, stdSimplex.ext (funext fun i => ?_)⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [cubeSimplex_succ, h]
      · have h0 : ∑ j : Fin (n + 1), x j.succ = 0 := by linarith
        rw [(Finset.sum_eq_zero_iff_of_nonneg fun j _ => stdSimplex.zero_le x _).1 h0 j (by simp)]
        simp [cubeSimplex_succ]
    · have hpos : (0 : ℝ) < 1 - x 0 := sub_pos.2 (lt_of_le_of_ne hle h)
      obtain ⟨c, hc⟩ := cubeSimplex_surjective n ⟨fun j => x j.succ / (1 - x 0),
        fun j => div_nonneg (stdSimplex.zero_le x _) hpos.le, by
          rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
          linarith⟩
      refine ⟨Fin.cons ⟨1 - x 0, hpos.le, by linarith⟩ c,
        stdSimplex.ext (funext fun i => ?_)⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [cubeSimplex_succ]
      · rw [cubeSimplex_succ, coneFirst_succ, Fin.cons_zero, Fin.tail_cons, hc]
        exact mul_div_cancel₀ _ hpos.ne'

/-- The join of the cube with the triangle, as a simplex. -/
def prismSimplex : ∀ n : ℕ, C((I^(Fin n)) × stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin (n + 3)))
  | 0 => ContinuousMap.snd
  | n + 1 => coneFirst.comp
      ⟨fun p => (p.1 0, prismSimplex n (Fin.tail p.1, p.2)),
        ((continuous_apply 0).comp continuous_fst).prodMk ((prismSimplex n).continuous.comp
          ((continuous_pi fun j => (continuous_apply j.succ).comp continuous_fst).prodMk
            continuous_snd))⟩

theorem prismSimplex_succ (c : I^(Fin (n + 1))) (b : stdSimplex ℝ (Fin 3)) :
    prismSimplex (n + 1) (c, b) = coneFirst (c 0, prismSimplex n (Fin.tail c, b)) :=
  rfl

theorem natAdd_succ (k : Fin 3) : (Fin.natAdd (n + 1) k : Fin (n + 1 + 3)) = (Fin.natAdd n k).succ :=
  Fin.ext (by simp; omega)

/-- A vanishing coordinate on the triangle gives one on the join. -/
theorem prismSimplex_natAdd_eq_zero : ∀ {n : ℕ} (c : I^(Fin n)) {b : stdSimplex ℝ (Fin 3)}
    {k : Fin 3}, b k = 0 → prismSimplex n (c, b) (Fin.natAdd n k) = 0
  | 0, c, b, k, h => by
    rw [show (Fin.natAdd 0 k : Fin (0 + 3)) = k from Fin.ext (Nat.zero_add _)]
    exact h
  | n + 1, c, b, k, h => by
    rw [natAdd_succ, prismSimplex_succ, coneFirst_succ, prismSimplex_natAdd_eq_zero _ h, mul_zero]

/-- On the boundary of the cube an early coordinate or all three late coordinates vanish. -/
theorem prismSimplex_eq_zero_of_mem_boundary : ∀ {n : ℕ} {c : I^(Fin n)}
    (b : stdSimplex ℝ (Fin 3)), c ∈ Cube.boundary (Fin n) →
      (∃ i : Fin (n + 3), (i : ℕ) < n ∧ prismSimplex n (c, b) i = 0) ∨
        ∀ k : Fin 3, prismSimplex n (c, b) (Fin.natAdd n k) = 0
  | 0, _, _, ⟨i, _⟩ => i.elim0
  | n + 1, c, b, ⟨i, hi⟩ => by
    by_cases h0 : c 0 = 0
    · exact .inr fun k => by simp [natAdd_succ, prismSimplex_succ, h0]
    by_cases h1 : c 0 = 1
    · exact .inl ⟨0, by simp, by simp [prismSimplex_succ, h1]⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.succ := by
      refine Fin.cases (fun h => ?_) (fun j _ => ⟨j, rfl⟩) i hi
      exact absurd h (by simp [h0, h1])
    rcases prismSimplex_eq_zero_of_mem_boundary (c := Fin.tail c) b ⟨j, hi⟩ with
      ⟨l, hl, hl'⟩ | hall
    · exact .inl ⟨l.succ, by simpa using hl, by simp [prismSimplex_succ, hl']⟩
    · exact .inr fun k => by simp [natAdd_succ, prismSimplex_succ, hall k]

/-- On an edge of the triangle the join is the parametrisation of the face by the cube. -/
theorem prismSimplex_map_succAbove : ∀ {n : ℕ} (c : I^(Fin n)) (k : Fin 3) (t : I),
    prismSimplex n (c, stdSimplex.map k.succAbove (cubeSimplex 1 fun _ => t)) =
      stdSimplex.map (Fin.natAdd n k).succAbove (cubeSimplex (n + 1) (Fin.snoc c t))
  | 0, c, k, t => by
    rw [show (Fin.natAdd 0 k : Fin (0 + 3)) = k from Fin.ext (Nat.zero_add _),
      show Fin.snoc (α := fun _ => I) c t = fun _ => t from
        funext fun i : Fin 1 => by rw [Subsingleton.elim i (Fin.last 0), Fin.snoc_last]]
    rfl
  | n + 1, c, k, t => by
    rw [natAdd_succ, prismSimplex_succ, prismSimplex_map_succAbove (Fin.tail c) k t,
      coneFirst_map_succAbove, cubeSimplex_succ (n := n + 1),
      show Fin.snoc (α := fun _ => I) c t 0 = c 0 from
        Fin.snoc_castSucc (α := fun _ => I) t c 0]
    congr 4
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.tail]
    · simp only [Fin.tail, Fin.snoc_castSucc]
      rw [Fin.succ_castSucc, Fin.snoc_castSucc]

end SimplexCube
