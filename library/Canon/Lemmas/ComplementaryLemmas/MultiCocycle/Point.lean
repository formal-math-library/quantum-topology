import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Basic
import Canon.Lemmas.ComplementaryLemmas.LinearSphere.Cube
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.LastVertex
import Canon.Lemmas.ComplementaryLemmas.MultiCocycle.Steps

/-!
# The linear combination of points of a sphere given by a cocycle

A point of a simplex cuts the unit interval into the weights of the vertices. So an `n`-fold cocycle
on the vertices gives a linear combination of points of the cube, and hence of the `n`-sphere: the
coefficient at a point is the value of the cocycle at the jumps of the vertices at its coordinates.

## Main definitions and results

* `ComplementaryLemmas.MultiCocycle.point`: the linear combination, with `coeff_point`.
* `ComplementaryLemmas.MultiCocycle.point_map`: it is natural in the simplex.
* `ComplementaryLemmas.MultiCocycle.point_injective`: at an interior point it determines the cocycle.
-/

open Function
open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.MultiCocycle

variable {A : Type} [AddCommGroup A] {n m k : ℕ}

/-- The sum of the weights of a point from a vertex on, as a point of the interval. -/
def weightPlace (t : stdSimplex ℝ (Fin (k + 1))) (j : Fin (k + 1)) : I :=
  ⟨upperWeight t j, upperWeight_nonneg t j,
    (upperWeight_antitone t (Fin.zero_le j)).trans_eq (upperWeight_zero t)⟩

/-- The linear combination of points of the sphere given by a cocycle on the vertices of a simplex
and a point of the simplex. -/
def point (c : MultiCocycle A (Fin (k + 1)) n) (t : stdSimplex ℝ (Fin (k + 1))) :
    LinearSphere A n :=
  LinearSphere.combination (fun τ : Fin n → Fin k => c.1 fun i => ((τ i).castSucc, (τ i).succ))
    fun τ => cubeCollapse fun i => weightPlace t (τ i).succ

theorem continuous_point (c : MultiCocycle A (Fin (k + 1)) n) : Continuous (point c) :=
  (LinearSphere.continuous_combination _).comp (continuous_pi fun _ =>
    continuous_cubeCollapse.comp (continuous_pi fun _ => (continuous_upperWeight _).subtype_mk _))

/-- The vertices before and after the place of a number. -/
def jump (t : stdSimplex ℝ (Fin (k + 1))) (a : ℝ) : Fin (k + 1) × Fin (k + 1) :=
  (lastVertex (Set.Ioi (place a : ℝ)) t, lastVertex (Set.Ici (place a : ℝ)) t)

/-- A monotone map of vertices preserves the jumps. -/
theorem jump_map {θ : Fin (m + 1) → Fin (k + 1)} (hθ : Monotone θ)
    (s : stdSimplex ℝ (Fin (m + 1))) (a : ℝ) :
    jump (stdSimplex.map θ s) a = Prod.map θ θ (jump s a) :=
  Prod.ext (lastVertex_map (isUpperSet_Ioi _) (place_lt_one a) (place_pos a).not_gt hθ s)
    (lastVertex_map (isUpperSet_Ici _) (place_lt_one a).le (place_pos a).not_ge hθ s)

theorem le_jump_fst_iff (t : stdSimplex ℝ (Fin (k + 1))) (a : ℝ) (j : Fin (k + 1)) :
    j ≤ (jump t a).1 ↔ place a < upperWeight t j :=
  le_lastVertex_iff (isUpperSet_Ioi _) (place_lt_one a) t j

theorem le_jump_snd_iff (t : stdSimplex ℝ (Fin (k + 1))) (a : ℝ) (j : Fin (k + 1)) :
    j ≤ (jump t a).2 ↔ place a ≤ upperWeight t j :=
  le_lastVertex_iff (isUpperSet_Ici _) (place_lt_one a).le t j

/-- The coefficient of the linear combination at a point is the value of the cocycle at the jumps at
its coordinates. -/
theorem coeff_point (c : MultiCocycle A (Fin (k + 1)) n) (t : stdSimplex ℝ (Fin (k + 1)))
    (x : Fin n → ℝ) : (point c t).coeff x = c.1 fun i => jump t (x i) := by
  classical
  rw [eq_sum_steps c fun i => (le_jump_snd_iff t _ _).2 ((le_jump_fst_iff t _ _).1 le_rfl).le]
  refine (LinearSphere.coeff_combination _ _ x).trans (Finset.sum_congr rfl fun τ _ => ?_)
  refine if_congr ?_ rfl rfl
  rw [cubeCollapse_eq_coe_iff]
  refine forall_congr' fun i => ?_
  rw [le_jump_snd_iff, Fin.le_castSucc_iff, ← not_le, le_jump_fst_iff, not_lt]
  exact Subtype.ext_iff.trans le_antisymm_iff

/-- The linear combination is natural in the simplex. -/
theorem point_map (c : MultiCocycle A (Fin (k + 1)) n) {θ : Fin (m + 1) → Fin (k + 1)}
    (hθ : Monotone θ) (s : stdSimplex ℝ (Fin (m + 1))) :
    point (pull θ c) s = point c (stdSimplex.map θ s) := by
  ext x
  rw [coeff_point, coeff_point]
  exact congrArg c.1 (funext fun i => (jump_map hθ s (x i)).symm)

/-- At an interior point the linear combination determines the cocycle. -/
theorem point_injective {t : stdSimplex ℝ (Fin (k + 1))} (ht : ∀ j, 0 < t j) :
    Injective fun c : MultiCocycle A (Fin (k + 1)) n => point c t := by
  have hw : StrictAnti (upperWeight t) := fun i j hij =>
    Finset.sum_lt_sum_of_subset (i := i)
      (Finset.monotone_filter_right _ fun _ _ => hij.le.trans) (by simp) (by simpa using hij) (ht i)
      fun i _ _ => (ht i).le
  have hpos (j) : 0 < upperWeight t j := Finset.sum_pos (fun i _ => ht i) ⟨j, by simp⟩
  refine fun c d h => ext_steps fun τ => ?_
  have hx (i) : ∃ a, place a = weightPlace t (τ i).succ := exists_place_eq
    (fun e => (hpos _).ne' (congrArg Subtype.val e))
    fun e => ((hw (Fin.succ_pos _)).trans_eq (upperWeight_zero t)).ne (congrArg Subtype.val e)
  choose x hx using hx
  have hj (i) : jump t (x i) = ((τ i).castSucc, (τ i).succ) := by
    have e : (place (x i) : ℝ) = upperWeight t (τ i).succ := congrArg Subtype.val (hx i)
    refine Prod.ext (eq_of_forall_le_iff fun j => ?_) (eq_of_forall_le_iff fun j => ?_)
    · rw [le_jump_fst_iff, e, hw.lt_iff_gt, Fin.le_castSucc_iff]
    · rw [le_jump_snd_iff, e, hw.le_iff_ge]
  have h' := congrArg (LinearSphere.coeff · x) h
  simpa only [coeff_point, hj] using h'

end ComplementaryLemmas.MultiCocycle
