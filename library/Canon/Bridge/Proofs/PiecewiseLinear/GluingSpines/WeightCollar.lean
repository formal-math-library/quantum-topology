/-
The collar between the rim of a dual spine and its shrunk copy.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.WeightShrink
import Mathlib.Topology.Order.IntermediateValue

/-!
# The shell between the rim and the shrunk rim

The rim of the dual spine of a block is a graph: along an edge of it one weight in `B` and one
outside vanish, one weight is third and two are largest.  Pushing the rim inwards for a time `τ` up
to `1 / 100` gives a collar which fills exactly the part of the spine of depth at most `1 / 100`,
starts at the rim and ends at its image under the shrinking.

## Main definitions and results

* `Canon.GluingSpines.edgePoint`: the points of the edges of the rim.
* `Canon.GluingSpines.collar`: the pushing.
* `Canon.GluingSpines.collar_injOn`, `exists_collar_eq`: the collar is a bijection onto the shell.
-/

noncomputable section

open Set Finset BipyramidSpines

namespace Canon.GluingSpines

variable {B : Finset (Fin 5)} {x y w : Fin 5 → ℝ} {τ σ z : ℝ} {e : Equiv.Perm (Fin 5)}

/-- The part of the dual spine of the block of depth at most `1 / 100`. -/
def shellSet (B : Finset (Fin 5)) : Set (Fin 5 → ℝ) :=
  {w | w ∈ blockSet B ∧ IsTopTwice w ∧ ∃ k, k ∈ B ∧ w k ≤ 1 / 100}

/-- The order of five labels fits `B`: the first is in it, the second outside. -/
def Fits (B : Finset (Fin 5)) (e : Equiv.Perm (Fin 5)) : Prop :=
  e 0 ∈ B ∧ e 1 ∉ B

/-- The point of an edge of the rim: two weights vanish, one is `z` and two are equal. -/
def edgePoint (e : Equiv.Perm (Fin 5)) (z : ℝ) : Fin 5 → ℝ :=
  fun i ↦ ![0, 0, z, (1 - z) / 2, (1 - z) / 2] (e.symm i)

/-- What a weight `u` gains in the time `τ`, not counting what the largest weights pay. -/
def push (B : Finset (Fin 5)) (τ : ℝ) (i : Fin 5) (u : ℝ) : ℝ :=
  (if i ∈ B then max 0 (τ - 3 / 100 * u) else 0) - min (u / 100) (τ / 3)

/-- The pushing of the rim: what is gained is paid in halves by the largest weights. -/
def collar (B : Finset (Fin 5)) (x : Fin 5 → ℝ) (τ : ℝ) (i : Fin 5) : ℝ :=
  x i + push B τ i (x i) -
    min ((∑ j, push B τ j (x j)) / 2) (4 / 100 * max 0 (x i + 2 * ‖x‖ - 1))

/-- The norm of the point of an edge is its pair of weights. -/
theorem norm_edgePoint (hz : z ∈ Icc (0 : ℝ) (1 / 3)) : ‖edgePoint e z‖ = (1 - z) / 2 := by
  obtain ⟨h0, h1⟩ := hz
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by linarith)).2 fun i ↦ ?_) ?_
  · obtain ⟨n, rfl⟩ := e.surjective i
    rw [edgePoint, Equiv.symm_apply_apply, Real.norm_eq_abs, abs_le]
    fin_cases n <;> simp <;> (try constructor) <;> linarith
  · refine le_trans (le_of_eq ?_) (norm_le_pi_norm _ (e 3))
    simp [edgePoint, abs_of_nonneg (show (0 : ℝ) ≤ 1 - z by linarith)]

/-- The points of the edges are weights. -/
theorem isWeight_edgePoint (hz : z ∈ Icc (0 : ℝ) (1 / 3)) : IsWeight (edgePoint e z) := by
  obtain ⟨h0, h1⟩ := hz
  refine ⟨fun i ↦ ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := e.surjective i
    rw [edgePoint, Equiv.symm_apply_apply]
    fin_cases n <;> simp <;> linarith
  · simp only [edgePoint]
    rw [Equiv.sum_comp e.symm ![0, 0, z, (1 - z) / 2, (1 - z) / 2]]
    simp [Fin.sum_univ_five]
    ring

/-- They lie on the rim. -/
theorem edgePoint_mem_rimSet (he : Fits B e) (hz : z ∈ Icc (0 : ℝ) (1 / 3)) :
    edgePoint e z ∈ rimSet B := by
  refine ⟨⟨isWeight_edgePoint hz, e 1, he.2, by simp [edgePoint]⟩,
    ⟨e 3, e 4, e.injective.ne (by decide), by simp [edgePoint], fun i ↦ ?_⟩,
    e 0, he.1, by simp [edgePoint]⟩
  refine le_trans (le_abs_self _) ((norm_le_pi_norm (edgePoint e z) i).trans (le_of_eq ?_))
  rw [norm_edgePoint hz]
  simp [edgePoint]

/-- A vanishing weight in `B` is pushed to the time. -/
theorem push_zero (hτ : 0 ≤ τ) (i : Fin 5) : push B τ i 0 = if i ∈ B then τ else 0 := by
  simp [push, min_eq_left (show (0 : ℝ) ≤ τ / 3 by linarith), max_eq_right hτ]

/-- A weight of a third or more only pays. -/
theorem push_of_le (hτ : τ ≤ 1 / 100) {u : ℝ} (hu : 1 / 3 ≤ u) (i : Fin 5) :
    push B τ i u = -(τ / 3) := by
  rw [push, min_eq_right (by linarith), max_eq_left (by linarith), ite_self, zero_sub]

/-- The third weight after pushing lies between the time, or zero, and the largest ones. -/
theorem push_third (hz : z ∈ Icc (0 : ℝ) (1 / 3)) (hτ : τ ∈ Icc (0 : ℝ) (1 / 100)) (i : Fin 5) :
    (if i ∈ B then τ else 0) ≤ z + push B τ i z ∧ 3 * (z + push B τ i z) ≤ 1 - τ := by
  obtain ⟨h0, h1⟩ := hz
  obtain ⟨h2, h3⟩ := hτ
  rw [push]
  split_ifs
  · rcases le_total (z / 100) (τ / 3) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      constructor <;> linarith
    · rw [min_eq_right h, max_eq_left (by linarith)]
      constructor <;> linarith
  · rcases le_total (z / 100) (τ / 3) with h | h
    · rw [min_eq_left h]
      constructor <;> linarith
    · rw [min_eq_right h]
      constructor <;> linarith

/-- The pushing on an edge of the rim. -/
theorem collar_edgePoint (he : Fits B e) (hz : z ∈ Icc (0 : ℝ) (1 / 3))
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 100)) (n : Fin 5) :
    collar B (edgePoint e z) τ (e n) = ![τ, 0, z + push B τ (e 2) z,
      (1 - τ - (z + push B τ (e 2) z)) / 2, (1 - τ - (z + push B τ (e 2) z)) / 2] n := by
  obtain ⟨h0, h1⟩ := hz
  obtain ⟨h2, h3⟩ := hτ
  have hp : ∀ n : Fin 5, push B τ (e n) (edgePoint e z (e n)) =
      ![τ, 0, push B τ (e 2) z, -(τ / 3), -(τ / 3)] n := fun n ↦ by
    fin_cases n <;> simp [edgePoint, push_zero h2, he.1, he.2,
      push_of_le h3 (show (1 / 3 : ℝ) ≤ (1 - z) / 2 by linarith)]
  have hsum : ∑ j, push B τ j (edgePoint e z j) = τ / 3 + push B τ (e 2) z := by
    rw [← Equiv.sum_comp e, sum_congr rfl fun n _ ↦ hp n]
    simp [Fin.sum_univ_five]
    ring
  have hbound : τ / 3 + push B τ (e 2) z ≤ 4 / 100 * (1 - 3 * z) ∧
      0 ≤ τ / 3 + push B τ (e 2) z := by
    rw [push]
    split_ifs
    · rcases le_total (z / 100) (τ / 3) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
        constructor <;> linarith
      · rw [min_eq_right h, max_eq_left (by linarith)]
        constructor <;> linarith
    · rcases le_total (z / 100) (τ / 3) with h | h
      · rw [min_eq_left h]
        constructor <;> linarith
      · rw [min_eq_right h]
        constructor <;> linarith
  rw [collar, hsum, hp n, norm_edgePoint ⟨h0, h1⟩, edgePoint, Equiv.symm_apply_apply]
  obtain ⟨hb, hb'⟩ := hbound
  fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> simp
  all_goals first
    | (rw [max_eq_left (by linarith), mul_zero, min_eq_right (by linarith)])
    | (rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring)

/-- On an edge the weights in `B` are at least the time. -/
theorem le_collar_edgePoint (he : Fits B e) (hz : z ∈ Icc (0 : ℝ) (1 / 3))
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 100)) {i : Fin 5} (hi : i ∈ B) :
    τ ≤ collar B (edgePoint e z) τ i := by
  obtain ⟨n, rfl⟩ := e.surjective i
  rw [collar_edgePoint he hz hτ]
  obtain ⟨h, h'⟩ := push_third (B := B) hz hτ (e 2)
  obtain ⟨h2, h3⟩ := hτ
  fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;> simp
  · exact absurd hi he.2
  · rwa [if_pos hi] at h
  all_goals linarith

/-- The pushed edge lies in the shell. -/
theorem collar_edgePoint_mem (he : Fits B e) (hz : z ∈ Icc (0 : ℝ) (1 / 3))
    (hτ : τ ∈ Icc (0 : ℝ) (1 / 100)) : collar B (edgePoint e z) τ ∈ shellSet B := by
  have h := push_third (B := B) hz hτ (e 2)
  have hn := collar_edgePoint he hz hτ
  obtain ⟨h2, h3⟩ := hτ
  have h0 : 0 ≤ z + push B τ (e 2) z := le_trans (by split_ifs <;> linarith) h.1
  refine ⟨⟨⟨fun i ↦ ?_, ?_⟩, e 1, he.2, by simp [hn]⟩,
    ⟨e 3, e 4, e.injective.ne (by decide), by simp [hn], fun i ↦ ?_⟩,
    e 0, he.1, by simp [hn]; linarith⟩
  · obtain ⟨n, rfl⟩ := e.surjective i
    rw [hn]
    fin_cases n <;> simp <;> linarith [h.2]
  · rw [← Equiv.sum_comp e, sum_congr rfl fun n _ ↦ hn n]
    simp [Fin.sum_univ_five]
    ring
  · obtain ⟨n, rfl⟩ := e.surjective i
    rw [hn, hn]
    fin_cases n <;> simp <;> linarith [h.2]

/-- Every point of the shell is on a pushed edge. -/
theorem exists_collar_eq (hw : w ∈ shellSet B) : ∃ e, Fits B e ∧ ∃ z ∈ Icc (0 : ℝ) (1 / 3),
    ∃ τ ∈ Icc (0 : ℝ) (1 / 100), collar B (edgePoint e z) τ = w := by
  obtain ⟨⟨⟨hnn, hsum⟩, j, hj, hj0⟩, ⟨a, b, hab, heq, hmax⟩, k₀, hk₀, hk₀t⟩ := hw
  obtain ⟨k, hk, hkmin⟩ := B.exists_min_image w ⟨k₀, hk₀⟩
  have hkt : w k ≤ 1 / 100 := (hkmin k₀ hk₀).trans hk₀t
  have htop : 1 ≤ 4 * w a := by
    have : ∑ i, w i ≤ ∑ i, if i = j then 0 else w a := sum_le_sum fun i _ ↦ by
      split_ifs with h
      exacts [(h ▸ hj0).le, hmax i]
    rw [hsum, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul] at this
    rwa [show (univ.filter fun i ↦ ¬i = j).card = 4 by
      rw [filter_ne' univ j, card_erase_of_mem (mem_univ j)]; simp, Nat.cast_ofNat] at this
  have hne : k ≠ j ∧ a ≠ k ∧ b ≠ k ∧ a ≠ j ∧ b ≠ j :=
    ⟨fun h ↦ hj (h ▸ hk), fun h ↦ by subst h; linarith, fun h ↦ by subst h; linarith,
      fun h ↦ by subst h; linarith, fun h ↦ by subst h; linarith⟩
  obtain ⟨r, hr⟩ : ∃ r, r ≠ k ∧ r ≠ j ∧ r ≠ a ∧ r ≠ b := by
    clear * -
    revert k j a b
    decide
  have hinj : Function.Injective ![k, j, r, a, b] := by
    intro m n h
    fin_cases m <;> fin_cases n <;> simp_all [eq_comm]
  obtain ⟨e, hen⟩ : ∃ e : Equiv.Perm (Fin 5), ∀ n, e n = ![k, j, r, a, b] n :=
    ⟨Equiv.ofBijective _ ⟨hinj, Finite.surjective_of_injective hinj⟩, fun _ ↦ rfl⟩
  have he : Fits B e := ⟨by simpa [hen] using hk, by simpa [hen] using hj⟩
  have hall : w k + w j + w r + w a + w b = 1 := by
    rw [← hsum, ← Equiv.sum_comp e]
    simp [Fin.sum_univ_five, hen]
  have hτ : w k ∈ Icc (0 : ℝ) (1 / 100) := ⟨hnn k, hkt⟩
  let c : ℝ → ℝ := fun z ↦ z + push B (w k) r z
  have hc : Continuous c := by
    unfold c push
    split_ifs <;> fun_prop
  have hc₀ : c 0 ≤ w r := by
    simp only [c, push_zero hτ.1, zero_add]
    split_ifs with h
    exacts [hkmin r h, hnn r]
  have hc₁ : w r ≤ c (1 / 3) := by
    simp only [c, push_of_le hτ.2 le_rfl]
    linarith [hmax r, hnn k]
  obtain ⟨z, hz, hzr⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn ⟨hc₀, hc₁⟩
  refine ⟨e, he, z, hz, w k, hτ, funext fun i ↦ ?_⟩
  obtain ⟨n, rfl⟩ := e.surjective i
  rw [collar_edgePoint he hz hτ, show e 2 = r by simp [hen],
    show z + push B (w k) r z = w r from hzr, hen]
  fin_cases n <;> simp <;> linarith

/-- The pushing begins at the identity. -/
theorem collar_edgePoint_zero (he : Fits B e) (hz : z ∈ Icc (0 : ℝ) (1 / 3)) :
    collar B (edgePoint e z) 0 = edgePoint e z := by
  have h : push B 0 (e 2) z = 0 := by
    rw [push, max_eq_left (by linarith [hz.1]), ite_self, zero_div,
      min_eq_right (by linarith [hz.1]), sub_zero]
  funext i
  obtain ⟨n, rfl⟩ := e.surjective i
  rw [collar_edgePoint he hz ⟨le_rfl, by norm_num⟩, h]
  simp [edgePoint]

/-- Every point of the rim is on an edge. -/
theorem exists_edgePoint_eq (hx : x ∈ rimSet B) :
    ∃ e, Fits B e ∧ ∃ z ∈ Icc (0 : ℝ) (1 / 3), edgePoint e z = x := by
  obtain ⟨hb, ht, k, hk, h0⟩ := hx
  obtain ⟨e, he, z, hz, τ, hτ, h⟩ :=
    exists_collar_eq (w := x) ⟨hb, ht, k, hk, by rw [h0]; norm_num⟩
  have hτ0 : τ = 0 := le_antisymm (by
    simpa [h, h0] using le_collar_edgePoint he hz hτ hk) hτ.1
  exact ⟨e, he, z, hz, by rw [← h, hτ0, collar_edgePoint_zero he hz]⟩

/-- The pushing begins at the identity. -/
theorem collar_zero (hx : x ∈ rimSet B) : collar B x 0 = x := by
  obtain ⟨e, he, z, hz, rfl⟩ := exists_edgePoint_eq hx
  exact collar_edgePoint_zero he hz

/-- It ends at the shrinking. -/
theorem collar_depth (hx : x ∈ rimSet B) : collar B x (1 / 100) = shrink B x := by
  obtain ⟨e, he, z, hz, rfl⟩ := exists_edgePoint_eq hx
  have hw := isWeight_edgePoint (e := e) hz
  obtain ⟨h0, h1⟩ := hz
  have hval : ∀ n, edgePoint e z (e n) = ![0, 0, z, (1 - z) / 2, (1 - z) / 2] n := fun n ↦ by
    simp [edgePoint]
  have hk : shrink B (edgePoint e z) (e 0) = 1 / 100 :=
    (shrink_eq_depth_iff hw he.1).2 (by simp [hval])
  have hj : shrink B (edgePoint e z) (e 1) = 0 :=
    (shrink_eq_zero_iff hw he.2).2 (by simp [hval])
  have hr : shift B (edgePoint e z) (e 2) = (if e 2 ∈ B then 1 - 3 * z else 0) - z := by
    rw [shift, sum_eq_single_of_mem (e 0) he.1 fun i hi hne ↦ ?_]
    · simp [hval, h0]
      split_ifs
      · rw [← Equiv.sum_comp e]
        simp [Fin.sum_univ_five, hval, h0, max_eq_left (show 0 ≤ (1 - z) / 2 - z by linarith)]
        ring
      · rfl
    · obtain ⟨n, rfl⟩ := e.surjective i
      fin_cases n <;> simp [hval] at hne hi ⊢
      · exact absurd hi he.2
      all_goals linarith
  have ha : shrink B (edgePoint e z) (e 4) = shrink B (edgePoint e z) (e 3) :=
    shrink_eq_of_top (fun i ↦ le_trans (le_abs_self _) ((norm_le_pi_norm (edgePoint e z) i).trans
      (le_of_eq (by rw [norm_edgePoint ⟨h0, h1⟩, hval]; simp)))) (by simp [hval])
  have hs : ∑ n, shrink B (edgePoint e z) (e n) = 1 := by
    rw [Equiv.sum_comp e (shrink B (edgePoint e z)), sum_shrink, hw.2]
  simp only [Fin.sum_univ_five, hk, hj, ha] at hs
  rw [shrink_apply, hval, hr] at hs
  have hp : push B (1 / 100) (e 2) z = 1 / 100 * ((if e 2 ∈ B then 1 - 3 * z else 0) - z) := by
    rw [push, min_eq_left (by linarith), max_eq_right (by linarith)]
    split_ifs <;> ring
  funext i
  obtain ⟨n, rfl⟩ := e.surjective i
  rw [collar_edgePoint he ⟨h0, h1⟩ ⟨by norm_num, le_rfl⟩, hp]
  simp at hs
  fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> simp
  · rw [hk]; norm_num
  · rw [hj]
  · rw [shrink_apply, hval, hr]; simp
  · linarith
  · rw [ha]; linarith

/-- At a fixed time the pushing moves all weights by a Lipschitz amount. -/
theorem abs_push_sub_le (B : Finset (Fin 5)) (τ : ℝ) (i : Fin 5) (u v : ℝ) :
    |push B τ i u - push B τ i v| ≤ 4 / 100 * |u - v| := by
  have h₁ : |(if i ∈ B then max 0 (τ - 3 / 100 * u) else 0) -
      (if i ∈ B then max 0 (τ - 3 / 100 * v) else 0)| ≤ 3 / 100 * |u - v| := by
    split_ifs
    · refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      rw [show τ - 3 / 100 * u - (τ - 3 / 100 * v) = -(3 / 100) * (u - v) by ring, abs_mul]
      norm_num
    · simp
  have h₂ : |min (u / 100) (τ / 3) - min (v / 100) (τ / 3)| ≤ 1 / 100 * |u - v| := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
    linarith
  rw [push, push, sub_sub_sub_comm]
  linarith [abs_sub ((if i ∈ B then max 0 (τ - 3 / 100 * u) else 0) -
    (if i ∈ B then max 0 (τ - 3 / 100 * v) else 0)) (min (u / 100) (τ / 3) - min (v / 100) (τ / 3))]

/-- At a fixed time the pushing is injective. -/
theorem injective_collar (B : Finset (Fin 5)) (τ : ℝ) :
    Function.Injective fun x ↦ collar B x τ := by
  intro x y h
  have hb : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i ↦ norm_le_pi_norm (x - y) i
  have hn : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have hS : |(∑ j, push B τ j (x j)) / 2 - (∑ j, push B τ j (y j)) / 2| ≤
      12 / 100 * ‖x - y‖ := by
    rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine le_trans (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
      (sum_le_five (c := 4 / 100 * ‖x - y‖) (by positivity) fun j _ ↦
        (abs_push_sub_le B τ j _ _).trans (by linarith [hb j]))) (by norm_num)) ?_
    linarith [norm_nonneg (x - y)]
  have key : ‖x - y‖ ≤ 1 / 5 * ‖x - y‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    have hi : collar B x τ i = collar B y τ i := congrFun h i
    simp only [collar] at hi
    have h₁ : |4 / 100 * max 0 (x i + 2 * ‖x‖ - 1) - 4 / 100 * max 0 (y i + 2 * ‖y‖ - 1)| ≤
        12 / 100 * ‖x - y‖ := by
      rw [← mul_sub, abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_left (c := 3 * ‖x - y‖)
        ((abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)) (abs_nonneg _)) ?_
      · rw [show x i + 2 * ‖x‖ - 1 - (y i + 2 * ‖y‖ - 1) =
          (x i - y i) + 2 * (‖x‖ - ‖y‖) by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_two]
        linarith [hb i]
      · norm_num
        linarith
    have h₂ := (abs_min_sub_min_le_max ((∑ j, push B τ j (x j)) / 2)
      (4 / 100 * max 0 (x i + 2 * ‖x‖ - 1)) ((∑ j, push B τ j (y j)) / 2)
      (4 / 100 * max 0 (y i + 2 * ‖y‖ - 1))).trans (max_le hS h₁)
    have h₃ := abs_push_sub_le B τ i (x i) (y i)
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases abs_cases (x i - y i) with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      linarith [abs_le.1 h₂, abs_le.1 h₃, hb i]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

/-- The pushing is injective on the collar. -/
theorem collar_injOn (B : Finset (Fin 5)) :
    InjOn (fun p : (Fin 5 → ℝ) × ℝ ↦ collar B p.1 p.2) (rimSet B ×ˢ Set.Icc 0 (1 / 100)) := by
  rintro ⟨x, τ⟩ ⟨hx, hτ⟩ ⟨y, σ⟩ ⟨hy, hσ⟩ h
  obtain ⟨e, he, z, hz, rfl⟩ := exists_edgePoint_eq hx
  obtain ⟨f, hf, u, hu, rfl⟩ := exists_edgePoint_eq hy
  dsimp only at h
  have hτσ : τ = σ := by
    refine le_antisymm ?_ ?_
    · have := le_collar_edgePoint he hz hτ hf.1
      rwa [h, collar_edgePoint hf hu hσ] at this
    · have := le_collar_edgePoint hf hu hσ he.1
      rwa [← h, collar_edgePoint he hz hτ] at this
  subst hτσ
  exact Prod.ext (injective_collar B τ h) rfl

end Canon.GluingSpines
