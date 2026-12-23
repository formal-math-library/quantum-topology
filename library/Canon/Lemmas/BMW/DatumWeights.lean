import Canon.Lemmas.BMW.Datum
import Canon.Lemmas.BMW.SiteMatrix
import Canon.Lemmas.Diagram.SlicedStateSum

/-!
# The state sum of a braiding datum

A braiding datum gives weights for sliced tangle diagrams: the braiding for `crossPos`, its
inverse `X - (q - q⁻¹) (1 - C D)` for `crossNeg`, the cup for a minimum and the cap for a
maximum.  The matrices of diagrams are unchanged by regular isotopy; in every context they
satisfy Kauffman's relations with `λ = a`, `z = q⁻¹ - q` and the loop value of the datum.

## Main definitions

* `BMW.Datum.weights`: the weights.

## Main results

* `BMW.Datum.weights_isRegular`: their matrices are invariant under regular isotopy.
* `Diagram.Sliced.Weights.sum_mat_inContext_eq_zero`: a linear relation between local words holds
  between the matrices of the diagrams that contain them.
-/

open Diagram Diagram.Sliced

namespace BMW.Datum

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum F F ι)

/-- The weights of a braiding datum. -/
def weights : Sliced.Weights F ι where
  pos := d.X
  neg x y u v := d.X x y u v -
    (d.q - d.q⁻¹) * ((if x = u ∧ y = v then 1 else 0) - d.C x y * d.D u v)
  cup := d.C
  cap := d.D

/-- The weights of a braiding datum satisfy the laws of regular isotopy. -/
theorem weights_isRegular : d.weights.IsRegular where
  pos_neg x y u v := by
    have h1 := d.quad x y u v
    simp only [smul_eq_mul] at h1
    have h2 : ∑ p, ∑ r, d.X x y p r * (if p = u ∧ r = v then (1 : F) else 0) = d.X x y u v := by
      simp [ite_and, Finset.sum_ite_eq', Finset.sum_ite_irrel]
    have h3 : ∑ p, ∑ r, d.X x y p r * (d.C p r * d.D u v) = d.a⁻¹ * d.C x y * d.D u v := by
      simp only [← mul_assoc, ← Finset.sum_mul, d.twist_cup, smul_eq_mul]
    simp only [weights, mul_sub, Finset.sum_sub_distrib, mul_left_comm (d.X _ _ _ _)
      (d.q - d.q⁻¹), ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  neg_pos x y u v := by
    have h1 := d.quad x y u v
    simp only [smul_eq_mul] at h1
    have h2 : ∑ p, ∑ r, (if x = p ∧ y = r then (1 : F) else 0) * d.X p r u v = d.X x y u v := by
      simp [ite_and, Finset.sum_ite_eq]
    have h3 : ∑ p, ∑ r, d.C x y * d.D p r * d.X p r u v = d.C x y * (d.a⁻¹ * d.D u v) := by
      simp only [mul_assoc, ← Finset.mul_sum, d.twist_cap, smul_eq_mul]
    simp only [weights]
    generalize d.q - d.q⁻¹ = z at h1 ⊢
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc z, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  braid := d.ybe
  zigzag := d.snake_DC
  zigzag' := d.snake_CD
  slide x a b c := by
    have h := d.slide_cap x a b c
    simp only [smul_eq_mul] at h
    have h1 : ∑ j, d.D a j * (if j = b ∧ x = c then (1 : F) else 0) =
        if x = c then d.D a b else 0 := by
      simp [ite_and, Finset.sum_ite_eq']
    have h2 : ∑ j, d.D a j * (d.C j x * d.D b c) = if x = a then d.D b c else 0 := by
      simp only [← mul_assoc, ← Finset.sum_mul, d.snake_DC, ite_mul, one_mul, zero_mul,
        eq_comm (a := a)]
    simp only [weights, mul_sub, Finset.sum_sub_distrib, mul_left_comm (d.D a _)
      (d.q - d.q⁻¹), ← Finset.mul_sum]
    rw [h, h1, h2]
    ring
  slide' x a b c := by
    have h := d.slide_cap x a b c
    simp only [smul_eq_mul] at h
    have h1 : ∑ i, (if x = a ∧ i = b then (1 : F) else 0) * d.D i c =
        if x = a then d.D b c else 0 := by
      simp [ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq']
    have h2 : ∑ i, d.C x i * d.D a b * d.D i c = if x = c then d.D a b else 0 := by
      simp only [mul_right_comm _ (d.D a b), ← Finset.sum_mul, d.snake_CD, ite_mul, one_mul,
        zero_mul]
    simp only [weights]
    generalize d.q - d.q⁻¹ = z at h ⊢
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc z, ← Finset.mul_sum]
    rw [h, h1, h2]
    ring

/-- A crossing and its inverse on two states: Kauffman's skein relation. -/
theorem weights_skein (g : List ι → F) (w : List ι) (hw : 2 ≤ w.length) :
    d.weights.wordOp [[.crossPos]] g w - d.weights.wordOp [[.crossNeg]] g w =
      (d.q⁻¹ - d.q) * (d.weights.wordOp [[.min], [.max]] g w -
        d.weights.wordOp [[.id, .id]] g w) := by
  rcases w with _ | ⟨x, _ | ⟨y, v⟩⟩ <;> simp at hw
  simp only [Weights.wordOp, Weights.rowOp, weights, ← Finset.sum_sub_distrib]
  simp only [sub_mul, sub_sub_cancel, mul_assoc, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have h : ∑ p, ∑ r, (if x = p ∧ y = r then (1 : F) else 0) * g (p :: r :: v) = g (x :: y :: v) := by
    simp [ite_and, Finset.sum_ite_eq]
  rw [h]
  ring

/-- A positive curl over a minimum. -/
theorem weights_curl_pos (g : List ι → F) (w : List ι) (hw : 2 ≤ w.length) :
    d.weights.wordOp [[.crossPos], [.min]] g w = d.a⁻¹ * d.weights.wordOp [[.min]] g w := by
  rcases w with _ | ⟨x, _ | ⟨y, v⟩⟩ <;> simp at hw
  simp only [Weights.wordOp, Weights.rowOp, weights]
  simp only [← mul_assoc, ← Finset.sum_mul, d.twist_cup, smul_eq_mul]

/-- A negative curl over a minimum. -/
theorem weights_curl_neg (g : List ι → F) (w : List ι) (hw : 2 ≤ w.length) :
    d.weights.wordOp [[.crossNeg], [.min]] g w = d.a * d.weights.wordOp [[.min]] g w := by
  rcases w with _ | ⟨x, _ | ⟨y, v⟩⟩ <;> simp at hw
  simp only [Weights.wordOp, Weights.rowOp, weights]
  have hz : d.q - d.q⁻¹ ≠ 0 := fun h => d.hz (by
    have h1 := mul_inv_cancel₀ d.hq
    linear_combination d.q * h + h1)
  have h0 : ∑ p, ∑ r, (d.X x y p r -
      (d.q - d.q⁻¹) * ((if x = p ∧ y = r then 1 else 0) - d.C x y * d.D p r)) * d.C p r =
        d.a * d.C x y := by
    have h1 : ∑ p, ∑ r, (if x = p ∧ y = r then (1 : F) else 0) * d.C p r = d.C x y := by
      simp [ite_and, Finset.sum_ite_eq]
    have h2 := d.twist_cup x y
    have h3 := d.loop
    simp only [smul_eq_mul, mul_one] at h2 h3
    generalize d.q - d.q⁻¹ = z at hz h3 ⊢
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, mul_assoc z, mul_assoc (d.C x y),
      ← Finset.mul_sum]
    rw [h1, h2, h3]
    have ha := d.ha
    field_simp
    ring
  simp only [← mul_assoc, ← Finset.sum_mul]
  rw [h0]

/-- A loop without crossings. -/
theorem weights_loop (g : List ι → F) (w : List ι) :
    d.weights.wordOp [[.max], [.min]] g w = d.loopValue * d.weights.wordOp [] g w := by
  simp only [Weights.wordOp, Weights.rowOp, weights]
  simp only [← mul_assoc, ← Finset.sum_mul, d.loop, loopValue, smul_eq_mul, mul_one]

end BMW.Datum

namespace Diagram.Sliced.Weights

variable {R : Type*} [CommRing R] {ι : Type*}

/-- A linear combination of operators under `k` strands. -/
theorem sum_under {α : Type*} [Fintype α] (k : ℕ) (c : α → R)
    (T : α → (List ι → R) → List ι → R) (f : List ι → R) (u : List ι) :
    ∑ i, c i * under k (T i) f u = under k (fun g v => ∑ i, c i * T i g v) f u := by
  induction k generalizing f u with
  | zero => rfl
  | succ k ih =>
    cases u with
    | nil => simp [under]
    | cons x u => exact ih _ u

/-- The zero operator under `k` strands is zero. -/
theorem under_zero (k : ℕ) (f : List ι → R) (u : List ι) :
    under k (fun _ _ => (0 : R)) f u = 0 := by
  induction k generalizing f u with
  | zero => rfl
  | succ k ih =>
    cases u with
    | nil => rfl
    | cons x u => exact ih _ u

variable [Fintype ι] [DecidableEq ι] (W : Weights R ι)

/-- A linear relation between the operators of local words with the same ends holds between the
matrices of the diagrams in which they stand in one context. -/
theorem sum_mat_inContext_eq_zero {n m b t : ℕ} (c : Fin m → R)
    (L : Fin m → List (List Elementary)) (hL : ∀ k, IsSliced (L k) b t)
    (hrel : ∀ (g : List ι → R) (w : List ι), t ≤ w.length →
      ∑ k, c k * W.wordOp (L k) g w = 0)
    (u v : List (List Elementary)) (l r : ℕ) (j : Fin m) (hj : L j ≠ [])
    (hw : IsSliced (u ++ (L j).map (pad l r) ++ v) n n) :
    ∑ k, c k • W.mat n (u ++ (L k).map (pad l r) ++ v) = 0 := by
  rw [List.append_assoc] at hw
  obtain ⟨mid, hu, hLv⟩ := isSliced_split hw
  have hmid : mid = l + t + r := by
    obtain ⟨s, L', hs⟩ := List.exists_cons_of_ne_nil hj
    have h2 := isSliced_map_pad (hL j) l r
    rw [hs] at h2 hLv
    exact hLv.1.symm.trans h2.1
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, mat,
    Matrix.of_apply, List.append_assoc, wordOp_append]
  set G := W.wordOp v fun w => if w = List.ofFn y then (1 : R) else 0
  have h : ∑ k, c k * W.wordOp u (W.wordOp ((L k).map (pad l r)) G) (List.ofFn x) =
      W.wordMap u (∑ k, c k • W.wordOp ((L k).map (pad l r)) G) (List.ofFn x) := by
    simp [map_sum, map_smul, Finset.sum_apply, wordMap_apply]
  rw [h, wordMap_apply, W.wordOp_congr hu (g := 0) fun w hw' => ?_, ← wordMap_apply, map_zero,
    Pi.zero_apply]
  have hlen : l + t + r ≤ w.length := by simp at hw'; omega
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    W.wordOp_map_pad (hL _) l r _ hlen]
  rw [sum_under, under_congr l (T := fun _ _ => (0 : R)) (g := G)
    fun p q hpq hp => hrel _ _ (by
      have := congrArg List.length hpq
      simp at this
      omega), under_zero]

end Diagram.Sliced.Weights
