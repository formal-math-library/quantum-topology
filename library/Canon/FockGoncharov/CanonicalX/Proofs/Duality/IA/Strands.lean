import Canon.FockGoncharov.CanonicalA
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Turns
import Canon.Lemmas.FockGoncharov.MatrixValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

/-!
# Strands of an integral `A`-point

The strands of the lamination of a tropical point of the `A`-space: following them is a
bijection, every strand is periodic, and the trace along a route does not depend on the strand or
the direction from which the curve is read.

## Main results

* `next_injOn`, `exists_period`: the strands are permuted.
* `mult_trace_eq_of_routeClass_eq`: the factor of a curve.
-/

namespace ConjectureProofs.FGDuality.IA

open FockGoncharov FockGoncharov.TrivalentRibbonGraph

section General

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- The weights through the two corners on either side of an edge at one of its ends add up to
twice the coordinate of the edge: every curve through the edge turns left or right there. -/
theorem corner_add_corner [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ) (d : E × Bool) :
    l.corner d + l.corner (otherEnd (Γ.right d)) = 2 * l.coord d.1 := by
  unfold ATropicalPoint.corner
  rw [left_otherEnd_right, right_otherEnd_right]
  have h1 : (otherEnd (Γ.right d)).1 = (Γ.right d).1 := rfl
  have h2 : (otherEnd d).1 = d.1 := rfl
  rw [h1, h2]
  ring

variable [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ)

/-- The lamination `ATropicalPoint.ofCoord a` has the coordinates `a` in the chart of `Γ`. -/
@[simp]
theorem coord_ofCoord (a : E → ℤ) : (ATropicalPoint.ofCoord a : ATropicalPoint Γ).coord = a :=
  rfl

/-- The loop around a hole passes through every corner of the hole. -/
theorem loopWeight_le_corner (d : E × Bool) : l.loopWeight d ≤ l.corner d := by
  have h : d ∈ Finset.univ.filter fun d' => Γ.hole d' = Γ.hole d := by simp
  exact Finset.inf'_le l.corner h

/-- The weight of the loop around a hole does not depend on the oriented edge of its face path
from which it is read. -/
theorem loopWeight_eq_of_hole_eq {d d' : E × Bool} (h : Γ.hole d' = Γ.hole d) :
    l.loopWeight d' = l.loopWeight d := by
  unfold ATropicalPoint.loopWeight
  exact Finset.inf'_congr _ (by rw [h]) fun _ _ => rfl

/-- The number of strands that turn left after `d` is the weight through the corner minus the
weight of the loop around the hole, and this difference is not negative. -/
theorem bundle_eq (d : E × Bool) : (l.bundle d : ℤ) = l.corner d - l.loopWeight d :=
  Int.toNat_of_nonneg (sub_nonneg.2 (loopWeight_le_corner l d))

/-- **The coordinate of an edge is half the total weight of the curves through it.** The number
of strands along the edge, plus the weights of the loops around the holes on its two sides, is
twice the coordinate. -/
theorem width_add_loopWeight (d : E × Bool) :
    (l.width d : ℤ) + l.loopWeight d + l.loopWeight (otherEnd d) = 2 * l.coord d.1 := by
  have h1 := bundle_eq l d
  have h2 := bundle_eq l (otherEnd (Γ.right d))
  have h3 : l.loopWeight (otherEnd (Γ.right d)) = l.loopWeight (otherEnd d) :=
    loopWeight_eq_of_hole_eq l (by rw [← left_otherEnd_right (Γ := Γ) d, hole_left_eq])
  have h4 := corner_add_corner l d
  unfold ATropicalPoint.width
  push_cast
  rw [h1, h2, h3]
  linarith

/-- The same strands run along an edge, whichever end it is seen from. -/
theorem width_otherEnd (d : E × Bool) : l.width (otherEnd d) = l.width d := by
  have h1 := width_add_loopWeight l d
  have h2 := width_add_loopWeight l (otherEnd d)
  rw [otherEnd_otherEnd_eq] at h2
  have h3 : (otherEnd d).1 = d.1 := rfl
  rw [h3] at h2
  exact_mod_cast (by linarith : (l.width (otherEnd d) : ℤ) = l.width d)

end General

section Reconstruction

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- A point that is moved by a map which sends a finite set into itself injectively returns to
its place, within as many steps as the set has elements. -/
theorem exists_iterate_eq_of_injOn {α : Type*} {f : α → α} {S : Finset α}
    (hf : ∀ s ∈ S, f s ∈ S) (hinj : Set.InjOn f S) {s : α} (hs : s ∈ S) :
    ∃ n, n < S.card ∧ f^[n + 1] s = s := by
  have hmem : ∀ i : ℕ, ∀ a ∈ S, f^[i] a ∈ S := by
    intro i
    induction i with
    | zero => exact fun a ha => ha
    | succ i ih => exact fun a ha => ih (f a) (hf a ha)
  have hcancel : ∀ i : ℕ, ∀ a ∈ S, ∀ b ∈ S, f^[i] a = f^[i] b → a = b := by
    intro i
    induction i with
    | zero => exact fun a _ b _ h => h
    | succ i ih => exact fun a ha b hb h => hinj ha hb (ih (f a) (hf a ha) (f b) (hf b hb) h)
  obtain ⟨i, hi, j, hj, hij, h⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (S.card + 1)) (t := S)
      (f := fun i => f^[i] s) (by simp) (fun i _ => hmem i s hs)
  rw [Finset.mem_range] at hi hj
  have key : ∀ i j : ℕ, i < j → j < S.card + 1 → f^[i] s = f^[j] s →
      ∃ n, n < S.card ∧ f^[n + 1] s = s := by
    intro i j hij hj h
    refine ⟨j - i - 1, by omega, ?_⟩
    have h1 : j = i + (j - i - 1 + 1) := by omega
    rw [h1, Function.iterate_add_apply] at h
    exact (hcancel i s hs _ (hmem _ s hs) h).symm
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · exact key i j h' hj h
  · exact key j i h' hi h.symm

/-- The search for the closed path of a point succeeds when the point returns within the given
number of steps, and the path found begins with the oriented edge of the point. -/
theorem closedRoute_eq_some {S : Type*} [DecidableEq S] (next : S → S) (dart : S → E × Bool)
    (s₀ : S) : ∀ (n : ℕ) (s : S) (k : ℕ), k < n → next^[k + 1] s = s₀ →
      ∃ r, closedRoute next dart s₀ n s = some (dart s :: r)
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, s, k, hk, h => by
    rw [closedRoute]
    split_ifs with h1
    · exact ⟨[], rfl⟩
    · cases k with
      | zero => exact absurd h h1
      | succ k =>
        obtain ⟨r, hr⟩ := closedRoute_eq_some next dart s₀ n (next s) k (by omega) h
        exact ⟨dart (next s) :: r, by rw [hr]; rfl⟩

variable [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ)

/-- The strands along an oriented edge are the positions below the number of strands. -/
theorem mem_strands (s : (E × Bool) × ℕ) : s ∈ l.strands ↔ s.2 < l.width s.1 := by
  unfold ATropicalPoint.strands
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨d, j, hj, rfl⟩
    exact hj
  · intro h
    exact ⟨s.1, s.2, h, rfl⟩

/-- The strands along the edge reached from `d` by a left turn: those that come from the third
edge at the vertex and those that come from `d`. -/
theorem width_left (d : E × Bool) :
    l.width (Γ.left d) = l.bundle (otherEnd (Γ.left d)) + l.bundle d := by
  rw [← width_otherEnd]
  unfold ATropicalPoint.width
  rw [right_otherEnd_left, otherEnd_otherEnd_eq]

/-- The strands along the edge reached from `d` by a right turn: those that come from `d` and
those that come from the third edge at the vertex. -/
theorem width_right (d : E × Bool) :
    l.width (Γ.right d) = l.bundle (otherEnd (Γ.right d)) + l.bundle (otherEnd (Γ.left d)) := by
  rw [← width_otherEnd]
  unfold ATropicalPoint.width
  rw [right_otherEnd_right]

/-- The strand that follows a strand is a strand: the positions stay within the edges. -/
theorem next_mem_strands {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : l.next s ∈ l.strands := by
  rw [mem_strands] at hs ⊢
  have h1 := width_left l s.1
  have h2 := width_right l s.1
  have h3 : l.width s.1 = l.bundle s.1 + l.bundle (otherEnd (Γ.right s.1)) := rfl
  unfold ATropicalPoint.next
  split_ifs with h
  · show s.2 < l.width (Γ.left s.1)
    omega
  · show l.width (Γ.right s.1) + s.2 - l.width s.1 < l.width (Γ.right s.1)
    omega

/-- Different strands are followed by different strands: the curves do not merge. -/
theorem next_injOn : Set.InjOn l.next l.strands := by
  have mixed : ∀ s t : (E × Bool) × ℕ, s.2 < l.bundle s.1 → ¬ t.2 < l.bundle t.1 →
      (Γ.left s.1, s.2) ≠ (Γ.right t.1, l.width (Γ.right t.1) + t.2 - l.width t.1) := by
    intro s t h1 h2 hst
    have h0 : Γ.left s.1 = Γ.right t.1 := (Prod.mk.inj hst).1
    have h3 : t.1 = otherEnd (Γ.right s.1) := by
      apply Γ.right.injective
      rw [right_otherEnd_right]
      exact h0.symm
    have h4 : s.2 = l.width (Γ.right t.1) + t.2 - l.width t.1 := (Prod.mk.inj hst).2
    have h5 : l.width (Γ.right t.1) = l.bundle (otherEnd (Γ.left s.1)) + l.bundle s.1 := by
      rw [← h0, width_left]
    have h6 : l.width t.1 =
        l.bundle (otherEnd (Γ.right s.1)) + l.bundle (otherEnd (Γ.left s.1)) := by
      rw [h3, width_otherEnd, width_right]
    rw [h3] at h2
    omega
  intro s hs t ht hst
  rw [Finset.mem_coe, mem_strands] at hs ht
  unfold ATropicalPoint.next at hst
  split_ifs at hst with h1 h2 h2
  · exact Prod.ext (Γ.left.injective (Prod.mk.inj hst).1) (Prod.mk.inj hst).2
  · exact absurd hst (mixed s t h1 h2)
  · exact absurd hst.symm (mixed t s h2 h1)
  · have h3 : s.1 = t.1 := Γ.right.injective (Prod.mk.inj hst).1
    have h4 : l.width (Γ.right s.1) + s.2 - l.width s.1 =
        l.width (Γ.right t.1) + t.2 - l.width t.1 := (Prod.mk.inj hst).2
    have h5 := width_right l s.1
    have h6 : l.width s.1 = l.bundle s.1 + l.bundle (otherEnd (Γ.right s.1)) := rfl
    rw [← h3] at h4 h2
    exact Prod.ext h3 (by omega)

/-- **The search for the closed path of a strand succeeds.** Every strand returns to itself
within as many steps as there are strands, so that the path of a strand is a closed path through
its oriented edge and the value given when the search fails is not used. -/
theorem route_eq_cons {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    ∃ r, l.route s = s.1 :: r := by
  obtain ⟨n, hn, h⟩ :=
    exists_iterate_eq_of_injOn (fun t ht => next_mem_strands l ht) (next_injOn l) hs
  obtain ⟨r, hr⟩ := closedRoute_eq_some l.next Prod.fst s _ s n hn h
  exact ⟨r, by unfold ATropicalPoint.route; rw [hr]; rfl⟩

/-- The path of a strand is not empty. -/
theorem route_ne_nil {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : l.route s ≠ [] := by
  obtain ⟨r, hr⟩ := route_eq_cons l hs
  rw [hr]
  exact List.cons_ne_nil _ _

end Reconstruction

section Reversal

variable {E K : Type*} [DecidableEq E] [Field K] (Γ : TrivalentRibbonGraph E) (x : E → K)

/-- The diagonal factor of the monodromy along an oriented edge. -/
def diagStep (x : E → K) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; 0, (x d.1)⁻¹]

/-- A step of a path and the same step run backwards: their matrices are the diagonal factors of
their first edges times a unipotent matrix and its transpose. -/
theorem step_rev {a b : E × Bool} (h : b = Γ.left a ∨ b = Γ.right a) :
    ∃ T : Matrix (Fin 2) (Fin 2) K,
      (if b = Γ.left a then xLeftStep x a else xRightStep x a) = diagStep x a * T ∧
      (if otherEnd a = Γ.left (otherEnd b) then xLeftStep x (otherEnd b)
        else xRightStep x (otherEnd b)) = diagStep x b * T.transpose := by
  have hb : ∀ b : E × Bool, (otherEnd b).1 = b.1 := fun _ => rfl
  have hU : (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) K).transpose = !![1, 0; 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hV : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K).transpose = !![1, 1; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rcases h with rfl | rfl
  · refine ⟨!![1, 1; 0, 1], ?_, ?_⟩
    · rw [if_pos rfl]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xLeftStep, diagStep]
    · rw [if_neg (otherEnd_ne_left_otherEnd_left Γ a), hU]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xRightStep, diagStep, hb]
  · refine ⟨!![1, 0; 1, 1], ?_, ?_⟩
    · rw [if_neg (left_ne_right Γ a).symm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xRightStep, diagStep]
    · rw [if_pos (left_otherEnd_right a).symm, hV]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [xLeftStep, diagStep, hb]

/-- The matrix of a path run backwards, in terms of the transpose of the matrix of the path. -/
theorem pathMatrix_reverse (a : E × Bool) (p : List (E × Bool))
    (hp : List.IsChain (IsTurn Γ) (a :: p)) :
    pathMatrix Γ (xLeftStep x) (xRightStep x) ((a :: p).reverse.map otherEnd) * diagStep x a =
      diagStep x ((a :: p).getLast (List.cons_ne_nil a p)) *
        (pathMatrix Γ (xLeftStep x) (xRightStep x) (a :: p)).transpose := by
  induction p generalizing a with
  | nil => simp [pathMatrix]
  | cons b p ih =>
    obtain ⟨hab, hp'⟩ := List.isChain_cons_cons.1 hp
    obtain ⟨T, h1, h2⟩ := step_rev Γ x hab
    have h3 : (a :: b :: p).reverse.map otherEnd =
        (p.reverse.map otherEnd) ++ otherEnd b :: [otherEnd a] := by simp
    have h4 : (b :: p).reverse.map otherEnd = p.reverse.map otherEnd ++ [otherEnd b] := by simp
    have h5 : pathMatrix Γ (xLeftStep x) (xRightStep x) [otherEnd b, otherEnd a] =
        diagStep x b * T.transpose := by
      simp [pathMatrix, h2]
    have h6 : pathMatrix Γ (xLeftStep x) (xRightStep x) (a :: b :: p) =
        diagStep x a * T * pathMatrix Γ (xLeftStep x) (xRightStep x) (b :: p) := by
      simp [pathMatrix, h1]
    have hD : (diagStep x a).transpose = diagStep x a := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [diagStep]
    rw [h3, pathMatrix_append, ← h4, h5, h6, List.getLast_cons (List.cons_ne_nil b p),
      Matrix.transpose_mul, Matrix.transpose_mul, hD, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ih b hp']

/-- **The monodromy along a closed curve has the same traces of powers in both directions.**
For coordinates that are not zero, the traces of the powers of the matrix of a closed path on
the graph do not change when the path is run backwards. -/
theorem trace_loopMatrix_reverse (hx : ∀ e, x e ≠ 0) (r : List (E × Bool))
    (hr : List.IsChain (IsTurn Γ) (r ++ r.take 1)) (n : ℕ) :
    Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (r.reverse.map otherEnd) ^ n) =
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) r ^ n) := by
  cases r with
  | nil => rfl
  | cons d r =>
    have h1 : (d :: r).reverse.map otherEnd = (otherEnd d :: r.reverse.map otherEnd).rotate 1 := by
      simp [List.rotate_cons_succ]
    have h2 : loopMatrix Γ (xLeftStep x) (xRightStep x) (otherEnd d :: r.reverse.map otherEnd) =
        pathMatrix Γ (xLeftStep x) (xRightStep x) ((d :: (r ++ [d])).reverse.map otherEnd) := by
      unfold loopMatrix
      congr 1
      simp
    have h3 := pathMatrix_reverse Γ x d (r ++ [d]) (by simpa using hr)
    have hlast : (d :: (r ++ [d])).getLast (List.cons_ne_nil _ _) = d := by simp
    rw [hlast] at h3
    have h4 : loopMatrix Γ (xLeftStep x) (xRightStep x) (d :: r) =
        pathMatrix Γ (xLeftStep x) (xRightStep x) (d :: (r ++ [d])) := by
      unfold loopMatrix
      simp
    let u : (Matrix (Fin 2) (Fin 2) K)ˣ :=
      ⟨diagStep x d, !![1, 0; 0, x d.1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [diagStep, hx d.1],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [diagStep, hx d.1]⟩
    have h5 : pathMatrix Γ (xLeftStep x) (xRightStep x) ((d :: (r ++ [d])).reverse.map otherEnd) =
        (u : Matrix (Fin 2) (Fin 2) K) *
          (pathMatrix Γ (xLeftStep x) (xRightStep x) (d :: (r ++ [d]))).transpose *
            ((u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ) : Matrix (Fin 2) (Fin 2) K) := by
      have h6 : (u : Matrix (Fin 2) (Fin 2) K) = diagStep x d := rfl
      rw [h6, ← h3, mul_assoc, ← h6, Units.mul_inv, mul_one]
    rw [h1, trace_loopMatrix_rotate_one, h2, h4, h5, Units.conj_pow, Matrix.trace_units_conj,
      ← Matrix.transpose_pow, Matrix.trace_transpose]

end Reversal

section StrandClasses

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- The closed path found by the search, when the point returns for the first time after
`P + 1` steps: the oriented edges of the `P + 1` points met. -/
theorem closedRoute_eq_map {S : Type*} [DecidableEq S] (next : S → S) (dart : S → E × Bool)
    (s₀ : S) : ∀ (n : ℕ) (s : S) (P : ℕ), P < n → next^[P + 1] s = s₀ →
      (∀ k < P, next^[k + 1] s ≠ s₀) →
      closedRoute next dart s₀ n s = some ((List.range (P + 1)).map fun i => dart (next^[i] s))
  | 0, _, _, hP, _, _ => absurd hP (Nat.not_lt_zero _)
  | n + 1, s, P, hP, h, hmin => by
    rw [closedRoute]
    split_ifs with h1
    · cases P with
      | zero => rfl
      | succ P => exact absurd h1 (hmin 0 (Nat.succ_pos P))
    · cases P with
      | zero => exact absurd h h1
      | succ P =>
        rw [closedRoute_eq_map next dart s₀ n (next s) P (by omega) h
          (fun k hk => hmin (k + 1) (by omega)), List.range_succ_eq_map (n := P + 1)]
        simp [List.map_map, Function.comp_def]

variable [Fintype E] [DecidableEq E] (l : ATropicalPoint Γ)

/-- The strands that follow a strand are strands. -/
theorem iterate_mem_strands (k : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.next^[k] s ∈ l.strands := by
  induction k generalizing s with
  | zero => exact hs
  | succ k ih => exact ih (next_mem_strands l hs)

/-- Every strand has a first return to itself. -/
theorem exists_period {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    ∃ P, P < l.strands.card ∧ l.next^[P + 1] s = s ∧ ∀ k < P, l.next^[k + 1] s ≠ s := by
  classical
  have h := exists_iterate_eq_of_injOn (fun t ht => next_mem_strands l ht) (next_injOn l) hs
  have h' : ∃ n, l.next^[n + 1] s = s := ⟨h.choose, h.choose_spec.2⟩
  exact ⟨Nat.find h', lt_of_le_of_lt (Nat.find_min' h' h.choose_spec.2) h.choose_spec.1,
    Nat.find_spec h', fun k hk => Nat.find_min h' hk⟩

/-- The closed path of a strand: the oriented edges of the strands met up to its first
return. -/
theorem route_eq_map {s : (E × Bool) × ℕ} {P : ℕ} (hP : P < l.strands.card)
    (h : l.next^[P + 1] s = s) (hmin : ∀ k < P, l.next^[k + 1] s ≠ s) :
    l.route s = (List.range (P + 1)).map fun i => (l.next^[i] s).1 := by
  unfold ATropicalPoint.route
  rw [closedRoute_eq_map l.next Prod.fst s _ s P hP h hmin]
  rfl

/-- The strand after a strand returns to itself for the first time after as many steps. -/
theorem period_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {P : ℕ}
    (h : l.next^[P + 1] s = s) (hmin : ∀ k < P, l.next^[k + 1] s ≠ s) :
    l.next^[P + 1] (l.next s) = l.next s ∧ ∀ k < P, l.next^[k + 1] (l.next s) ≠ l.next s := by
  refine ⟨?_, fun k hk heq => hmin k hk ?_⟩
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', h]
  · rw [← Function.iterate_succ_apply, Function.iterate_succ_apply'] at heq
    exact next_injOn l (Finset.mem_coe.2 (iterate_mem_strands l (k + 1) hs))
      (Finset.mem_coe.2 hs) heq

/-- The closed path of the strand after a strand is the same closed path, read from its second
oriented edge. -/
theorem route_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.route (l.next s) = (l.route s).rotate 1 := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l hs
  obtain ⟨h', hmin'⟩ := period_next l hs h hmin
  rw [route_eq_map l hP h hmin, route_eq_map l hP h' hmin']
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [← Function.iterate_succ_apply]
    rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
    · rw [Nat.mod_eq_of_lt h3]
    · have h4 : i = P := by omega
      rw [h4, Nat.mod_self, h]
      rfl

/-- The closed path of the `k`-th strand after a strand is the same closed path, read from its
`k`-th oriented edge. -/
theorem route_iterate (k : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.route (l.next^[k] s) = (l.route s).rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', route_next l (iterate_mem_strands l k hs), ih,
      List.rotate_rotate]

/-- At least as many strands follow the closed path of the strand after `s` as follow the closed
path of `s`. -/
theorem mult_le_mult_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.mult s ≤ l.mult (l.next s) := by
  unfold ATropicalPoint.mult
  apply Finset.card_le_card_of_injOn l.next
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter] at hu ⊢
    exact ⟨next_mem_strands l hu.1, by rw [route_next l hu.1, route_next l hs, hu.2]⟩
  · exact (next_injOn l).mono fun u hu => Finset.mem_coe.2 (Finset.mem_filter.1 hu).1

/-- The weight of a curve can be read from any of its strands in the same direction. -/
theorem mult_iterate (k : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.mult (l.next^[k] s) = l.mult s := by
  have hle : ∀ (k : ℕ) {s : (E × Bool) × ℕ}, s ∈ l.strands → l.mult s ≤ l.mult (l.next^[k] s) := by
    intro k
    induction k with
    | zero => exact fun _ => le_rfl
    | succ k ih => exact fun hs => (mult_le_mult_next l hs).trans (ih (next_mem_strands l hs))
  obtain ⟨P, -, h, -⟩ := exists_period l hs
  have h1 : l.next^[P + 1] s = l.next^[P + 1 + k * P] (l.next^[k] s) := by
    rw [← Function.iterate_add_apply]
    have h2 : P + 1 + k * P + k = (P + 1) * (k + 1) := by ring
    rw [h2, Function.IsPeriodicPt.mul_const (show Function.IsPeriodicPt l.next (P + 1) s from h),
      h]
  have h3 := hle (P + 1 + k * P) (iterate_mem_strands l k hs)
  rw [← h1, h] at h3
  exact le_antisymm h3 (hle k hs)

/-- Strands whose closed paths differ only in the oriented edge from which they are read lie on
curves of the same weight. -/
theorem mult_eq_of_isRotated {s t : (E × Bool) × ℕ} (hs : s ∈ l.strands)
    (h : l.route s ~r l.route t) : l.mult s = l.mult t := by
  obtain ⟨k, hk⟩ := h
  rw [← route_iterate l k hs] at hk
  rw [← mult_iterate l k hs]
  unfold ATropicalPoint.mult
  rw [hk]

/-- The same strand run in the opposite direction. -/
def srev (s : (E × Bool) × ℕ) : (E × Bool) × ℕ :=
  (otherEnd s.1, l.width s.1 - 1 - s.2)

/-- A strand run in the opposite direction is a strand. -/
theorem srev_mem_strands {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : srev l s ∈ l.strands := by
  rw [mem_strands] at hs ⊢
  show l.width s.1 - 1 - s.2 < l.width (otherEnd s.1)
  rw [width_otherEnd]
  omega

/-- A strand run in the opposite direction twice is the strand itself. -/
theorem srev_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : srev l (srev l s) = s := by
  rw [mem_strands] at hs
  refine Prod.ext (otherEnd_otherEnd_eq s.1) ?_
  show l.width (otherEnd s.1) - 1 - (l.width s.1 - 1 - s.2) = s.2
  rw [width_otherEnd]
  omega

/-- The curves can be followed backwards: the strand after a strand, run in the opposite
direction, is followed by the first strand run in the opposite direction. -/
theorem next_srev_next {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.next (srev l (l.next s)) = srev l s := by
  obtain ⟨d, j⟩ := s
  have hj : j < l.width d := (mem_strands l _).1 hs
  have hw : l.width d = l.bundle d + l.bundle (otherEnd (Γ.right d)) := rfl
  by_cases h : j < l.bundle d
  · have h1 : l.next (d, j) = (Γ.left d, j) := if_pos h
    have h2 := width_left l d
    have h3 : ¬ (l.width (Γ.left d) - 1 - j < l.bundle (otherEnd (Γ.left d))) := by omega
    rw [h1]
    refine (if_neg h3).trans (Prod.ext (right_otherEnd_left d) ?_)
    show l.width (Γ.right (otherEnd (Γ.left d))) + (l.width (Γ.left d) - 1 - j) -
      l.width (otherEnd (Γ.left d)) = l.width d - 1 - j
    rw [right_otherEnd_left, width_otherEnd, width_otherEnd]
    omega
  · have h1 : l.next (d, j) = (Γ.right d, l.width (Γ.right d) + j - l.width d) := if_neg h
    have h2 := width_right l d
    have h3 : l.width (Γ.right d) - 1 - (l.width (Γ.right d) + j - l.width d) <
        l.bundle (otherEnd (Γ.right d)) := by omega
    rw [h1]
    refine (if_pos h3).trans (Prod.ext (left_otherEnd_right d) ?_)
    show l.width (Γ.right d) - 1 - (l.width (Γ.right d) + j - l.width d) = l.width d - 1 - j
    omega

/-- Following a curve for `n` steps, turning round and following it for `n` steps leads back to
the first strand, run in the opposite direction. -/
theorem next_iterate_srev (n : ℕ) {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    l.next^[n] (srev l (l.next^[n] s)) = srev l s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih (next_mem_strands l hs)]
    exact next_srev_next l hs

/-- A strand run in the opposite direction returns to itself for the first time after as many
steps as the strand. -/
theorem period_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) {P : ℕ}
    (h : l.next^[P + 1] s = s) (hmin : ∀ k < P, l.next^[k + 1] s ≠ s) :
    l.next^[P + 1] (srev l s) = srev l s ∧ ∀ k < P, l.next^[k + 1] (srev l s) ≠ srev l s := by
  have key : ∀ {t : (E × Bool) × ℕ}, t ∈ l.strands → ∀ m, l.next^[m] t = t →
      l.next^[m] (srev l t) = srev l t := by
    intro t ht m hm
    have h1 := next_iterate_srev l m ht
    rwa [hm] at h1
  refine ⟨key hs _ h, fun k hk heq => hmin k hk ?_⟩
  have h1 := key (srev_mem_strands l hs) _ heq
  rwa [srev_srev l hs] at h1

/-- The closed path of a strand run in the opposite direction is the closed path of the strand
run backwards, up to the oriented edge from which it is read. -/
theorem route_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    (l.route (srev l s)).rotate 1 = (l.route s).reverse.map otherEnd := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l hs
  obtain ⟨h', hmin'⟩ := period_srev l hs h hmin
  rw [route_eq_map l hP h hmin, route_eq_map l hP h' hmin']
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_map, List.length_reverse, List.length_range] at h2
    have hi : l.next^[(i + 1) % (P + 1)] (srev l s) = srev l (l.next^[P - i] s) := by
      rcases Nat.lt_or_ge (i + 1) (P + 1) with h3 | h3
      · rw [Nat.mod_eq_of_lt h3]
        have h4 := next_iterate_srev l (i + 1) (iterate_mem_strands l (P - i) hs)
        rw [← Function.iterate_add_apply] at h4
        have h5 : i + 1 + (P - i) = P + 1 := by omega
        rw [h5, h] at h4
        exact h4
      · have h4 : i = P := by omega
        rw [h4, Nat.mod_self, Nat.sub_self]
        rfl
    rw [List.getElem_rotate]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_map,
      List.length_range]
    rw [hi]
    have h6 : P + 1 - 1 - i = P - i := by omega
    rw [h6]
    rfl

/-- A curve has the same weight read from its strands in either direction. -/
theorem mult_srev {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) : l.mult (srev l s) = l.mult s := by
  have hle : ∀ {u : (E × Bool) × ℕ}, u ∈ l.strands → l.mult u ≤ l.mult (srev l u) := by
    intro u hu
    unfold ATropicalPoint.mult
    apply Finset.card_le_card_of_injOn (srev l)
    · intro v hv
      rw [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      refine ⟨srev_mem_strands l hv.1, List.rotate_injective 1 ?_⟩
      show (l.route (srev l v)).rotate 1 = (l.route (srev l u)).rotate 1
      rw [route_srev l hv.1, route_srev l hu, hv.2]
    · intro v hv w hw hvw
      have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).1
      have hw' := (Finset.mem_filter.1 (Finset.mem_coe.1 hw)).1
      rw [← srev_srev l hv', ← srev_srev l hw', hvw]
  have h1 := hle (srev_mem_strands l hs)
  rw [srev_srev l hs] at h1
  exact le_antisymm h1 (hle hs)

/-- The closed path of a strand is a closed path on the graph without backtracking: every
oriented edge, the first one after the last one included, is reached from the one before it by a
left or a right turn. -/
theorem isChain_route {s : (E × Bool) × ℕ} (hs : s ∈ l.strands) :
    List.IsChain (IsTurn Γ) (l.route s ++ (l.route s).take 1) := by
  obtain ⟨P, hP, h, hmin⟩ := exists_period l hs
  have h1 : l.route s ++ (l.route s).take 1 =
      (List.range (P + 2)).map fun i => (l.next^[i] s).1 := by
    rw [route_eq_map l hP h hmin, List.range_succ (n := P + 1), List.map_append]
    congr 1
    rw [List.range_succ_eq_map]
    simp [h]
  rw [h1, List.isChain_map, List.isChain_range_succ]
  intro m _
  rw [Function.iterate_succ_apply']
  unfold IsTurn ATropicalPoint.next
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **The factor of a curve in the canonical function does not depend on the strand from which
the curve is read.** Two strands whose closed paths are the same up to the oriented edge from
which they are read and up to the direction lie on curves of the same weight, and for
coordinates that are not zero the monodromies along their closed paths have the same traces of
powers. -/
theorem mult_trace_eq_of_routeClass_eq {K : Type*} [Field K] (x : E → K) (hx : ∀ e, x e ≠ 0)
    {s t : (E × Bool) × ℕ} (hs : s ∈ l.strands) (ht : t ∈ l.strands)
    (h : routeClass (l.route s) = routeClass (l.route t)) :
    l.mult s = l.mult t ∧ ∀ n : ℕ,
      Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route s) ^ n) =
        Matrix.trace (loopMatrix Γ (xLeftStep x) (xRightStep x) (l.route t) ^ n) := by
  unfold routeClass at h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h, -⟩ | ⟨h, -⟩
  · rw [Cycle.coe_eq_coe] at h
    exact ⟨mult_eq_of_isRotated l hs h, fun n => (trace_loopMatrix_of_isRotated Γ _ _ h n).symm⟩
  · rw [Cycle.reverse_coe, Cycle.map_coe, Cycle.coe_eq_coe] at h
    have h1 : l.route (srev l t) ~r (l.route t).reverse.map otherEnd := ⟨1, route_srev l ht⟩
    refine ⟨?_, fun n => ?_⟩
    · rw [mult_eq_of_isRotated l hs (h.trans h1.symm), mult_srev l ht]
    · exact (trace_loopMatrix_of_isRotated Γ _ _ h n).symm.trans
        (trace_loopMatrix_reverse Γ x hx _ (isChain_route l ht) n)

end StrandClasses

end ConjectureProofs.FGDuality.IA
