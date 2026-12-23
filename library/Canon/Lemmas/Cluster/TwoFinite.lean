/-
Matrices all of whose mutations have small entries are skew-symmetrizable.
-/
import Canon.Lemmas.Cluster.ExchangeType
import Canon.RingTheory.ClusterAlgebra.Geometric
import Canon.StandardForms.ClusterType.SignSkewSymmetric
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two-finite matrices

An integer matrix is two-finite if every matrix that arises from it by mutations is
sign-skew-symmetric with `|b_ij b_ji| ≤ 3`.  Two-finite matrices are skew-symmetrizable: the
products of the entries round a closed path agree, up to the sign, in both directions.  A path of
the least length for which this fails has no chords, and a mutation makes it shorter.

## Main definitions

* `Cluster.cycleProduct B f m`: the product of the entries round a closed path.

## Main results

* `Cluster.isSkewSymmetrizable_of_cycleProduct`: the criterion by closed paths.
* `Cluster.isSkewSymmetrizable_of_twoFinite`: two-finite matrices are skew-symmetrizable.
-/

namespace StandardForms.ClusterType.IsSignSkewSymmetric

variable {ι : Type*} {B : Matrix ι ι ℤ} (hB : IsSignSkewSymmetric B) {i j : ι}

include hB

/-- The diagonal of a sign-skew-symmetric matrix vanishes. -/
theorem apply_self (i : ι) : B i i = 0 :=
  (hB i i).elim And.left fun h => absurd h (not_lt.2 (mul_self_nonneg _))

/-- The entry at the mirror place of a positive entry is negative. -/
theorem neg_of_pos (h : 0 < B i j) : B j i < 0 :=
  (hB i j).elim (fun h' => absurd h'.1 h.ne') fun h' => neg_of_mul_neg_right h' h.le

/-- The entry at the mirror place of a negative entry is positive. -/
theorem pos_of_neg (h : B i j < 0) : 0 < B j i :=
  (hB i j).elim (fun h' => absurd h'.1 h.ne) fun h' => pos_of_mul_neg_right h' h.le

/-- The entry at the mirror place of a zero vanishes. -/
theorem eq_zero (h : B i j = 0) : B j i = 0 :=
  (hB i j).elim And.right fun h' => absurd h' (by rw [h, zero_mul]; exact lt_irrefl _)

end StandardForms.ClusterType.IsSignSkewSymmetric

namespace Cluster

open Finset StandardForms.ClusterType

variable {ι : Type*}

/-- The product of the entries of a matrix round the closed path `f 0, …, f m, f 0`. -/
def cycleProduct (B : Matrix ι ι ℤ) (f : ℕ → ι) (m : ℕ) : ℤ :=
  (∏ t ∈ range m, B (f t) (f (t + 1))) * B (f m) (f 0)

/-- The product from another place of the path. -/
theorem cycleProduct_rotate (B : Matrix ι ι ℤ) {f g : ℕ → ι} {m : ℕ}
    (h : ∀ t ≤ m, g t = f (t + 1)) (h' : g (m + 1) = f 0) :
    cycleProduct B g (m + 1) = cycleProduct B f (m + 1) := by
  rw [cycleProduct, cycleProduct, prod_range_succ, prod_range_succ', h', h m le_rfl,
    h 0 (Nat.zero_le m)]
  have h1 : ∏ t ∈ range m, B (g t) (g (t + 1)) = ∏ t ∈ range m, B (f (t + 1)) (f (t + 1 + 1)) :=
    prod_congr rfl fun t ht => by
      have := mem_range.1 ht
      rw [h t this.le, h (t + 1) this]
  rw [h1]
  ring

/-- A closed path that comes twice through a place is made of two closed paths. -/
theorem cycleProduct_split (B : Matrix ι ι ℤ) {f : ℕ → ι} {j k : ℕ} (h : f (j + (k + 1)) = f j) :
    cycleProduct B f (j + (k + 1)) =
      cycleProduct B f j * cycleProduct B (fun t => f (j + t)) k := by
  rw [cycleProduct, cycleProduct, cycleProduct, prod_range_add, prod_range_succ, h]
  simp only [add_assoc, add_zero, h]
  ring

/-- A chord of a closed path divides it into two closed paths. -/
theorem cycleProduct_chord (B : Matrix ι ι ℤ) (f : ℕ → ι) (j k : ℕ) :
    cycleProduct B f (j + k) * (B (f j) (f (j + k)) * B (f (j + k)) (f j)) =
      cycleProduct B (Function.update f (j + 1) (f (j + k))) (j + 1) *
        cycleProduct B (fun t => f (j + t)) k := by
  have h1 : ∀ t ≤ j, Function.update f (j + 1) (f (j + k)) t = f t := fun t ht =>
    Function.update_of_ne (by omega) _ _
  have h2 : ∏ t ∈ range j, B (Function.update f (j + 1) (f (j + k)) t)
      (Function.update f (j + 1) (f (j + k)) (t + 1)) = ∏ t ∈ range j, B (f t) (f (t + 1)) :=
    prod_congr rfl fun t ht => by
      have := mem_range.1 ht
      rw [h1 t this.le, h1 (t + 1) this]
  rw [cycleProduct, cycleProduct, cycleProduct, prod_range_add, prod_range_succ, h1 j le_rfl,
    h1 0 (Nat.zero_le j), Function.update_self, h2]
  simp only [add_assoc, add_zero]
  ring

/-- **The criterion for skew-symmetrizable matrices**: a sign-skew-symmetric matrix is
skew-symmetrizable if the products of its entries round every closed path agree, up to the sign, in
both directions. -/
theorem isSkewSymmetrizable_of_cycleProduct [Fintype ι] {B : Matrix ι ι ℤ}
    (hB : IsSignSkewSymmetric B)
    (h : ∀ m f, cycleProduct B f m = cycleProduct (-B.transpose) f m) : B.IsSkewSymmetrizable := by
  classical
  let G : SimpleGraph ι :=
    { Adj := fun i j => B i j ≠ 0
      symm := ⟨fun i j h h' => h (hB.eq_zero h')⟩
      loopless := ⟨fun i h => h (hB.apply_self i)⟩ }
  let r : ι → ι → ℚ := fun i j => -(B i j : ℚ) / B j i
  have hr : ∀ {i j}, B i j ≠ 0 → 0 < r i j := fun {i j} hij => by
    rcases lt_or_gt_of_ne hij with h | h
    · have h' := hB.pos_of_neg h
      exact div_pos (by exact_mod_cast neg_pos.2 h) (by exact_mod_cast h')
    · have h' := hB.neg_of_pos h
      exact div_pos_of_neg_of_neg (by exact_mod_cast neg_neg_of_pos h) (by exact_mod_cast h')
  let w : ∀ {u v : ι}, G.Walk u v → ℚ := fun p => (p.darts.map fun d => r d.fst d.snd).prod
  have hcons : ∀ {u v x : ι} (e : G.Adj u v) (p : G.Walk v x), w (p.cons e) = r u v * w p :=
    fun e p => rfl
  have hpos : ∀ {u v : ι} (p : G.Walk u v), 0 < w p := fun p => by
    induction p with
    | nil => exact one_pos
    | cons e p ih =>
      rw [hcons]
      exact mul_pos (hr e) ih
  have happ : ∀ {u v x : ι} (p : G.Walk u v) (q : G.Walk v x), w (p.append q) = w p * w q :=
    fun p q => by
      simp only [w, SimpleGraph.Walk.darts_append, List.map_append, List.prod_append]
  -- the weight by the places of a walk
  have hvert : ∀ {u v : ι} (p : G.Walk u v),
      w p * ∏ t ∈ range p.length, (-B (p.getVert (t + 1)) (p.getVert t) : ℚ) =
        ∏ t ∈ range p.length, (B (p.getVert t) (p.getVert (t + 1)) : ℚ) := fun p => by
    induction p with
    | nil => exact one_mul _
    | @cons u v x e p ih =>
      have he : (B v u : ℚ) ≠ 0 := by
        exact_mod_cast fun h' => e (hB.eq_zero h')
      rw [hcons, SimpleGraph.Walk.length_cons, prod_range_succ', prod_range_succ']
      simp only [SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_zero]
      have hr' : r u v * -(B v u : ℚ) = B u v := by
        simp only [r]
        field_simp
      rw [← ih, ← hr']
      ring
  have hclosed : ∀ {u : ι} (p : G.Walk u u), w p = 1 := fun {u} p => by
    have h1 : ∏ t ∈ range p.length, (B (p.getVert t) (p.getVert (t + 1)) : ℚ) ≠ 0 :=
      prod_ne_zero_iff.2 fun t ht => by
        exact_mod_cast p.adj_getVert_succ (mem_range.1 ht)
    have h2 : ∏ t ∈ range p.length, (B (p.getVert t) (p.getVert (t + 1)) : ℚ) =
        ∏ t ∈ range p.length, (-B (p.getVert (t + 1)) (p.getVert t) : ℚ) := by
      rcases Nat.eq_zero_or_pos p.length with h0 | h0
      · rw [h0, range_zero, prod_empty, prod_empty]
      · obtain ⟨m, hm⟩ : ∃ m, p.length = m + 1 := ⟨p.length - 1, by omega⟩
        have h3 := h m p.getVert
        have h4 : p.getVert (m + 1) = p.getVert 0 := by
          rw [← hm, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
        rw [cycleProduct, cycleProduct, ← h4, ← prod_range_succ,
          ← prod_range_succ fun t => (-B.transpose) (p.getVert t) (p.getVert (t + 1)), ← hm] at h3
        exact_mod_cast h3
    have h3 := hvert p
    rw [← h2] at h3
    exact mul_right_cancel₀ h1 (h3.trans (one_mul _).symm)
  -- the product of the weights on a walk from a chosen place of the component
  have hD : ∀ i, ∃ x : ℚ, 0 < x ∧
      ∀ p : G.Walk (G.connectedComponentMk i).out i, w p = x := fun i => by
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk i))
    refine ⟨w p, hpos p, fun q => mul_right_cancel₀ (hpos q.reverse).ne' ?_⟩
    rw [← happ, ← happ, hclosed, hclosed]
  choose D hD0 hD using hD
  have hstep : ∀ i j, B i j ≠ 0 → D i * r i j = D j := fun i j hij => by
    have hj := hD j
    have e : G.Adj i j := hij
    rw [← SimpleGraph.ConnectedComponent.sound e.reachable] at hj
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk i))
    rw [← hD i p, ← hj (p.append (.cons e .nil)), happ, hcons]
    exact congrArg _ (mul_one _).symm
  -- a common denominator
  obtain ⟨d, hd⟩ : ∃ d : ι → ℤ, ∀ i, (d i : ℚ) = D i * ∏ k, ((D k).den : ℚ) :=
    ⟨fun i => (D i).num * ∏ k ∈ univ.erase i, ((D k).den : ℤ), fun i => by
      rw [← mul_prod_erase univ _ (mem_univ i), ← mul_assoc, Rat.mul_den_eq_num]
      push_cast
      rfl⟩
  have hN : (0 : ℚ) < ∏ k, ((D k).den : ℚ) := prod_pos fun k _ => by exact_mod_cast (D k).den_pos
  refine ⟨d, fun i => ?_, fun i j => ?_⟩
  · have := mul_pos (hD0 i) hN
    rw [← hd] at this
    exact_mod_cast this
  · by_cases hij : B i j = 0
    · rw [hij, hB.eq_zero hij, mul_zero, mul_zero, neg_zero]
    · have hji : (B j i : ℚ) ≠ 0 := by
        exact_mod_cast fun h' => hij (hB.eq_zero h')
      have h1 : (d i : ℚ) * B i j = -(d j * B j i) := by
        rw [hd, hd, ← hstep i j hij]
        simp only [r]
        field_simp
      exact_mod_cast h1

section

variable [DecidableEq ι]

/-- Matrix mutation commutes with the passage to the negative transpose. -/
theorem matrixMutation_neg_transpose (B : Matrix ι ι ℤ) (k : ι) :
    matrixMutation id (-B.transpose) k = -(matrixMutation id B k).transpose := by
  ext i j
  rw [Matrix.neg_apply, Matrix.transpose_apply]
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j h, matrixMutation_of_eq id B k j i h.symm,
      Matrix.neg_apply, Matrix.transpose_apply]
  · rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2, matrixMutation_of_ne id B k j i h.2 h.1]
    simp only [Matrix.neg_apply, Matrix.transpose_apply, id, neg_neg]
    ring

variable {M : Matrix ι ι ℤ} {f : ℕ → ι} {N : ℕ} (hN : 2 ≤ N) (ha : f N ≠ f (N + 1))
  (hc : f 0 ≠ f (N + 1)) (hne : ∀ t, 1 ≤ t → t < N → f t ≠ f (N + 1))
  (h1 : ∀ t, 1 ≤ t → t < N → M (f t) (f (N + 1)) = 0)
  (h2 : ∀ t, 1 ≤ t → t < N → M (f (N + 1)) (f t) = 0)

include hN ha hc hne h1 h2

/-- A mutation at the last place of a path changes no entry between two other places in a row, if
this place has no chords. -/
theorem matrixMutation_apply_succ {t : ℕ} (ht : t < N) :
    matrixMutation id M (f (N + 1)) (f t) (f (t + 1)) = M (f t) (f (t + 1)) := by
  have h3 : f t ≠ f (N + 1) := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    exacts [hc, hne t h ht]
  have h4 : f (t + 1) ≠ f (N + 1) := by
    rcases (Nat.succ_le_of_lt ht).eq_or_lt with h | h
    · rw [← h] at ha ⊢
      exact ha
    · exact hne _ (by omega) h
  rw [matrixMutation_of_ne id M _ _ _ h3 h4]
  rcases Nat.eq_zero_or_pos t with rfl | h
  · rw [id, h2 _ le_rfl (by omega), mul_zero, neg_zero, max_self, mul_zero, add_zero, add_zero]
  · rw [h1 t h ht, max_self, zero_mul, zero_mul, add_zero, add_zero]

/-- The product round the path does not change in this mutation. -/
theorem cycleProduct_matrixMutation :
    cycleProduct (matrixMutation id M (f (N + 1))) f (N + 1) = cycleProduct M f (N + 1) := by
  rw [cycleProduct, cycleProduct, prod_range_succ, prod_range_succ,
    matrixMutation_of_eq id M (f (N + 1)) (f N) (f (N + 1)) (Or.inr rfl),
    matrixMutation_of_eq id M (f (N + 1)) (f (N + 1)) (f 0) (Or.inl rfl),
    prod_congr rfl fun t ht =>
      matrixMutation_apply_succ hN ha hc hne h1 h2 (mem_range.1 ht)]
  ring

/-- The product round the path without its last place after this mutation. -/
theorem cycleProduct_matrixMutation_of_pos {s : ℤ}
    (hs : max (M (f N) (f (N + 1))) 0 * M (f (N + 1)) (f 0) +
      M (f N) (f (N + 1)) * max (-M (f (N + 1)) (f 0)) 0 =
        s * (M (f N) (f (N + 1)) * M (f (N + 1)) (f 0))) :
    cycleProduct (matrixMutation id M (f (N + 1))) f N =
      cycleProduct M f N + s * cycleProduct M f (N + 1) := by
  rw [cycleProduct, cycleProduct, cycleProduct, prod_range_succ,
    matrixMutation_of_ne id M (f (N + 1)) (f N) (f 0) ha hc, id, add_assoc, hs,
    prod_congr rfl fun t ht =>
      matrixMutation_apply_succ hN ha hc hne h1 h2 (mem_range.1 ht)]
  ring

end

variable [DecidableEq ι] {𝓑 : Set (Matrix ι ι ℤ)}
  (hmut : ∀ B ∈ 𝓑, ∀ k, matrixMutation id B k ∈ 𝓑) (hsign : ∀ B ∈ 𝓑, IsSignSkewSymmetric B)
  (hle : ∀ B ∈ 𝓑, ∀ i j, |B i j * B j i| ≤ 3)

include hmut hsign hle

/-- The three edges of a triangle are oriented in a cyclic way. -/
theorem not_pos_of_twoFinite {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) {i j k : ι}
    (hij : 0 < B i j) (hik : 0 < B i k) (hkj : 0 < B k j) : False := by
  have hki : i ≠ k := fun e => by
    subst e
    exact absurd ((hsign B hB).apply_self i) hik.ne'
  have hjk' : j ≠ k := fun e => by
    subst e
    exact absurd ((hsign B hB).apply_self j) hkj.ne'
  have h1 := matrixMutation_of_ne id B k i j hki hjk'
  have h2 := matrixMutation_of_ne id B k j i hjk' hki
  have hji := (hsign B hB).neg_of_pos hij
  have hki' := (hsign B hB).neg_of_pos hik
  have hjk := (hsign B hB).neg_of_pos hkj
  rw [id, max_eq_left hik.le, max_eq_right (by omega), mul_zero, add_zero] at h1
  rw [id, max_eq_right hjk.le, max_eq_left (by omega), zero_mul, add_zero] at h2
  have h3 := hle _ (hmut B hB k) i j
  rw [h1, h2] at h3
  have h4 : 2 ≤ B i j + B i k * B k j := by nlinarith
  have h5 : B j i + B j k * -B k i ≤ -2 := by nlinarith
  have h6 := (abs_le.1 h3).1
  nlinarith

/-- After a mutation at a corner of an oriented triangle the opposite edge has vanished or has
changed its direction. -/
theorem eq_or_lt_of_twoFinite {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) {i j k : ι} (hij : 0 < B i j)
    (hjk : 0 < B j k) :
    B i j * B j k = -B i k ∧ B k j * B j i = B k i ∨
      -B i k < B i j * B j k ∧ B k i < B k j * B j i := by
  have h1 : i ≠ j := fun e => by
    subst e
    exact absurd ((hsign B hB).apply_self i) hij.ne'
  have h2 : k ≠ j := fun e => by
    subst e
    exact absurd ((hsign B hB).apply_self k) hjk.ne'
  have hji := (hsign B hB).neg_of_pos hij
  have hkj := (hsign B hB).neg_of_pos hjk
  have h3 := matrixMutation_of_ne id B j i k h1 h2
  have h4 := matrixMutation_of_ne id B j k i h2 h1
  rw [id, max_eq_left hij.le, max_eq_right (by omega), mul_zero, add_zero] at h3
  rw [id, max_eq_right hkj.le, max_eq_left (by omega), zero_mul, add_zero] at h4
  have h5 := matrixMutation_of_eq id B j k j (Or.inr rfl)
  have h6 := matrixMutation_of_eq id B j j i (Or.inl rfl)
  have h7 : ¬ 0 < matrixMutation id B j k i := fun h7 =>
    not_pos_of_twoFinite hmut hsign hle (hmut B hB j) h7 (by rw [h5]; omega) (by rw [h6]; omega)
  rcases hsign _ (hmut B hB j) i k with h | h
  · rw [h3, h4] at h
    exact Or.inl ⟨by linarith [h.1], by linarith [h.2]⟩
  · right
    rcases lt_or_ge 0 (matrixMutation id B j i k) with h8 | h8
    · have h9 := (hsign _ (hmut B hB j)).neg_of_pos h8
      rw [h3] at h8
      rw [h4] at h9
      constructor <;> linarith
    · exact absurd h (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos h8 (not_lt.1 h7)))

/-- The products of the entries round an oriented triangle, in both directions. -/
theorem mul_mul_of_pos_of_twoFinite {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) {i j k : ι} (hij : 0 < B i j)
    (hjk : 0 < B j k) (hki : 0 < B k i) :
    B i j * B j k * B k i = -(B j i * B k j * B i k) := by
  rcases eq_or_lt_of_twoFinite hmut hsign hle hB hij hjk with ⟨h, h'⟩ | ⟨h1, h1'⟩
  · linear_combination B k i * h + B i k * h'
  rcases eq_or_lt_of_twoFinite hmut hsign hle hB hjk hki with ⟨h, h'⟩ | ⟨h2, h2'⟩
  · linear_combination B i j * h + B j i * h'
  rcases eq_or_lt_of_twoFinite hmut hsign hle hB hki hij with ⟨h, h'⟩ | ⟨h3, h3'⟩
  · linear_combination B j k * h + B k j * h'
  have hji := (hsign B hB).neg_of_pos hij
  have hkj := (hsign B hB).neg_of_pos hjk
  have hik := (hsign B hB).neg_of_pos hki
  have hor : ∀ {x y}, 0 < B x y → B x y = 1 ∨ B y x = -1 := fun {x y} h => by
    have h4 := (hsign B hB).neg_of_pos h
    have h5 := (abs_le.1 (hle B hB x y)).1
    by_contra hc
    rw [not_or] at hc
    have h6 : 2 ≤ B x y := by omega
    have h7 : B y x ≤ -2 := by omega
    nlinarith
  exfalso
  rcases hor hij with e1 | e1 <;> rcases hor hjk with e2 | e2 <;> rcases hor hki with e3 | e3 <;>
    simp only [e1, e2, e3] at * <;> omega

/-- The products of the entries round a triangle, in both directions. -/
theorem mul_mul_of_twoFinite {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) (i j k : ι) :
    B i j * B j k * B k i = -(B j i * B k j * B i k) := by
  have hpos : ∀ {x y}, B x y < 0 → 0 < B y x := (hsign B hB).pos_of_neg
  have hzero : ∀ {x y}, B x y = 0 → B y x = 0 := (hsign B hB).eq_zero
  have key : ∀ i j k, 0 < B i j → B i j * B j k * B k i = -(B j i * B k j * B i k) := by
    intro i j k hij
    rcases lt_trichotomy (B j k) 0 with h1 | h1 | h1
    · rcases lt_trichotomy (B k i) 0 with h2 | h2 | h2
      · exact (not_pos_of_twoFinite hmut hsign hle hB hij (hpos h2) (hpos h1)).elim
      · rw [h2, hzero h2, mul_zero, mul_zero, neg_zero]
      · exact (not_pos_of_twoFinite hmut hsign hle hB (hpos h1) h2 hij).elim
    · rw [h1, hzero h1, mul_zero, mul_zero, zero_mul, zero_mul, neg_zero]
    · rcases lt_trichotomy (B k i) 0 with h2 | h2 | h2
      · exact (not_pos_of_twoFinite hmut hsign hle hB (hpos h2) hij h1).elim
      · rw [h2, hzero h2, mul_zero, mul_zero, neg_zero]
      · exact mul_mul_of_pos_of_twoFinite hmut hsign hle hB hij h1 h2
  rcases lt_trichotomy (B i j) 0 with h | h | h
  · linear_combination key j i k (hpos h)
  · rw [h, hzero h, zero_mul, zero_mul, zero_mul, zero_mul, neg_zero]
  · exact key i j k h

omit hmut hle in
/-- Two products round a closed path agree if there is a chord from its last place, or if the path
comes twice through this place. -/
theorem cycleProduct_eq_of_chord {N : ℕ}
    (ih : ∀ m ≤ N, ∀ B ∈ 𝓑, ∀ f, cycleProduct B f m = cycleProduct (-B.transpose) f m)
    {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) (f : ℕ → ι) {j : ℕ} (h1 : 1 ≤ j) (h2 : j < N)
    (h : f j = f (N + 1) ∨ B (f j) (f (N + 1)) ≠ 0) :
    cycleProduct B f (N + 1) = cycleProduct (-B.transpose) f (N + 1) := by
  by_cases he : f j = f (N + 1)
  · obtain ⟨k, hk⟩ : ∃ k, N + 1 = j + (k + 1) := ⟨N - j, by omega⟩
    rw [hk] at he ⊢
    rw [cycleProduct_split B he.symm, cycleProduct_split _ he.symm, ih j h2.le B hB,
      ih k (by omega) B hB]
  · have h3 := h.resolve_left he
    have h4 : B (f (N + 1)) (f j) ≠ 0 := fun h4 => by
      rcases hsign B hB (f j) (f (N + 1)) with h5 | h5
      · exact h3 h5.1
      · rw [h4, mul_zero] at h5
        exact lt_irrefl _ h5
    obtain ⟨k, hk⟩ : ∃ k, N + 1 = j + k := ⟨N + 1 - j, by omega⟩
    rw [hk] at h3 h4 ⊢
    have h5 := cycleProduct_chord B f j k
    have h6 := cycleProduct_chord (-B.transpose) f j k
    rw [ih (j + 1) (by omega) B hB, ih k (by omega) B hB, ← h6] at h5
    simp only [Matrix.neg_apply, Matrix.transpose_apply, neg_mul_neg] at h5
    rw [mul_comm (B (f (j + k)) (f j))] at h5
    exact mul_right_cancel₀ (mul_ne_zero h3 h4) h5

omit hle in
/-- The same if the path runs through its last place in one direction. -/
theorem cycleProduct_eq_of_pos {N : ℕ} (hN : 2 ≤ N)
    (ih : ∀ m ≤ N, ∀ B ∈ 𝓑, ∀ f, cycleProduct B f m = cycleProduct (-B.transpose) f m)
    {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) (f : ℕ → ι)
    (h : 0 < B (f N) (f (N + 1)) * B (f (N + 1)) (f 0)) :
    cycleProduct B f (N + 1) = cycleProduct (-B.transpose) f (N + 1) := by
  by_cases hch : ∃ j, 1 ≤ j ∧ j < N ∧ (f j = f (N + 1) ∨ B (f j) (f (N + 1)) ≠ 0)
  · obtain ⟨j, h1, h2, h3⟩ := hch
    exact cycleProduct_eq_of_chord hsign ih hB f h1 h2 h3
  have hne : ∀ t, 1 ≤ t → t < N → f t ≠ f (N + 1) := fun t h1 h2 h3 =>
    hch ⟨t, h1, h2, Or.inl h3⟩
  have h1 : ∀ t, 1 ≤ t → t < N → B (f t) (f (N + 1)) = 0 := fun t h1 h2 =>
    by_contra fun h3 => hch ⟨t, h1, h2, Or.inr h3⟩
  have h2 : ∀ t, 1 ≤ t → t < N → B (f (N + 1)) (f t) = 0 := fun t h3 h4 =>
    (hsign B hB).eq_zero (h1 t h3 h4)
  have ha : f N ≠ f (N + 1) := fun e => by
    rw [e, (hsign B hB).apply_self, zero_mul] at h
    exact lt_irrefl _ h
  have hc : f 0 ≠ f (N + 1) := fun e => by
    rw [e, (hsign B hB).apply_self, mul_zero] at h
    exact lt_irrefl _ h
  have key : ∀ s : ℤ, s ≠ 0 →
      (∀ M, (M = B ∨ M = -B.transpose) → max (M (f N) (f (N + 1))) 0 * M (f (N + 1)) (f 0) +
        M (f N) (f (N + 1)) * max (-M (f (N + 1)) (f 0)) 0 =
          s * (M (f N) (f (N + 1)) * M (f (N + 1)) (f 0))) →
      cycleProduct B f (N + 1) = cycleProduct (-B.transpose) f (N + 1) := fun s hs hM => by
    have h3 := cycleProduct_matrixMutation_of_pos hN ha hc hne h1 h2 (hM B (Or.inl rfl))
    have h4 := cycleProduct_matrixMutation_of_pos (M := -B.transpose) hN ha hc hne
      (fun t h3 h4 => by rw [Matrix.neg_apply, Matrix.transpose_apply, h2 t h3 h4, neg_zero])
      (fun t h3 h4 => by rw [Matrix.neg_apply, Matrix.transpose_apply, h1 t h3 h4, neg_zero])
      (hM _ (Or.inr rfl))
    rw [matrixMutation_neg_transpose, ← ih N le_rfl _ (hmut B hB _), ← ih N le_rfl B hB, h3] at h4
    exact mul_left_cancel₀ hs (add_left_cancel h4)
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · have h5 := (hsign B hB).neg_of_pos h3
    have h6 := (hsign B hB).neg_of_pos h4
    refine key 1 one_ne_zero ?_
    rintro M (rfl | rfl)
    · rw [max_eq_left h3.le, max_eq_right (by omega)]
      ring
    · simp only [Matrix.neg_apply, Matrix.transpose_apply]
      rw [max_eq_left (by omega), max_eq_right (by omega)]
      ring
  · have h5 := (hsign B hB).pos_of_neg h3
    have h6 := (hsign B hB).pos_of_neg h4
    refine key (-1) (by norm_num) ?_
    rintro M (rfl | rfl)
    · rw [max_eq_right h3.le, max_eq_left (by omega)]
      ring
    · simp only [Matrix.neg_apply, Matrix.transpose_apply]
      rw [max_eq_right (by omega), max_eq_left (by omega)]
      ring

/-- **The products round a closed path in both directions agree** for the matrices of a family that
is closed under mutation. -/
theorem cycleProduct_eq_of_twoFinite (m : ℕ) {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) (f : ℕ → ι) :
    cycleProduct B f m = cycleProduct (-B.transpose) f m := by
  induction m using Nat.strong_induction_on generalizing B f with
  | _ m ih =>
  rcases m with _ | _ | _ | m
  · simp [cycleProduct, (hsign B hB).apply_self]
  · simp [cycleProduct, mul_comm]
  · have := mul_mul_of_twoFinite hmut hsign hle hB (f 0) (f 1) (f 2)
    simp only [cycleProduct, prod_range_succ, range_zero, prod_empty, Matrix.neg_apply,
      Matrix.transpose_apply]
    linear_combination this
  have ih' : ∀ k ≤ m + 2, ∀ B ∈ 𝓑, ∀ f, cycleProduct B f k = cycleProduct (-B.transpose) f k :=
    fun k hk B hB f => ih k (by omega) hB f
  let g : ℕ → ι := fun t => if t ≤ m + 2 then f (t + 1) else f 0
  have hg : ∀ t ≤ m + 2, g t = f (t + 1) := fun t ht => if_pos ht
  have hg' : g (m + 2 + 1) = f 0 := if_neg (by omega)
  -- the case of a path that runs through its first place in one direction
  have hpos : ∀ B ∈ 𝓑, 0 < B (f (m + 2 + 1)) (f 0) * B (f 0) (f 1) →
      cycleProduct B f (m + 2 + 1) = cycleProduct (-B.transpose) f (m + 2 + 1) := fun B hB h => by
    rw [← cycleProduct_rotate B hg hg', ← cycleProduct_rotate (-B.transpose) hg hg']
    refine cycleProduct_eq_of_pos hmut hsign (Nat.le_add_left 2 m) ih' hB g ?_
    rwa [hg _ le_rfl, hg', hg 0 (Nat.zero_le _)]
  rcases lt_trichotomy (B (f (m + 2 + 1)) (f 0) * B (f 0) (f 1)) 0 with h | h | h
  · by_cases hch : ∃ j, 1 ≤ j ∧ j < m + 2 ∧ (f j = f (m + 2 + 1) ∨ B (f j) (f (m + 2 + 1)) ≠ 0)
    · obtain ⟨j, h1, h2, h3⟩ := hch
      exact cycleProduct_eq_of_chord hsign ih' hB f h1 h2 h3
    by_cases ha0 : B (f (m + 2)) (f (m + 2 + 1)) = 0
    · have h' := (hsign B hB).eq_zero ha0
      have h0 : m + 2 ∈ range (m + 2 + 1) := mem_range.2 (by omega)
      rw [cycleProduct, cycleProduct, prod_eq_zero h0 ha0, prod_eq_zero h0 (by
        rw [Matrix.neg_apply, Matrix.transpose_apply, h', neg_zero]), zero_mul, zero_mul]
    have hne : ∀ t, 1 ≤ t → t < m + 2 → f t ≠ f (m + 2 + 1) := fun t h1 h2 h3 =>
      hch ⟨t, h1, h2, Or.inl h3⟩
    have h1 : ∀ t, 1 ≤ t → t < m + 2 → B (f t) (f (m + 2 + 1)) = 0 := fun t h1 h2 =>
      by_contra fun h3 => hch ⟨t, h1, h2, Or.inr h3⟩
    have h2 : ∀ t, 1 ≤ t → t < m + 2 → B (f (m + 2 + 1)) (f t) = 0 := fun t h3 h4 =>
      (hsign B hB).eq_zero (h1 t h3 h4)
    have ha : f (m + 2) ≠ f (m + 2 + 1) := fun e =>
      ha0 (by rw [e, (hsign B hB).apply_self])
    have hc : f 0 ≠ f (m + 2 + 1) := fun e => by
      rw [e, (hsign B hB).apply_self, zero_mul] at h
      exact lt_irrefl _ h
    -- a mutation at the last place turns one of the two edges at the first place round
    have h3 := hpos _ (hmut B hB (f (m + 2 + 1))) (by
      rw [matrixMutation_of_eq id B (f (m + 2 + 1)) (f (m + 2 + 1)) (f 0) (Or.inl rfl),
        matrixMutation_apply_succ (by omega) ha hc hne h1 h2 (by omega)]
      linarith)
    rw [← matrixMutation_neg_transpose, cycleProduct_matrixMutation (by omega) ha hc hne h1 h2,
      cycleProduct_matrixMutation (by omega) ha hc hne
        (fun t h3 h4 => by rw [Matrix.neg_apply, Matrix.transpose_apply, h2 t h3 h4, neg_zero])
        fun t h3 h4 => by rw [Matrix.neg_apply, Matrix.transpose_apply, h1 t h3 h4, neg_zero]] at h3
    exact h3
  · rcases mul_eq_zero.1 h with h | h
    · have h' := (hsign B hB).eq_zero h
      rw [cycleProduct, cycleProduct, h, Matrix.neg_apply, Matrix.transpose_apply, h', mul_zero,
        neg_zero, mul_zero]
    · have h' := (hsign B hB).eq_zero h
      have h0 : 0 ∈ range (m + 2 + 1) := mem_range.2 (by omega)
      rw [cycleProduct, cycleProduct, prod_eq_zero h0 h, prod_eq_zero h0 (by
        rw [Matrix.neg_apply, Matrix.transpose_apply, h', neg_zero]), zero_mul, zero_mul]
  · exact hpos B hB h

/-- **Two-finite matrices are skew-symmetrizable.** -/
theorem isSkewSymmetrizable_of_twoFinite [Fintype ι] {B : Matrix ι ι ℤ} (hB : B ∈ 𝓑) :
    B.IsSkewSymmetrizable :=
  isSkewSymmetrizable_of_cycleProduct (hsign B hB) fun m f =>
    cycleProduct_eq_of_twoFinite hmut hsign hle m hB f

end Cluster
