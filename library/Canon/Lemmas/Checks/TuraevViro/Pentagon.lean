/-
The identities of the moves for the weights of all colours.
-/
import Canon.Lemmas.Checks.TuraevViro.PentagonOne
import Mathlib.Algebra.Field.GeomSum

/-!
# The identity of Biedenharn and Elliott

The identity of the pentagon with an edge of colour `1` gives the one for every colour by induction:
a sixth vertex, joined to the vertex `4` by an edge of colour `1`, carries it from two colours of
the edge `04` to the next one.  It follows that `6j`-symbols are orthogonal, how two colours fuse,
and that a new vertex in a tetrahedron changes its weight by a constant factor.

## Main results

* `Checks.TuraevViroMoves.isPentagon`: the identity of Biedenharn and Elliott.
* `Checks.TuraevViroMoves.sum_tetra_sq`: orthogonality.
* `Checks.TuraevViroMoves.sum_newVertex`: a new vertex.
* `Checks.TuraevViroMoves.sum_loop_sq`: the factor of a new vertex.
-/

namespace Checks.TuraevViroMoves

open QuantumGroup _root_.TuraevViro Finset

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

/-- The weight of the colour `m` of a diagonal in the cone over a pentagon. -/
def coneWeight (A : Kˣ) (r u w u' w' n c d m : ℕ) : K :=
  loop A m * (tri A r n 1 m * tri A r u u' m * tri A r w w' m) *
    (tetra A r c n u m u' 1 * tetra A r d n w m w' 1)

/-- The two sides of the identity of the pentagon agree after the sum over a diagonal. -/
theorem sum_coneWeight_mul {n : ℕ} (h₁ : IsPentagon A r 1) (hn : IsPentagon A r n)
    (u w y p a b u' w' c d : ℕ) :
    ∑ m ∈ range (r - 1), coneWeight A r u w u' w' n c d m *
        ∑ x ∈ range (r - 1), summand A r u w y p a b u' w' m x =
      ∑ m ∈ range (r - 1), coneWeight A r u w u' w' n c d m *
        (tetra A r u w y b a p * tetra A r u w y w' u' m * tri A r u w y) := by
  let F (x q : ℕ) : K := loop A x * loop A q * (tri A r x 1 q * tri A r p n q * tri A r a c q) *
    (tri A r a u' x * tri A r b w' x * tetra A r y a b x w' u') *
    (tetra A r u' x a q c 1 * tetra A r u p a q c n) *
    (tetra A r q d b w p n * tetra A r q d b w' x 1 * tri A r q d b)
  trans ∑ x ∈ range (r - 1), ∑ q ∈ range (r - 1), F x q
  · have e₁ (m x : ℕ) : coneWeight A r u w u' w' n c d m * summand A r u w y p a b u' w' m x =
        ∑ q ∈ range (r - 1), loop A m * loop A x * (tri A r n 1 m * tri A r w w' m) *
          tetra A r d n w m w' 1 * (tetra A r w p b x w' m * tetra A r y a b x w' u' *
            (tri A r p m x * tri A r a u' x * tri A r b w' x)) *
          summand A r m u' u x p a n c 1 q := by
      rw [← mul_sum, h₁, coneWeight, summand,
        (by rw [tetra_swap12, tetra_swap03] : tetra A r c n u m u' 1 = tetra A r m u' u c n 1),
        (by rw [tetra_swap01, tetra_swap03, tetra_swap23] :
          tetra A r u p a x u' m = tetra A r m u' u a p x),
        (by rw [tri_rotate, tri_swap] : tri A r u u' m = tri A r m u' u)]
      ring
    simp only [mul_sum, e₁]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun q _ => ?_
    rw [show F x q = loop A x * loop A q * (tri A r x 1 q * tri A r p n q * tri A r a c q) *
      (tri A r a u' x * tri A r b w' x * tetra A r y a b x w' u') *
      (tetra A r u' x a q c 1 * tetra A r u p a q c n) *
      ∑ m ∈ range (r - 1), summand A r q d b n p w x w' 1 m by rw [h₁], mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [summand, summand,
      (by rw [tetra_swap12, tetra_swap03] : tetra A r m x p q n 1 = tetra A r q n p m x 1),
      (by rw [tetra_swap01, tetra_swap12, tetra_swap01] :
        tetra A r w p b x w' m = tetra A r b p w m w' x),
      (by rw [tri_rotate, tri_rotate, tri_swap, tri_rotate, tri_rotate] :
        tri A r p m x = tri A r p x m)]
    ring
  · trans (∑ q ∈ range (r - 1), summand A r u w y p a b c d n q) *
      (tetra A r c d y w' u' 1 * tri A r c d y)
    · rw [sum_comm, sum_mul]
      refine sum_congr rfl fun q _ => ?_
      trans loop A q * (tetra A r u p a q c n * tetra A r w p b q d n *
        (tri A r p n q * tri A r a c q * tri A r b d q)) *
          ∑ x ∈ range (r - 1), summand A r c d y q a b u' w' 1 x
      · rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        dsimp only [F]
        rw [summand,
          (by rw [tetra_swap03] : tetra A r u' x a q c 1 = tetra A r c q a x u' 1),
          (by rw [tetra_swap12, tetra_swap03] : tetra A r q d b w p n = tetra A r w p b q d n),
          (by rw [tetra_swap12] : tetra A r q d b w' x 1 = tetra A r d q b x w' 1),
          (by rw [tri_rotate, tri_swap] : tri A r x 1 q = tri A r q 1 x),
          (by rw [tri_rotate, tri_swap] : tri A r q d b = tri A r b d q)]
        ring
      · rw [h₁, summand, (by rw [tetra_swap01, tetra_swap03, tetra_swap23] :
          tetra A r y a b q d c = tetra A r c d y b a q)]
        ring
    · trans tetra A r u w y b a p * tri A r u w y *
        ∑ m ∈ range (r - 1), summand A r c d y n u w u' w' 1 m
      · rw [hn, h₁, (by rw [tetra_swap03] : tetra A r c d y w u n = tetra A r u w y d c n)]
        ring
      · rw [mul_sum]
        refine sum_congr rfl fun m _ => ?_
        rw [summand, coneWeight, (by rw [tetra_swap01, tetra_swap12] :
          tetra A r u w y w' u' m = tetra A r y u w m w' u')]
        ring

variable (hq : QIntNeZero (K := K) (A ^ 2) r)

include hq

/-- The weight of an edge does not vanish. -/
theorem loop_ne_zero {a : ℕ} (ha : a + 2 ≤ r) : loop A a ≠ (0 : K) :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (by exact_mod_cast hq (a + 1) (by omega) (by omega))

/-- The weight of an admissible triangle does not vanish. -/
theorem tri_ne_zero {a b c : ℕ} (h : Admissible r a b c) : tri A r a b c ≠ (0 : K) := by
  have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
  rw [tri, if_pos h, faceSymbol]
  obtain ⟨h1, h2, h3, -, -, -, -, h4⟩ := h
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ (e _ ?_)) (e _ ?_)) (e _ ?_))
    (e _ ?_)
  · exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
  all_goals omega

/-- A triangle is a face of a tetrahedron with an edge of colour `1` that counts. -/
theorem exists_tetra_ne_zero {n u u' : ℕ} (h : Admissible r u u' (n + 1)) :
    ∃ c, tetra A r c n u (n + 1) u' 1 ≠ (0 : K) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h'
  obtain ⟨s, hs⟩ := h7
  by_cases hu : u = u' + n + 1
  · refine ⟨u' + 1, right_ne_zero_of_mul (a := tri A r n (u' + 1) u) ?_⟩
    rw [tetra_swap12, tri_mul_tetra_add_sub hq (s := s) ⟨by omega, by omega, h1, by omega, by omega,
      by omega, ⟨s, by omega⟩, by omega⟩ h.swap_right (by omega)]
    obtain ⟨t, rfl⟩ : ∃ t, s = n + t := ⟨s - n, by omega⟩
    rw [Nat.cast_add, add_sub_cancel_left]
    exact hq t (by omega) (by omega)
  · obtain ⟨c, rfl⟩ : ∃ c, u' = c + 1 := ⟨u' - 1, by omega⟩
    refine ⟨c, right_ne_zero_of_mul (a := tri A r c n u) ?_⟩
    obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
    rw [tri_mul_tetra_add_add hq (s := t) ⟨by omega, by omega, h1, by omega, by omega,
      by omega, ⟨t, by omega⟩, by omega⟩ h (by omega)]
    exact neg_ne_zero.2 (by exact_mod_cast hq (t + 2) (by omega) (by omega))

/-- The identity of the pentagon passes from two colours to the next one. -/
theorem isPentagon_succ {n : ℕ} (h₁ : IsPentagon A r 1) (hn : IsPentagon A r n)
    (hm : ∀ m, m + 1 = n → IsPentagon A r m) : IsPentagon A r (n + 1) := by
  intro u w y p a b u' w'
  by_cases H : Admissible r u u' (n + 1) ∧ Admissible r w w' (n + 1)
  swap
  · rw [sum_eq_zero fun x _ => ?_]
    · by_contra h
      have h := admissible_of_tetra_ne_zero (mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (Ne.symm h)).1).2
      exact H ⟨h.2.1, h.2.2.1⟩
    · by_contra h
      simp only [summand, mul_ne_zero_iff] at h
      exact H ⟨(admissible_of_tetra_ne_zero h.2.1.1.1).2.1,
        (admissible_of_tetra_ne_zero h.2.1.1.2).2.1⟩
  obtain ⟨hu, hw⟩ := H
  obtain ⟨c, hc⟩ := exists_tetra_ne_zero hq hu
  obtain ⟨d, hd⟩ := exists_tetra_ne_zero hq hw
  have h := sum_coneWeight_mul h₁ hn u w y p a b u' w' c d
  rw [← sub_eq_zero, ← sum_sub_distrib, sum_eq_single (n + 1), ← mul_sub] at h
  · refine sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left ?_)
    have := hu.2.2.1
    refine mul_ne_zero (mul_ne_zero (loop_ne_zero hq this) (mul_ne_zero (mul_ne_zero
      (tri_ne_zero hq ?_) (tri_ne_zero hq hu)) (tri_ne_zero hq hw))) (mul_ne_zero hc hd)
    exact ⟨by omega, by omega, this, by omega, by omega, by omega, ⟨n + 1, by omega⟩, by omega⟩
  · intro m _ h'
    by_cases hm' : m + 1 = n
    · rw [hm m hm', sub_self]
    · have h0 : tri A r n 1 m = 0 := by
        refine if_neg fun ⟨_, _, _, i, j, k, l, _⟩ => ?_
        rw [Nat.even_iff] at l
        omega
      simp only [coneWeight, h0, zero_mul, mul_zero, sub_self]
  · intro h'
    have := hu.2.2.1
    exact absurd (mem_range.2 (by omega)) h'

/-- A tetrahedron with an edge of colour `0` is a triangle. -/
theorem tri_mul_tetra_zero {u p a : ℕ} (h : Admissible r u p a) :
    tri A r u p a * tetra A r u p a p u 0 = 1 := by
  obtain ⟨α, β, γ, rfl, rfl, rfl⟩ : ∃ α β γ, u = α + β ∧ p = α + γ ∧ a = β + γ := by
    obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
    exact ⟨s - a, s - p, s - u, by omega, by omega, by omega⟩
  have hr := h.2.2.2.2.2.2.2
  rw [tri, if_pos h, tetra, if_pos, faceSymbol_eq_of_strands A (α := α) (β := β) (γ := γ) rfl rfl
    rfl, sixJ_eq_of_single A (T₁ := α + β + γ) (T₂ := α + β) (T₃ := α + γ) (T₄ := α + β + γ)
      (Q₁ := α + β + α + γ) (Q₂ := α + β + γ) (Q₃ := α + β + γ) (z := α + β + γ) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  · have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
    rw [show α + β + γ - (α + β) = γ by omega, show α + β + γ - (α + γ) = β by omega, Nat.sub_self,
      show α + β + α + γ - (α + β + γ) = α by omega, qFactorial_zero]
    have h1 := e α (by omega)
    have h2 := e β (by omega)
    have h3 := e γ (by omega)
    have h4 := e (α + β + γ + 1) (by omega)
    have h5 : ((-1) ^ (α + β + γ) * (-1) ^ (α + β + γ) : K) = 1 := by
      rw [← mul_pow]; simp
    field_simp
    linear_combination h5
  · simp only [Admissible, Nat.even_iff] at h ⊢
    omega

/-- A triangle with an edge of colour `0` is a loop. -/
theorem loop_mul_tri_zero {p : ℕ} (h : p + 2 ≤ r) : loop A p * tri A r p 0 p = (1 : K) := by
  have h1 := hq.qFactorial_ne_zero (n := p) (by omega)
  have h2 := hq (p + 1) (by omega) (by omega)
  rw [tri, if_pos ⟨h, by omega, h, by omega, by omega, by omega, ⟨p, by omega⟩, by omega⟩,
    faceSymbol_eq_of_strands A (α := 0) (β := p) (γ := 0) (by ring) (by ring) (by ring), loop,
    qFactorial_zero, show 0 + p + 0 = p by ring, qFactorial_succ]
  push_cast at h2 ⊢
  have h5 : ((-1) ^ p * (-1) ^ p : K) = 1 := by
    rw [← mul_pow]; simp
  field_simp
  linear_combination h5

/-- The identity of the pentagon for a new edge that meets an edge of colour `0`. -/
theorem isPentagon_zero : IsPentagon A r 0 := by
  intro u w y p a b u' w'
  have h0 {i j : ℕ} (h : Admissible r i j 0) : j = i := by
    have := h.2.2.2.2.1
    have := h.2.2.2.2.2.1
    omega
  by_cases H : u' = u ∧ w' = w ∧ Admissible r u p a ∧ Admissible r w p b
  swap
  · rw [sum_eq_zero fun x _ => ?_]
    · by_contra h
      have h := mul_ne_zero_iff.1 (mul_ne_zero_iff.1 (Ne.symm h)).1
      have h1 := admissible_of_tetra_ne_zero h.1
      have h2 := admissible_of_tetra_ne_zero h.2
      exact H ⟨h0 h2.2.1, h0 h2.2.2.1, h1.2.1.swap_right, h1.2.2.1.swap_right⟩
    · by_contra h
      simp only [summand, mul_ne_zero_iff] at h
      have h1 := admissible_of_tetra_ne_zero h.2.1.1.1
      have h2 := admissible_of_tetra_ne_zero h.2.1.1.2
      exact H ⟨h0 h1.2.1, h0 h2.2.1, h1.1, h2.1⟩
  obtain ⟨rfl, rfl, hu, hw⟩ := H
  rw [sum_eq_single p]
  · trans tetra A r u' w' y b a p
    · trans tetra A r u' w' y b a p * (loop A p * tri A r p 0 p) *
        (tri A r u' p a * tetra A r u' p a p u' 0) * (tri A r w' p b * tetra A r w' p b p w' 0)
      · rw [summand, tri_rotate a, tri_rotate b,
          (by rw [tetra_swap01, tetra_swap03, tetra_swap23] :
            tetra A r y a b p w' u' = tetra A r u' w' y b a p)]
        ring
      · rw [loop_mul_tri_zero hq hu.2.1, tri_mul_tetra_zero hq hu, tri_mul_tetra_zero hq hw]
        ring
    · by_cases h : Admissible r u' w' y
      · rw [mul_assoc, mul_comm (tetra A r u' w' y w' u' 0), tri_mul_tetra_zero hq h, mul_one]
      · rw [tetra, if_neg fun h' => h h'.1, zero_mul, zero_mul]
  · intro x _ hx
    by_contra h
    simp only [summand, mul_ne_zero_iff] at h
    exact hx (h0 (admissible_of_tetra_ne_zero h.2.1.1.1).2.2.1)
  · intro h
    have := hu.2.1
    exact absurd (mem_range.2 (by omega)) h

/-- The identity of Biedenharn and Elliott. -/
theorem isPentagon (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) (z : ℕ) :
    IsPentagon A r z := by
  have h₁ := isPentagon_one hq hr0
  induction z using Nat.strong_induction_on with
  | _ z h =>
    obtain _ | _ | z := z
    · exact isPentagon_zero hq
    · exact h₁
    · exact isPentagon_succ hq h₁ (h _ (by omega)) fun m hm => h m (by omega)

/-- The `6j`-symbols with four fixed colours are orthogonal. -/
theorem sum_tetra_sq (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) {a b c a' b' : ℕ}
    (h : Admissible r c a b) (h' : Admissible r c a' b') :
    loop A c * (tri A r c a b * tri A r c a' b') * ∑ x ∈ range (r - 1),
      loop A x * (tetra A r c a b x b' a' ^ 2 * (tri A r a a' x * tri A r b b' x)) = 1 := by
  have e := isPentagon hq hr0 a' 0 c c a a b a' b'
  have hc : tri A r 0 c c = tri A r c 0 c := tri_swap _ _ _
  rw [(by rw [tetra_swap12, tetra_swap23] : tetra A r 0 c c b a a = tetra A r c a b a c 0),
    (by rw [tetra_swap12, tetra_swap23] : tetra A r 0 c c b' a' a' = tetra A r c a' b' a' c 0),
    hc] at e
  rw [sum_congr rfl fun x _ => (?_ : _ = summand A r 0 c c a a b a' b' a' x), e]
  · trans (loop A c * tri A r c 0 c) * (tri A r c a b * tetra A r c a b a c 0) *
      (tri A r c a' b' * tetra A r c a' b' a' c 0)
    · ring
    · rw [loop_mul_tri_zero hq h.1, tri_mul_tetra_zero hq h, tri_mul_tetra_zero hq h', one_mul,
        one_mul]
  · rw [summand,
      (by rw [tetra_swap12, tetra_swap23] : tetra A r 0 a a x a' a' = tetra A r a a' x a' a 0)]
    by_cases hx : Admissible r a a' x
    · linear_combination -(loop A x * tetra A r c a b x b' a' ^ 2 * (tri A r a a' x *
        tri A r b b' x)) * tri_mul_tetra_zero hq hx
    · rw [tri, if_neg hx]
      ring

/-- The weights of the colours that two colours fuse to. -/
theorem sum_loop (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) {a b : ℕ} (ha : a + 2 ≤ r)
    (hb : b + 2 ≤ r) : ∑ x ∈ range (r - 1), (if Admissible r a b x then loop A x else 0) =
      loop A a * (loop A b : K) := by
  have h0 {i : ℕ} (hi : i + 2 ≤ r) : Admissible r 0 i i :=
    ⟨by omega, hi, hi, by omega, by omega, by omega, ⟨i, by omega⟩, by omega⟩
  have h := sum_tetra_sq hq hr0 (h0 ha) (h0 hb)
  have h1 : loop A 0 = (1 : K) := by
    rw [loop, pow_zero, one_mul]
    exact qInt_one _
  have h2 : loop A a * tri A r 0 a a = (1 : K) := by
    rw [tri_swap, loop_mul_tri_zero hq ha]
  have h3 : loop A b * tri A r 0 b b = (1 : K) := by
    rw [tri_swap, loop_mul_tri_zero hq hb]
  rw [sum_congr rfl fun x _ => (?_ : _ = if Admissible r a b x then loop A x else 0), h1] at h
  · set S := ∑ x ∈ range (r - 1), if Admissible r a b x then loop A x else (0 : K)
    linear_combination loop A a * loop A b * h - S * loop A b * tri A r 0 b b * h2 - S * h3
  · rw [(by rw [tetra_swap12, tetra_swap23] : tetra A r 0 a a x b b = tetra A r a b x b a 0)]
    split_ifs with hx
    · linear_combination (loop A x * (tri A r a b x * tetra A r a b x b a 0 + 1)) *
        tri_mul_tetra_zero hq hx
    · rw [tri, if_neg hx]
      ring

/-- A new vertex in a tetrahedron. -/
theorem sum_newVertex (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) (e01 e02 e03 e12 e13 e23 : ℕ) :
    ∑ p ∈ range (r - 1), ∑ q ∈ range (r - 1), ∑ s ∈ range (r - 1), ∑ t ∈ range (r - 1),
      loop A p * loop A q * loop A s * loop A t * (tetra A r e01 e02 e12 s q p *
        tetra A r e01 e03 e13 t q p * tetra A r e02 e03 e23 t s p * tetra A r e12 e13 e23 t s q *
          (tri A r e01 p q * tri A r e02 p s * tri A r e03 p t * tri A r e12 q s * tri A r e13 q t *
            tri A r e23 s t)) =
      (∑ p ∈ range (r - 1), loop A p ^ 2) * tetra A r e01 e02 e12 e23 e13 e03 := by
  set T := tetra A r e01 e02 e12 e23 e13 e03
  -- the sum over the colour of the edge to the vertex `3`
  have e₁ (p q s : ℕ) : ∑ t ∈ range (r - 1), loop A p * loop A q * loop A s * loop A t *
      (tetra A r e01 e02 e12 s q p * tetra A r e01 e03 e13 t q p * tetra A r e02 e03 e23 t s p *
        tetra A r e12 e13 e23 t s q * (tri A r e01 p q * tri A r e02 p s * tri A r e03 p t *
          tri A r e12 q s * tri A r e13 q t * tri A r e23 s t)) =
      loop A p * loop A q * (T * tri A r e01 e02 e12 * tri A r e01 p q) * (loop A s *
        (tetra A r e01 e02 e12 s q p ^ 2 * (tri A r e02 p s * tri A r e12 q s))) := by
    trans loop A p * loop A q * loop A s * tetra A r e01 e02 e12 s q p *
      (tri A r e01 p q * tri A r e02 p s * tri A r e12 q s) *
        ∑ t ∈ range (r - 1), summand A r e01 e02 e12 e03 e13 e23 q s p t
    · rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [summand]
      ring
    · rw [isPentagon hq hr0]
      ring
  simp only [e₁, ← mul_sum]
  by_cases hT : T = 0
  · simp only [hT, zero_mul, mul_zero, sum_const_zero]
  have h := (admissible_of_tetra_ne_zero hT).1
  have h0 := loop_ne_zero hq h.1
  rw [sum_mul]
  refine sum_congr rfl fun p hp => ?_
  trans loop A p * T * (loop A e01)⁻¹ *
    ∑ q ∈ range (r - 1), if Admissible r e01 p q then loop A q else 0
  · rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    split_ifs with hq'
    · have h' := sum_tetra_sq hq hr0 h hq'
      set S := ∑ x ∈ range (r - 1), loop A x * _
      linear_combination loop A p * loop A q * T * (loop A e01)⁻¹ * h' - loop A p * loop A q * T *
        tri A r e01 e02 e12 * tri A r e01 p q * S * inv_mul_cancel₀ h0
    · rw [show tri A r e01 p q = 0 from if_neg hq']
      ring
  · rw [sum_loop hq hr0 h.1 (by have := mem_range.1 hp; omega)]
    field_simp

omit hq in
/-- The factor of a new vertex. -/
theorem sum_loop_sq (hv : A ^ (4 * r) = 1) (h4 : A ^ 4 ≠ 1) :
    (((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 * ∑ p ∈ range (r - 1), loop A p ^ 2 =
      -2 * r := by
  have geom {x : Kˣ} (hx : x ^ r = 1) (h1 : x ≠ 1) : ∑ n ∈ range r, (x : K) ^ n = 0 := by
    have h := geom_sum_mul (x : K) r
    rw [← Units.val_pow_eq_pow_val, hx, Units.val_one, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right fun h => h1 (Units.ext (sub_eq_zero.1 h))
  have h1 := geom (x := A ^ 4) (by rw [← pow_mul, hv]) h4
  have h2 := geom (x := (A ^ 4)⁻¹) (by rw [inv_pow, ← pow_mul, hv, inv_one])
    (by rwa [Ne, inv_eq_one])
  obtain _ | r := r
  · simp
  rw [sum_range_succ'] at h1 h2
  rw [mul_sum, Nat.add_sub_cancel]
  have e (n : ℕ) : (((A ^ 2 : Kˣ) : K) - ((A ^ 2)⁻¹ : Kˣ)) ^ 2 * loop A n ^ 2 =
      ((A ^ 4 : Kˣ) : K) ^ (n + 1) + (((A ^ 4)⁻¹ : Kˣ) : K) ^ (n + 1) - 2 := by
    have h := sub_inv_mul_qInt (A ^ 2) ((n : ℤ) + 1)
    rw [zpow_neg, ← Nat.cast_succ, zpow_natCast, Nat.cast_succ] at h
    have hx : (((A ^ 2) ^ (n + 1) : Kˣ) : K) ^ 2 = ((A ^ 4 : Kˣ) : K) ^ (n + 1) := by
      push_cast
      ring
    have hy : ((((A ^ 2) ^ (n + 1))⁻¹ : Kˣ) : K) ^ 2 = (((A ^ 4)⁻¹ : Kˣ) : K) ^ (n + 1) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, inv_pow, ← pow_mul,
        ← pow_mul, ← pow_mul, show 2 * ((n + 1) * 2) = 4 * (n + 1) by ring]
    rw [← hx, ← hy, loop]
    trans ((((A ^ 2) ^ (n + 1) : Kˣ) : K) - (((A ^ 2) ^ (n + 1))⁻¹ : Kˣ)) ^ 2
    · rw [← h, mul_pow, mul_pow, ← pow_mul, mul_comm n, pow_mul, neg_one_sq, one_pow, one_mul]
    · linear_combination -2 * ((A ^ 2) ^ (n + 1)).mul_inv
  rw [sum_congr rfl fun n _ => e n, sum_sub_distrib, sum_add_distrib]
  simp only [sum_const, card_range, nsmul_eq_mul]
  push_cast at h1 h2 ⊢
  linear_combination h1 + h2

end Checks.TuraevViroMoves
