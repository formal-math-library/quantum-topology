/-
The identity of Biedenharn and Elliott with an edge of colour 1.
-/
import Canon.Lemmas.Checks.TuraevViro.MoveWeights

/-!
# The identity of the pentagon with an edge of colour `1`

Two tetrahedra `0123` and `0124` with a common triangle have the same weight as the three
tetrahedra at a new edge `34`, summed over the colour of that edge.  When the edge `04` has colour
`1`, only two colours of the new edge count, and the identity is a relation between neighbouring
sums of Racah.

## Main definitions

* `Checks.TuraevViroMoves.summand`: the summand of a colour of the new edge.
* `Checks.TuraevViroMoves.IsPentagon`: the identity for a colour of the edge `04`.

## Main results

* `Checks.TuraevViroMoves.isPentagon_one`
-/

namespace Checks.TuraevViroMoves

open QuantumGroup _root_.TuraevViro Finset

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

/-- The four triples of a `6j`-symbol that counts are admissible. -/
theorem admissible_of_tetra_ne_zero {a b c d e f : ℕ} (h : tetra A r a b c d e f ≠ 0) :
    Admissible r a b c ∧ Admissible r a e f ∧ Admissible r b d f ∧ Admissible r c d e :=
  by_contra fun h' => h (if_neg h')

/-- The triple of a face symbol that counts is admissible. -/
theorem admissible_of_tri_ne_zero {a b c : ℕ} (h : tri A r a b c ≠ 0) : Admissible r a b c :=
  by_contra fun h' => h (if_neg h')

/-- The exchange of the first and the last vertex. -/
theorem tetra_swap03 (a b c d e f : ℕ) : tetra A r a b c d e f = tetra A r e d c b a f := by
  rw [tetra_swap01, tetra_swap12, tetra_swap23, tetra_swap12, tetra_swap01]

/-- The weight of three tetrahedra at an edge `34` of colour `x`.  The edges `01`, `02`, `12`, `03`,
`13`, `23`, `14`, `24`, `04` have the colours `u`, `w`, `y`, `p`, `a`, `b`, `u'`, `w'`, `z`. -/
def summand (A : Kˣ) (r u w y p a b u' w' z x : ℕ) : K :=
  loop A x * (tetra A r u p a x u' z * tetra A r w p b x w' z * tetra A r y a b x w' u' *
    (tri A r p z x * tri A r a u' x * tri A r b w' x))

/-- The sum does not see an exchange of two pairs of lower parameters. -/
theorem racah_comm {v : Kˣ} {T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℤ} :
    racah v r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ = racah v r T₃ T₄ T₁ T₂ Q₃ Q₂ Q₁ :=
  sum_congr rfl fun z _ => by simp only [racahTerm]; ring

/-- A summand next to an edge of colour `1`, as a multiple of a sum of Racah. -/
theorem mul_summand_one (hr : 0 < r) (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K))
    {u w y p a b u' w' x : ℕ} {c σ c₁ c₂ : K} {T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℤ}
    (h₁ : Admissible r u p a) (h₂ : Admissible r w p b) (h₃ : Admissible r y a b)
    (h₄ : Admissible r u 1 u') (h₅ : Admissible r w 1 w') (h₆ : Admissible r y u' w')
    (hx : x = p + 1 ∨ x + 1 = p)
    (hσ : Admissible r p 1 x → c * (loop A x * tri A r p 1 x) = σ)
    (hc₁ : Admissible r a u' x → tri A r a u' x * tetra A r u p a x u' 1 = c₁)
    (hc₂ : Admissible r b w' x → tri A r b w' x * tetra A r w p b x w' 1 = c₂)
    (t₁ : 2 * T₁ = a + x + u') (t₂ : 2 * T₂ = b + x + w') (t₃ : 2 * T₃ = y + a + b)
    (t₄ : 2 * T₄ = y + w' + u') (q₁ : 2 * Q₁ = a + b + w' + u') (q₂ : 2 * Q₂ = y + b + x + u')
    (q₃ : 2 * Q₃ = y + a + x + w') :
    c * summand A r u w y p a b u' w' 1 x =
      σ * c₁ * c₂ * racah (A ^ 2) r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ := by
  by_cases h : Admissible r p 1 x ∧ Admissible r a u' x ∧ Admissible r b w' x
  · have h0 : tetra A r y a b x w' u' = racah (A ^ 2) r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ := by
      rw [tetra, if_pos ⟨h₃, h₆.swap_right, h.2.1.swap_right, h.2.2.swap_right⟩, racah_comm]
      exact sixJ_eq_racah hr hr0 t₃ t₄ t₁ t₂ q₃ q₂ q₁
    rw [← hσ h.1, ← hc₁ h.2.1, ← hc₂ h.2.2, ← h0, summand]
    ring
  · have h0 : summand A r u w y p a b u' w' 1 x = 0 := by
      by_contra h0
      simp only [summand, mul_ne_zero_iff] at h0
      exact h ⟨admissible_of_tri_ne_zero h0.2.2.1.1, admissible_of_tri_ne_zero h0.2.2.1.2,
        admissible_of_tri_ne_zero h0.2.2.2⟩
    rw [h0, racah_eq_zero hr hr0, mul_zero, mul_zero]
    intro i1 _ _ i4 _ _ _ i8 i9 _ j2 j3 j4 j5 _ _
    have k1 : x ≤ a + u' := by zify; linarith
    have k2 : a ≤ u' + x := by zify; linarith
    have k3 : u' ≤ x + a := by zify; linarith
    have k4 : x ≤ b + w' := by zify; linarith
    have k5 : b ≤ w' + x := by zify; linarith
    have k6 : w' ≤ x + b := by zify; linarith
    have k7 : a + u' + x + 4 ≤ 2 * r := by zify; linarith
    have k8 : b + w' + x + 4 ≤ 2 * r := by zify; linarith
    have k9 : Even (a + u' + x) := (Int.even_coe_nat _).1 ⟨T₁, by push_cast; linarith⟩
    have k0 : Even (b + w' + x) := (Int.even_coe_nat _).1 ⟨T₂, by push_cast; linarith⟩
    have l1 := h₁.2.1
    have l2 := h₁.2.2.1
    have l3 := h₂.2.2.1
    have l4 := h₄.2.2.1
    have l5 := h₅.2.2.1
    have l6 : x + 2 ≤ r := by omega
    clear i1 i4 i8 i9 j2 j3 j4 j5 t₁ t₂ t₃ t₄ q₁ q₂ q₃
    refine h ⟨⟨l1, by omega, l6, by omega, by omega, by omega, ?_, by omega⟩,
      ⟨l2, l4, l6, k1, k2, k3, k9, k7⟩, l3, l5, l6, k4, k5, k6, k0, k8⟩
    rw [Nat.even_iff]
    omega

/-- Two tetrahedra, one with an edge of colour `1`, as a multiple of a sum of Racah. -/
theorem tetra_mul_tetra_one (hr : 0 < r) (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K))
    {u w y p a b u' w' : ℕ} {c : K} {T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ : ℤ}
    (h₁ : Admissible r u p a) (h₂ : Admissible r w p b) (h₃ : Admissible r y a b)
    (hc : Admissible r u w y → tri A r u w y * tetra A r u w y w' u' 1 = c)
    (t₁ : 2 * T₁ = u + p + a) (t₂ : 2 * T₂ = w + p + b) (t₃ : 2 * T₃ = y + a + b)
    (t₄ : 2 * T₄ = u + w + y) (q₁ : 2 * Q₁ = u + w + a + b) (q₂ : 2 * Q₂ = u + y + b + p)
    (q₃ : 2 * Q₃ = w + y + a + p) :
    tetra A r u w y b a p * tetra A r u w y w' u' 1 * tri A r u w y =
      c * racah (A ^ 2) r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ := by
  by_cases h : Admissible r u w y
  · have h0 : tetra A r u w y b a p = racah (A ^ 2) r T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ := by
      rw [tetra, if_pos ⟨h, h₁.swap_right, h₂.swap_right, h₃.swap_right⟩,
        sixJ_eq_racah hr hr0 (T₁ := T₄) (T₂ := T₁) (T₃ := T₂) (T₄ := T₃) (Q₁ := Q₁) (Q₂ := Q₂)
          (Q₃ := Q₃) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (by linarith)]
      exact sum_congr rfl fun z _ => by simp only [racahTerm]; ring
    rw [← hc h, h0]
    ring
  · rw [tri, if_neg h, mul_zero, racah_eq_zero hr hr0, mul_zero]
    intro _ _ i3 _ i5 _ i7 _ _ _ _ _ _ _ _ j7
    have k1 : u ≤ w + y := by zify; linarith
    have k2 : w ≤ y + u := by zify; linarith
    have k3 : y ≤ u + w := by zify; linarith
    have k4 : u + w + y + 4 ≤ 2 * r := by zify; linarith
    have k5 : Even (u + w + y) := (Int.even_coe_nat _).1 ⟨T₄, by push_cast; linarith⟩
    exact h ⟨h₁.1, h₂.1, h₃.1, k3, k1, k2, k5, k4⟩

/-- Next to an edge of colour `1` only two colours count. -/
theorem mul_sum_summand_one {u w y p a b u' w' : ℕ} {c E F : K}
    (hE : c * summand A r u w y p a b u' w' 1 (p + 1) = E)
    (hF : ∀ x, x + 1 = p → c * summand A r u w y p a b u' w' 1 x = F) (h0 : p = 0 → F = 0) :
    c * ∑ x ∈ range (r - 1), summand A r u w y p a b u' w' 1 x = E + F := by
  have h {x : ℕ} (hx : summand A r u w y p a b u' w' 1 x ≠ 0) : Admissible r p 1 x := by
    simp only [summand, mul_ne_zero_iff] at hx
    exact admissible_of_tri_ne_zero hx.2.2.1.1
  have hr (x : ℕ) (hx : x ∉ range (r - 1)) : summand A r u w y p a b u' w' 1 x = 0 :=
    by_contra fun h' => hx (mem_range.2 (by have := (h h').2.2.1; omega))
  have hp {x : ℕ} (hx : summand A r u w y p a b u' w' 1 x ≠ 0) : x = p + 1 ∨ x + 1 = p := by
    obtain ⟨-, -, -, h1, h2, h3, h4, -⟩ := h hx
    rw [Nat.even_iff] at h4
    omega
  obtain _ | p := p
  · rw [h0 rfl, add_zero, ← hE, sum_eq_single 1 (fun x _ hx => by_contra fun h' => hx ?_) (hr 1)]
    have := hp h'
    omega
  · rw [← hE, ← hF p rfl, ← mul_add, add_comm (summand _ _ _ _ _ _ _ _ _ _ _ (p + 1 + 1))]
    refine congrArg _ (sum_eq_add p (p + 1 + 1) (by omega) (fun x _ hx => by_contra fun h' => ?_)
      (hr _) (hr _))
    have := hp h'
    omega

/-- The identity of the pentagon when the edge `04` has colour `z`. -/
def IsPentagon (A : Kˣ) (r z : ℕ) : Prop :=
  ∀ u w y p a b u' w', ∑ x ∈ range (r - 1), summand A r u w y p a b u' w' z x =
    tetra A r u w y b a p * tetra A r u w y w' u' z * tri A r u w y

variable (hq : QIntNeZero (K := K) (A ^ 2) r)

include hq

/-- An edge of colour `1` at which `u` and `p` grow. -/
theorem tri_mul_tetra₁ {u p a : ℕ} {s : ℤ} (h : Admissible r u p a)
    (h' : Admissible r a (u + 1) (p + 1)) (hs : 2 * s = u + p + a) :
    tri A r a (u + 1) (p + 1) * tetra A r u p a (p + 1) (u + 1) 1 = qInt (A ^ 2) (s + 1 - a) := by
  rw [tri_rotate, tetra_swap03]
  exact tri_mul_tetra_sub_sub hq h'.rotate h.rotate.rotate (by linarith)

/-- An edge of colour `1` at which `u` falls and `p` grows. -/
theorem tri_mul_tetra₂ {u p a : ℕ} {s : ℤ} (h : Admissible r (u + 1) p a)
    (h' : Admissible r a u (p + 1)) (hs : 2 * s = (u + 1) + p + a) :
    tri A r a u (p + 1) * tetra A r (u + 1) p a (p + 1) u 1 = qInt (A ^ 2) (s - u) := by
  rw [tri_rotate, tetra_swap03]
  exact tri_mul_tetra_add_sub hq h'.rotate h.rotate.rotate (by linarith)

/-- An edge of colour `1` at which `u` grows and `p` falls. -/
theorem tri_mul_tetra₃ {u p a : ℕ} {s : ℤ} (h : Admissible r u (p + 1) a)
    (h' : Admissible r a (u + 1) p) (hs : 2 * s = u + (p + 1) + a) :
    tri A r a (u + 1) p * tetra A r u (p + 1) a p (u + 1) 1 = qInt (A ^ 2) (s - p) := by
  rw [tri_rotate, tri_swap, tetra_swap03, tetra_swap12]
  exact tri_mul_tetra_add_sub hq h'.swap_right.rotate h.swap_right.rotate (by linarith)

/-- An edge of colour `1` at which `u` and `p` fall. -/
theorem tri_mul_tetra₄ {u p a : ℕ} {s : ℤ} (h : Admissible r (u + 1) (p + 1) a)
    (h' : Admissible r a u p) (hs : 2 * s = (u + 1) + (p + 1) + a) :
    tri A r a u p * tetra A r (u + 1) (p + 1) a p u 1 = -qInt (A ^ 2) (s + 1) := by
  rw [tri_rotate, tetra_swap03, tri_mul_tetra_add_add hq h'.rotate h.rotate.rotate
    (s := s - 1) (by linarith)]
  ring_nf

/-- A loop and the triangles of colours `p`, `1` and `p + 1`. -/
theorem loop_mul_tri_add {p : ℕ} (h : Admissible r p 1 (p + 1)) :
    qInt (A ^ 2) ((p : ℤ) + 1) * (loop A (p + 1) * tri A r p 1 (p + 1)) = 1 := by
  have hr := h.2.2.1
  have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
  have h1 := e p (by omega)
  have h2 := hq (p + 1) (by omega) (by omega)
  have h3 := hq (p + 2) (by omega) (by omega)
  rw [tri, if_pos h, faceSymbol_eq_of_strands A (α := 0) (β := p) (γ := 1) (by ring) (by ring) rfl,
    loop, qFactorial_zero, qFactorial_one, qFactorial_succ _ (0 + p + 1), show 0 + p + 1 = p + 1 by
    ring, qFactorial_succ]
  push_cast at h2 h3 ⊢
  rw [show (p : ℤ) + 1 + 1 = p + 2 by ring]
  have h5 : ((-1) ^ (p + 1) * (-1) ^ (p + 1) : K) = 1 := by
    rw [← mul_pow]; simp
  field_simp
  linear_combination h5

/-- A loop and the triangle of colours `p + 1`, `1` and `p`. -/
theorem loop_mul_tri_sub {p : ℕ} (h : Admissible r (p + 1) 1 p) :
    qInt (A ^ 2) ((p : ℤ) + 2) * (loop A p * tri A r (p + 1) 1 p) = -1 := by
  have hr := h.1
  have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
  have h1 := e p (by omega)
  have h2 := hq (p + 1) (by omega) (by omega)
  have h4 := h.2.2.2.2.2.2.2
  have h3 := hq (p + 2) (by omega) (by omega)
  rw [tri, if_pos h, faceSymbol_eq_of_strands A (α := 1) (β := p) (γ := 0) (by ring) (by ring)
    (by ring), loop, qFactorial_zero, qFactorial_one, qFactorial_succ _ (1 + p + 0),
    show 1 + p + 0 = p + 1 by ring, qFactorial_succ, pow_succ (-1 : K)]
  push_cast at h2 h3 ⊢
  rw [show (p : ℤ) + 1 + 1 = p + 2 by ring]
  have h5 : ((-1) ^ p * (-1) ^ p : K) = 1 := by
    rw [← mul_pow]; simp
  field_simp
  linear_combination -h5

omit hq in
/-- The exchange of the two vertices that the edge of colour `z` does not meet. -/
theorem summand_swap (u w y p a b u' w' z x : ℕ) :
    summand A r u w y p a b u' w' z x = summand A r w u y p b a w' u' z x := by
  rw [summand, summand, tetra_swap01 y a b]
  ring

/-- The case in which both colours grow. -/
theorem sum_summand_add_add (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) {u w y p a b : ℕ}
    (h₁ : Admissible r u p a) (h₂ : Admissible r w p b) (h₃ : Admissible r y a b)
    (h₄ : Admissible r u 1 (u + 1)) (h₅ : Admissible r w 1 (w + 1))
    (h₆ : Admissible r y (u + 1) (w + 1)) :
    ∑ x ∈ range (r - 1), summand A r u w y p a b (u + 1) (w + 1) 1 x =
      tetra A r u w y b a p * tetra A r u w y (w + 1) (u + 1) 1 * tri A r u w y := by
  have hr : 0 < r := by have := h₁.1; omega
  have hc : qInt (A ^ 2) ((p : ℤ) + 1) ≠ (0 : K) := by
    exact_mod_cast hq (p + 1) (by omega) (by have := h₁.2.1; omega)
  have half {m : ℕ} (h : Even m) : ∃ T : ℤ, 2 * T = m := by
    obtain ⟨T, rfl⟩ := h
    exact ⟨T, by push_cast; ring⟩
  obtain ⟨T₁, t₁⟩ := half h₁.2.2.2.2.2.2.1
  obtain ⟨T₂, t₂⟩ := half h₂.2.2.2.2.2.2.1
  obtain ⟨T₃, t₃⟩ := half h₃.2.2.2.2.2.2.1
  obtain ⟨T₄, t₄⟩ := half h₆.2.2.2.2.2.2.1
  push_cast at t₁ t₂ t₃ t₄
  have b₁ : T₁ + 2 ≤ r := by have := h₁.2.2.2.2.2.2.2; omega
  have b₂ : T₂ + 2 ≤ r := by have := h₂.2.2.2.2.2.2.2; omega
  have b₃ : T₃ + 2 ≤ r := by have := h₃.2.2.2.2.2.2.2; omega
  have b₄ := h₂.1
  have b₅ := h₃.1
  refine mul_left_cancel₀ hc ?_
  rw [mul_sum_summand_one
    (E := 1 * qInt (A ^ 2) (T₁ + 1 - a) * qInt (A ^ 2) (T₂ + 1 - b) *
      racah (A ^ 2) r (T₁ + 1) (T₂ + 1) T₃ T₄ (T₁ + T₂ - p + 1) (T₁ + T₃ - a + 1) (T₂ + T₃ - b + 1))
    (F := -1 * qInt (A ^ 2) (T₁ + 1 - p) * qInt (A ^ 2) (T₂ + 1 - p) *
      racah (A ^ 2) r T₁ T₂ T₃ T₄ (T₁ + T₂ - p + 1) (T₁ + T₃ - a) (T₂ + T₃ - b))
    (mul_summand_one hr hr0 h₁ h₂ h₃ h₄ h₅ h₆ (Or.inl rfl) (loop_mul_tri_add hq)
      (fun h => tri_mul_tetra₁ hq h₁ h t₁) (fun h => tri_mul_tetra₁ hq h₂ h t₂)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)) ?_ ?_,
    tetra_mul_tetra_one hr hr0 (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) (T₄ := T₄ - 1) (Q₁ := T₁ + T₂ - p)
      (Q₂ := T₁ + T₃ - a) (Q₃ := T₂ + T₃ - b) h₁ h₂ h₃
      (fun h => tri_mul_tetra_add_add hq h h₆ (s := T₄ - 1) (by linarith)) t₁ t₂ t₃ (by linarith)
      (by linarith) (by linarith) (by linarith)]
  · have h := racah_add_add (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) (T₄ := T₄ - 1) (Q₁ := T₁ + T₂ - p)
      (Q₂ := T₁ + T₃ - a) (Q₃ := T₂ + T₃ - b) hr hq hr0 (by linarith) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show T₁ + T₂ - (T₁ + T₂ - p) + 1 = p + 1 by ring, sub_add_cancel,
      show T₁ + T₃ - a - T₃ + 1 = T₁ + 1 - a by ring,
      show T₂ + T₃ - b - T₃ + 1 = T₂ + 1 - b by ring,
      show T₁ + T₂ - p - T₁ + 1 = T₂ + 1 - p by ring,
      show T₁ + T₂ - p - T₂ + 1 = T₁ + 1 - p by ring] at h
    linear_combination -h
  · rintro x rfl
    have e : ((x + 1 : ℕ) : ℤ) = x + 1 := by push_cast; ring
    rw [e] at t₁ t₂ ⊢
    refine mul_summand_one hr hr0 h₁ h₂ h₃ h₄ h₅ h₆ (Or.inr rfl) (fun h => ?_)
      (fun h => ?_) (fun h => ?_) (by push_cast; linarith) (by push_cast; linarith) (by linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)
    · rw [add_assoc]
      exact loop_mul_tri_sub hq h
    · rw [tri_mul_tetra₃ hq h₁ h t₁, show T₁ + 1 - ((x : ℤ) + 1) = T₁ - x by ring]
    · rw [tri_mul_tetra₃ hq h₂ h t₂, show T₂ + 1 - ((x : ℤ) + 1) = T₂ - x by ring]
  · rintro rfl
    rw [racah_eq_zero hr hr0, mul_zero]
    have := h₁.2.2.2.1
    have := h₁.2.2.2.2.1
    intro _ _ _ _ _ _ _ _ _ _ _ j _ _ _ _
    omega

/-- The case in which one colour grows and the other one falls. -/
theorem sum_summand_add_sub (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) {u w y p a b : ℕ}
    (h₁ : Admissible r u p a) (h₂ : Admissible r (w + 1) p b) (h₃ : Admissible r y a b)
    (h₄ : Admissible r u 1 (u + 1)) (h₅ : Admissible r (w + 1) 1 w)
    (h₆ : Admissible r y (u + 1) w) :
    ∑ x ∈ range (r - 1), summand A r u (w + 1) y p a b (u + 1) w 1 x =
      tetra A r u (w + 1) y b a p * tetra A r u (w + 1) y w (u + 1) 1 * tri A r u (w + 1) y := by
  have hr : 0 < r := by have := h₁.1; omega
  have hc : qInt (A ^ 2) ((p : ℤ) + 1) ≠ (0 : K) := by
    exact_mod_cast hq (p + 1) (by omega) (by have := h₁.2.1; omega)
  have half {m : ℕ} (h : Even m) : ∃ T : ℤ, 2 * T = m := by
    obtain ⟨T, rfl⟩ := h
    exact ⟨T, by push_cast; ring⟩
  obtain ⟨T₁, t₁⟩ := half h₁.2.2.2.2.2.2.1
  obtain ⟨T₂, t₂⟩ := half h₂.2.2.2.2.2.2.1
  obtain ⟨T₃, t₃⟩ := half h₃.2.2.2.2.2.2.1
  obtain ⟨T₄, t₄⟩ := half h₆.2.2.2.2.2.2.1
  push_cast at t₁ t₂ t₃ t₄
  have b₁ : T₁ + 2 ≤ r := by have := h₁.2.2.2.2.2.2.2; omega
  have b₂ : T₂ + 2 ≤ r := by have := h₂.2.2.2.2.2.2.2; omega
  have b₃ : T₃ + 2 ≤ r := by have := h₃.2.2.2.2.2.2.2; omega
  have b₄ := h₂.1
  have b₅ := h₃.1
  refine mul_left_cancel₀ hc ?_
  rw [mul_sum_summand_one
    (E := 1 * qInt (A ^ 2) (T₁ + 1 - a) * qInt (A ^ 2) (T₂ - w) *
      racah (A ^ 2) r (T₁ + 1) T₂ T₃ T₄ (T₁ + T₂ - p) (T₁ + T₃ - a + 1) (T₂ + T₃ - b))
    (F := -1 * qInt (A ^ 2) (T₁ + 1 - p) * -qInt (A ^ 2) (T₂ + 1) *
      racah (A ^ 2) r T₁ (T₂ - 1) T₃ T₄ (T₁ + T₂ - p) (T₁ + T₃ - a) (T₂ + T₃ - b - 1))
    (mul_summand_one hr hr0 h₁ h₂ h₃ h₄ h₅ h₆ (Or.inl rfl) (loop_mul_tri_add hq)
      (fun h => tri_mul_tetra₁ hq h₁ h t₁) (fun h => tri_mul_tetra₂ hq h₂ h t₂)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)) ?_ ?_,
    tetra_mul_tetra_one hr hr0 (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) (T₄ := T₄) (Q₁ := T₁ + T₂ - p)
      (Q₂ := T₁ + T₃ - a) (Q₃ := T₂ + T₃ - b) h₁ h₂ h₃
      (fun h => tri_mul_tetra_add_sub hq h h₆ (s := T₄) (by linarith)) t₁ (by push_cast; linarith)
      t₃ (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by push_cast; linarith)]
  · have h := racah_add_sub (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) (T₄ := T₄) (Q₁ := T₁ + T₂ - p)
      (Q₂ := T₁ + T₃ - a) (Q₃ := T₂ + T₃ - b) hr hq hr0 (by linarith) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show T₁ + T₂ - (T₁ + T₂ - p) + 1 = p + 1 by ring,
      show T₂ + T₃ - b - T₁ = T₄ - u by linarith,
      show T₁ + T₃ - a - T₃ + 1 = T₁ + 1 - a by ring,
      show T₁ + T₃ - a - T₄ + 1 = T₂ - w by linarith,
      show T₁ + T₂ - p - T₂ + 1 = T₁ + 1 - p by ring] at h
    linear_combination -h
  · rintro x rfl
    have e : ((x + 1 : ℕ) : ℤ) = x + 1 := by push_cast; ring
    rw [e] at t₁ t₂ ⊢
    refine mul_summand_one hr hr0 h₁ h₂ h₃ h₄ h₅ h₆ (Or.inr rfl) (fun h => ?_)
      (fun h => ?_) (fun h => ?_) (by push_cast; linarith) (by linarith) (by linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by linarith)
    · rw [add_assoc]
      exact loop_mul_tri_sub hq h
    · rw [tri_mul_tetra₃ hq h₁ h t₁, show T₁ + 1 - ((x : ℤ) + 1) = T₁ - x by ring]
    · exact tri_mul_tetra₄ hq h₂ h t₂
  · rintro rfl
    rw [racah_eq_zero hr hr0, mul_zero]
    have := h₁.2.2.2.1
    have := h₁.2.2.2.2.1
    intro _ _ _ _ _ _ _ _ _ _ _ j _ _ _ _
    omega

/-- The case in which both colours fall. -/
theorem sum_summand_sub_sub (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) {u w y p a b : ℕ}
    (h₁ : Admissible r (u + 1) p a) (h₂ : Admissible r (w + 1) p b) (h₃ : Admissible r y a b)
    (h₄ : Admissible r (u + 1) 1 u) (h₅ : Admissible r (w + 1) 1 w) (h₆ : Admissible r y u w) :
    ∑ x ∈ range (r - 1), summand A r (u + 1) (w + 1) y p a b u w 1 x =
      tetra A r (u + 1) (w + 1) y b a p * tetra A r (u + 1) (w + 1) y w u 1 *
        tri A r (u + 1) (w + 1) y := by
  have hr : 0 < r := by have := h₁.1; omega
  have hc : qInt (A ^ 2) ((p : ℤ) + 1) ≠ (0 : K) := by
    exact_mod_cast hq (p + 1) (by omega) (by have := h₁.2.1; omega)
  have half {m : ℕ} (h : Even m) : ∃ T : ℤ, 2 * T = m := by
    obtain ⟨T, rfl⟩ := h
    exact ⟨T, by push_cast; ring⟩
  obtain ⟨T₁, t₁⟩ := half h₁.2.2.2.2.2.2.1
  obtain ⟨T₂, t₂⟩ := half h₂.2.2.2.2.2.2.1
  obtain ⟨T₃, t₃⟩ := half h₃.2.2.2.2.2.2.1
  obtain ⟨T₄, t₄⟩ := half h₆.2.2.2.2.2.2.1
  push_cast at t₁ t₂ t₃ t₄
  have b₁ : T₁ + 2 ≤ r := by have := h₁.2.2.2.2.2.2.2; omega
  have b₂ : T₂ + 2 ≤ r := by have := h₂.2.2.2.2.2.2.2; omega
  have b₃ : T₃ + 2 ≤ r := by have := h₃.2.2.2.2.2.2.2; omega
  have b₄ := h₂.1
  have b₅ := h₃.1
  refine mul_left_cancel₀ hc ?_
  rw [mul_sum_summand_one
    (E := 1 * qInt (A ^ 2) (T₁ - u) * qInt (A ^ 2) (T₂ - w) *
      racah (A ^ 2) r T₁ T₂ T₃ T₄ (T₁ + T₂ - p - 1) (T₁ + T₃ - a) (T₂ + T₃ - b))
    (F := -1 * -qInt (A ^ 2) (T₁ + 1) * -qInt (A ^ 2) (T₂ + 1) *
      racah (A ^ 2) r (T₁ - 1) (T₂ - 1) T₃ T₄ (T₁ + T₂ - p - 1) (T₁ + T₃ - a - 1)
        (T₂ + T₃ - b - 1))
    (mul_summand_one hr hr0 h₁ h₂ h₃ h₄ h₅ h₆ (Or.inl rfl) (loop_mul_tri_add hq)
      (fun h => tri_mul_tetra₂ hq h₁ h t₁) (fun h => tri_mul_tetra₂ hq h₂ h t₂)
      (by push_cast; linarith) (by push_cast; linarith) (by linarith) (by linarith)
      (by linarith) (by push_cast; linarith) (by push_cast; linarith)) ?_ ?_,
    tetra_mul_tetra_one hr hr0 (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) (T₄ := T₄ + 1) (Q₁ := T₁ + T₂ - p)
      (Q₂ := T₁ + T₃ - a) (Q₃ := T₂ + T₃ - b) h₁ h₂ h₃
      (fun h => tri_mul_tetra_sub_sub hq h h₆ (s := T₄ + 1) (by linarith)) (by push_cast; linarith)
      (by push_cast; linarith) t₃ (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith)]
  · have h := racah_sub_sub (T₁ := T₁) (T₂ := T₂) (T₃ := T₃) (T₄ := T₄ + 1) (Q₁ := T₁ + T₂ - p)
      (Q₂ := T₁ + T₃ - a) (Q₃ := T₂ + T₃ - b) hr hq hr0 (by linarith) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show T₁ + T₂ - (T₁ + T₂ - p) + 1 = p + 1 by ring, add_sub_cancel_right,
      show T₁ + T₂ - p - T₃ = T₄ + 1 - y by linarith,
      show T₁ + T₃ - a - (T₄ + 1) + 1 = T₂ - w by linarith,
      show T₂ + T₃ - b - (T₄ + 1) + 1 = T₁ - u by linarith] at h
    linear_combination -h
  · rintro x rfl
    have e : ((x + 1 : ℕ) : ℤ) = x + 1 := by push_cast; ring
    rw [e] at t₁ t₂ ⊢
    refine mul_summand_one hr hr0 h₁ h₂ h₃ h₄ h₅ h₆ (Or.inr rfl) (fun h => ?_)
      (fun h => tri_mul_tetra₄ hq h₁ h t₁) (fun h => tri_mul_tetra₄ hq h₂ h t₂)
      (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
      (by linarith)
    rw [add_assoc]
    exact loop_mul_tri_sub hq h
  · rintro rfl
    rw [racah_eq_zero hr hr0, mul_zero]
    have := h₁.2.2.2.1
    have := h₁.2.2.2.2.1
    intro _ _ _ _ _ _ _ _ _ _ _ j _ _ _ _
    omega

/-- The identity of the pentagon for a new edge that meets an edge of colour `1`. -/
theorem isPentagon_one (hr0 : qInt (A ^ 2) (r : ℤ) = (0 : K)) : IsPentagon A r 1 := by
  intro u w y p a b u' w'
  by_cases H : Admissible r u p a ∧ Admissible r w p b ∧ Admissible r y a b ∧
    Admissible r u 1 u' ∧ Admissible r w 1 w' ∧ Admissible r y u' w'
  swap
  · rw [sum_eq_zero fun x _ => ?_]
    · by_contra h
      have h := mul_ne_zero_iff.1 (Ne.symm h)
      have h1 := admissible_of_tetra_ne_zero (mul_ne_zero_iff.1 h.1).1
      have h2 := admissible_of_tetra_ne_zero (mul_ne_zero_iff.1 h.1).2
      exact H ⟨h1.2.1.swap_right, h1.2.2.1.swap_right, h1.2.2.2.swap_right, h2.2.1.swap_right,
        h2.2.2.1.swap_right, h2.2.2.2.swap_right⟩
    · by_contra h
      simp only [summand, mul_ne_zero_iff] at h
      have h1 := admissible_of_tetra_ne_zero h.2.1.1.1
      have h2 := admissible_of_tetra_ne_zero h.2.1.1.2
      have h3 := admissible_of_tetra_ne_zero h.2.1.2
      exact H ⟨h1.1, h2.1, h3.1, h1.2.1.swap_right, h2.2.1.swap_right, h3.2.1.swap_right⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := H
  have step {m n : ℕ} (h : Admissible r m 1 n) : n = m + 1 ∨ m = n + 1 := by
    obtain ⟨-, -, -, i, j, k, l, -⟩ := h
    rw [Nat.even_iff] at l
    omega
  obtain rfl | rfl := step h₄ <;> obtain rfl | rfl := step h₅
  · exact sum_summand_add_add hq hr0 h₁ h₂ h₃ h₄ h₅ h₆
  · exact sum_summand_add_sub hq hr0 h₁ h₂ h₃ h₄ h₅ h₆
  · simp only [summand_swap _ w]
    rw [sum_summand_add_sub hq hr0 h₂ h₁ h₃.swap_right h₅ h₄ h₆.swap_right,
      tetra_swap12 w _ y a, tetra_swap12 w _ y u', tri_swap w]
  · exact sum_summand_sub_sub hq hr0 h₁ h₂ h₃ h₄ h₅ h₆

end Checks.TuraevViroMoves
