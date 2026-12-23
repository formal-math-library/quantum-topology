/-
The weights of edges, triangles and tetrahedra of a coloured triangulation.
-/
import Canon.Lemmas.Checks.TuraevViro.RacahRelations
import Canon.Lemmas.TuraevViro.LevelThreeFactor

/-!
# Weights of coloured edges, triangles and tetrahedra

The weights of the Turaev–Viro state sums in terms of face symbols and `6j`-symbols, set to `0` for
colours that are not admissible, are symmetric in the vertices.  A tetrahedron with an edge of
colour `1` is, up to the weight of a triangle, a quantum integer.

## Main definitions

* `Checks.TuraevViroMoves.loop`, `tri`, `tetra`: the weights.

## Main results

* `Checks.TuraevViroMoves.tri_mul_tetra_add_add`, `tri_mul_tetra_add_sub`, `tri_mul_tetra_sub_sub`:
  tetrahedra with an edge of colour `1`.
-/

namespace Checks.TuraevViroMoves

open QuantumGroup _root_.TuraevViro Finset
open FurtherTheory.QuantumSixJ (ifac ifac_natCast ifac_of_neg)

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

/-- The weight `(-1) ^ a [a + 1]` of an edge of colour `a`. -/
def loop (A : Kˣ) (a : ℕ) : K :=
  (-1) ^ a * qInt (A ^ 2) (a + 1)

/-- The weight of a triangle: the face symbol, `0` unless the triple is admissible. -/
def tri (A : Kˣ) (r a b c : ℕ) : K :=
  if Admissible r a b c then faceSymbol A a b c else 0

/-- The weight of a tetrahedron `0123` with the colours `a`, …, `f` on the edges `01`, `02`, `12`,
`23`, `13`, `03`: the `6j`-symbol, `0` unless the four triples are admissible. -/
def tetra (A : Kˣ) (r a b c d e f : ℕ) : K :=
  if Admissible r a b c ∧ Admissible r a e f ∧ Admissible r b d f ∧ Admissible r c d e then
    sixJ A a b c d e f else 0

/-- Admissibility does not see a cyclic change of the colours. -/
theorem admissible_rotate (a b c : ℕ) : Admissible r a b c ↔ Admissible r b c a :=
  ⟨fun h => h.rotate, fun h => h.rotate.rotate⟩

/-- Admissibility does not see an exchange of colours. -/
theorem admissible_swap (a b c : ℕ) : Admissible r a b c ↔ Admissible r b a c :=
  ⟨fun h => h.swap_right.rotate.rotate, fun h => h.swap_right.rotate.rotate⟩

/-- The weight of a triangle does not see a cyclic change of its edges. -/
theorem tri_rotate (a b c : ℕ) : tri A r a b c = tri A r b c a := by
  simp only [tri, admissible_rotate a b c, faceSymbol_cycle A a b c]

/-- The weight of a triangle does not see an exchange of its edges. -/
theorem tri_swap (a b c : ℕ) : tri A r a b c = tri A r b a c := by
  simp only [tri, admissible_swap a b c]
  rw [faceSymbol_congr A (show ({a, b, c} : Multiset ℕ) = {b, a, c} from Multiset.cons_swap _ _ _)]

/-- The exchange of the first two vertices. -/
theorem tetra_swap01 (a b c d e f : ℕ) : tetra A r a b c d e f = tetra A r a c b d f e := by
  have h : sixJ A a b c d e f = sixJ A a c b d f e := by
    rw [sixJ_cycle_columns A a b c d e f, sixJ_swap_columns A b c a e f d,
      sixJ_cycle_columns A c b a f e d, sixJ_cycle_columns A b a c e d f]
  simp only [tetra, h]
  congr 1
  simp only [eq_iff_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h1.swap_right, h2.swap_right, h4, h3⟩

/-- The exchange of the middle two vertices. -/
theorem tetra_swap12 (a b c d e f : ℕ) : tetra A r a b c d e f = tetra A r b a c e d f := by
  simp only [tetra, sixJ_swap_columns A a b c d e f]
  congr 1
  simp only [eq_iff_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨(admissible_swap _ _ _).1 h1, h3, h2, h4.swap_right⟩

/-- The exchange of the last two vertices. -/
theorem tetra_swap23 (a b c d e f : ℕ) : tetra A r a b c d e f = tetra A r a f e d c b := by
  have h : sixJ A a b c d e f = sixJ A a f e d c b := by
    rw [sixJ_cycle_columns A a b c d e f, sixJ_swap_rows A b c a e f d,
      sixJ_cycle_columns A e f a b c d, sixJ_swap_columns A f a e c d b]
  simp only [tetra, h]
  congr 1
  simp only [eq_iff_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    exact ⟨h2.swap_right, h1.swap_right, h3.swap_right.rotate, h4.swap_right.rotate⟩

/-- The `6j`-symbol when its alternating sum has the single term `z`. -/
theorem sixJ_eq_of_single (A : Kˣ) {i j k l m n T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z : ℕ}
    (h₁ : (i + j + k) / 2 = T₁) (h₂ : (i + m + n) / 2 = T₂) (h₃ : (j + l + n) / 2 = T₃)
    (h₄ : (k + l + m) / 2 = T₄) (g₁ : (i + j + l + m) / 2 = Q₁) (g₂ : (i + k + l + n) / 2 = Q₂)
    (g₃ : (j + k + m + n) / 2 = Q₃) (hlo : max (max T₁ T₂) (max T₃ T₄) = z)
    (hhi : min (min Q₁ Q₂) Q₃ = z) :
    sixJ A i j k l m n = (-1) ^ z * qFactorial (A ^ 2) (z + 1) /
      (qFactorial (A ^ 2) (z - T₁) * qFactorial (A ^ 2) (z - T₂) * qFactorial (A ^ 2) (z - T₃) *
        qFactorial (A ^ 2) (z - T₄) * qFactorial (A ^ 2) (Q₁ - z) * qFactorial (A ^ 2) (Q₂ - z) *
        qFactorial (A ^ 2) (Q₃ - z)) := by
  subst h₁ h₂ h₃ h₄ g₁ g₂ g₃
  simp only [sixJ, hlo, hhi, Icc_self, sum_singleton]

/-- The face symbol with `α`, `β` and `γ` strands between the pairs of its edges. -/
theorem faceSymbol_eq_of_strands (A : Kˣ) {i j k α β γ : ℕ} (hi : i = α + β) (hj : j = α + γ)
    (hk : k = β + γ) :
    faceSymbol A i j k = (-1) ^ (α + β + γ) * qFactorial (A ^ 2) α * qFactorial (A ^ 2) γ *
      qFactorial (A ^ 2) β / qFactorial (A ^ 2) (α + β + γ + 1) := by
  rw [faceSymbol, show (i + j + k) / 2 = α + β + γ by omega, show (i + j - k) / 2 = α by omega,
    show (j + k - i) / 2 = γ by omega, show (k + i - j) / 2 = β by omega]

variable (hq : QIntNeZero (K := K) (A ^ 2) r)

include hq

/-- A tetrahedron with an edge of colour `1` at which both colours grow. -/
theorem tri_mul_tetra_add_add {u w y : ℕ} {s : ℤ} (h : Admissible r u w y)
    (h' : Admissible r y (u + 1) (w + 1)) (hs : 2 * s = u + w + y) :
    tri A r u w y * tetra A r u w y (w + 1) (u + 1) 1 = -qInt (A ^ 2) (s + 2) := by
  obtain ⟨α, β, γ, rfl, rfl, rfl⟩ : ∃ α β γ, u = α + β ∧ w = α + γ ∧ y = β + γ := by
    obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
    exact ⟨s - y, s - w, s - u, by omega, by omega, by omega⟩
  have hr := h'.2.2.2.2.2.2.2
  obtain rfl : s = α + β + γ := by push_cast at hs; linarith
  rw [tri, if_pos h, tetra, if_pos, faceSymbol_eq_of_strands A (α := α) (β := β) (γ := γ) rfl rfl
    rfl, sixJ_eq_of_single A (T₁ := α + β + γ) (T₂ := α + β + 1) (T₃ := α + γ + 1)
      (T₄ := α + β + γ + 1) (Q₁ := α + β + α + γ + 1) (Q₂ := α + β + γ + 1) (Q₃ := α + β + γ + 1)
      (z := α + β + γ + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
  · have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
    rw [show α + β + γ + 1 - (α + β + γ) = 1 by omega,
      show α + β + γ + 1 - (α + β + 1) = γ by omega,
      show α + β + γ + 1 - (α + γ + 1) = β by omega, Nat.sub_self,
      show α + β + α + γ + 1 - (α + β + γ + 1) = α by omega, qFactorial_zero, qFactorial_one,
      qFactorial_succ _ (α + β + γ + 1)]
    have h1 := e α (by omega)
    have h2 := e β (by omega)
    have h3 := e γ (by omega)
    have h4 := e (α + β + γ + 1) (by omega)
    push_cast
    rw [show (α : ℤ) + β + γ + 1 + 1 = α + β + γ + 2 by ring]
    have h5 : ((-1) ^ (α + β + γ) * (-1) ^ (α + β + γ) : K) = 1 := by
      rw [← mul_pow]; simp
    field_simp
    linear_combination -qInt (A ^ 2) ((α : ℤ) + β + γ + 2) * h5
  · simp only [Admissible, Nat.even_iff] at h h' ⊢
    omega

/-- A tetrahedron with an edge of colour `1` at which one colour grows and one falls. -/
theorem tri_mul_tetra_add_sub {u w y : ℕ} {s : ℤ} (h : Admissible r u (w + 1) y)
    (h' : Admissible r y (u + 1) w) (hs : 2 * s = u + (w + 1) + y) :
    tri A r u (w + 1) y * tetra A r u (w + 1) y w (u + 1) 1 = qInt (A ^ 2) (s - u) := by
  obtain ⟨α, β, γ, rfl, rfl, rfl⟩ : ∃ α β γ, u = α + β ∧ w = α + γ ∧ y = β + γ + 1 := by
    obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
    obtain ⟨-, -, -, h4, h5, h6, -, -⟩ := h'
    exact ⟨s - y, s - (w + 1), s - u - 1, by omega, by omega, by omega⟩
  have hr := h.2.2.2.2.2.2.2
  obtain rfl : s = α + β + γ + 1 := by push_cast at hs; linarith
  rw [tri, if_pos h, tetra, if_pos, faceSymbol_eq_of_strands A (α := α) (β := β) (γ := γ + 1) rfl
    (by ring) (by ring), sixJ_eq_of_single A (T₁ := α + β + γ + 1) (T₂ := α + β + 1)
      (T₃ := α + γ + 1) (T₄ := α + β + γ + 1) (Q₁ := α + β + α + γ + 1) (Q₂ := α + β + γ + 1)
      (Q₃ := α + β + γ + 2) (z := α + β + γ + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
  · have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
    rw [show α + β + γ + 1 - (α + β + 1) = γ by omega,
      show α + β + γ + 1 - (α + γ + 1) = β by omega, Nat.sub_self,
      show α + β + α + γ + 1 - (α + β + γ + 1) = α by omega,
      show α + β + γ + 2 - (α + β + γ + 1) = 1 by omega, qFactorial_zero, qFactorial_one,
      qFactorial_succ _ γ, ← add_assoc (α + β) γ 1]
    have h1 := e α (by omega)
    have h2 := e β (by omega)
    have h3 := e γ (by omega)
    have h4 := e (α + β + γ + 1 + 1) (by omega)
    push_cast
    rw [show (α : ℤ) + β + γ + 1 - (α + β) = γ + 1 by ring]
    have h5 : ((-1) ^ (α + β + γ + 1) * (-1) ^ (α + β + γ + 1) : K) = 1 := by
      rw [← mul_pow]; simp
    field_simp
    linear_combination qInt (A ^ 2) ((γ : ℤ) + 1) * h5
  · simp only [Admissible, Nat.even_iff] at h h' ⊢
    omega

/-- A tetrahedron with an edge of colour `1` at which both colours fall. -/
theorem tri_mul_tetra_sub_sub {u w y : ℕ} {s : ℤ} (h : Admissible r (u + 1) (w + 1) y)
    (h' : Admissible r y u w) (hs : 2 * s = (u + 1) + (w + 1) + y) :
    tri A r (u + 1) (w + 1) y * tetra A r (u + 1) (w + 1) y w u 1 = qInt (A ^ 2) (s - y) := by
  obtain ⟨α, β, γ, rfl, rfl, rfl⟩ : ∃ α β γ, u = α + β ∧ w = α + γ ∧ y = β + γ := by
    obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
    obtain ⟨-, -, -, h4, h5, h6, -, -⟩ := h'
    exact ⟨s - y - 1, s - (w + 1), s - (u + 1), by omega, by omega, by omega⟩
  have hr := h.2.2.2.2.2.2.2
  obtain rfl : s = α + β + γ + 1 := by push_cast at hs; linarith
  rw [tri, if_pos h, tetra, if_pos, faceSymbol_eq_of_strands A (α := α + 1) (β := β) (γ := γ)
    (by ring) (by ring) rfl, sixJ_eq_of_single A (T₁ := α + β + γ + 1) (T₂ := α + β + 1)
      (T₃ := α + γ + 1) (T₄ := α + β + γ) (Q₁ := α + β + α + γ + 1) (Q₂ := α + β + γ + 1)
      (Q₃ := α + β + γ + 1) (z := α + β + γ + 1) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]
  · have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
    rw [show α + β + γ + 1 - (α + β + 1) = γ by omega,
      show α + β + γ + 1 - (α + γ + 1) = β by omega, Nat.sub_self,
      show α + β + α + γ + 1 - (α + β + γ + 1) = α by omega,
      show α + β + γ + 1 - (α + β + γ) = 1 by omega, qFactorial_zero, qFactorial_one,
      qFactorial_succ _ α, show α + 1 + β + γ = α + β + γ + 1 by ring]
    have h1 := e α (by omega)
    have h2 := e β (by omega)
    have h3 := e γ (by omega)
    have h4 := e (α + β + γ + 1 + 1) (by omega)
    push_cast
    rw [show (α : ℤ) + β + γ + 1 - (β + γ) = α + 1 by ring]
    have h5 : ((-1) ^ (α + β + γ + 1) * (-1) ^ (α + β + γ + 1) : K) = 1 := by
      rw [← mul_pow]; simp
    field_simp
    linear_combination qInt (A ^ 2) ((α : ℤ) + 1) * h5
  · simp only [Admissible, Nat.even_iff] at h h' ⊢
    omega

end Checks.TuraevViroMoves
