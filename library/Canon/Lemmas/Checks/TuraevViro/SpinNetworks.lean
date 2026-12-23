/-
Laws of the trihedral and tetrahedral coefficients that hold for the values of spin networks.
-/
import Canon.Lemmas.Checks.TuraevViro.AdmissibleWeights
import Canon.Lemmas.TuraevViro.QNumber
import Canon.TuraevViro.Admissible
import Canon.TuraevViro.Coefficient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The coefficients as values of spin networks

The trihedral and the tetrahedral coefficient are the values of a theta graph and of a tetrahedron
with coloured edges, an edge of colour `i` standing for `i` parallel strands with a Jones–Wenzl
projector on them (Kauffman and Lins, *Temperley–Lieb recoupling theory and invariants of
3-manifolds*).  The closed formulas obey the laws that such values have.

* The vertex with the colours `a`, `b` and `a + b` is the projector on `a + b` strands.  So the
  theta graph with these colours is a loop of colour `a + b` (`Checks.TuraevViro.theta_add`), and a
  tetrahedron with two vertices of this kind is a theta graph (`Checks.TuraevViro.tet_eq_theta`).
* Four strands, one of them of colour `1`, are joined by an edge in two ways, each of which gives a
  basis.  The tetrahedral coefficients, divided by the trihedral ones, are the entries of the two
  changes of basis, which are inverse to each other
  (`Checks.TuraevViro.sum_tet_mul_tet`).
-/

namespace Checks.TuraevViro

open QuantumGroup _root_.TuraevViro

variable {K : Type*} [Field K] {A : Kˣ} {r : ℕ}

/-- The theta graph with the colours `a`, `b` and `a + b` has the value of a loop of colour
`a + b`. -/
theorem theta_add (hq : QIntNeZero (K := K) (A ^ 2) r) {a b : ℕ} (h : a + b < r) :
    theta A a b (a + b) = (-1) ^ (a + b) * qInt (A ^ 2) ((a + b : ℕ) + 1) := by
  have e1 : (a + b + (a + b)) / 2 = a + b := by omega
  have e2 : (a + b - (a + b)) / 2 = 0 := by omega
  have e3 : (b + (a + b) - a) / 2 = b := by omega
  have e4 : (a + b + a - b) / 2 = a := by omega
  have n1 := hq.qFactorial_ne_zero (show a < r by omega)
  have n2 := hq.qFactorial_ne_zero (show b < r by omega)
  have n3 := hq.qFactorial_ne_zero h
  rw [theta, e1, e2, e3, e4, qFactorial_zero, qFactorial_succ]
  field_simp

/-- The tetrahedral coefficient when its alternating sum has the single term `z`. -/
theorem tet_eq_of_single (A : Kˣ) {i j k l m n T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z : ℕ}
    (h₁ : (i + j + k) / 2 = T₁) (h₂ : (i + m + n) / 2 = T₂) (h₃ : (j + l + n) / 2 = T₃)
    (h₄ : (k + l + m) / 2 = T₄) (g₁ : (i + j + l + m) / 2 = Q₁) (g₂ : (i + k + l + n) / 2 = Q₂)
    (g₃ : (j + k + m + n) / 2 = Q₃) (hlo : max (max T₁ T₂) (max T₃ T₄) = z)
    (hhi : min (min Q₁ Q₂) Q₃ = z) :
    tet A i j k l m n =
      qFactorial (A ^ 2) (Q₁ - T₁) * qFactorial (A ^ 2) (Q₂ - T₁) * qFactorial (A ^ 2) (Q₃ - T₁) *
            (qFactorial (A ^ 2) (Q₁ - T₂) * qFactorial (A ^ 2) (Q₂ - T₂) *
              qFactorial (A ^ 2) (Q₃ - T₂)) *
            (qFactorial (A ^ 2) (Q₁ - T₃) * qFactorial (A ^ 2) (Q₂ - T₃) *
              qFactorial (A ^ 2) (Q₃ - T₃)) *
            (qFactorial (A ^ 2) (Q₁ - T₄) * qFactorial (A ^ 2) (Q₂ - T₄) *
              qFactorial (A ^ 2) (Q₃ - T₄)) /
          (qFactorial (A ^ 2) i * qFactorial (A ^ 2) j * qFactorial (A ^ 2) k *
            qFactorial (A ^ 2) l * qFactorial (A ^ 2) m * qFactorial (A ^ 2) n) *
        ((-1) ^ z * qFactorial (A ^ 2) (z + 1) /
          (qFactorial (A ^ 2) (z - T₁) * qFactorial (A ^ 2) (z - T₂) *
            qFactorial (A ^ 2) (z - T₃) * qFactorial (A ^ 2) (z - T₄) *
            qFactorial (A ^ 2) (Q₁ - z) * qFactorial (A ^ 2) (Q₂ - z) *
            qFactorial (A ^ 2) (Q₃ - z))) := by
  subst h₁ h₂ h₃ h₄ g₁ g₂ g₃
  simp only [tet, hlo, hhi, Finset.Icc_self, Finset.sum_singleton, Fin.prod_univ_four,
    Fin.prod_univ_three]
  rfl

/-- A tetrahedron two of whose vertices are projectors is a theta graph: the `i` strands between the
two vertices run along. -/
theorem tet_eq_theta (hq : QIntNeZero (K := K) (A ^ 2) r) {i j l n : ℕ} (h : Admissible r j l n)
    (h' : Admissible r (i + j) l (i + n)) :
    tet A i j (i + j) l (i + n) n = theta A (i + j) l (i + n) := by
  obtain ⟨u, v, w, rfl, rfl, rfl⟩ : ∃ u v w, j = u + v ∧ l = u + w ∧ n = v + w := by
    obtain ⟨-, -, -, h1, h2, h3, ⟨s, hs⟩, -⟩ := h
    exact ⟨s - n, s - l, s - j, by omega, by omega, by omega⟩
  obtain ⟨-, -, -, -, -, -, -, hr⟩ := h'
  rw [tet_eq_of_single A (T₁ := i + u + v) (T₂ := i + v + w) (T₃ := u + v + w)
    (T₄ := i + u + v + w) (Q₁ := i + u + v + w) (Q₂ := i + u + v + w) (Q₃ := i + u + v + v + w)
    (z := i + u + v + w) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega), theta]
  have e (x : ℕ) (h : x < r) := hq.qFactorial_ne_zero h
  rw [show i + u + v + w - (i + u + v) = w by omega,
    show i + u + v + v + w - (i + u + v) = v + w by omega,
    show i + u + v + w - (i + v + w) = u by omega,
    show i + u + v + v + w - (i + v + w) = u + v by omega,
    show i + u + v + w - (u + v + w) = i by omega,
    show i + u + v + v + w - (u + v + w) = i + v by omega,
    show i + u + v + w - (i + u + v + w) = 0 by omega,
    show i + u + v + v + w - (i + u + v + w) = v by omega,
    show (i + (u + v) + (u + w) + (i + (v + w))) / 2 = i + u + v + w by omega,
    show (i + (u + v) + (u + w) - (i + (v + w))) / 2 = u by omega,
    show (u + w + (i + (v + w)) - (i + (u + v))) / 2 = w by omega,
    show (i + (v + w) + (i + (u + v)) - (u + w)) / 2 = i + v by omega, qFactorial_zero]
  have := e i (by omega)
  have := e u (by omega)
  have := e v (by omega)
  have := e w (by omega)
  have := e (u + v) (by omega)
  have := e (u + w) (by omega)
  have := e (v + w) (by omega)
  have := e (i + (u + v)) (by omega)
  have := e (i + (v + w)) (by omega)
  field_simp

section Recoupling

variable {x y z : ℕ}

/-- The tetrahedron with the colours `a, 1, a + 1, c, b, c + 1`. -/
theorem tet_add_add (hq : QIntNeZero (K := K) (A ^ 2) r) (h : x + y + z + 3 < r) :
    tet A (y + z + 1) 1 (y + z + 2) (x + y + 1) (x + z + 1) (x + y + 2) =
      (-1) ^ (x + y + z) * qFactorial (A ^ 2) (x + y + z + 3) * qFactorial (A ^ 2) (y + 1) *
          qFactorial (A ^ 2) (x + 1) * qFactorial (A ^ 2) (z + 1) /
        (qFactorial (A ^ 2) (y + z + 2) * qFactorial (A ^ 2) (x + z + 1) *
          qFactorial (A ^ 2) (x + y + 2)) := by
  rw [tet_eq_of_single A (T₁ := y + z + 2) (T₂ := x + y + z + 2) (T₃ := x + y + 2)
    (T₄ := x + y + z + 2) (Q₁ := x + y + z + 2) (Q₂ := x + y + y + z + 3) (Q₃ := x + y + z + 3)
    (z := x + y + z + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]
  have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
  rw [show x + y + z + 2 - (y + z + 2) = x by omega,
    show x + y + y + z + 3 - (y + z + 2) = x + y + 1 by omega,
    show x + y + z + 3 - (y + z + 2) = x + 1 by omega,
    show x + y + z + 2 - (x + y + z + 2) = 0 by omega,
    show x + y + y + z + 3 - (x + y + z + 2) = y + 1 by omega,
    show x + y + z + 3 - (x + y + z + 2) = 1 by omega,
    show x + y + z + 2 - (x + y + 2) = z by omega,
    show x + y + y + z + 3 - (x + y + 2) = y + z + 1 by omega,
    show x + y + z + 3 - (x + y + 2) = z + 1 by omega, qFactorial_zero, qFactorial_one]
  have := e x (by omega)
  have := e z (by omega)
  have := e (y + 1) (by omega)
  have := e (x + y + 1) (by omega)
  have := e (y + z + 1) (by omega)
  have := e (x + z + 1) (by omega)
  have := e (y + z + 2) (by omega)
  have := e (x + y + 2) (by omega)
  field_simp
  ring

/-- The tetrahedron with the colours `a, 1, a + 1, c, b, c - 1`. -/
theorem tet_add_sub (hq : QIntNeZero (K := K) (A ^ 2) r) (h : x + y + z + 3 < r) :
    tet A (y + z + 1) 1 (y + z + 2) (x + y + 1) (x + z + 1) (x + y) =
      (-1) ^ (x + y + z) * qFactorial (A ^ 2) (x + y + z + 3) * qFactorial (A ^ 2) (y + 1) *
          qFactorial (A ^ 2) x * qFactorial (A ^ 2) (z + 1) /
        (qFactorial (A ^ 2) (y + z + 2) * qFactorial (A ^ 2) (x + z + 1) *
          qFactorial (A ^ 2) (x + y + 1)) := by
  rw [tet_eq_of_single A (T₁ := y + z + 2) (T₂ := x + y + z + 1) (T₃ := x + y + 1)
    (T₄ := x + y + z + 2) (Q₁ := x + y + z + 2) (Q₂ := x + y + y + z + 2) (Q₃ := x + y + z + 2)
    (z := x + y + z + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]
  have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
  rw [show x + y + z + 2 - (y + z + 2) = x by omega,
    show x + y + y + z + 2 - (y + z + 2) = x + y by omega,
    show x + y + z + 2 - (x + y + z + 1) = 1 by omega,
    show x + y + y + z + 2 - (x + y + z + 1) = y + 1 by omega,
    show x + y + z + 2 - (x + y + 1) = z + 1 by omega,
    show x + y + y + z + 2 - (x + y + 1) = y + z + 1 by omega,
    show x + y + z + 2 - (x + y + z + 2) = 0 by omega,
    show x + y + y + z + 2 - (x + y + z + 2) = y by omega, qFactorial_zero, qFactorial_one]
  have := e x (by omega)
  have := e y (by omega)
  have := e (z + 1) (by omega)
  have := e (x + y) (by omega)
  have := e (x + y + 1) (by omega)
  have := e (y + z + 1) (by omega)
  have := e (x + z + 1) (by omega)
  have := e (y + z + 2) (by omega)
  field_simp
  ring

/-- The tetrahedron with the colours `a, 1, a - 1, c, b, c + 1`. -/
theorem tet_sub_add (hq : QIntNeZero (K := K) (A ^ 2) r) (h : x + y + z + 3 < r) :
    tet A (y + z + 1) 1 (y + z) (x + y + 1) (x + z + 1) (x + y + 2) =
      (-1) ^ (x + y + z) * qFactorial (A ^ 2) (x + y + z + 3) * qFactorial (A ^ 2) (y + 1) *
          qFactorial (A ^ 2) (x + 1) * qFactorial (A ^ 2) z /
        (qFactorial (A ^ 2) (y + z + 1) * qFactorial (A ^ 2) (x + z + 1) *
          qFactorial (A ^ 2) (x + y + 2)) := by
  rw [tet_eq_of_single A (T₁ := y + z + 1) (T₂ := x + y + z + 2) (T₃ := x + y + 2)
    (T₄ := x + y + z + 1) (Q₁ := x + y + z + 2) (Q₂ := x + y + y + z + 2) (Q₃ := x + y + z + 2)
    (z := x + y + z + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]
  have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
  rw [show x + y + z + 2 - (y + z + 1) = x + 1 by omega,
    show x + y + y + z + 2 - (y + z + 1) = x + y + 1 by omega,
    show x + y + z + 2 - (x + y + z + 1) = 1 by omega,
    show x + y + y + z + 2 - (x + y + z + 1) = y + 1 by omega,
    show x + y + z + 2 - (x + y + 2) = z by omega,
    show x + y + y + z + 2 - (x + y + 2) = y + z by omega,
    show x + y + z + 2 - (x + y + z + 2) = 0 by omega,
    show x + y + y + z + 2 - (x + y + z + 2) = y by omega, qFactorial_zero, qFactorial_one]
  have := e (x + 1) (by omega)
  have := e y (by omega)
  have := e z (by omega)
  have := e (x + y + 1) (by omega)
  have := e (x + y + 2) (by omega)
  have := e (y + z) (by omega)
  have := e (x + z + 1) (by omega)
  have := e (y + z + 1) (by omega)
  field_simp
  ring

/-- The tetrahedron with the colours `a, 1, a - 1, c, b, c - 1`. -/
theorem tet_sub_sub (hq : QIntNeZero (K := K) (A ^ 2) r) (h : x + y + z + 3 < r) :
    tet A (y + z + 1) 1 (y + z) (x + y + 1) (x + z + 1) (x + y) =
      -(-1) ^ (x + y + z) * qFactorial (A ^ 2) (x + y + z + 2) * qFactorial (A ^ 2) y *
          qFactorial (A ^ 2) (x + 1) * qFactorial (A ^ 2) (z + 1) /
        (qFactorial (A ^ 2) (y + z + 1) * qFactorial (A ^ 2) (x + z + 1) *
          qFactorial (A ^ 2) (x + y + 1)) := by
  rw [tet_eq_of_single A (T₁ := y + z + 1) (T₂ := x + y + z + 1) (T₃ := x + y + 1)
    (T₄ := x + y + z + 1) (Q₁ := x + y + z + 2) (Q₂ := x + y + y + z + 1) (Q₃ := x + y + z + 1)
    (z := x + y + z + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)]
  have e (n : ℕ) (h : n < r) := hq.qFactorial_ne_zero h
  rw [show x + y + z + 2 - (y + z + 1) = x + 1 by omega,
    show x + y + y + z + 1 - (y + z + 1) = x + y by omega,
    show x + y + z + 1 - (y + z + 1) = x by omega,
    show x + y + z + 2 - (x + y + z + 1) = 1 by omega,
    show x + y + y + z + 1 - (x + y + z + 1) = y by omega,
    show x + y + z + 1 - (x + y + z + 1) = 0 by omega,
    show x + y + z + 2 - (x + y + 1) = z + 1 by omega,
    show x + y + y + z + 1 - (x + y + 1) = y + z by omega,
    show x + y + z + 1 - (x + y + 1) = z by omega, qFactorial_zero, qFactorial_one]
  have := e x (by omega)
  have := e y (by omega)
  have := e z (by omega)
  have := e (x + y) (by omega)
  have := e (x + y + 1) (by omega)
  have := e (y + z) (by omega)
  have := e (x + z + 1) (by omega)
  have := e (y + z + 1) (by omega)
  field_simp
  ring

/-- A theta graph with an edge of colour `1` is, up to its projectors, one loop less. -/
theorem theta_one_sub (hq : QIntNeZero (K := K) (A ^ 2) r) {n : ℕ} (h : n + 1 < r) :
    theta A (n + 1) 1 n = -(-1) ^ n * qInt (A ^ 2) (n + 2) := by
  have e1 := hq.qFactorial_ne_zero (show n < r by omega)
  have e2 := hq.qFactorial_ne_zero h
  rw [TuraevViroWeights.theta_add A (i := n + 1) (j := 1) (k := n) (a := n) (b := 1) (c := 0) rfl
    rfl (zero_add n).symm, add_zero, qFactorial_succ _ (n + 1), qFactorial_one, qFactorial_zero,
    pow_succ, show ((n + 1 : ℕ) + 1 : ℤ) = n + 2 by push_cast; ring]
  field_simp

/-- **The changes of basis are inverse to each other.**  For four strands of the colours `1`,
`a + 1`, `b` and `c + 1`, the products of tetrahedral coefficients, summed over the colour `e` of
the edge that joins them in one way, vanish for different colours `f`, `g` in the other way. -/
theorem sum_tet_mul_tet (hq : QIntNeZero (K := K) (A ^ 2) r) {a b c f g : ℕ}
    (h₁ : Admissible r a b (c + 1)) (h₂ : Admissible r (a + 2) b (c + 1)) (hf : f = c ∨ f = c + 2)
    (hg : g = c ∨ g = c + 2) :
    ∑ e ∈ {a, a + 2}, tet A (a + 1) 1 e (c + 1) b f * tet A (a + 1) 1 e (c + 1) b g *
        ((-1) ^ e * qInt (A ^ 2) (e + 1)) / (theta A (a + 1) 1 e * theta A b (c + 1) e) =
      if f = g then theta A (a + 1) b f * theta A (c + 1) 1 f / ((-1) ^ f * qInt (A ^ 2) (f + 1))
      else 0 := by
  obtain ⟨x, y, z, rfl, rfl, rfl⟩ : ∃ x y z, a = y + z ∧ b = x + z + 1 ∧ c = x + y := by
    obtain ⟨-, -, -, h3, h4, h5, ⟨s, hs⟩, -⟩ := h₁
    obtain ⟨-, -, -, -, h7, -⟩ := h₂
    exact ⟨s - a - 1, s - b, s - c - 1, by omega, by omega, by omega⟩
  have hr : x + y + z + 3 < r := by
    have := h₂.2.2.2.2.2.2.2
    omega
  have key : qInt (A ^ 2) (x + 1) * qInt (A ^ 2) (z + 1) +
      qInt (A ^ 2) (x + y + z + 3) * qInt (A ^ 2) (y + 1) =
        (qInt (A ^ 2) (y + z + 2) * qInt (A ^ 2) (x + y + 2) : K) := by
    have h := qInt_mul_qInt_sub_cyclic (A ^ 2) (R := K) (x + 1) (x + y + z + 3) (x + y + 2)
    rw [show (x + y + z + 3 - (x + y + 2) : ℤ) = z + 1 by ring,
      show (x + y + 2 - (x + 1) : ℤ) = y + 1 by ring,
      show (x + 1 - (x + y + z + 3) : ℤ) = -(y + z + 2) by ring, qInt_neg] at h
    linear_combination h
  have hD (n : ℕ) (m : ℤ) (hm : (n : ℤ) + 1 = m) (h : n + 1 < r) : qInt (A ^ 2) m ≠ (0 : K) := by
    subst hm
    exact_mod_cast hq (n + 1) (by omega) h
  have F (n : ℕ) (m : ℤ) (hm : (n : ℤ) + 1 = m) :
      (qFactorial (A ^ 2) (n + 1) : K) = qFactorial (A ^ 2) n * qInt (A ^ 2) m :=
    hm ▸ qFactorial_succ _ n
  have F1 := F x _ rfl
  have F2 := F y _ rfl
  have F3 := F z _ rfl
  have F4 := F (x + y + z + 2) (x + y + z + 3) (by push_cast; ring)
  have F5 := F (y + z + 1) (y + z + 2) (by push_cast; ring)
  have F6 := F (y + z) (y + z + 1) (by push_cast; ring)
  have F7 := F (x + y) (x + y + 1) (by push_cast; ring)
  have F8 := F (x + y + 1) (x + y + 2) (by push_cast; ring)
  have t1 : ((-1) ^ (x + y + z + 1) : K) = -(-1) ^ (x + y + z) := by ring
  have t2 : ((-1) ^ (x + y + z + 2) : K) = (-1) ^ (x + y + z) := by ring
  have t3 : ((-1) ^ (y + z + 2) : K) = (-1) ^ (y + z) := by ring
  have t4 : ((-1) ^ (x + y + 2) : K) = (-1) ^ (x + y) := by ring
  have c1 : (((y + z + 2 : ℕ) : ℤ) + 1) = y + z + 3 := by push_cast; ring
  have c2 : (((x + y + 2 : ℕ) : ℤ) + 1) = x + y + 3 := by push_cast; ring
  have R1 := theta_add hq (a := y + z + 1) (b := 1) (by omega)
  have R2 := theta_one_sub hq (n := y + z) (by omega)
  have R3 := theta_add hq (a := x + y + 1) (b := 1) (by omega)
  have R4 := theta_one_sub hq (n := x + y) (by omega)
  rw [add_assoc _ 1 1, one_add_one_eq_two, t3, c1] at R1
  rw [add_assoc _ 1 1, one_add_one_eq_two, t4, c2] at R3
  have U1 := TuraevViroWeights.theta_add A (i := x + z + 1) (j := x + y + 1) (k := y + z)
    (a := z) (b := x + 1) (c := y) (by omega) (by omega) (by omega)
  have U2 := TuraevViroWeights.theta_add A (i := x + z + 1) (j := x + y + 1) (k := y + z + 2)
    (a := z + 1) (b := x) (c := y + 1) (by omega) (by omega) (by omega)
  have V1 := TuraevViroWeights.theta_add A (i := y + z + 1) (j := x + z + 1) (k := x + y)
    (a := y) (b := z + 1) (c := x) (by omega) (by omega) (by omega)
  have V2 := TuraevViroWeights.theta_add A (i := y + z + 1) (j := x + z + 1) (k := x + y + 2)
    (a := y + 1) (b := z) (c := x + 1) (by omega) (by omega) (by omega)
  rw [show z + (x + 1) + y = x + y + z + 1 by omega, add_assoc _ 1 1, one_add_one_eq_two] at U1
  rw [show z + 1 + x + (y + 1) = x + y + z + 2 by omega] at U2
  rw [show y + (z + 1) + x = x + y + z + 1 by omega, add_assoc _ 1 1, one_add_one_eq_two] at V1
  rw [show y + 1 + z + (x + 1) = x + y + z + 2 by omega] at V2
  have e (n : ℕ) (h : n < r) : qFactorial (A ^ 2) n ≠ (0 : K) := hq.qFactorial_ne_zero h
  have e1 := e x (by omega)
  have e2 := e y (by omega)
  have e3 := e z (by omega)
  have e4 := e (x + y + z + 2) (by omega)
  have e5 := e (y + z) (by omega)
  have e6 := e (x + y) (by omega)
  have e7 := e (x + z + 1) (by omega)
  have d1 := hD x _ rfl (by omega)
  have d2 := hD y _ rfl (by omega)
  have d3 := hD z _ rfl (by omega)
  have d4 := hD (x + y + z + 2) (x + y + z + 3) (by push_cast; ring) hr
  have d5 := hD (y + z) (y + z + 1) (by push_cast; ring) (by omega)
  have d6 := hD (y + z + 1) (y + z + 2) (by push_cast; ring) (by omega)
  have d7 := hD (y + z + 2) (y + z + 3) (by push_cast; ring) (by omega)
  have d8 := hD (x + y) (x + y + 1) (by push_cast; ring) (by omega)
  have d9 := hD (x + y + 1) (x + y + 2) (by push_cast; ring) (by omega)
  have d10 := hD (x + y + 2) (x + y + 3) (by push_cast; ring) (by omega)
  have S1 := tet_add_add hq hr
  have S2 := tet_add_sub hq hr
  have S3 := tet_sub_add hq hr
  have S4 := tet_sub_sub hq hr
  rw [Finset.sum_pair (by omega), c1, t3]
  rcases hf with rfl | rfl <;> rcases hg with rfl | rfl
  · rw [if_pos rfl, R1, R2, R4, U1, U2, V1, S2, S4]
    simp only [t1, t2, F1, F2, F3, F4, F5, F6, F7, Nat.cast_add]
    field_simp
    linear_combination key
  · rw [if_neg (by omega), R1, R2, U1, U2, S1, S2, S3, S4]
    simp only [t1, t2, F1, F2, F3, F4, F5, F6, F7, F8, Nat.cast_add]
    field_simp
    ring
  · rw [if_neg (by omega), R1, R2, U1, U2, S1, S2, S3, S4]
    simp only [t1, t2, F1, F2, F3, F4, F5, F6, F7, F8, Nat.cast_add]
    field_simp
    ring
  · rw [if_pos rfl, R1, R2, R3, U1, U2, V2, S1, S3, t4, c2]
    simp only [t1, t2, F1, F2, F3, F4, F5, F6, F7, F8, Nat.cast_add]
    field_simp
    linear_combination key

end Recoupling

end Checks.TuraevViro
