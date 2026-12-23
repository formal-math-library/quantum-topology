import Mathlib.Analysis.Complex.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Canon.BMW.MinusTrace

/-!
# Walk graphs for the Birman–Murakami–Wenzl algebras

The minimal idempotents of the quotients of the Birman–Murakami–Wenzl algebras by the radicals
of the Markov trace are indexed by the walks from a root of a graded graph: the graph of the
tensor products with the vector representation. `BMW.WalkGraph r q` lists the properties of this
graph that the induction along the tower uses, for any complex parameters: nonzero weights `D`,
the eigenvalues `val` of the Jucys–Murphy elements on the edges, the generating function of the
weights around a vertex and its recursion along an edge, and the exchange of the two steps of an
ascending walk. A walk graph is positive when the weights have the signs of the powers of the
loop value, the eigenvalues are of modulus one and the exchanges have weights that are not
negative; this is what the positivity of the trace needs.

## Main definitions

* `BMW.murphyShift r q u`, `BMW.murphyFactor r q y u`: the two rational functions of the
  recursion of the generating functions.
* `BMW.crossWeight q v w`: the product of the two off-diagonal entries of a crossing.
* `BMW.WalkGraph r q`: the structure.
* `BMW.WalkGraph.IsPositive`: the positivity of a walk graph.
-/

open Filter

namespace BMW

/-- The shift `r⁻¹ / ((q - q⁻¹) u) - u / (u ^ 2 - r⁻²)` that turns the recursion of the
generating functions of the Jucys–Murphy elements into a multiplicative one. -/
noncomputable def murphyShift (r q : ℂˣ) (u : ℂ) : ℂ :=
  (r : ℂ)⁻¹ / (((q : ℂ) - (q : ℂ)⁻¹) * u) - u / (u ^ 2 - ((r : ℂ) ^ 2)⁻¹)

/-- The factor of the recursion at a step with eigenvalue `y`; its conjugate value is
`r⁻² y⁻¹`. -/
noncomputable def murphyFactor (r q : ℂˣ) (y u : ℂ) : ℂ :=
  (u - y) ^ 2 * (u - (q : ℂ) ^ 2 * (((r : ℂ) ^ 2 * y)⁻¹)) *
      (u - ((q : ℂ) ^ 2)⁻¹ * (((r : ℂ) ^ 2 * y)⁻¹)) /
    ((u - ((r : ℂ) ^ 2 * y)⁻¹) ^ 2 * (u - (q : ℂ) ^ 2 * y) * (u - ((q : ℂ) ^ 2)⁻¹ * y))

/-- The weight `1 - (q - q⁻¹)² v w / (w - v)²` of two successive ascending steps with different
eigenvalues `v`, `w`: the product of the two off-diagonal entries of the crossing between
them. -/
noncomputable def crossWeight (q : ℂˣ) (v w : ℂ) : ℂ :=
  1 - ((q : ℂ) - (q : ℂ)⁻¹) ^ 2 * v * w / (w - v) ^ 2

/-- The weight is symmetric in the two eigenvalues. -/
theorem crossWeight_comm (q : ℂˣ) (v w : ℂ) : crossWeight q v w = crossWeight q w v := by
  rw [crossWeight, crossWeight, ← neg_sub v w, neg_sq, mul_right_comm]

/-- For parameters on the unit circle the loop value is real. -/
theorem star_loop {r q : ℂˣ} (hr : star (r : ℂ) = (r : ℂ)⁻¹) (hq : star (q : ℂ) = (q : ℂ)⁻¹) :
    star (BWMAlgebra.loopValue (r : ℂ) q) = BWMAlgebra.loopValue (r : ℂ) q := by
  have h : BWMAlgebra.loopValue (r : ℂ) q = ((r : ℂ) - (r : ℂ)⁻¹) / ((q : ℂ) - (q : ℂ)⁻¹) + 1 := rfl
  rw [h, star_add, star_one, star_div₀, star_sub, star_sub, star_inv₀, star_inv₀, hr, hq,
    inv_inv, inv_inv, ← neg_sub (r : ℂ), ← neg_sub (q : ℂ), neg_div_neg_eq]

/-- The graph of the tensor products with the vector representation, seen by the induction along
the tower of Birman–Murakami–Wenzl algebras with parameters `r`, `q`. -/
structure WalkGraph (r q : ℂˣ) where
  /-- The vertices. -/
  V : Type
  /-- The neighbours of a vertex. -/
  nbr : V → Finset V
  /-- The root. -/
  root : V
  /-- The number of strands at which a vertex first occurs. -/
  deg : V → ℕ
  /-- The weight of a vertex, its quantum dimension. -/
  D : V → ℂ
  /-- The eigenvalue of the Jucys–Murphy element of a step. -/
  val : V → V → ℂ
  /-- Being neighbours is symmetric. -/
  mem_nbr_symm : ∀ {a b}, b ∈ nbr a → a ∈ nbr b
  /-- Neighbours differ by one in degree. -/
  deg_nbr : ∀ {a b}, b ∈ nbr a → deg b = deg a + 1 ∨ deg a = deg b + 1
  /-- The root has degree zero. -/
  deg_root : deg root = 0
  /-- Only the root has degree zero. -/
  eq_root_of_deg : ∀ {a}, deg a = 0 → a = root
  /-- A vertex other than the root has a neighbour below it. -/
  exists_lower : ∀ {a}, a ≠ root → ∃ b ∈ nbr a, deg b + 1 = deg a
  /-- The weights are not zero. -/
  D_ne_zero : ∀ a, D a ≠ 0
  /-- The root has weight one. -/
  D_root : D root = 1
  /-- The weights are an eigenvector of the graph with eigenvalue the loop value. -/
  sum_D : ∀ a, ∑ b ∈ nbr a, D b = BWMAlgebra.loopValue (r : ℂ) q * D a
  /-- The steps from the root have the eigenvalue `1`. -/
  val_root : ∀ {a}, a ∈ nbr root → val root a = 1
  /-- The two directions of an edge have eigenvalues with product `r⁻²`. -/
  val_mul_val : ∀ {a b}, b ∈ nbr a → val a b * val b a = ((r : ℂ) ^ 2)⁻¹
  /-- Two ascending steps from one vertex have different eigenvalues. -/
  val_injOn : ∀ {a b c}, b ∈ nbr a → c ∈ nbr a → deg b = deg a + 1 → deg c = deg a + 1 →
    val a b = val a c → b = c
  /-- The recursion of the generating functions of the weights along an edge. -/
  recursion : ∀ {a b}, b ∈ nbr a → ∀ᶠ u : ℂ in cofinite,
    (D b)⁻¹ * (∑ c ∈ nbr b, D c / (u - val b c)) + murphyShift r q u =
      ((D a)⁻¹ * (∑ c ∈ nbr a, D c / (u - val a c)) + murphyShift r q u) *
        murphyFactor r q (val a b) u
  /-- Two successive ascending steps have different eigenvalues. -/
  step : ∀ {a b c}, b ∈ nbr a → c ∈ nbr b → deg b = deg a + 1 → deg c = deg b + 1 →
    val a b ≠ val b c
  /-- If their weight is not zero, the two steps can be exchanged. -/
  swap : ∀ {a b c}, b ∈ nbr a → c ∈ nbr b → deg b = deg a + 1 → deg c = deg b + 1 →
    crossWeight q (val a b) (val b c) ≠ 0 →
    ∃ b', b' ∈ nbr a ∧ c ∈ nbr b' ∧ deg b' = deg a + 1 ∧ val a b' = val b c ∧
      val b' c = val a b
  /-- Two different vertices below a vertex are the middles of two exchanged walks. -/
  diamond : ∀ {b b' c}, c ∈ nbr b → c ∈ nbr b' → deg c = deg b + 1 → deg c = deg b' + 1 →
    b ≠ b' → ∃ a, b ∈ nbr a ∧ b' ∈ nbr a ∧ deg b = deg a + 1 ∧
      val a b' = val b c ∧ val a b = val b' c ∧ crossWeight q (val a b) (val b c) ≠ 0

namespace WalkGraph

variable {r q : ℂˣ} (Γ : WalkGraph r q)

/-- The positivity of a walk graph: the weight of a vertex is a positive multiple of the power of
the loop value to its degree, the eigenvalues are of modulus one, and the weights of two
ascending steps are not negative. -/
structure IsPositive : Prop where
  /-- The weights have the signs of the powers of the loop value. -/
  exists_pos : ∀ a, ∃ w : ℝ, 0 < w ∧ Γ.D a = BWMAlgebra.loopValue (r : ℂ) q ^ Γ.deg a * w
  /-- The eigenvalues are of modulus one. -/
  norm_val : ∀ {a b}, b ∈ Γ.nbr a → ‖Γ.val a b‖ = 1
  /-- The weights of two ascending steps are not negative. -/
  crossWeight_nonneg : ∀ {a b c}, b ∈ Γ.nbr a → c ∈ Γ.nbr b → Γ.deg b = Γ.deg a + 1 →
    Γ.deg c = Γ.deg b + 1 → ∃ w : ℝ, 0 ≤ w ∧ crossWeight q (Γ.val a b) (Γ.val b c) = w

/-- The eigenvalues of the steps are not zero. -/
theorem val_ne_zero {a b : Γ.V} (h : b ∈ Γ.nbr a) : Γ.val a b ≠ 0 :=
  left_ne_zero_of_mul (b := Γ.val b a) (by rw [Γ.val_mul_val h]; simp)

/-- Two ascending steps to one vertex have different eigenvalues. -/
theorem val_injOn_lower {b b' c : Γ.V} (hb : c ∈ Γ.nbr b) (hb' : c ∈ Γ.nbr b')
    (db : Γ.deg c = Γ.deg b + 1) (db' : Γ.deg c = Γ.deg b' + 1)
    (h : Γ.val b c = Γ.val b' c) : b = b' := by
  by_contra hne
  obtain ⟨a, h1, h2, h3, h4, h5, -⟩ := Γ.diamond hb hb' db db' hne
  exact hne (Γ.val_injOn h1 h2 h3 (by omega) (by rw [h5, ← h, ← h4]))

/-- The generating function of the weights around a vertex: the sum over the neighbours `b` of
`D b / D a / (u - val a b)`. -/
noncomputable def gen (a : Γ.V) (u : ℂ) : ℂ :=
  (Γ.D a)⁻¹ * ∑ c ∈ Γ.nbr a, Γ.D c / (u - Γ.val a c)

/-- The recursion of the generating functions, in terms of `BMW.WalkGraph.gen`. -/
theorem gen_recursion {a b : Γ.V} (h : b ∈ Γ.nbr a) :
    ∀ᶠ u : ℂ in cofinite, Γ.gen b u + murphyShift r q u =
      (Γ.gen a u + murphyShift r q u) * murphyFactor r q (Γ.val a b) u :=
  Γ.recursion h

/-- The generating function at the root is `x / (u - 1)`. -/
theorem gen_root (u : ℂ) :
    Γ.gen Γ.root u = BWMAlgebra.loopValue (r : ℂ) q / (u - 1) := by
  rw [gen, Finset.sum_congr rfl fun c hc => by rw [Γ.val_root hc], ← Finset.sum_div, Γ.sum_D,
    Γ.D_root, mul_one, inv_one, one_mul]

end WalkGraph

end BMW
