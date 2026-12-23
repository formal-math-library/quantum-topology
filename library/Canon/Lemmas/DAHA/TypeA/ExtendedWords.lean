/-
Identities between words in the extended affine braid group with a second affine generator.
-/
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Group
import Mathlib.Data.Nat.Choose.Basic

/-!
# Words in the generators of a double affine braid group of type A

A group with elements `t 0, …, t (n - 1)`, `x`, `p` and central `e`, `z`, subject to the
relations that the invertible generators `T_i`, `X_1`, `π` of a double affine Hecke algebra of
type A satisfy.  The lemmas show that replacing `x` by `c y x`, for `y = p t (n-1) ⋯ t 0` or its
inverse and a central `c`, respects the relations, and compute the products of the elements
`X_i`.
-/

namespace DAHA.TypeA.Words

section Monoid

variable {G : Type*} [Monoid G]

/-- The product `t (k - 1) ⋯ t 0`. -/
def down (t : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => t k * down t k

/-- The product `t 0 ⋯ t (k - 1)`. -/
def up (t : ℕ → G) : ℕ → G
  | 0 => 1
  | k + 1 => up t k * t k

/-- The element `X_k`, that is `t (k - 1) ⋯ t 0 x t 0 ⋯ t (k - 1)`. -/
def lift (t : ℕ → G) (x : G) (k : ℕ) : G :=
  down t k * x * up t k

/-- The product of the first `k` of the elements `X_i`, in increasing order. -/
def liftProd (t : ℕ → G) (x : G) : ℕ → G
  | 0 => 1
  | k + 1 => liftProd t x k * lift t x k

/-- The element `X_0` is `x`. -/
theorem lift_zero (t : ℕ → G) (x : G) : lift t x 0 = x := by simp [lift, down, up]

/-- The recursion `X_(k+1) = t k X_k t k`. -/
theorem lift_succ (t : ℕ → G) (x : G) (k : ℕ) : lift t x (k + 1) = t k * lift t x k * t k := by
  simp [lift, down, up, mul_assoc]

/-- A monoid homomorphism moves the words to the words in the images. -/
theorem map_down {H F : Type*} [Monoid H] [FunLike F G H] [MonoidHomClass F G H] (f : F)
    (t : ℕ → G) (k : ℕ) : f (down t k) = down (f ∘ t) k := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [down, down, map_mul, ih]; rfl

/-- A monoid homomorphism moves the words to the words in the images. -/
theorem map_up {H F : Type*} [Monoid H] [FunLike F G H] [MonoidHomClass F G H] (f : F)
    (t : ℕ → G) (k : ℕ) : f (up t k) = up (f ∘ t) k := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [up, up, map_mul, ih]; rfl

/-- A monoid homomorphism moves the elements `X_k` to those of the images. -/
theorem map_lift {H F : Type*} [Monoid H] [FunLike F G H] [MonoidHomClass F G H] (f : F)
    (t : ℕ → G) (x : G) (k : ℕ) : f (lift t x k) = lift (f ∘ t) (f x) k := by
  rw [lift, lift, map_mul, map_mul, map_down, map_up]

/-- A monoid homomorphism moves the products of the `X_i` to those of the images. -/
theorem map_liftProd {H F : Type*} [Monoid H] [FunLike F G H] [MonoidHomClass F G H] (f : F)
    (t : ℕ → G) (x : G) (k : ℕ) : f (liftProd t x k) = liftProd (f ∘ t) (f x) k := by
  induction k with
  | zero => exact map_one f
  | succ k ih => rw [liftProd, liftProd, map_mul, ih, map_lift]

end Monoid

variable {G : Type*} [Group G]

/-- The relations that `t`, `x`, `p` and the central elements `e`, `z` are assumed to satisfy in
the lemmas below: the relations among the invertible generators of the algebra, without the
quadratic one. -/
def Rels (n : ℕ) (t : ℕ → G) (x p e z : G) : Prop :=
  (∀ g, Commute e g) ∧ (∀ g, Commute z g) ∧
  (∀ i, i + 1 < n → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1)) ∧
  (∀ i j, i + 1 < j → j < n → Commute (t i) (t j)) ∧
  (∀ j, 1 ≤ j → j < n → Commute x (t j)) ∧
  (0 < n → Commute x (t 0 * x * t 0)) ∧
  (∀ i, i + 1 < n → p * t i = t (i + 1) * p) ∧
  (∀ m, n = m + 1 → p * p * t m = t 0 * (p * p)) ∧
  (0 < n → p * x = e * (t 0 * x * t 0) * p) ∧
  p * lift t x n = z * x * p

variable {n : ℕ} {t : ℕ → G} {x p e z : G}

/-- The product `t k ⋯ t 0` ends in `t 0`. -/
theorem down_succ (t : ℕ → G) (k : ℕ) : down t (k + 1) = down (fun i => t (i + 1)) k * t 0 := by
  induction k with
  | zero => simp [down]
  | succ k ih => rw [down, ih, ← mul_assoc]; rfl

/-- An element that commutes with the letters commutes with their product. -/
theorem commute_down (t : ℕ → G) (g : G) (k : ℕ) (h : ∀ i < k, Commute g (t i)) :
    Commute g (down t k) := by
  induction k with
  | zero => exact Commute.one_right g
  | succ k ih => exact (h k k.lt_succ_self).mul_right (ih fun i hi => h i (by omega))

/-- An element that commutes with the letters commutes with their product. -/
theorem commute_up (t : ℕ → G) (g : G) (k : ℕ) (h : ∀ i < k, Commute g (t i)) :
    Commute g (up t k) := by
  induction k with
  | zero => exact Commute.one_right g
  | succ k ih => exact (ih fun i hi => h i (by omega)).mul_right (h k k.lt_succ_self)

/-- An element that moves each letter to the next one moves their product. -/
theorem shift_down (g : G) (k : ℕ) (h : ∀ i < k, g * t i = t (i + 1) * g) :
    g * down t k = down (fun i => t (i + 1)) k * g := by
  induction k with
  | zero => simp [down]
  | succ k ih =>
    rw [down, ← mul_assoc, h k k.lt_succ_self, mul_assoc, ih fun i hi => h i (by omega),
      ← mul_assoc]
    rfl

namespace Rels

/-- The relations, from each of them. -/
theorem mk (e_central : ∀ g, Commute e g) (z_central : ∀ g, Commute z g)
    (braid : ∀ i, i + 1 < n → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1))
    (far : ∀ i j, i + 1 < j → j < n → Commute (t i) (t j))
    (x_far : ∀ j, 1 ≤ j → j < n → Commute x (t j))
    (x_braid : 0 < n → Commute x (t 0 * x * t 0))
    (p_shift : ∀ i, i + 1 < n → p * t i = t (i + 1) * p)
    (p_sq : ∀ m, n = m + 1 → p * p * t m = t 0 * (p * p))
    (p_x : 0 < n → p * x = e * (t 0 * x * t 0) * p)
    (p_last : p * lift t x n = z * x * p) : Rels n t x p e z :=
  ⟨e_central, z_central, braid, far, x_far, x_braid, p_shift, p_sq, p_x, p_last⟩

variable (R : Rels n t x p e z)
include R

/-- The element `e` is central. -/
theorem e_central : ∀ g, Commute e g := R.1

/-- The element `z` is central. -/
theorem z_central : ∀ g, Commute z g := R.2.1

/-- The braid relation of neighbouring letters. -/
theorem braid : ∀ i, i + 1 < n → t i * t (i + 1) * t i = t (i + 1) * t i * t (i + 1) := R.2.2.1

/-- Distant letters commute. -/
theorem far : ∀ i j, i + 1 < j → j < n → Commute (t i) (t j) := R.2.2.2.1

/-- The element `x` commutes with the letters after the first. -/
theorem x_far : ∀ j, 1 ≤ j → j < n → Commute x (t j) := R.2.2.2.2.1

/-- The element `x` commutes with `X_2`. -/
theorem x_braid : 0 < n → Commute x (t 0 * x * t 0) := R.2.2.2.2.2.1

/-- The element `p` moves each letter to the next one. -/
theorem p_shift : ∀ i, i + 1 < n → p * t i = t (i + 1) * p := R.2.2.2.2.2.2.1

/-- The square of `p` moves the last letter to the first. -/
theorem p_sq : ∀ m, n = m + 1 → p * p * t m = t 0 * (p * p) := R.2.2.2.2.2.2.2.1

/-- The element `p` carries `x` to `e X_2`. -/
theorem p_x : 0 < n → p * x = e * (t 0 * x * t 0) * p := R.2.2.2.2.2.2.2.2.1

/-- The element `p` carries the last of the `X_i` to `z x`. -/
theorem p_last : p * lift t x n = z * x * p := R.2.2.2.2.2.2.2.2.2

/-- Moving a letter through `t (k - 1) ⋯ t 0`. -/
theorem down_shift {j k : ℕ} (hj : j + 1 < k) (hk : k ≤ n) :
    down t k * t (j + 1) = t j * down t k := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (j + 1) k with h | h
    · rw [down, mul_assoc, ih h (by omega), ← mul_assoc, ← (R.far j k h (by omega)).eq, mul_assoc]
    · obtain rfl : k = j + 1 := by omega
      have hc : Commute (t (j + 1)) (down t j) :=
        commute_down t _ j fun i hi => (R.far i (j + 1) (by omega) (by omega)).symm
      rw [down, down]
      calc t (j + 1) * (t j * down t j) * t (j + 1)
          = t (j + 1) * t j * (down t j * t (j + 1)) := by group
        _ = (t (j + 1) * t j * t (j + 1)) * down t j := by rw [← hc.eq]; group
        _ = (t j * t (j + 1) * t j) * down t j := by rw [R.braid j (by omega)]
        _ = t j * (t (j + 1) * (t j * down t j)) := by group

/-- Moving a letter through `t 0 ⋯ t (k - 1)`. -/
theorem up_shift {j k : ℕ} (hj : j + 1 < k) (hk : k ≤ n) :
    up t k * t j = t (j + 1) * up t k := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge (j + 1) k with h | h
    · rw [up, mul_assoc, ← (R.far j k h (by omega)).eq, ← mul_assoc, ih h (by omega), mul_assoc]
    · obtain rfl : k = j + 1 := by omega
      have hc : Commute (t (j + 1)) (up t j) :=
        commute_up t _ j fun i hi => (R.far i (j + 1) (by omega) (by omega)).symm
      rw [up, up]
      calc up t j * t j * t (j + 1) * t j
          = up t j * (t j * t (j + 1) * t j) := by group
        _ = up t j * (t (j + 1) * t j * t (j + 1)) := by rw [R.braid j (by omega)]
        _ = (up t j * t (j + 1)) * (t j * t (j + 1)) := by group
        _ = t (j + 1) * (up t j * t j * t (j + 1)) := by rw [← hc.eq]; group

/-- The element `y = p t (n - 1) ⋯ t 0` commutes with `t j` for `j ≥ 1`. -/
theorem y_far {j : ℕ} (h1 : 1 ≤ j) (hj : j < n) : Commute (p * down t n) (t j) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  show p * down t n * t (i + 1) = t (i + 1) * (p * down t n)
  rw [mul_assoc, R.down_shift hj le_rfl, ← mul_assoc, R.p_shift i hj, mul_assoc]

/-- The conjugate of `y` by `p` is its conjugate by `t 0`. -/
theorem p_y (hn : 0 < n) :
    p * (p * down t n) = t 0 * (p * down t n) * (t 0)⁻¹ * p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : p * down t m = down (fun i => t (i + 1)) m * p :=
    shift_down p m fun i hi => R.p_shift i (by omega)
  calc p * (p * down t (m + 1)) = (p * p * t m) * down t m := by rw [down]; group
    _ = t 0 * p * (p * down t m) := by rw [R.p_sq m rfl]; group
    _ = t 0 * p * (down (fun i => t (i + 1)) m * p) := by rw [h1]
    _ = t 0 * (p * down t (m + 1)) * (t 0)⁻¹ * p := by rw [down_succ]; group

/-- The first two of the elements `Y_i` have a product commuting with `t 0`. -/
theorem y_pair (hn : 0 < n) :
    Commute (p * down t n * (t 0)⁻¹ * (p * down t n) * (t 0)⁻¹) (t 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set W := down (fun i => t (i + 1)) m
  have h1 : p * down t m = W * p := shift_down p m fun i hi => R.p_shift i (by omega)
  have h2 : down t (m + 1) * W = down t m * down t (m + 1) := by
    have : ∀ k ≤ m, down t (m + 1) * down (fun i => t (i + 1)) k =
        down t k * down t (m + 1) := by
      intro k hk
      induction k with
      | zero => simp [down]
      | succ k ih =>
        show down t (m + 1) * (t (k + 1) * down (fun i => t (i + 1)) k) = _
        rw [← mul_assoc, R.down_shift (by omega) le_rfl, mul_assoc, ih (by omega), ← mul_assoc]
        rfl
    exact this m le_rfl
  have hd : down t (m + 1) = W * t 0 := down_succ t m
  have hy : p * down t (m + 1) * (t 0)⁻¹ * (p * down t (m + 1)) * (t 0)⁻¹
      = p * (W * p) * W := by rw [hd]; group
  rw [hy, ← h1]
  show p * (p * down t m) * W * t 0 = t 0 * (p * (p * down t m) * W)
  calc p * (p * down t m) * W * t 0 = p * p * (down t m * down t (m + 1)) := by rw [hd]; group
    _ = p * p * (down t (m + 1) * W) := by rw [h2]
    _ = (p * p * t m) * (down t m * W) := by rw [down]; group
    _ = t 0 * (p * (p * down t m) * W) := by rw [R.p_sq m rfl]; group

/-- The commutation of `x` with `y`, seen through `t 0`. -/
theorem x_t_y (hn : 0 < n) :
    x * t 0 * (p * down t n) = e⁻¹ * ((t 0)⁻¹ * (p * down t n) * (t 0)⁻¹ * x * t 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set W := down (fun i => t (i + 1)) m
  have hW : Commute x W := commute_down _ _ m fun i hi => R.x_far (i + 1) (by omega) (by omega)
  rw [down_succ]
  symm
  calc e⁻¹ * ((t 0)⁻¹ * (p * (W * t 0)) * (t 0)⁻¹ * x * t 0)
      = e⁻¹ * ((t 0)⁻¹ * p * (W * x) * t 0) := by group
    _ = e⁻¹ * ((t 0)⁻¹ * (p * x) * W * t 0) := by rw [← hW.eq]; group
    _ = e⁻¹ * (((t 0)⁻¹ * e) * (t 0 * x * t 0) * p * W * t 0) := by rw [R.p_x hn]; group
    _ = x * t 0 * (p * (W * t 0)) := by rw [← (R.e_central (t 0)⁻¹).eq]; group

/-- The commutation of `x` with the inverse of `y`, seen through `t 0`. -/
theorem x_t_y_inv (hn : 0 < n) :
    x * t 0 * (p * down t n)⁻¹ = e * (t 0 * (p * down t n)⁻¹ * t 0 * x * t 0) := by
  have h := R.x_t_y hn
  generalize p * down t n = y at h ⊢
  calc x * t 0 * y⁻¹ = t 0 * y⁻¹ * t 0 * ((t 0)⁻¹ * y * (t 0)⁻¹ * x * t 0) * y⁻¹ := by group
    _ = t 0 * y⁻¹ * t 0 * (e * (x * t 0 * y)) * y⁻¹ := by rw [h]; group
    _ = ((t 0 * y⁻¹ * t 0) * e) * (x * t 0) := by group
    _ = e * (t 0 * y⁻¹ * t 0 * x * t 0) := by rw [← (R.e_central _).eq]; group

/-- A central element times a product `g x` keeps `X_1` commuting with `X_2`. -/
theorem twist_x_braid {g a : G} {c : G} (hc : ∀ h, Commute c h) (ha : ∀ h, Commute a h)
    {K : G} (hxg : x * t 0 * g = a * (K * x * t 0)) (hK : Commute (g * K) (t 0))
    (hn : 0 < n) : Commute (c * g * x) (t 0 * (c * g * x) * t 0) := by
  have hx : x * t 0 * (x * t 0) = t 0 * x * (t 0 * x) := by
    calc x * t 0 * (x * t 0) = x * (t 0 * x * t 0) := by group
      _ = t 0 * x * t 0 * x := (R.x_braid hn).eq
      _ = t 0 * x * (t 0 * x) := by group
  show c * g * x * (t 0 * (c * g * x) * t 0) = t 0 * (c * g * x) * t 0 * (c * g * x)
  calc c * g * x * (t 0 * (c * g * x) * t 0)
      = (c * g * x * t 0 * c) * (g * x * t 0) := by group
    _ = c * c * g * (x * t 0 * g) * x * t 0 := by
          rw [← (hc (c * g * x * t 0)).eq]; group
    _ = c * c * (g * a) * (K * x * t 0) * x * t 0 := by rw [hxg]; group
    _ = c * c * a * (g * K) * (x * t 0 * (x * t 0)) := by rw [← (ha g).eq]; group
    _ = c * c * a * ((g * K) * t 0) * (x * (t 0 * x)) := by rw [hx]; group
    _ = c * c * a * (t 0 * (g * K)) * (x * (t 0 * x)) := by rw [hK.eq]
    _ = c * c * (a * (t 0 * g)) * (K * x * t 0) * x := by group
    _ = c * c * (t 0 * g) * (a * (K * x * t 0)) * x := by rw [(ha (t 0 * g)).eq]; group
    _ = c * (c * t 0) * g * (x * t 0 * g) * x := by rw [← hxg]; group
    _ = (c * (t 0 * c * g * x * t 0)) * g * x := by rw [(hc (t 0)).eq]; group
    _ = t 0 * (c * g * x) * t 0 * (c * g * x) := by
          rw [(hc (t 0 * c * g * x * t 0)).eq]; group

/-- The element `p` carries `X_i` to `e X_(i+1)`. -/
theorem p_lift {i : ℕ} (hi : i < n) : p * lift t x i = e * lift t x (i + 1) * p := by
  induction i with
  | zero => rw [lift_zero, lift_succ, lift_zero]; exact R.p_x hi
  | succ i ih =>
    rw [lift_succ, lift_succ t x (i + 1)]
    calc p * (t i * lift t x i * t i) = (p * t i) * lift t x i * t i := by group
      _ = t (i + 1) * (p * lift t x i) * t i := by rw [R.p_shift i hi]; group
      _ = t (i + 1) * (e * lift t x (i + 1) * p) * t i := by rw [ih (by omega)]
      _ = (t (i + 1) * e) * lift t x (i + 1) * (p * t i) := by group
      _ = e * t (i + 1) * lift t x (i + 1) * (t (i + 1) * p) := by
            rw [R.p_shift i hi, ← (R.e_central _).eq]
      _ = e * (t (i + 1) * lift t x (i + 1) * t (i + 1)) * p := by group

/-- The product `x t 0 ⋯ t (k - 1)`, raised to the power `k + 1`, is `X_0 ⋯ X_k`. -/
theorem pow_x_up {k : ℕ} (hk : k ≤ n) : (x * up t k) ^ (k + 1) = liftProd t x (k + 1) := by
  induction k with
  | zero => simp [up, liftProd, lift_zero]
  | succ k ih =>
    set ψ := x * up t k
    have key : ∀ j ≤ k + 1, (x * up t (k + 1)) ^ j =
        ψ ^ j * down (fun i => t (k + 1 - j + i)) j := by
      intro j hj
      induction j with
      | zero => simp [down]
      | succ j jh =>
        rw [pow_succ, jh (by omega), pow_succ ψ j]
        have hx : Commute x (down (fun i => t (k + 1 - j + i)) j) :=
          commute_down _ _ j fun i hi => R.x_far _ (by omega) (by omega)
        have hmove : down (fun i => t (k + 1 - j + i)) j * up t (k + 1) =
            up t k * down (fun i => t (k + 1 - (j + 1) + i)) (j + 1) := by
          have : ∀ a ≤ j, down (fun i => t (k + 1 - j + i)) a * up t (k + 1) =
              up t (k + 1) * down (fun i => t (k + 1 - (j + 1) + i)) a := by
            intro a ha
            induction a with
            | zero => simp [down]
            | succ a ah =>
              rw [down, down, mul_assoc, ah (by omega), ← mul_assoc, ← mul_assoc]
              congr 1
              have := R.up_shift (j := k + 1 - (j + 1) + a) (k := k + 1) (by omega) hk
              rw [show k + 1 - j + a = k + 1 - (j + 1) + a + 1 by omega]
              exact this.symm
          rw [this j le_rfl, up, mul_assoc, down]
          congr 2
          exact congrArg t (by omega)
        calc ψ ^ j * down (fun i => t (k + 1 - j + i)) j * (x * up t (k + 1))
            = ψ ^ j * (down (fun i => t (k + 1 - j + i)) j * x) * up t (k + 1) := by group
          _ = ψ ^ j * x * (down (fun i => t (k + 1 - j + i)) j * up t (k + 1)) := by
                rw [← hx.eq]; group
          _ = ψ ^ j * (x * up t k) * down (fun i => t (k + 1 - (j + 1) + i)) (j + 1) := by
                rw [hmove]; group
    have h1 := key (k + 1) le_rfl
    simp only [Nat.sub_self, zero_add] at h1
    rw [pow_succ, h1, ih (by omega)]
    show _ = liftProd t x (k + 1) * lift t x (k + 1)
    simp only [lift, mul_assoc]

/-- The power `(x p)^k` is the product of the first `k` of the `X_i` times `p^k`, up to the
central factor `e ^ (k.choose 2)`. -/
theorem pow_x_p {k : ℕ} (hk : k ≤ n + 1) :
    (x * p) ^ k = e ^ k.choose 2 * liftProd t x k * p ^ k := by
  induction k with
  | zero => simp [liftProd]
  | succ k ih =>
    have hprod : ∀ j ≤ k, x * p * liftProd t x j = e ^ j * liftProd t x (j + 1) * p := by
      intro j hj
      induction j with
      | zero => simp [liftProd, lift_zero]
      | succ j jh =>
        have hc := ((R.e_central (liftProd t x (j + 1))).symm).eq
        calc x * p * liftProd t x (j + 1) = (x * p * liftProd t x j) * lift t x j := by
              simp only [liftProd, mul_assoc]
          _ = e ^ j * liftProd t x (j + 1) * (p * lift t x j) := by rw [jh (by omega)]; group
          _ = e ^ j * (liftProd t x (j + 1) * e) * lift t x (j + 1) * p := by
                rw [R.p_lift (by omega)]; group
          _ = e ^ j * (e * liftProd t x (j + 1)) * lift t x (j + 1) * p := by rw [hc]
          _ = e ^ (j + 1) * liftProd t x (j + 1 + 1) * p := by
                simp only [pow_succ, liftProd, mul_assoc]
    have hc := ((R.e_central (x * p)).pow_left (k.choose 2)).symm.eq
    rw [pow_succ', ih (by omega), Nat.choose_succ_succ, Nat.choose_one_right, add_comm k,
      pow_add, pow_succ']
    calc x * p * (e ^ k.choose 2 * liftProd t x k * p ^ k)
        = (x * p * e ^ k.choose 2) * liftProd t x k * p ^ k := by group
      _ = e ^ k.choose 2 * (x * p * liftProd t x k) * p ^ k := by rw [hc]; group
      _ = e ^ k.choose 2 * e ^ k * liftProd t x (k + 1) * (p * p ^ k) := by
            rw [hprod k le_rfl]; group

/-- Replacing `p` by `c g p` respects the relations, if `g` satisfies the rules that `x` and its
inverse satisfy. -/
theorem pi_twist {c a g g' : G} (hc : ∀ h, Commute c h) (ha : ∀ h, Commute a h)
    (hfar : ∀ j, 1 ≤ j → j < n → Commute g (t j)) (hgx : Commute g x)
    (hg2 : 0 < n → Commute g (t 0 * x * t 0)) (hpg : 0 < n → p * g = a * g' * p)
    (hpair : 0 < n → Commute (g * g') (t 0)) : Rels n t x (c * g * p) e z :=
  Rels.mk
    (e_central := R.e_central)
    (z_central := R.z_central)
    (braid := R.braid)
    (far := R.far)
    (x_far := R.x_far)
    (x_braid := R.x_braid)
    (p_shift := fun i hi => by
       have h := (hfar (i + 1) (by omega) hi).eq
       calc c * g * p * t i = c * g * (p * t i) := by group
         _ = c * (g * t (i + 1)) * p := by rw [R.p_shift i hi]; group
         _ = (c * t (i + 1)) * g * p := by rw [h]; group
         _ = t (i + 1) * (c * g * p) := by rw [(hc _).eq]; group)
    (p_sq := fun m hm => by
       subst hm
       have hq : c * g * p * (c * g * p) = c * c * a * (g * g') * (p * p) := by
         calc c * g * p * (c * g * p) = c * (g * p * c) * g * p := by group
           _ = c * c * g * (p * g) * p := by rw [← (hc (g * p)).eq]; group
           _ = c * c * (g * a) * g' * (p * p) := by rw [hpg (by omega)]; group
           _ = c * c * a * (g * g') * (p * p) := by rw [← (ha g).eq]; group
       have hcc : Commute (c * c * a) (t 0) := ((hc _).mul_left (hc _)).mul_left (ha _)
       rw [hq]
       calc c * c * a * (g * g') * (p * p) * t m
           = c * c * a * (g * g') * (t 0 * (p * p)) := by rw [← R.p_sq m rfl]; group
         _ = c * c * a * (g * g' * t 0) * (p * p) := by group
         _ = c * c * a * t 0 * (g * g') * (p * p) := by rw [(hpair (by omega)).eq]; group
         _ = t 0 * (c * c * a * (g * g') * (p * p)) := by rw [hcc.eq]; group)
    (p_x := fun hn => by
       calc c * g * p * x = c * g * (p * x) := by group
         _ = c * (g * e) * (t 0 * x * t 0) * p := by rw [R.p_x hn]; group
         _ = (c * e) * (g * (t 0 * x * t 0)) * p := by rw [← (R.e_central g).eq]; group
         _ = e * c * (t 0 * x * t 0 * g) * p := by rw [(hc e).eq, (hg2 hn).eq]
         _ = e * (c * (t 0 * x * t 0)) * g * p := by group
         _ = e * (t 0 * x * t 0) * (c * g * p) := by rw [(hc _).eq]; group)
    (p_last := by
       calc c * g * p * lift t x n = c * g * (p * lift t x n) := by group
         _ = c * (g * z) * x * p := by rw [R.p_last]; group
         _ = (c * z) * (g * x) * p := by rw [← (R.z_central g).eq]; group
         _ = z * (c * x) * g * p := by rw [(hc z).eq, hgx.eq]; group
         _ = z * x * (c * g * p) := by rw [(hc x).eq]; group)

/-- The product of `x` and `X_2` commutes with `t 0`. -/
theorem x_pair (hn : 0 < n) : Commute (x * (t 0 * x * t 0)) (t 0) := by
  show x * (t 0 * x * t 0) * t 0 = t 0 * (x * (t 0 * x * t 0))
  calc x * (t 0 * x * t 0) * t 0 = t 0 * x * t 0 * x * t 0 := by rw [(R.x_braid hn).eq]
    _ = t 0 * (x * t 0 * x * t 0) := by group
    _ = t 0 * (x * (t 0 * x * t 0)) := by group

/-- Replacing `p` by `c x p` respects the relations. -/
theorem plus {c : G} (hc : ∀ h, Commute c h) : Rels n t x (c * x * p) e z :=
  R.pi_twist hc R.e_central R.x_far (Commute.refl x) R.x_braid R.p_x R.x_pair

/-- Replacing `p` by `c x⁻¹ p` respects the relations. -/
theorem plus_inv {c : G} (hc : ∀ h, Commute c h) : Rels n t x (c * x⁻¹ * p) e z :=
  R.pi_twist hc (a := e⁻¹) (fun h => (R.e_central h).inv_left) (g' := (t 0 * x * t 0)⁻¹)
    (fun j h1 hj => (R.x_far j h1 hj).inv_left) (Commute.refl x).inv_left
    (fun hn => (R.x_braid hn).inv_left)
    (fun hn => by
      have h := R.p_x hn
      generalize t 0 * x * t 0 = w at h ⊢
      have hw : p * x⁻¹ = w⁻¹ * e⁻¹ * p := by
        calc p * x⁻¹ = w⁻¹ * e⁻¹ * (e * w * p) * x⁻¹ := by group
          _ = w⁻¹ * e⁻¹ * (p * x) * x⁻¹ := by rw [h]
          _ = w⁻¹ * e⁻¹ * p := by group
      rw [hw, ((R.e_central w⁻¹).inv_left).eq])
    (fun hn => by
      have h := (R.x_pair hn).inv_left
      rw [mul_inv_rev, ← ((R.x_braid hn).inv_left.inv_right).eq] at h
      exact h)

/-- Replacing `x` by `c g x` respects the relations, if `g` satisfies the rules that `y` and its
inverse satisfy. -/
theorem minus {c g : G} (hc : ∀ h, Commute c h)
    (hfar : ∀ j, 1 ≤ j → j < n → Commute g (t j))
    (hpg : 0 < n → p * g = t 0 * g * (t 0)⁻¹ * p)
    (hbraid : 0 < n → Commute (c * g * x) (t 0 * (c * g * x) * t 0))
    (hlast : p * (down t n * (g * x) * up t n) = z * (g * x * p)) :
    Rels n t (c * g * x) p e z :=
  Rels.mk
    (e_central := R.e_central)
    (z_central := R.z_central)
    (braid := R.braid)
    (far := R.far)
    (x_far := fun j h1 hj => ((hc _).mul_left (hfar j h1 hj)).mul_left (R.x_far j h1 hj))
    (x_braid := hbraid)
    (p_shift := R.p_shift)
    (p_sq := R.p_sq)
    (p_x := fun hn => by
       calc p * (c * g * x) = (p * c) * g * x := by group
         _ = c * (p * g) * x := by rw [← (hc p).eq]; group
         _ = c * t 0 * g * (t 0)⁻¹ * (p * x) := by rw [hpg hn]; group
         _ = c * t 0 * g * (((t 0)⁻¹) * e) * (t 0 * x * t 0) * p := by rw [R.p_x hn]; group
         _ = (c * t 0 * g * e) * (x * t 0) * p := by rw [← (R.e_central (t 0)⁻¹).eq]; group
         _ = e * ((c * t 0) * g * x * t 0) * p := by rw [← (R.e_central (c * t 0 * g)).eq]; group
         _ = e * (t 0 * (c * g * x) * t 0) * p := by rw [(hc (t 0)).eq]; group)
    (p_last := by
       calc p * lift t (c * g * x) n = (p * down t n * c) * (g * x) * up t n := by
             rw [lift]; group
         _ = c * (p * (down t n * (g * x) * up t n)) := by rw [← (hc (p * down t n)).eq]; group
         _ = (c * z) * (g * x * p) := by rw [hlast]; group
         _ = z * (c * g * x) * p := by rw [(hc z).eq]; group)

/-- The identity `y x t 0 ⋯ t (n - 1) = z x p`. -/
theorem y_x_up : p * down t n * x * up t n = z * x * p := by
  rw [← R.p_last, lift]; group

/-- Replacing `x` by `c y x` respects the relations. -/
theorem minus_y {c : G} (hc : ∀ h, Commute c h) :
    Rels n t (c * (p * down t n) * x) p e z :=
  R.minus hc (fun _ h1 hj => R.y_far h1 hj) R.p_y
    (fun hn => R.twist_x_braid hc (fun h => (R.e_central h).inv_left)
      (K := (t 0)⁻¹ * (p * down t n) * (t 0)⁻¹)
      (R.x_t_y hn)
      (by simpa only [mul_assoc] using R.y_pair hn) hn)
    (by
      calc p * (down t n * (p * down t n * x) * up t n)
          = p * down t n * (p * down t n * x * up t n) := by group
        _ = p * down t n * z * x * p := by rw [R.y_x_up]; group
        _ = z * (p * down t n * x * p) := by rw [← (R.z_central (p * down t n)).eq]; group)

/-- Replacing `x` by `c y⁻¹ x` respects the relations. -/
theorem minus_y_inv {c : G} (hc : ∀ h, Commute c h) :
    Rels n t (c * (p * down t n)⁻¹ * x) p e z :=
  R.minus hc (fun _ h1 hj => (R.y_far h1 hj).inv_left)
    (fun hn => by
      have h := R.p_y hn
      generalize p * down t n = y at h ⊢
      calc p * y⁻¹ = (p * y * p⁻¹)⁻¹ * p := by group
        _ = (t 0 * y * (t 0)⁻¹ * p * p⁻¹)⁻¹ * p := by rw [h]
        _ = t 0 * y⁻¹ * (t 0)⁻¹ * p := by group)
    (fun hn => R.twist_x_braid hc R.e_central (K := t 0 * (p * down t n)⁻¹ * t 0)
      (R.x_t_y_inv hn)
      (by
        have h := (R.y_pair hn).inv_left
        generalize p * down t n = y at h ⊢
        show y⁻¹ * (t 0 * y⁻¹ * t 0) * t 0 = t 0 * (y⁻¹ * (t 0 * y⁻¹ * t 0))
        calc y⁻¹ * (t 0 * y⁻¹ * t 0) * t 0
            = (t 0)⁻¹ * ((y * (t 0)⁻¹ * y * (t 0)⁻¹)⁻¹ * t 0) * t 0 := by group
          _ = (t 0)⁻¹ * (t 0 * (y * (t 0)⁻¹ * y * (t 0)⁻¹)⁻¹) * t 0 := by rw [h.eq]
          _ = t 0 * (y⁻¹ * (t 0 * y⁻¹ * t 0)) := by group) hn)
    (by
      have h := R.y_x_up
      generalize hy : p * down t n = y at h ⊢
      calc p * (down t n * (y⁻¹ * x) * up t n) = (p * down t n) * y⁻¹ * x * up t n := by group
        _ = y⁻¹ * (y * x * up t n) := by rw [hy]; group
        _ = (y⁻¹ * z) * (x * p) := by rw [h]; group
        _ = z * (y⁻¹ * x * p) := by rw [← (R.z_central y⁻¹).eq]; group)

/-- The power `(c x p)^(n + 1)` of a twisted generator. -/
theorem pow_plus {c : G} (hc : ∀ g, Commute c g) :
    (c * x * p) ^ (n + 1) =
      c ^ (n + 1) * e ^ (n + 1).choose 2 * (liftProd t x (n + 1) * p ^ (n + 1)) := by
  rw [mul_assoc c, (hc (x * p)).mul_pow, R.pow_x_p le_rfl, mul_assoc, mul_assoc]

/-- The product of the elements `X_i` built on `c y x`. -/
theorem liftProd_minus {c : G} (hc : ∀ g, Commute c g) :
    liftProd t (c * (p * down t n) * x) (n + 1) =
      (c * z) ^ (n + 1) * e ^ (n + 1).choose 2 * (liftProd t x (n + 1) * p ^ (n + 1)) := by
  rw [← (R.minus_y hc).pow_x_up le_rfl]
  have h : c * (p * down t n) * x * up t n = c * z * (x * p) := by
    calc c * (p * down t n) * x * up t n = c * (p * down t n * x * up t n) := by group
      _ = c * z * (x * p) := by rw [R.y_x_up]; group
  rw [h, ((hc (x * p)).mul_left (R.z_central (x * p))).mul_pow, R.pow_x_p le_rfl]
  simp only [mul_assoc]

include R in
/-- The element `x` commutes with every `X_k`. -/
theorem x_lift {k : ℕ} (hk : k ≤ n) : Commute x (lift t x k) := by
  induction k with
  | zero => rw [lift_zero]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [lift_succ, lift_zero]; exact R.x_braid hk
    · rw [lift_succ]
      exact ((R.x_far k h hk).mul_right (ih (by omega))).mul_right (R.x_far k h hk)

include R in
/-- The letter `t i` commutes with `X_k` for `k ≠ i, i + 1`. -/
theorem t_lift {i k : ℕ} (hi : i < n) (hk : k ≤ n) (h1 : k ≠ i) (h2 : k ≠ i + 1) :
    Commute (t i) (lift t x k) := by
  induction k using Nat.strong_induction_on generalizing i with
  | _ k ih =>
  rcases k with - | k
  · rw [lift_zero]; exact (R.x_far i (by omega) hi).symm
  · rw [lift_succ]
    rcases lt_trichotomy (k + 1) i with h | h | h
    · have := R.far k i h hi
      exact (this.symm.mul_right (ih k (by omega) hi (by omega) (by omega) (by omega))).mul_right this.symm
    · omega
    · rcases Nat.lt_or_ge (i + 2) (k + 1) with h' | h'
      · have := R.far i k (by omega) hk
        exact (this.mul_right (ih k (by omega) hi (by omega) (by omega) (by omega))).mul_right this
      · obtain rfl : k = i + 1 := by omega
        have hL : Commute (t (i + 1)) (lift t x i) := ih i (by omega) hk (by omega) (by omega) (by omega)
        have hb := R.braid i hk
        rw [lift_succ, commute_iff_eq]
        calc t i * (t (i + 1) * (t i * lift t x i * t i) * t (i + 1))
            = (t i * t (i + 1) * t i) * lift t x i * t i * t (i + 1) := by group
          _ = t (i + 1) * t i * (t (i + 1) * lift t x i) * t i * t (i + 1) := by rw [hb]; group
          _ = t (i + 1) * t i * lift t x i * (t (i + 1) * t i * t (i + 1)) := by
              rw [hL.eq]; group
          _ = t (i + 1) * (t i * lift t x i * t i) * t (i + 1) * t i := by rw [← hb]; group

include R in
/-- The elements `X_i` commute. -/
theorem lift_comm {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    Commute (lift t x i) (lift t x j) := by
  induction i generalizing j with
  | zero => rw [lift_zero]; exact R.x_lift hj
  | succ i ih =>
    rcases eq_or_ne j (i + 1) with rfl | h1
    · exact Commute.refl _
    · rcases eq_or_ne j i with rfl | h2
      · exact (ih hj hi).symm
      · rw [lift_succ]
        have := R.t_lift hi hj h2 h1
        exact (this.mul_left (ih (by omega) hj)).mul_left this

end Rels

end DAHA.TypeA.Words
