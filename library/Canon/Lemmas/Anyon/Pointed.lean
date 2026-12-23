/-
Fusion theories of a finite group: the pentagon and hexagon equations in terms of cocycles.
-/
import Canon.Anyon.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Fusion theories of a finite group

For a finite group `G` with the fusion rules `a × b = ab`, every fusion space is one-dimensional,
F-symbols amount to a function `f : G → G → G → ℂ` and R-symbols to a function `c : G → G → ℂ`.
The pentagon equation becomes the 3-cocycle equation (Kitaev's Eq. (183)); for a commutative
group the hexagon equations become two equations relating `c` and `f`, for `c` without zeros; and
a theory on a group that is not commutative has no braiding.
-/

namespace Anyon

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- For the fusion rules of a finite group and F-symbols given by `f`, the pentagon equation is
the 3-cocycle equation `f(xy,z,w) f(x,y,zw) = f(x,y,z) f(x,yz,w) f(y,z,w)`. -/
theorem pentagon_group_iff (f : G → G → G → ℂ) :
    Pentagon (fun a b c : G => a * b = c) (fun a b c _ _ _ => f a b c) ↔
      ∀ x y z w : G, f (x * y) z w * f x y (z * w) = f x y z * f x (y * z) w * f y z w := by
  constructor
  · intro h x y z w
    have e := h x y z w (x * y * z * w) (x * y) (x * y * z) (y * (z * w)) (z * w) rfl rfl rfl
      (by group) rfl rfl
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc] at e
    linear_combination e
  · intro h x y z w u p q s t h1 h2 h3 h4 h5 h6
    subst h1 h2 h3 h6 h5
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
    linear_combination h x y z w

/-- The fusion rules of a finite group with trivial associativity relations satisfy the pentagon
equation. -/
theorem pentagon_group_one :
    Pentagon (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) :=
  (pentagon_group_iff fun _ _ _ => (1 : ℂ)).2 (by simp)

omit [Fintype G] [DecidableEq G] in
/-- The duality axiom for the fusion rules of a group and F-symbols given by `f` with
`f(b, b⁻¹, b) ≠ 0`: the vacuum fuses with a label to that label only, and the antiparticle of a
label is its inverse. -/
theorem duality_group {f : G → G → G → ℂ} (hf : ∀ b, f b b⁻¹ b ≠ 0) :
    (∀ x s : G, 1 * x = s → s = x) ∧
      ∀ b : G, b * b⁻¹ = 1 ∧ b⁻¹ * b = 1 ∧ b * 1 = b ∧ 1 * b = b ∧ f b b⁻¹ b ≠ 0 :=
  ⟨fun x s h => by rw [← h, one_mul], fun b =>
    ⟨mul_inv_cancel b, inv_mul_cancel b, mul_one b, one_mul b, hf b⟩⟩

omit [Fintype G] [DecidableEq G] in
/-- A sum over a group of terms supported at the product `y * z`. -/
theorem sum_ite_mul_eq {A : Type*} [AddCommMonoid A] [Fintype G] [DecidableEq G] (y z : G)
    (P : G → Prop) [DecidablePred P] (g : G → A) :
    (∑ r, if y * z = r ∧ P r then g r else 0) = if P (y * z) then g (y * z) else 0 := by
  simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- If the fusion rules of a finite group admit R-symbols satisfying the hexagon equations, then
the group is commutative: a product `x * y` occurs in `y × x`. -/
theorem mul_comm_of_hexagon_group {F : G → G → G → G → G → G → ℂ} {R : G → G → G → ℂ}
    (h : Hexagon (fun a b c : G => a * b = c) F R) (x y : G) : x * y = y * x :=
  ((h.1 x y (x * y) rfl).1).symm

/-- If R-symbols for the fusion rules of a finite group with trivial associativity relations
satisfy the hexagon equations, then the exchanges with the vacuum are trivial. -/
theorem vacuum_of_hexagon_group_one {R : G → G → G → ℂ}
    (h : Hexagon (fun a b c : G => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) R) (x : G) :
    R x 1 x = 1 ∧ R 1 x x = 1 := by
  have hR : R x 1 x ≠ 0 ∧ R 1 x x ≠ 0 := ⟨(h.1 x 1 x (mul_one x)).2, (h.1 1 x x (one_mul x)).2⟩
  have e1 := h.2.1 x 1 1 x x x (mul_one x) (mul_one x) (one_mul x) (one_mul x)
  have e2 := h.2.2 x 1 1 x x x (mul_one x) (mul_one x) (one_mul x) (one_mul x)
  simp only [sum_ite_mul_eq] at e1 e2
  simp only [mul_one, one_mul, if_true] at e1 e2
  refine ⟨mul_right_cancel₀ hR.1 (e1.trans (one_mul _).symm), ?_⟩
  exact inv_eq_one.1 (mul_right_cancel₀ (inv_ne_zero hR.2) (e2.trans (one_mul _).symm))

end Anyon

namespace Anyon

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- For the fusion rules of a finite commutative group, F-symbols given by `f` and R-symbols
given by `c`, the hexagon equations say that `c` does not vanish and
`c(x,z) f(y,x,z) c(x,y) = f(y,z,x) c(x,yz) f(x,y,z)` and
`c(z,x)⁻¹ f(y,x,z) c(y,x)⁻¹ = f(y,z,x) c(yz,x)⁻¹ f(x,y,z)`. -/
theorem hexagon_commGroup_iff (f : G → G → G → ℂ) (c : G → G → ℂ) :
    Hexagon (fun a b c : G => a * b = c) (fun a b c _ _ _ => f a b c) (fun a b _ => c a b) ↔
      (∀ x y : G, c x y ≠ 0) ∧
      (∀ x y z : G, c x z * f y x z * c x y = f y z x * c x (y * z) * f x y z) ∧
      (∀ x y z : G, (c z x)⁻¹ * f y x z * (c y x)⁻¹ = f y z x * (c (y * z) x)⁻¹ * f x y z) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun x y => (h0 x y (x * y) rfl).2, fun x y z => ?_, fun x y z => ?_⟩
    · have e := h1 x y z (x * y * z) (x * y) (z * x) rfl rfl rfl
        (by simp only [mul_comm, mul_left_comm])
      simp only [sum_ite_mul_eq] at e
      rw [if_pos (by simp only [mul_left_comm, mul_comm])] at e
      exact e
    · have e := h2 x y z (x * y * z) (x * y) (z * x) rfl rfl rfl
        (by simp only [mul_comm, mul_left_comm])
      simp only [sum_ite_mul_eq] at e
      rw [if_pos (by simp only [mul_left_comm, mul_comm])] at e
      exact e
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun a b c e => ⟨(mul_comm b a).trans e, h0 a b⟩,
      fun x y z u p q e1 e2 e3 e4 => ?_, fun x y z u p q e1 e2 e3 e4 => ?_⟩
    · subst e1 e2 e3
      simp only [sum_ite_mul_eq]
      rw [if_pos (by simp only [mul_left_comm, mul_comm])]
      exact h1 x y z
    · subst e1 e2 e3
      simp only [sum_ite_mul_eq]
      rw [if_pos (by simp only [mul_left_comm, mul_comm])]
      exact h2 x y z

end Anyon
