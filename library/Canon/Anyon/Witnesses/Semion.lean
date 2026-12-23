/-
The semion theory: the group of order two with its nontrivial 3-cocycle.
-/
import Canon.Anyon.Basic
import Canon.Lemmas.Anyon.MultiplicityFree
import Canon.Lemmas.Anyon.Pointed
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Complex.Basic

/-!
# The semion theory

The label set is the group `ℤˣ = {1, -1}` of order two with the fusion rules of the group
multiplication. Its nontrivial 3-cocycle `f(-1,-1,-1) = -1` gives unitary associativity relations
that satisfy the pentagon equation, and the hexagon equations hold exactly when the exchange of two
nontrivial particles is `±i` (semions); with trivial associativity relations the exchange is
`±1` (a boson or a fermion).
-/

namespace Anyon

/-- The F-symbols of the semion theory on the group `ℤˣ = {1, -1}`: the 3-cocycle with
`f(-1,-1,-1) = -1` and the other seven values equal to `1`. -/
def semionF (a b c _u _e _f : ℤˣ) : ℂ :=
  if a = -1 ∧ b = -1 ∧ c = -1 then -1 else 1

/-- R-symbols on the group `ℤˣ = {1, -1}`: the exchange of two nontrivial particles is `s`, and
the exchange with the vacuum is trivial. -/
def semionR (s : ℂ) (a b _c : ℤˣ) : ℂ :=
  if a = -1 ∧ b = -1 then s else 1

/-- The semion F-symbols satisfy the pentagon equation. -/
theorem pentagon_semionF : Pentagon (fun a b c : ℤˣ => a * b = c) semionF := by
  refine (pentagon_group_iff fun a b c : ℤˣ => if a = -1 ∧ b = -1 ∧ c = -1 then (-1 : ℂ) else 1).2
    fun x y z w => ?_
  rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
    rcases Int.units_eq_one_or z with rfl | rfl <;>
    rcases Int.units_eq_one_or w with rfl | rfl <;> norm_num [Units.ext_iff]

/-- The function with `f(-1,-1,-1) = i` and the other seven values `1` is not a 3-cocycle: the
corresponding F-symbols violate the pentagon equation. -/
theorem not_pentagon_semion_I :
    ¬ Pentagon (fun a b c : ℤˣ => a * b = c)
      (fun a b c _ _ _ => if a = -1 ∧ b = -1 ∧ c = -1 then Complex.I else 1) := by
  intro h
  have e := (pentagon_group_iff fun a b c : ℤˣ =>
    if a = -1 ∧ b = -1 ∧ c = -1 then Complex.I else 1).1 h (-1) (-1) (-1) (-1)
  norm_num [Units.ext_iff] at e

/-- For the semion F-symbols the hexagon equations hold if and only if the exchange `s` of two
nontrivial particles satisfies `s² = -1`, that is `s = ±i`. -/
theorem hexagon_semionF_iff (s : ℂ) :
    Hexagon (fun a b c : ℤˣ => a * b = c) semionF (semionR s) ↔ s ^ 2 = -1 := by
  rw [show Hexagon (fun a b c : ℤˣ => a * b = c) semionF (semionR s) ↔ _ from
    hexagon_commGroup_iff (fun a b c : ℤˣ => if a = -1 ∧ b = -1 ∧ c = -1 then (-1 : ℂ) else 1)
      (fun a b : ℤˣ => if a = -1 ∧ b = -1 then s else 1)]
  constructor
  · rintro ⟨-, h1, -⟩
    have e := h1 (-1) (-1) (-1)
    norm_num [Units.ext_iff] at e
    linear_combination -e
  · intro hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    refine ⟨fun x y => ?_, fun x y z => ?_, fun x y z => ?_⟩
    · split_ifs
      · exact hs0
      · exact one_ne_zero
    all_goals
      rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;>
      rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num [Units.ext_iff]
    · linear_combination -hs
    · grind

/-- For the group of order two with trivial associativity relations the hexagon equations hold
if and only if the exchange `s` of two nontrivial particles satisfies `s² = 1`: a boson or a
fermion. -/
theorem hexagon_units_one_iff (s : ℂ) :
    Hexagon (fun a b c : ℤˣ => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) (semionR s) ↔
      s ^ 2 = 1 := by
  rw [show Hexagon (fun a b c : ℤˣ => a * b = c) (fun _ _ _ _ _ _ => (1 : ℂ)) (semionR s) ↔ _
    from hexagon_commGroup_iff (fun _ _ _ : ℤˣ => (1 : ℂ))
      (fun a b : ℤˣ => if a = -1 ∧ b = -1 then s else 1)]
  constructor
  · rintro ⟨-, h1, -⟩
    have e := h1 (-1) (-1) (-1)
    norm_num [Units.ext_iff] at e
    linear_combination e
  · intro hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs
    refine ⟨fun x y => ?_, fun x y z => ?_, fun x y z => ?_⟩
    · split_ifs
      · exact hs0
      · exact one_ne_zero
    all_goals
      rcases Int.units_eq_one_or x with rfl | rfl <;>
      rcases Int.units_eq_one_or y with rfl | rfl <;>
      rcases Int.units_eq_one_or z with rfl | rfl <;> norm_num [Units.ext_iff]
    · linear_combination hs
    · grind

/-- The duality axiom for the semion theory: the vacuum fuses with a label to that label only,
the antiparticle of a label is its inverse, the four vertices of the amplitude are allowed, and
no amplitude vanishes. -/
theorem semionF_duality :
    (∀ x s : ℤˣ, 1 * x = s → s = x) ∧
      ∀ b : ℤˣ, b * b⁻¹ = 1 ∧ b⁻¹ * b = 1 ∧ b * 1 = b ∧ 1 * b = b ∧
        semionF b b⁻¹ b b 1 1 ≠ 0 := by
  refine ⟨fun x s h => by rw [← h, one_mul], fun b =>
    ⟨mul_inv_cancel b, inv_mul_cancel b, mul_one b, one_mul b, ?_⟩⟩
  unfold semionF
  split_ifs <;> norm_num

/-- The triangle equations for the semion theory: the cocycle is normalised, so that every F-move
on a tree with a vacuum leg is trivial. -/
theorem semionF_triangle (x w u : ℤˣ) (_h : x * w = u) :
    semionF x 1 w u x w = 1 ∧ semionF 1 x w u x u = 1 ∧ semionF x w 1 u u w = 1 := by
  unfold semionF
  exact ⟨if_neg fun h => absurd h.2.1 (by decide), if_neg fun h => absurd h.1 (by decide),
    if_neg fun h => absurd h.2.2 (by decide)⟩

/-- The semion F-symbols are unitary: the cocycle has values of absolute value one, so that the
rows and the columns of every F-move are orthonormal. -/
theorem unitary_semionF :
    (∀ a b c u e : ℤˣ, a * b = e → e * c = u →
      (∑ g, if a * g = u ∧ b * c = g then semionF a b c u e g * star (semionF a b c u e g)
        else 0) = 1) ∧
    (∀ a b c u e e' : ℤˣ, e ≠ e' → a * b = e → e * c = u → a * b = e' → e' * c = u →
      (∑ g, if a * g = u ∧ b * c = g then semionF a b c u e g * star (semionF a b c u e' g)
        else 0) = 0) ∧
    (∀ a b c u g : ℤˣ, a * g = u → b * c = g →
      (∑ e, if a * b = e ∧ e * c = u then star (semionF a b c u e g) * semionF a b c u e g
        else 0) = 1) ∧
    (∀ a b c u g g' : ℤˣ, g ≠ g' → a * g = u → b * c = g → a * g' = u → b * c = g' →
      (∑ e, if a * b = e ∧ e * c = u then star (semionF a b c u e g) * semionF a b c u e g'
        else 0) = 0) :=
  unitary_group (fun a b c : ℤˣ => if a = -1 ∧ b = -1 ∧ c = -1 then (-1 : ℂ) else 1)
    fun a b c => by split_ifs <;> simp

/-- The R-symbols `semionR s` on the group of order two are unitary for a phase `s`: two labels
that fuse to a third fuse to it in both orders, and every exchange scalar has absolute value
one. -/
theorem semionR_unitary {s : ℂ} (hs : ‖s‖ = 1) (a b c : ℤˣ) (h : a * b = c) :
    b * a = c ∧ ‖semionR s a b c‖ = 1 := by
  refine ⟨by rw [mul_comm, h], ?_⟩
  unfold semionR
  split_ifs
  · exact hs
  · exact norm_one

end Anyon
