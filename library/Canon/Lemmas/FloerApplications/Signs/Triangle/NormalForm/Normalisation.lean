/-
Signs of gluing at three corners that are coboundaries.
-/
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Group.Units.Basic

/-!
# Normalisation of three gluing signs

Triangles are labelled by the ends at their three corners.  Gluing a strip at a corner changes
that label and multiplies a choice of orientations by a sign.  If the signs multiply under two
gluings at one corner and gluings at two corners commute, they are removed by multiplying the
orientations by the signs of a gluing to a reference triangle.

## Main results

* `FarFloer.Signs.exists_normalisation`: the signs that remove them.
-/

namespace FarFloer.Signs

variable {A : Type*} {κ : A → A → A → A → ℤˣ}

/-- A multiplicative sign is one on a pair of equal ends. -/
theorem apply_self_eq_one (P : A → Prop)
    (h : ∀ x x' x'' y z, P x → P x' → P x'' → P y → P z →
      κ x x' y z * κ x' x'' y z = κ x x'' y z) {x y z : A} (hx : P x) (hy : P y) (hz : P z) :
    κ x x y z = 1 :=
  mul_eq_left.1 (h x x x y z hx hx hx hy hz)

/-- **Normalisation.**  Let `κ₁ a' a b c` belong to gluing at the first corner, `κ₂ b' b a c` at
the middle one and `κ₃ c c' a b` at the last one.  If they are multiplicative and commute, some
sign `μ` of the labels turns each into one. -/
theorem exists_normalisation (P : A → Prop) {o : A} (ho : P o)
    {κ₁ κ₂ κ₃ : A → A → A → A → ℤˣ}
    (h₁ : ∀ a'' a' a b c, P a'' → P a' → P a → P b → P c →
      κ₁ a'' a' b c * κ₁ a' a b c = κ₁ a'' a b c)
    (h₂ : ∀ b'' b' b a c, P b'' → P b' → P b → P a → P c →
      κ₂ b'' b' a c * κ₂ b' b a c = κ₂ b'' b a c)
    (h₃ : ∀ c c' c'' a b, P c → P c' → P c'' → P a → P b →
      κ₃ c c' a b * κ₃ c' c'' a b = κ₃ c c'' a b)
    (h₁₂ : ∀ a' a b' b c, P a' → P a → P b' → P b → P c →
      κ₁ a' a b c * κ₂ b' b a' c = κ₂ b' b a c * κ₁ a' a b' c)
    (h₁₃ : ∀ a' a b c c', P a' → P a → P b → P c → P c' →
      κ₁ a' a b c * κ₃ c c' a' b = κ₃ c c' a b * κ₁ a' a b c')
    (h₂₃ : ∀ a b' b c c', P a → P b' → P b → P c → P c' →
      κ₂ b' b a c * κ₃ c c' a b' = κ₃ c c' a b * κ₂ b' b a c') :
    ∃ μ : A → A → A → ℤˣ,
      (∀ a' a b c, P a' → P a → P b → P c → κ₁ a' a b c * μ a b c = μ a' b c) ∧
      (∀ b' b a c, P b' → P b → P a → P c → κ₂ b' b a c * μ a b c = μ a b' c) ∧
      ∀ c c' a b, P c → P c' → P a → P b → κ₃ c c' a b * μ a b c = μ a b c' := by
  let μ : A → A → A → ℤˣ := fun a b c => κ₁ a o o o * κ₂ b o a o * κ₃ o c a b
  have hout : ∀ c c' a b, P c → P c' → P a → P b → κ₃ c c' a b * μ a b c = μ a b c' :=
    fun c c' a b hc hc' ha hb => by
      simp only [μ, ← h₃ o c c' a b ho hc hc' ha hb]
      ac_rfl
  have hcor : ∀ b' b a, P b' → P b → P a → κ₂ b' b a o * μ a b o = μ a b' o :=
    fun b' b a hb' hb ha => by
      simp only [μ, apply_self_eq_one P h₃ ho ha hb, apply_self_eq_one P h₃ ho ha hb', mul_one,
        ← h₂ b' b o a o hb' hb ho ha ho]
      ac_rfl
  have hin : ∀ a' a, P a' → P a → κ₁ a' a o o * μ a o o = μ a' o o := fun a' a ha' ha => by
    have e₂ : ∀ x, P x → κ₂ o o x o = 1 := fun x hx => apply_self_eq_one P h₂ ho hx ho
    simp only [μ, e₂ a ha, e₂ a' ha', apply_self_eq_one P h₃ ho ha ho,
      apply_self_eq_one P h₃ ho ha' ho, mul_one, ← h₁ a' a o o o ha' ha ho ho ho]
  clear_value μ
  have hin' : ∀ a' a b, P a' → P a → P b → κ₁ a' a b o * μ a b o = μ a' b o :=
    fun a' a b ha' ha hb => calc
      κ₁ a' a b o * μ a b o = κ₂ b o a o * κ₁ a' a b o * μ a o o := by
        rw [← hcor b o a hb ho ha, mul_left_comm, mul_assoc]
      _ = κ₂ b o a' o * (κ₁ a' a o o * μ a o o) := by
        rw [← h₁₂ a' a b o o ha' ha hb ho ho, mul_comm (κ₁ a' a o o), mul_assoc]
      _ = μ a' b o := by rw [hin a' a ha' ha, hcor b o a' hb ho ha']
  refine ⟨μ, fun a' a b c ha' ha hb hc => ?_, fun b' b a c hb' hb ha hc => ?_, hout⟩
  · calc
      κ₁ a' a b c * μ a b c = κ₃ o c a b * κ₁ a' a b c * μ a b o := by
        rw [← hout o c a b ho hc ha hb, mul_left_comm, mul_assoc]
      _ = κ₃ o c a' b * (κ₁ a' a b o * μ a b o) := by
        rw [← h₁₃ a' a b o c ha' ha hb ho hc, mul_comm (κ₁ a' a b o), mul_assoc]
      _ = μ a' b c := by rw [hin' a' a b ha' ha hb, hout o c a' b ho hc ha' hb]
  · calc
      κ₂ b' b a c * μ a b c = κ₃ o c a b * κ₂ b' b a c * μ a b o := by
        rw [← hout o c a b ho hc ha hb, mul_left_comm, mul_assoc]
      _ = κ₃ o c a b' * (κ₂ b' b a o * μ a b o) := by
        rw [← h₂₃ a b' b o c ha hb' hb ho hc, mul_comm (κ₂ b' b a o), mul_assoc]
      _ = μ a b' c := by rw [hcor b' b a hb' hb ha, hout o c a b' ho hc ha hb']

end FarFloer.Signs
