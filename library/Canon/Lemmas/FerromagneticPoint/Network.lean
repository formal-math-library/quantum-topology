/-
Spins on a network of noisy bonds.
-/
import Canon.Lemmas.FerromagneticPoint.Posterior
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation

/-!
# Spins on a network of noisy bonds

A network has spins in `ZMod 2` on its vertices, and every bond shows whether the spins at its two
ends agree.  The bond `e` is wrong with probability `p e`, between `0` and `1 / 2`: at `0` the bond
is known for certain, at `1 / 2` it says nothing and is as good as erased.

## Main definitions

* `ComparisonTheorems.RandomBond.cut`: the bonds with different spins at their ends.
* `ComparisonTheorems.RandomBond.noise`: the law of the wrong bonds.
* `ComparisonTheorems.RandomBond.signError`: the error of the relative sign of two spins.
* `ComparisonTheorems.RandomBond.Joined`: two vertices are joined by bonds along which a configuration is
  constant.
-/

open Finset

namespace ComparisonTheorems.RandomBond

variable {V E : Type*}

/-- The bonds whose two ends carry different spins. -/
def cut (ends : E → V × V) : (V → ZMod 2) →+ (E → ZMod 2) where
  toFun σ e := σ (ends e).1 + σ (ends e).2
  map_zero' := by ext; simp
  map_add' σ τ := by ext; simp only [Pi.add_apply]; ring

/-- The two ends of a bond of the cut carry different spins. -/
theorem cut_apply (ends : E → V × V) (σ : V → ZMod 2) (e : E) :
    cut ends σ e = σ (ends e).1 + σ (ends e).2 :=
  rfl

/-- The vertices `u` and `v` are joined by a path of bonds that are not erased, along which the
configuration `σ` is constant. -/
def Joined (ends : E → V × V) (p : E → ℝ) (σ : V → ZMod 2) : V → V → Prop :=
  Relation.ReflTransGen fun u v =>
    σ u = σ v ∧ ∃ e, p e ≠ 1 / 2 ∧ (ends e = (u, v) ∨ ends e = (v, u))

section Joined

variable {ends : E → V × V} {p : E → ℝ} {σ : V → ZMod 2} {u v w : V}

/-- A configuration is constant along a constant path. -/
theorem Joined.eq (h : Joined ends p σ u v) : σ u = σ v := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.1

/-- Paths can be walked backwards. -/
theorem Joined.symm (h : Joined ends p σ u v) : Joined ends p σ v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.1.symm, h.2.imp fun _ he => ⟨he.1, he.2.symm⟩⟩ ih

/-- Paths can be put together. -/
theorem Joined.trans (h : Joined ends p σ u v) (h' : Joined ends p σ v w) : Joined ends p σ u w :=
  Relation.ReflTransGen.trans h h'

end Joined

variable [Fintype E]

/-- The probability that the wrong bonds are those of `c`, when the bond `e` is wrong with
probability `p e`, independently of the others. -/
def noise (p : E → ℝ) (c : E → ZMod 2) : ℝ :=
  ∏ e, if c e = 0 then 1 - p e else p e

/-- Probabilities are not negative. -/
theorem noise_nonneg {p : E → ℝ} (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1) (c : E → ZMod 2) :
    0 ≤ noise p c :=
  prod_nonneg fun e _ => by split_ifs <;> linarith [h₀ e, h₁ e]

/-- Turning all bonds exchanges right and wrong. -/
theorem noise_one_sub (p : E → ℝ) (c : E → ZMod 2) :
    noise (fun e => 1 - p e) c = noise p (c + 1) := by
  refine prod_congr rfl fun e _ => ?_
  rw [Pi.add_apply, Pi.one_apply]
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) (c e) with h | h <;>
    simp [h, CharTwo.add_self_eq_zero]

/-- If two configurations are both turned on a set of vertices, and they differ at one end only of
every bond that leaves the set and is not erased, then their joint weight does not change. -/
theorem noise_add_cut_mul (ends : E → V × V) (p : E → ℝ) (t : E → ZMod 2) (x s χ : V → ZMod 2)
    (h : ∀ e, p e ≠ 1 / 2 → χ (ends e).1 = χ (ends e).2 ∨ (x + s) (ends e).1 ≠ (x + s) (ends e).2) :
    noise p (t + cut ends (x + χ)) * noise p (t + cut ends (s + χ)) =
      noise p (t + cut ends x) * noise p (t + cut ends s) := by
  have key : ∀ a b a' b' c c' : ZMod 2, c = c' ∨ a + b ≠ a' + b' →
      (a + c + (a' + c') = a + a' ∧ b + c + (b' + c') = b + b') ∨
        a + c + (a' + c') = b + b' ∧ b + c + (b' + c') = a + a' := by decide
  simp only [noise, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  rcases eq_or_ne (p e) (1 / 2) with he | he
  · norm_num [he]
  rcases key _ _ _ _ _ _ (h e he) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [show (t + cut ends (x + χ)) e = (t + cut ends x) e from congrArg (t e + ·) h₁,
      show (t + cut ends (s + χ)) e = (t + cut ends s) e from congrArg (t e + ·) h₂]
  · rw [show (t + cut ends (x + χ)) e = (t + cut ends s) e from congrArg (t e + ·) h₁,
      show (t + cut ends (s + χ)) e = (t + cut ends x) e from congrArg (t e + ·) h₂, mul_comm]

variable [Fintype V] [DecidableEq V] [DecidableEq E]

/-- The probability that a sample of the posterior has a wrong relative sign of the spins at `u` and
`v`. -/
noncomputable def signError (ends : E → V × V) (p : E → ℝ) (u v : V) : ℝ :=
  pairProb (noise p) (cut ends) fun x s => x u + x v ≠ s u + s v

/-- Probabilities are not negative. -/
theorem signError_nonneg (ends : E → V × V) {p : E → ℝ} (h₀ : ∀ e, 0 ≤ p e) (h₁ : ∀ e, p e ≤ 1)
    (u v : V) : 0 ≤ signError ends p u v :=
  pairProb_nonneg (noise_nonneg h₀ h₁) _

/-- The error of a relative sign does not change when all bonds are turned. -/
theorem signError_one_sub (ends : E → V × V) (p : E → ℝ) (u v : V) :
    signError ends (fun e => 1 - p e) u v = signError ends p u v := by
  rw [signError, pairProb, funext (noise_one_sub p), pairMean_add_right]
  rfl

end ComparisonTheorems.RandomBond
