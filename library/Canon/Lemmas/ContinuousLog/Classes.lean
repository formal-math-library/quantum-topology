/-
Functions without zeros up to exponentials.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Functions without zeros up to exponentials

## Main definitions

* `ContinuousLog.LogClasses`: the group of functions without zeros on a set, up to functions with
  logarithms.
* `ContinuousLog.logClass`: the class of a function.
-/

open Complex Set

noncomputable section

namespace ContinuousLog

variable {X : Type*} [TopologicalSpace X] {A : Set X} {f g : X → ℂ}

/-- The functions on `A` with logarithms. -/
def logSubgroup (A : Set X) : Subgroup (A → ℂˣ) where
  carrier := {f | ∃ ℓ : A → ℂ, Continuous ℓ ∧ ∀ p, (f p : ℂ) = exp (ℓ p)}
  one_mem' := ⟨0, continuous_zero, by simp⟩
  mul_mem' := by
    rintro f g ⟨ℓ, hℓ, hf⟩ ⟨ℓ', hℓ', hg⟩
    exact ⟨ℓ + ℓ', hℓ.add hℓ', fun p => by simp [hf, hg, exp_add]⟩
  inv_mem' := by
    rintro f ⟨ℓ, hℓ, hf⟩
    exact ⟨-ℓ, hℓ.neg, fun p => by simp [hf, exp_neg]⟩

/-- The functions without zeros on `A`, up to functions with logarithms. -/
def LogClasses (A : Set X) : Type _ := (A → ℂˣ) ⧸ logSubgroup A

instance : CommGroup (LogClasses A) := QuotientGroup.Quotient.commGroup _

open Classical in
/-- The class of a function without zeros on `A`. -/
def logClass (A : Set X) (f : X → ℂ) : LogClasses A :=
  QuotientGroup.mk fun p => if h : f p = 0 then 1 else .mk0 (f p) h

theorem logClass_congr (h : ∀ p ∈ A, f p = g p) : logClass A f = logClass A g :=
  congrArg QuotientGroup.mk (funext fun p => by simp only [h p p.2])

theorem logClass_mul (hf : ∀ p ∈ A, f p ≠ 0) (hg : ∀ p ∈ A, g p ≠ 0) :
    logClass A (fun p => f p * g p) = logClass A f * logClass A g := by
  refine congrArg QuotientGroup.mk (funext fun p => ?_)
  simp [hf p p.2, hg p p.2]

theorem logClass_eq_iff (hf : ∀ p ∈ A, f p ≠ 0) (hg : ∀ p ∈ A, g p ≠ 0) :
    logClass A f = logClass A g ↔ HasLogOn (fun p => f p / g p) A := by
  refine eq_comm.trans (QuotientGroup.eq.trans ?_)
  constructor
  · rintro ⟨ℓ, hℓ, h⟩
    refine ⟨Function.extend Subtype.val ℓ 0, continuousOn_iff_continuous_domRestrict.2 ?_,
      fun p hp => ?_⟩
    · exact hℓ.congr fun p => (Subtype.val_injective.extend_apply ℓ 0 p).symm
    · rw [Subtype.val_injective.extend_apply ℓ 0 ⟨p, hp⟩, ← h ⟨p, hp⟩]
      simp [hf p hp, hg p hp, div_eq_inv_mul]
  · rintro ⟨ℓ, hℓ, h⟩
    exact ⟨fun p => ℓ p, continuousOn_iff_continuous_domRestrict.1 hℓ, fun p => by
      rw [← h p p.2]
      simp [hf p p.2, hg p p.2, div_eq_inv_mul]⟩

theorem logClass_eq_one (hf : HasLogOn f A) : logClass A f = 1 := by
  have h1 : logClass A (fun _ : X => 1) = 1 :=
    congrArg QuotientGroup.mk (funext fun p => by simp)
  rw [← h1, logClass_eq_iff (fun _ => hf.ne_zero) fun _ _ => one_ne_zero]
  exact hf.congr fun p _ => div_one _

end ContinuousLog
