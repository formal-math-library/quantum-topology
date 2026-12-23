/-
Quasi-isomorphisms of complexes without differential are additive bijections.
-/
import Canon.FieldTheory.WeissDescent
import Mathlib.Data.Real.Basic

/-!
# Quasi-isomorphisms without differential

The cohomology of a complex whose differentials vanish is the complex itself, so that its
quasi-isomorphisms are the additive bijections.  Being bijective on cohomology is not enough: the
third power map of the real numbers is a bijection that is no quasi-isomorphism.

## Main statements

* `Checks.AdditiveQuasiIso.isQuasiIsoOn_iff`: quasi-isomorphisms without differential.
* `Checks.AdditiveQuasiIso.not_isQuasiIsoOn_pow`: the third power map.
-/

open Set

namespace Checks.AdditiveQuasiIso

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- A group in every degree, without differential, is a complex. -/
theorem isComplexOn_zero (A : Type*) [AddCommGroup A] : IsComplexOn (fun _ => (univ : Set A)) 0 :=
  ⟨fun _ => mem_univ _, fun _ _ _ _ _ => mem_univ _, fun _ _ _ => mem_univ _,
    fun _ _ _ _ _ => (sub_zero 0).symm, fun _ _ _ => rfl⟩

/-- Between complexes without differential that are the same group in every degree, the
quasi-isomorphisms are the additive bijections. -/
theorem isQuasiIsoOn_iff {f : A → B} :
    IsQuasiIsoOn (fun _ => univ) 0 (fun _ => univ) 0 f ↔
      (∀ a b, f (a - b) = f a - f b) ∧ Function.Bijective f := by
  constructor
  · intro h
    have hs : ∀ a b, f (a - b) = f a - f b := fun a b => h.map_sub 0 a (mem_univ a) b (mem_univ b)
    refine ⟨hs, fun a b hab => ?_, fun x => ?_⟩
    · obtain ⟨_, -, h0⟩ := h.exists_primitive 0 (a - b) (mem_univ _) rfl 0 (mem_univ _)
        (by rw [hs, hab, sub_self]; rfl)
      exact sub_eq_zero.1 h0.symm
    · obtain ⟨c, -, -, _, -, hc⟩ := h.exists_cocycle 0 x (mem_univ x) rfl
      exact ⟨c, sub_eq_zero.1 hc⟩
  · rintro ⟨hs, hi, hf⟩
    have h0 : f 0 = 0 := by simpa using hs 0 0
    refine ⟨isComplexOn_zero A, isComplexOn_zero B, fun _ _ _ => mem_univ _,
      fun _ a _ b _ => hs a b, fun _ _ _ => h0, fun _ x _ _ => ?_, fun _ c _ _ y _ hy => ?_⟩
    · obtain ⟨c, rfl⟩ := hf x
      exact ⟨c, mem_univ c, rfl, 0, mem_univ 0, sub_self _⟩
    · exact ⟨0, mem_univ 0, hi (h0.trans hy.symm)⟩

/-- The third power map of the real numbers is no quasi-isomorphism, although it is bijective. -/
theorem not_isQuasiIsoOn_pow :
    ¬ IsQuasiIsoOn (fun _ => (univ : Set ℝ)) 0 (fun _ => univ) 0 (fun x : ℝ => x ^ 3) :=
  fun h => absurd ((isQuasiIsoOn_iff.1 h).1 1 (-1)) (by norm_num)

end Checks.AdditiveQuasiIso
