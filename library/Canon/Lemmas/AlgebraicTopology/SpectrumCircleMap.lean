/-
The structure maps of a spectrum as pointed maps out of the smash product with the circle.
-/
import Canon.AlgebraicTopology.StableHomotopy.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Spectra and the smash product with the circle

A pointed map `S¹ ∧ X → Y` is a continuous map `S¹ × X → Y` that takes the points of `{1} × X` and
of `S¹ × {*}` to the base point.  The structure maps of spectra are exactly the composites of such
maps with the path `t ↦ exp (2πit)` once around the circle.

## Main results

* `SequentialSpectrum.existsUnique_circleMap`: the pointed map `S¹ ∧ X_n → X_{n+1}` of a spectrum.
* `SequentialSpectrum.exists_of_circleMap`: the spectrum of such maps.
-/

open Topology
open scoped Real unitInterval

noncomputable section

universe u

namespace SequentialSpectrum

/-- The path once around the circle, times a space. -/
def circleCylinder (X : Type u) [TopologicalSpace X] : C(I × X, Circle × X) where
  toFun p := (Circle.exp (2 * π * p.1), p.2)

/-- The circle times a space is a quotient of the interval times it. -/
theorem isQuotientMap_circleCylinder (X : Type u) [TopologicalSpace X] :
    IsQuotientMap (circleCylinder X) := by
  have h1 : Continuous fun t : I => Circle.exp (2 * π * t) := by fun_prop
  refine ((h1.isProperMap.prodMap isProperMap_id).isClosedMap).isQuotientMap
    (circleCylinder X).continuous fun ⟨z, x⟩ => ?_
  obtain ⟨t, ht, h⟩ : z ∈ (fun t : ℝ => Circle.exp (2 * π * t)) '' Set.Icc 0 (0 + 1) := by
    have hp : Function.Periodic (fun t : ℝ => Circle.exp (2 * π * t)) 1 := fun t => by
      simp only [mul_add, mul_one, Circle.exp_add_two_pi]
    rw [hp.image_Icc one_pos]
    obtain ⟨s, hs⟩ := Circle.exp_surjective z
    exact ⟨s / (2 * π), by
      change Circle.exp (2 * π * (s / (2 * π))) = z
      rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', hs]⟩
  exact ⟨(⟨t, by simpa using ht⟩, x), Prod.ext h rfl⟩

/-- **The structure maps of a spectrum are pointed maps `S¹ ∧ X_n → X_{n+1}`**: exactly one
continuous map of `S¹ × X_n`, trivial on `{1} × X_n` and on `S¹ × {*}`, gives the structure map
along the path once around the circle. -/
theorem existsUnique_circleMap (X : SequentialSpectrum.{u}) (n : ℕ) :
    ∃! s : C(Circle × X.space n, X.space (n + 1)),
      (∀ x, s (1, x) = X.base (n + 1)) ∧ (∀ z, s (z, X.base n) = X.base (n + 1)) ∧
        ∀ (t : I) (x : X.space n), X.structMap n (t, x) = s (Circle.exp (2 * π * t), x) := by
  have hq := isQuotientMap_circleCylinder (X.space n)
  have hf : Function.FactorsThrough (X.structMap n) (circleCylinder (X.space n)) := by
    rintro ⟨t, x⟩ ⟨t', x'⟩ h
    obtain ⟨h1, rfl⟩ : Circle.exp (2 * π * t) = Circle.exp (2 * π * t') ∧ x = x' :=
      Prod.ext_iff.1 h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
    replace hm : (t : ℝ) = t' + m :=
      mul_left_cancel₀ Real.two_pi_pos.ne' (hm.trans (by ring))
    obtain ⟨⟨h3, h4⟩, h5, h6⟩ := And.intro t.2 t'.2
    have hm1 : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
    have hm2 : -1 ≤ m := by exact_mod_cast (show -1 ≤ (m : ℝ) by linarith)
    obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = -1 := by lia
    all_goals push_cast at hm
    · rw [show t = t' from Subtype.ext (by linarith)]
    · rw [show t = 1 from Subtype.ext (by rw [Set.Icc.coe_one]; linarith),
        show t' = 0 from Subtype.ext (by rw [Set.Icc.coe_zero]; linarith), structMap_one,
        structMap_zero]
    · rw [show t = 0 from Subtype.ext (by rw [Set.Icc.coe_zero]; linarith),
        show t' = 1 from Subtype.ext (by rw [Set.Icc.coe_one]; linarith), structMap_one,
        structMap_zero]
  have hs (t : I) (x : X.space n) : hq.lift (X.structMap n) hf (Circle.exp (2 * π * t), x) =
      X.structMap n (t, x) := DFunLike.congr_fun (hq.lift_comp (X.structMap n) hf) (t, x)
  refine ⟨hq.lift (X.structMap n) hf, ⟨fun x => ?_, fun z => ?_, fun t x => (hs t x).symm⟩,
    fun s h => ContinuousMap.ext fun p => ?_⟩
  · simpa [structMap_zero] using hs 0 x
  · obtain ⟨⟨t, x⟩, h⟩ := hq.surjective (z, X.base n)
    obtain ⟨rfl, rfl⟩ : Circle.exp (2 * π * t) = z ∧ x = X.base n := Prod.ext_iff.1 h
    rw [hs, structMap_base]
  · obtain ⟨⟨t, x⟩, rfl⟩ := hq.surjective p
    exact (h.2.2 t x).symm.trans (hs t x).symm

/-- **All pointed maps `S¹ ∧ Z_n → Z_{n+1}` are the structure maps of a spectrum.** -/
theorem exists_of_circleMap {Z : ℕ → Type u} [∀ n, TopologicalSpace (Z n)] {b : ∀ n, Z n}
    {s : ∀ n, C(Circle × Z n, Z (n + 1))} (h₁ : ∀ n x, s n (1, x) = b (n + 1))
    (h₂ : ∀ n z, s n (z, b n) = b (n + 1)) :
    ∃ (X : SequentialSpectrum.{u}) (e : ∀ n, X.space n ≃ₜ Z n), (∀ n, e n (X.base n) = b n) ∧
      ∀ n (t : I) x, e (n + 1) (X.structMap n (t, x)) = s n (Circle.exp (2 * π * t), e n x) :=
  ⟨{ space := Z
     base := b
     structMap := fun n => (s n).comp (circleCylinder (Z n))
     structMap_zero := fun n x => by simp [circleCylinder, h₁]
     structMap_one := fun n x => by simp [circleCylinder, h₁]
     structMap_base := fun n t => h₂ n _ },
    fun n => Homeomorph.refl (Z n), fun _ => rfl, fun _ _ _ => rfl⟩

end SequentialSpectrum

end
