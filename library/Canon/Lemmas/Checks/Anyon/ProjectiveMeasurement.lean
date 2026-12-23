/-
Charge measurements on a line of anyons are projective.
-/
import Canon.Anyon.LineProtocol
import Canon.Lemmas.Anyon.LineProtocol
import Canon.Lemmas.Anyon.MeasurementOnly.CurveProjection

/-!
# Charge measurements are projective

A measurement of the charge of two neighbours on a line of anyons is an orthogonal, projective
measurement: its effects are the orthogonal projections `Π_c`, so that the outcome `c` has the
probability `⟨Ψ, Π_c Ψ⟩`, and a repeated measurement gives the same outcome.

## Main results

* `Checks.lineNormSq_effect_measure`: the probability of an outcome.
* `Checks.effect_measure_effect_measure`: repeated measurements.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

namespace Checks

open Anyon

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]

/-- Projections of two neighbours onto different charges are orthogonal. -/
theorem adjacentProj_comp_of_ne {c d : SimpleClass C} (h : d ≠ c) : ∀ (i : ℕ) (l : List C),
    adjacentProj d i l ≫ adjacentProj c i l = 0
  | 0, a :: b :: l => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    have h1 : chargeProj d (a ⊗ b) ≫ chargeProj c (a ⊗ b) = 0 := by
      rw [chargeProj_eq_sum d, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by
        rw [Category.assoc, comp_chargeProj_of_ne h, Limits.comp_zero]
    change ((α_ a b (chargeTensor l)).inv ≫ chargeProj d (a ⊗ b) ▷ chargeTensor l ≫
        (α_ a b (chargeTensor l)).hom) ≫ (α_ a b (chargeTensor l)).inv ≫
          chargeProj c (a ⊗ b) ▷ chargeTensor l ≫ (α_ a b (chargeTensor l)).hom = 0
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, h1]
    simp
  | 0, [_] | 0, [] | _ + 1, [] => Limits.zero_comp
  | i + 1, a :: l => by
    have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
    change a ◁ adjacentProj d i l ≫ a ◁ adjacentProj c i l = 0
    rw [← MonoidalCategory.whiskerLeft_comp, adjacentProj_comp_of_ne h i l,
      MonoidalPreadditive.whiskerLeft_zero]

variable [BraidedCategory C] {x : C} {N : ℕ}

open Classical in
/-- **A repeated measurement gives the same outcome.** -/
theorem effect_measure_effect_measure (i : Fin (N - 1)) (c d : SimpleClass C) (Φ : LineState x) :
    (LineOperation.measure N i).effect d ((LineOperation.measure N i).effect c Φ) =
      if d = c then (LineOperation.measure N i).effect c Φ else 0 := by
  have h1 : ∀ Ψ : TotalState (chargeTensor (List.replicate N x)),
      applyTotal (adjacentProj d i (List.replicate N x))
        (applyTotal (adjacentProj c i (List.replicate N x)) Ψ) =
      if d = c then applyTotal (adjacentProj c i (List.replicate N x)) Ψ else 0 := fun Ψ => by
    split_ifs with h
    · subst h
      funext e
      simp only [applyTotal, Category.assoc]
      rw [adjacentProj_comp_self d i _ (by have := i.2; simp; omega)]
    · funext e
      simp only [applyTotal, Category.assoc]
      rw [adjacentProj_comp_of_ne (Ne.symm h)]
      exact Limits.comp_zero
  simp only [LineOperation.effect, Pi.single_eq_same, h1]
  split_ifs <;> simp

/-- **The probability of the outcome `c` is `⟨Ψ, Π_c Ψ⟩`.** -/
theorem lineNormSq_effect_measure (i : Fin (N - 1)) (c : SimpleClass C)
    (Ψ : TotalState (chargeTensor (List.replicate N x))) :
    lineNormSq ((LineOperation.measure N i).effect c (Pi.single N Ψ)) =
      ∑ᶠ d, (stateInner (Ψ d) (Ψ d ≫ adjacentProj c i (List.replicate N x))).re := by
  rw [LineOperation.effect, Pi.single_eq_same, lineNormSq_single, totalNormSq]
  have hi : i.val + 1 < (List.replicate N x).length := by
    have := i.2
    simp
    omega
  refine finsum_congr fun d => ?_
  rw [stateNormSq, stateInner, stateInner, daggerInner, daggerInner, applyTotal, dagger_comp,
    dagger_adjacentProj, Category.assoc, reassoc_of% adjacentProj_comp_self c i _ hi,
    Category.assoc]

end Checks
