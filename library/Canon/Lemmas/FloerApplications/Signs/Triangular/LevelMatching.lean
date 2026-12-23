/-
A map that is bijective on a part of the source is bijective in homology.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.FloerAnalysis.Flavours.TriangularMaps
import Mathlib.LinearAlgebra.Prod

/-!
# Matchings with pairs in the source

This is the algebra of a death of two crossings: a chain map that, on a part of the source, is
bijective onto the target and the projected boundaries is bijective in homology.

## Main results

* `FarFloer.Signs.bijective_homology_of_bijective_source_part`: bijective in homology.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis FloerAnalysis.FlavourLevels
open FloerAnalysis.PolynomialHomology
open Finsupp (single lmapDomain lcomapDomain)
open scoped Polynomial

noncomputable section

namespace FarFloer.Signs

/-- A chain map that with a projection of the boundary is bijective on a part of the source, whose
complement the projection detects, is bijective in homology. -/
theorem bijective_homology_of_bijective_source_part {R M N E P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]
    [AddCommGroup P] [Module R P] {δ : M →ₗ[R] M} {δ' : N →ₗ[R] N} {f : M →ₗ[R] N}
    (j : P →ₗ[R] M) (π : M →ₗ[R] E) (hsq : ∀ v, δ (δ v) = 0) (hf : ∀ v, f (δ v) = δ' (f v))
    (hker : ∀ v, π v = 0 → v ∈ LinearMap.range j)
    (hbij : Function.Bijective ((f ∘ₗ j).prod (π ∘ₗ δ ∘ₗ j))) :
    (∀ a, δ a = 0 → f a ∈ LinearMap.range δ' → a ∈ LinearMap.range δ) ∧
      ∀ b, δ' b = 0 → ∃ a, δ a = 0 ∧ b - f a ∈ LinearMap.range δ' := by
  -- only zero is in the source part with no image and no projected boundary
  have h0 : ∀ v, π v = 0 → π (δ v) = 0 → f v = 0 → v = 0 := fun v hv hv' hfv => by
    obtain ⟨t, rfl⟩ := hker v hv
    have : t = 0 := hbij.1 (Prod.ext (hfv.trans (by simp)) (hv'.trans (by simp)))
    rw [this, map_zero]
  refine ⟨fun a ha ⟨b, hb⟩ => ?_, fun b hb => ?_⟩
  · obtain ⟨t, ht⟩ := hbij.2 (b, π a)
    have h1 : f (j t) = b := congrArg Prod.fst ht
    have h2 : π (δ (j t)) = π a := congrArg Prod.snd ht
    refine ⟨j t, (sub_eq_zero.1 (h0 (a - δ (j t)) ?_ ?_ ?_)).symm⟩
    · rw [map_sub, h2, sub_self]
    · rw [map_sub, ha, hsq, sub_zero, map_zero]
    · rw [map_sub, hf, h1, hb, sub_self]
  · obtain ⟨t, ht⟩ := hbij.2 (b, 0)
    have h1 : f (j t) = b := congrArg Prod.fst ht
    have h2 : π (δ (j t)) = 0 := congrArg Prod.snd ht
    refine ⟨j t, h0 (δ (j t)) h2 (by rw [hsq, map_zero]) (by rw [hf, h1, hb]), ?_⟩
    rw [h1, sub_self]
    exact zero_mem _

end FarFloer.Signs
