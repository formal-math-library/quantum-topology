/-
Inverting a smooth family of diffeomorphisms of a vector space.
-/
import Canon.Lemmas.Manifold.InverseDiffeomorph
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inverses of smooth families

A smooth family, over a vector space of parameters, of bijections of a finite-dimensional space
with injective differentials has a smooth family of inverses.

## Main results

* `ContDiff.exists_family_inverse`: the inverse family.
-/

open scoped ContDiff Manifold
open Function

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Inverse families.**  If `f` is smooth on `P × E` and every `f (p, ·)` is a bijection with
injective differentials, then `(p, y) ↦ (f (p, ·))⁻¹ y` is smooth. -/
theorem ContDiff.exists_family_inverse {f : P × E → E} (hf : ContDiff ℝ ∞ f)
    (hbij : ∀ p, Bijective fun y => f (p, y))
    (hinj : ∀ p y, Injective (fderiv ℝ (fun y => f (p, y)) y)) :
    ∃ g : P × E → E, ContDiff ℝ ∞ g ∧ (∀ p y, g (p, f (p, y)) = y) ∧
      ∀ p y, f (p, g (p, y)) = y := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set F : P × E → P × E := fun q => (q.1, f q) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
  have hFbij : Bijective F := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p, y⟩ ⟨p', y'⟩ h
      obtain ⟨rfl, h'⟩ := Prod.mk.inj h
      exact Prod.ext rfl ((hbij _).1 h')
    · rintro ⟨p, z⟩
      obtain ⟨y, hy⟩ := (hbij p).2 z
      exact ⟨(p, y), Prod.ext rfl hy⟩
  have hFd : ∀ q, Bijective (fderiv ℝ F q) := by
    rintro ⟨p, y⟩
    have hD := (hf.differentiable (by simp) (p, y)).hasFDerivAt
    have hslice : fderiv ℝ (fun y => f (p, y)) y =
        (fderiv ℝ f (p, y)).comp (ContinuousLinearMap.inr ℝ P E) :=
      (hD.comp y (hasFDerivAt_prodMk_right p y)).fderiv
    have hfd : fderiv ℝ F (p, y) =
        (ContinuousLinearMap.fst ℝ P E).prod (fderiv ℝ f (p, y)) :=
      (hasFDerivAt_fst.prodMk hD).fderiv
    have hi : Injective (fderiv ℝ F (p, y)) := by
      rw [hfd, injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have ha : a = 0 := h1
      subst ha
      have h3 : fderiv ℝ (fun y => f (p, y)) y b = 0 := by rw [hslice]; exact h2
      rw [(injective_iff_map_eq_zero _).1 (hinj p y) b h3]
      rfl
    exact ⟨hi, LinearMap.surjective_of_injective hi⟩
  obtain ⟨φ, hφ⟩ := Manifold.exists_diffeomorph_of_bijective_mfderiv (n := ∞) (by simp)
    hFs.contMDiff hFbij fun q => by rw [mfderiv_eq_fderiv]; exact hFd q
  have hright : ∀ q, F (φ.symm q) = q := fun q => by rw [← hφ]; exact φ.apply_symm_apply q
  refine ⟨fun q => (φ.symm q).2, contDiff_snd.comp φ.symm.contMDiff.contDiff, fun p y => ?_,
    fun p z => ?_⟩
  · show (φ.symm (F (p, y))).2 = y
    rw [← hφ, φ.symm_apply_apply]
  · obtain ⟨h1, h2⟩ := Prod.mk.inj (hright (p, z))
    rwa [show (φ.symm (p, z)) = (p, (φ.symm (p, z)).2) from Prod.ext h1 rfl] at h2
