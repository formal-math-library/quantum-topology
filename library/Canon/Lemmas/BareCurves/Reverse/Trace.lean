/-
A braid and the one with the letters in the other order have one closure.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients
import Canon.Lemmas.SkeinStructure.Meridian.FullTwistIdempotent

/-!
# Reversed braids

The reversal of words fixes the diagonal matrix units of the Hecke algebra. So each trace is
invariant under it, in particular the closure in the annulus.

## Main results

* `HeckeAlgebraB.ContentRep.Admissible.apply_rev`: traces are invariant under the reversal of words.
* `BareCurves.braidClosure_reverse`: closures of reversed words.
-/

open SkeinCount
open Braid (BraidGroup)

noncomputable section

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R]

/-- **Traces are invariant under the reversal of words.** -/
theorem ContentRep.Admissible.apply_rev {t : Rˣ} (ht : Admissible t) {m : ℕ} {C : Type*}
    [AddCommGroup C] [Module R C] (φ : HeckeAlgebraB R ((t : R) - 1) t m →ₗ[R] C)
    (hφ : ∀ a b, φ (a * b) = φ (b * a)) (y : HeckeAlgebraB R ((t : R) - 1) t m) :
    φ (rev ((t : R) - 1) (t : R) y) = φ y := by
  classical
  let ψ := φ.comp (rev ((t : R) - 1) (t : R)) - φ
  have hψ (a b) : ψ (a * b) = ψ (b * a) := by
    simp only [ψ, LinearMap.sub_apply, LinearMap.comp_apply, rev_mul]
    rw [hφ, hφ a]
  suffices h : ψ y = 0 from sub_eq_zero.1 h
  rw [eq_sum_matUnit ht y, map_sum]
  refine Finset.sum_eq_zero fun U _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun V _ => ?_
  rw [map_smul]
  by_cases hUV : U = V
  · subst hUV
    rw [show ψ (matUnit ht U U) = 0 from sub_eq_zero.2 (congrArg φ (rev_matUnit_self ht U)),
      smul_zero]
  by_cases h : U.shape = V.shape
  · have e1 := matUnit_mul_matUnit ht (U := U) (V := U) (V' := U) (W := V) rfl h
    have e2 := matUnit_mul_matUnit ht (U := U) (V := V) (V' := U) (W := U) h rfl
    rw [if_pos rfl] at e1
    rw [if_neg (Ne.symm hUV)] at e2
    rw [← e1, hψ, e2, map_zero, smul_zero]
  · rw [matUnit_of_shape_ne ht h, map_zero, smul_zero]

/-- The reversal of a word in the Hecke algebra. -/
theorem rev_braidHom_mk (a b : R) [Invertible b] {k : ℕ} (w : List (Fin (k - 1) × Bool)) :
    rev a b (braidHom a b k (BraidGroup.mk k (.mk w))) =
      braidHom a b k (BraidGroup.mk k (.mk w.reverse)) := by
  induction w with
  | nil => exact (congrArg _ (map_one _)).trans ((rev_one a b).trans (map_one _).symm)
  | cons x w ih =>
    obtain ⟨i, ε⟩ := x
    rw [List.reverse_cons, ← FreeGroup.mul_mk, ← List.singleton_append, ← FreeGroup.mul_mk,
      map_mul (BraidGroup.mk k), map_mul (BraidGroup.mk k), map_mul (braidHom a b k),
      map_mul (braidHom a b k), rev_mul, ih]
    congr 1
    cases ε with
    | true =>
      exact (congrArg _ (braidHom_σ a b i)).trans ((rev_T a b i).trans (braidHom_σ a b i).symm)
    | false =>
      have h : BraidGroup.mk k (.mk [(i, false)]) = (BraidGroup.σ i)⁻¹ := rfl
      rw [h, braidHom_σ_inv, map_smul, map_sub, map_smul, rev_T, rev_one]

end HeckeAlgebraB

/-- The closures of a word and of the reversed word. -/
theorem Homfly.Annulus.braidClosure_reverse {R : Type*} [CommRing R] (x v : Rˣ) {s : Rˣ}
    (ht : HeckeAlgebraB.ContentRep.Admissible (s * s)) {k : ℕ} (w : List (Fin (k - 1) × Bool)) :
    braidClosure x v ((s : R) - ↑s⁻¹) (BraidGroup.mk k (.mk w.reverse)) =
      braidClosure x v ((s : R) - ↑s⁻¹) (BraidGroup.mk k (.mk w)) := by
  have h1 (g : BraidGroup k) := congrArg (closure x v ((s : R) - ↑s⁻¹) k)
    (SkeinStructure.heckeToSkeinHom_braidHom x s rfl g)
  simp only [map_smul, closure_ofBraid] at h1
  have h2 : BraidGroup.exponentSum k (BraidGroup.mk k (.mk w.reverse)) =
      BraidGroup.exponentSum k (BraidGroup.mk k (.mk w)) := by
    induction w with
    | nil => rfl
    | cons x w ih =>
      rw [List.reverse_cons, ← FreeGroup.mul_mk, ← List.singleton_append (l := w),
        ← FreeGroup.mul_mk, map_mul, map_mul, map_mul, map_mul, ih, mul_comm]
  have h3 := ht.apply_rev ((closure x v ((s : R) - ↑s⁻¹) k).comp
    (heckeToSkeinHom x s rfl k).toLinearMap) (fun a b => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul]
      exact closure_mul_comm _ _ _ _ _)
    (HeckeAlgebraB.braidHom _ _ k (BraidGroup.mk k (.mk w)))
  rw [HeckeAlgebraB.rev_braidHom_mk] at h3
  have h4 := (h1 _).symm.trans (h3.trans (h1 _))
  rw [h2] at h4
  exact (Units.isUnit _).smul_left_cancel.1 h4

namespace BareCurves

/-- **A braid and the one with the letters in the other order** have one closure. -/
theorem braidClosure_reverse (v : Scalarsˣ) {k : ℕ} (w : List (Fin (k - 1) × Bool)) :
    Homfly.Annulus.braidClosure 1 v (↑rootVar - ↑rootVar⁻¹) (BraidGroup.mk k (.mk w.reverse)) =
      Homfly.Annulus.braidClosure 1 v _ (BraidGroup.mk k (.mk w)) :=
  Homfly.Annulus.braidClosure_reverse 1 v (LowDimensionalTopology.OoguriVafa.admissible_halfPower_sq _) w

end BareCurves
