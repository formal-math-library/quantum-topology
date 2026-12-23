/-
Scaling almost complex structures towards `i` and complex linear isomorphisms.
-/
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily

/-!
# Scaling a split structure

Scaling a structure towards `i` commutes with complex linear isomorphisms, so on a product with
`i` in a complex linear frame it scales the factor.

## Main results

* `FarFloer.Signs.scaleToI_comp`: scaling commutes with complex linear isomorphisms.
* `FarFloer.Signs.scaleToI_pair`: scaling a product with `i` in a complex linear frame.
-/

open Set
open FloerAnalysis

open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Signs

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]

/-- **Scaling commutes with complex linear isomorphisms.** -/
theorem scaleToI_comp {T : E →L[ℝ] F} (hT : Function.Bijective T)
    (hTI : ∀ v, T (Complex.I • v) = Complex.I • T v) {A : E →L[ℝ] E} {B : F →L[ℝ] F}
    (hB : ∀ v, B (T v) = T (A v)) {t : ℝ} (hu : IsUnit (A + Scaling.mulI E))
    (hu' : IsUnit (1 + t • Scaling.deviation A)) (v : E) :
    Scaling.scaleToI t B (T v) = T (Scaling.scaleToI t A v) := by
  have hadd : ∀ w, (B + Scaling.mulI F) (T w) = T ((A + Scaling.mulI E) w) := fun w => by
    show B (T w) + Complex.I • T w = T (A w + Complex.I • w)
    rw [map_add, hB, hTI]
  have hsurj : ∀ {G : F →L[ℝ] F} {H : E →L[ℝ] E}, IsUnit H → (∀ w, G (T w) = T (H w)) →
      IsUnit G ∧ ∀ w, Ring.inverse G (T w) = T (Ring.inverse H w) := by
    intro G H hH hG
    have hG' : IsUnit G := Scaling.isUnit_of_injective fun a b hab => by
      obtain ⟨a, rfl⟩ := hT.2 a
      obtain ⟨b, rfl⟩ := hT.2 b
      rw [hG, hG] at hab
      exact congrArg T ((ContinuousLinearMap.isUnit_iff_bijective.1 hH).1 (hT.1 hab))
    refine ⟨hG', fun w => ?_⟩
    calc Ring.inverse G (T w) = Ring.inverse G (G (T (Ring.inverse H w))) := by
          rw [hG, show H (Ring.inverse H w) = w from
            DFunLike.congr_fun (Ring.mul_inverse_cancel _ hH) w]
      _ = T (Ring.inverse H w) := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hG') _
  have hdev : ∀ w, Scaling.deviation B (T w) = T (Scaling.deviation A w) := fun w => by
    show Ring.inverse (B + Scaling.mulI F) (Complex.I • T w - B (T w)) =
      T (Ring.inverse (A + Scaling.mulI E) (Complex.I • w - A w))
    rw [← hTI, hB, ← map_sub, (hsurj hu hadd).2]
  have hone : ∀ w, (1 + t • Scaling.deviation B) (T w) = T ((1 + t • Scaling.deviation A) w) :=
    fun w => by
      show T w + t • Scaling.deviation B (T w) = T (w + t • Scaling.deviation A w)
      rw [hdev, map_add, map_smul]
  show (1 + t • Scaling.deviation B)
    (Complex.I • Ring.inverse (1 + t • Scaling.deviation B) (T v)) =
    T ((1 + t • Scaling.deviation A) (Complex.I • Ring.inverse (1 + t • Scaling.deviation A) v))
  rw [(hsurj hu' hone).2, ← hTI, hone]

variable {A : E →L[ℝ] E} {t : ℝ} (hu : IsUnit (A + Scaling.mulI E))
  (hu' : IsUnit (1 + t • Scaling.deviation A))

omit [FiniteDimensional ℝ E] in
/-- An invertible map times an invertible map is invertible. -/
theorem isUnit_prodMap {H : E →L[ℝ] E} {G : ℂ →L[ℝ] ℂ} (hH : IsUnit H) (hG : IsUnit G) :
    IsUnit (H.prodMap G) := by
  obtain ⟨h, rfl⟩ := hH
  obtain ⟨g, rfl⟩ := hG
  refine ⟨⟨_, (↑h⁻¹ : E →L[ℝ] E).prodMap (↑g⁻¹ : ℂ →L[ℝ] ℂ), ?_, ?_⟩, rfl⟩ <;>
    refine ContinuousLinearMap.ext fun z => Prod.ext ?_ ?_
  exacts [DFunLike.congr_fun h.mul_inv z.1, DFunLike.congr_fun g.mul_inv z.2,
    DFunLike.congr_fun h.inv_mul z.1, DFunLike.congr_fun g.inv_mul z.2]

include hu hu' in
omit [FiniteDimensional ℝ E] in
/-- **Scaling a product with `i`** scales the factor. -/
theorem scaleToI_prodMap :
    IsUnit (A.prodMap (Scaling.mulI ℂ) + Scaling.mulI (E × ℂ)) ∧
      IsUnit (1 + t • Scaling.deviation (A.prodMap (Scaling.mulI ℂ))) ∧
      Scaling.scaleToI t (A.prodMap (Scaling.mulI ℂ)) =
        (Scaling.scaleToI t A).prodMap (Scaling.mulI ℂ) := by
  have hI : IsUnit (Scaling.mulI ℂ + Scaling.mulI ℂ) :=
    Scaling.isUnit_of_injective ((injective_iff_map_eq_zero _).2 fun v hv => by
      have h2 : (2 * Complex.I) • v = 0 := by rw [mul_smul, two_smul]; exact hv
      exact (smul_eq_zero.1 h2).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have e1 : A.prodMap (Scaling.mulI ℂ) + Scaling.mulI (E × ℂ) =
      (A + Scaling.mulI E).prodMap (Scaling.mulI ℂ + Scaling.mulI ℂ) := by
    ext z <;> rfl
  have hA : IsUnit (A.prodMap (Scaling.mulI ℂ) + Scaling.mulI (E × ℂ)) :=
    e1 ▸ isUnit_prodMap hu hI
  have hd : Scaling.deviation (A.prodMap (Scaling.mulI ℂ)) =
      (Scaling.deviation A).prodMap (0 : ℂ →L[ℝ] ℂ) := by
    refine hA.mul_left_cancel ?_
    rw [Scaling.deviation, ← mul_assoc, Ring.mul_inverse_cancel _ hA, one_mul, e1]
    refine ContinuousLinearMap.ext fun z => Prod.ext ?_ ?_
    · exact (DFunLike.congr_fun (show (A + Scaling.mulI E) * Scaling.deviation A =
        Scaling.mulI E - A by rw [Scaling.deviation, ← mul_assoc,
          Ring.mul_inverse_cancel _ hu, one_mul]) z.1).symm
    · show Complex.I • z.2 - Complex.I • z.2 = Complex.I • (0 : ℂ) + Complex.I • (0 : ℂ)
      simp
  have e2 : 1 + t • Scaling.deviation (A.prodMap (Scaling.mulI ℂ)) =
      (1 + t • Scaling.deviation A).prodMap (1 : ℂ →L[ℝ] ℂ) := by
    rw [hd]
    refine ContinuousLinearMap.ext fun z => Prod.ext rfl ?_
    show z.2 + t • (0 : ℂ) = z.2
    simp
  have hB : IsUnit (1 + t • Scaling.deviation (A.prodMap (Scaling.mulI ℂ))) :=
    e2 ▸ isUnit_prodMap hu' isUnit_one
  refine ⟨hA, hB, hB.mul_right_cancel ?_⟩
  rw [Scaling.scaleToI, Scaling.ofDeviation, mul_assoc, Ring.inverse_mul_cancel _ hB, mul_one, e2]
  refine ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl
  exact (DFunLike.congr_fun (show Scaling.scaleToI t A * (1 + t • Scaling.deviation A) =
    (1 + t • Scaling.deviation A) * Scaling.mulI E by
      rw [Scaling.scaleToI, Scaling.ofDeviation, mul_assoc,
        Ring.inverse_mul_cancel _ hu', mul_one]) z.1).symm

/-- Scaling a structure that is a product with `i` in a complex linear frame scales the factor. -/
theorem scaleToI_pair {T : E × ℂ →L[ℝ] F} {B : F →L[ℝ] F} {K : E →L[ℝ] E} {t : ℝ}
    (hT : Function.Bijective T)
    (hTI : ∀ a τ, T (Complex.I • a, Complex.I * τ) = Complex.I • T (a, τ))
    (hB : ∀ a τ, B (T (a, τ)) = T (K a, Complex.I * τ)) (hu : IsUnit (K + Scaling.mulI E))
    (hu' : IsUnit (1 + t • Scaling.deviation K)) (a : E) (τ : ℂ) :
    Scaling.scaleToI t B (T (a, τ)) = T (Scaling.scaleToI t K a, Complex.I * τ) := by
  obtain ⟨h₁, h₂, h₃⟩ := scaleToI_prodMap hu hu'
  rw [scaleToI_comp hT (fun z => hTI z.1 z.2) (fun z => hB z.1 z.2) h₁ h₂ (a, τ), h₃]
  rfl

end Algebra

end FarFloer.Signs

end
