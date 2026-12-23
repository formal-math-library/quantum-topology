/-
Forms of top degree on configurations: sums, multiples and wedge products.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationChange

/-!
# Forms of top degree on configurations

An integrand over configurations is a form of top degree if at each configuration its values are
those of an alternating map (`BVBFV.IsTopForm`).  Sums and multiples of such integrands by functions
of the configuration are forms of top degree, and so are wedge products of forms of any degrees.

## Main results

* `Supplements.isTopForm_add`, `Supplements.isTopForm_sum`, `Supplements.isTopForm_mul`
* `Supplements.isTopForm_wedgeValue`: wedge products.
* `Supplements.isTopForm_snd`: integrands on configurations without bulk points.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace Supplements

variable {n k m : ℕ} {M N : Type*}
  {F G : (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ}

/-- The zero integrand is a form of top degree. -/
theorem isTopForm_zero : IsTopForm (n := n) fun (_ : Fin k → M) (_ : Fin m → N) _ => (0 : ℂ) :=
  fun _ _ => ⟨0, fun _ => rfl⟩

/-- Sums of forms of top degree are forms of top degree. -/
theorem isTopForm_add (hF : IsTopForm F) (hG : IsTopForm G) :
    IsTopForm fun x y w => F x y w + G x y w := fun x y => by
  obtain ⟨Ω, hΩ⟩ := hF x y
  obtain ⟨Ω', hΩ'⟩ := hG x y
  exact ⟨Ω + Ω', fun w => congrArg₂ (· + ·) (hΩ w) (hΩ' w)⟩

/-- A function of the configuration times a form of top degree is a form of top degree. -/
theorem isTopForm_mul (g : (Fin k → M) → (Fin m → N) → ℂ) (hF : IsTopForm F) :
    IsTopForm fun x y w => g x y * F x y w := fun x y => by
  obtain ⟨Ω, hΩ⟩ := hF x y
  exact ⟨g x y • Ω, fun w => congrArg (g x y * ·) (hΩ w)⟩

/-- A form of top degree times a function of the configuration is a form of top degree. -/
theorem isTopForm_mul_right (hF : IsTopForm F) (g : (Fin k → M) → (Fin m → N) → ℂ) :
    IsTopForm fun x y w => F x y w * g x y := by
  simpa only [mul_comm] using isTopForm_mul g hF

/-- The negative of a form of top degree is a form of top degree. -/
theorem isTopForm_neg (hF : IsTopForm F) : IsTopForm fun x y w => -F x y w := by
  simpa only [neg_one_mul] using isTopForm_mul (fun _ _ => -1) hF

/-- Differences of forms of top degree are forms of top degree. -/
theorem isTopForm_sub (hF : IsTopForm F) (hG : IsTopForm G) :
    IsTopForm fun x y w => F x y w - G x y w := by
  simpa only [sub_eq_add_neg] using isTopForm_add hF (isTopForm_neg hG)

/-- Finite sums of forms of top degree are forms of top degree. -/
theorem isTopForm_sum {α : Type*} (s : Finset α) {F : α → (Fin k → M) → (Fin m → N) →
    (Fin (k * (n + 1) + m * n) → ConfigurationVector n k m) → ℂ} (hF : ∀ a ∈ s, IsTopForm (F a)) :
    IsTopForm fun x y w => ∑ a ∈ s, F a x y w := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isTopForm_zero
  | insert a s ha h =>
    simp only [Finset.sum_insert ha]
    exact isTopForm_add (hF a (Finset.mem_insert_self a s))
      (h fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- The complex conjugate of a form of top degree is a form of top degree. -/
theorem isTopForm_conj (hF : IsTopForm F) :
    IsTopForm fun x y w => (starRingEnd ℂ) (F x y w) := fun x y => by
  obtain ⟨Ω, hΩ⟩ := hF x y
  exact ⟨Complex.conjLIE.toLinearEquiv.toLinearMap.compAlternatingMap Ω, fun w =>
    congrArg (starRingEnd ℂ) (hΩ w)⟩

/-- **Wedge products** of forms at the configurations are forms of top degree. -/
theorem isTopForm_wedgeValue
    (L : (Fin k → M) → (Fin m → N) → List (HomForm (ConfigurationVector n k m))) :
    IsTopForm (n := n) fun x y w => (wedgeValue (L x y) w : ℂ) := fun x y =>
  ⟨(Complex.ofRealCLM.compContinuousAlternatingMap
    (wedgeForm (k * (n + 1) + m * n) (L x y))).toAlternatingMap, fun w =>
      congrArg (fun r : ℝ => (r : ℂ)) (wedgeForm_apply (L x y) w).symm⟩

/-- On configurations without bulk points alternating maps in the vectors at the points of the
boundary are forms of top degree. -/
theorem isTopForm_snd {F : (Fin 0 → M) → (Fin m → N) →
      (Fin (0 * (n + 1) + m * n) → Fin m → EuclideanSpace ℝ (Fin n)) → ℂ}
    (hF : ∀ x y, ∃ Ω : (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (0 * (n + 1) + m * n)]→ₗ[ℝ] ℂ,
      ∀ w, F x y w = Ω w) :
    IsTopForm (n := n) fun x y w => F x y fun a => (w a).2 := fun x y => by
  obtain ⟨Ω, hΩ⟩ := hF x y
  exact ⟨Ω.compLinearMap (LinearMap.snd ℝ _ _), fun w => hΩ _⟩

/-- Wedge products of forms at the points of the boundary are forms of top degree on
configurations without bulk points. -/
theorem isTopForm_wedgeValue_snd
    (L : (Fin 0 → M) → (Fin m → N) → List (HomForm (Fin m → EuclideanSpace ℝ (Fin n)))) :
    IsTopForm (n := n) fun x y w => (wedgeValue (L x y) (fun a => (w a).2) : ℂ) :=
  isTopForm_snd (F := fun x y w => (wedgeValue (L x y) w : ℂ)) fun x y =>
    ⟨(Complex.ofRealCLM.compContinuousAlternatingMap
      (wedgeForm (0 * (n + 1) + m * n) (L x y))).toAlternatingMap, fun w =>
        congrArg (fun r : ℝ => (r : ℂ)) (wedgeForm_apply (L x y) w).symm⟩

end Supplements

end
