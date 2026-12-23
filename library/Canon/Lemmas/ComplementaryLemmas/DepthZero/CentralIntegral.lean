/-
Integrals over the quotient of a group by its centre.
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Integrals over the quotient of a group by its centre

A function on a group `G` that is invariant under the centre is integrated over the quotient by its
values at representatives. For a bi-invariant measure the integral does not change when the function
is translated on the left or on the right.

## Main definitions

* `ComplementaryLemmas.CentralIntegral.HasIntegral`: integrability together with the value of the integral.

## Main results

* `ComplementaryLemmas.CentralIntegral.integral_translate`: invariance under translations.
* `ComplementaryLemmas.CentralIntegral.integrable`: integrability of bounded continuous functions that
  vanish outside a set of finite measure.
-/

open MeasureTheory

namespace ComplementaryLemmas.CentralIntegral

section HasIntegral

variable {X : Type*} [MeasurableSpace X]

/-- The function `f` is integrable, with the integral `c`. -/
def HasIntegral (μ : Measure X) (f : X → ℂ) (c : ℂ) : Prop := Integrable f μ ∧ ∫ x, f x ∂μ = c

variable {μ : Measure X} {f f' : X → ℂ} {c c' : ℂ}

theorem hasIntegral_zero : HasIntegral μ (fun _ => 0) 0 :=
  ⟨integrable_zero _ _ _, integral_zero _ _⟩

theorem HasIntegral.add (h : HasIntegral μ f c) (h' : HasIntegral μ f' c') :
    HasIntegral μ (fun x => f x + f' x) (c + c') :=
  ⟨h.1.add h'.1, (integral_add h.1 h'.1).trans (congrArg₂ _ h.2 h'.2)⟩

theorem HasIntegral.const_mul (h : HasIntegral μ f c) (r : ℂ) :
    HasIntegral μ (fun x => r * f x) (r * c) :=
  ⟨h.1.const_mul r, (integral_const_mul r f).trans (congrArg _ h.2)⟩

end HasIntegral

variable {G : Type*} [Group G]

/-- A function that is invariant under the centre. -/
def IsCentral (Φ : G → ℂ) : Prop := ∀ z ∈ Subgroup.center G, ∀ g, Φ (g * z) = Φ g

theorem IsCentral.out_mk {Φ : G → ℂ} (hΦ : IsCentral Φ) (g : G) :
    Φ (Quotient.out (g : G ⧸ Subgroup.center G)) = Φ g := by
  obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul (Subgroup.center G) g
  rw [hz, hΦ z z.2]

theorem IsCentral.translate {Φ : G → ℂ} (hΦ : IsCentral Φ) (x y : G) :
    IsCentral fun g => Φ (x * g * y) := fun z hz g => by
  have e : x * (g * z) * y = x * g * y * z := by
    rw [mul_assoc _ y z, Subgroup.mem_center_iff.1 hz y]
    simp only [mul_assoc]
  simp only [e, hΦ z hz]

variable [MeasurableSpace G]

instance measurableMul [MeasurableMul G] : MeasurableMul (G ⧸ Subgroup.center G) where
  measurable_const_mul c := by
    induction c using QuotientGroup.induction_on with
    | H x =>
      exact QuotientGroup.measurable_from_quotient.2
        (QuotientGroup.measurable_coe.comp (measurable_const_mul x))
  measurable_mul_const c := by
    induction c using QuotientGroup.induction_on with
    | H x =>
      exact QuotientGroup.measurable_from_quotient.2
        (QuotientGroup.measurable_coe.comp (measurable_mul_const x))

variable (μ : Measure (G ⧸ Subgroup.center G)) {Φ : G → ℂ}

/-- The integral over the quotient does not change under translations. -/
theorem integral_translate [MeasurableMul G] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    (hΦ : IsCentral Φ) (x y : G) :
    ∫ q, Φ (x * Quotient.out q * y) ∂μ = ∫ q, Φ (Quotient.out q) ∂μ := by
  let F : G ⧸ Subgroup.center G → ℂ := fun q => Φ (Quotient.out q)
  have h : ∀ q : G ⧸ Subgroup.center G, Φ (x * Quotient.out q * y) =
      F ((x : G ⧸ Subgroup.center G) * q * (y : G ⧸ Subgroup.center G)) := fun q => by
    induction q using QuotientGroup.induction_on with
    | H g => exact ((hΦ.translate x y).out_mk g).trans (hΦ.out_mk (x * g * y)).symm
  simp only [h]
  exact (integral_mul_left_eq_self (fun q => F (q * (y : G ⧸ Subgroup.center G)))
    (x : G ⧸ Subgroup.center G)).trans (integral_mul_right_eq_self F _)

/-- Bounded continuous functions that vanish outside a set of finite measure are integrable. -/
theorem integrable [TopologicalSpace G] [BorelSpace G] (hΦ : IsCentral Φ) (hc : Continuous Φ)
    {M : ℝ} (hM : ∀ g, ‖Φ g‖ ≤ M) {S : Set (G ⧸ Subgroup.center G)} (hS : μ S ≠ ⊤)
    (hΦS : ∀ g, Φ g ≠ 0 → (g : G ⧸ Subgroup.center G) ∈ S) :
    Integrable (fun q => Φ (Quotient.out q)) μ := by
  have hm : Measurable fun q : G ⧸ Subgroup.center G => Φ (Quotient.out q) := by
    refine QuotientGroup.measurable_from_quotient.2 ?_
    rw [show (fun q : G ⧸ Subgroup.center G => Φ (Quotient.out q)) ∘ _ = Φ from funext hΦ.out_mk]
    exact hc.measurable
  refine (integrableOn_iff_integrable_of_support_subset fun q hq => ?_).1
    (Measure.integrableOn_of_bounded hS hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => hM (Quotient.out q)))
  have := hΦS _ hq
  rwa [QuotientGroup.out_eq'] at this

end ComplementaryLemmas.CentralIntegral
