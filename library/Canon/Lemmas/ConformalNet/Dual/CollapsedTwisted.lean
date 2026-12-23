/-
The inverse of the embedding of a collapse.
-/
import Canon.Lemmas.ConformalNet.Dual.CollapseSector
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue

/-!
# The embedding of a collapse

A collapse carries the padded standard interval onto the standard one by an invertible embedding.

## Main results

* `ConformalNet.IsPadCollapse.exists_inverseEmb`: the inverse of the embedding.
-/

open VonNeumannAlgebra Set
open scoped ContDiff NNReal

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

open BiInterval

namespace IsPadCollapse

variable {a b : ℝ≥0} {c : ℝ → ℝ}

/-- The embedding of the padded standard interval has an inverse. -/
theorem exists_inverseEmb (hc : IsPadCollapse a b c) :
    ∃ g : Emb standard (standard.pad a b),
      g.comp hc.standardEmb = Emb.id _ ∧ hc.standardEmb.comp g = Emb.id _ := by
  have hsurj : Function.Surjective c := fun y => by
    have h₁ : c (min (y - a) (-1 - a)) ≤ y := by
      rw [hc.apply_of_le _ (min_le_right _ _)]
      linarith [min_le_left (y - (a : ℝ)) (-1 - a)]
    have h₂ : y ≤ c (max (y + b) (1 + b)) := by
      rw [hc.apply_of_ge _ (le_max_right _ _)]
      linarith [le_max_left (y + (b : ℝ)) (1 + b)]
    have hle : min (y - (a : ℝ)) (-1 - a) ≤ max (y + (b : ℝ)) (1 + b) :=
      ((min_le_left _ _).trans (by linarith [a.coe_nonneg, b.coe_nonneg])).trans (le_max_left _ _)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hle hc.contDiff.continuous.continuousOn ⟨h₁, h₂⟩
    exact ⟨t, ht⟩
  let e : ℝ ≃ₜ ℝ := (hc.strictMono.orderIsoOfSurjective c hsurj).toHomeomorph
  have hl : ∀ t, e.symm (c t) = t := fun t => e.symm_apply_apply t
  have hr : ∀ t, c (e.symm t) = t := fun t => e.apply_symm_apply t
  have hd : ∀ t, HasDerivAt c (deriv c t) t := fun t =>
    (hc.contDiff.differentiable (by simp) t).hasDerivAt
  have hs : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm_deriv (fun t => (hc.deriv_pos t).ne') hd hc.contDiff
  have hmem : ∀ t ∈ standard.toInterval.carrier,
      e.symm t ∈ (standard.pad a b).toInterval.carrier := fun t ht => by
    constructor
    · refine hc.strictMono.le_iff_le.1 ?_
      rw [hr, show (standard.pad a b).lo = -1 - (a : ℝ) from rfl, hc.apply_of_le _ le_rfl]
      simpa using (show (-1 : ℝ) ≤ t from ht.1)
    · refine hc.strictMono.le_iff_le.1 ?_
      rw [hr, show (standard.pad a b).hi = 1 + (b : ℝ) from rfl, hc.apply_of_ge _ le_rfl]
      simpa using (show t ≤ (1 : ℝ) from ht.2)
  refine ⟨{ toFun := fun x => ⟨e.symm x, hmem x x.2⟩
            exists_extension := ⟨e.symm, hs, fun x => ⟨rfl, ?_⟩⟩
            colours := ?_ },
    Emb.ext (funext fun x => Subtype.ext (hl x)), Emb.ext (funext fun x => Subtype.ext (hr x))⟩
  · intro h0
    have h := (hd (e.symm x)).comp (x : ℝ) (hs.differentiable (by simp) x).hasDerivAt
    rw [show c ∘ e.symm = id from funext hr] at h
    have h' := h.unique (hasDerivAt_id (x : ℝ))
    rw [h0, mul_zero] at h'
    exact zero_ne_one h'
  · obtain ⟨ε, hε, hc0⟩ := hc.eq_self_near
    refine ⟨ε, hε, fun x hx => ?_⟩
    show e.symm (x : ℝ) = x
    conv_lhs => rw [← hc0 x hx]
    exact hl x

end IsPadCollapse

end ConformalNet
