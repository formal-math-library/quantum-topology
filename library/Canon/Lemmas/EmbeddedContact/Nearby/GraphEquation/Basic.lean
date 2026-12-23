/-
Definitions and first lemmas: the equation for the complex surfaces near a holomorphic curve.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Nearby.Basic

/-!
# The equation for the complex surfaces near a holomorphic curve: definitions and first lemmas

## Main definitions

* `EmbeddedContact.planeTerm S P`: the term of the equation for a linear structure.

## Main results

* `EmbeddedContact.eq_planeTerm_iff`: the equation for planes.
-/

open Complex FarFloer.Taubes Set
open scoped ContDiff Manifold

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace EmbeddedContact

section Planes

/-- For the linear structure `S` on `ℂ × ℂ` the graph of the real linear map `L` is a complex line
exactly when `L 1 + i L i` is this term, for `P = (L 1, L i)`. -/
def planeTerm (S : ℂ × ℂ →L[ℝ] ℂ × ℂ) (P : ℂ × ℂ) : ℂ :=
  let a := S (1, P.1)
  P.1 + I * P.2 + I * (a.2 - a.1.re * P.1 - a.1.im * P.2)

/-- **The equation for planes.** -/
theorem eq_planeTerm_iff {S : ℂ × ℂ →L[ℝ] ℂ × ℂ} (hS : ∀ w, S (S w) = -w) (L : ℂ →L[ℝ] ℂ) :
    L 1 + I * L I = planeTerm S (L 1, L I) ↔ ∀ h, ∃ h', S (h, L h) = (h', L h') := by
  have hL (h : ℂ) : L h = h.re * L 1 + h.im * L I := by
    have h1 : h = h.re • (1 : ℂ) + h.im • I := by simp
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    simp
  set a := S (1, L 1) with ha
  have h1 : L 1 + I * L I = planeTerm S (L 1, L I) ↔ a.2 = L a.1 := by
    rw [planeTerm, left_eq_add, mul_eq_zero, hL a.1, sub_sub, sub_eq_zero]
    exact or_iff_right I_ne_zero
  refine h1.trans ⟨fun h x => ?_, fun h => ?_⟩
  · have him : a.1.im ≠ 0 := fun h0 => by
      have h2 : a = a.1.re • (1, L 1) := by
        refine Prod.ext ?_ ?_
        · apply Complex.ext <;> simp [h0]
        · rw [h, hL, h0]
          simp
      have h3 := hS (1, L 1)
      rw [← ha, h2, map_smul, ← ha, h2, smul_smul] at h3
      have h4 := congrArg (fun w : ℂ × ℂ => w.1.re) h3
      simp only [Prod.smul_mk, Prod.neg_mk, smul_re, one_re, neg_re, smul_eq_mul, mul_one] at h4
      nlinarith [mul_self_nonneg a.1.re]
    have h2 : (x, L x) = (x.re - x.im / a.1.im * a.1.re) • (1, L 1) + (x.im / a.1.im) • a := by
      have h3 : x = (x.re - x.im / a.1.im * a.1.re) • (1 : ℂ) + (x.im / a.1.im) • a.1 := by
        apply Complex.ext <;> simp [him]
      refine Prod.ext h3 ?_
      conv_lhs => rw [h3, map_add, map_smul, map_smul, ← h]
      rfl
    refine ⟨(x.re - x.im / a.1.im * a.1.re) • a.1 - (x.im / a.1.im) • (1 : ℂ), ?_⟩
    have h4 : S a = -(1, L 1) := hS _
    rw [h2, map_add, map_smul, map_smul, ← ha, h4, map_sub, map_smul, map_smul, ← h, smul_neg,
      ← sub_eq_add_neg]
    rfl
  · obtain ⟨h', h'⟩ := h 1
    rw [← ha] at h'
    rw [h']

end Planes

end EmbeddedContact
