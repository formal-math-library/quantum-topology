/-
What may not be added to Hitchin's operators.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Order

/-!
# Changes of Hitchin's operators

A scalar one-form may be added to operators `u(v)` that satisfy
`QuantumRep.SUn.QuantumModuli.IsConnectionForm` only if it comes from Teichmüller space, and the
translation by a torsion point of the Jacobian may not be added at all: it keeps the holomorphic
sections and is linear, but it is not local.

## Main results

* `scalar_eq_of_sameMarkedStructure`: the scalar is the same at two markings of one surface.
* `scalar_eq_zero_of_add_translation`: a multiple of a translation is not local.
-/

open FlatConnection QuantumRep.SUn
open scoped MatrixGroups

namespace Checks.HitchinOperatorLaws

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ) →ₗ[ℂ]
      ({p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ)}
  {a : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) → ℂ}
  {c c' : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
  {s : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d} → ℂ}
  {p : {p : Q.Total // Q.proj p ∈ irreducibleModuli g n d}}

/-- If `u(v)` and `u(v) + a(v)` are both operators of a connection in the Verlinde bundle, then the
scalar `a(v)` is the same for two paths of markings that give one path in Teichmüller space. -/
theorem scalar_eq_of_sameMarkedStructure (hu : Q.IsConnectionForm k u)
    (hua : Q.IsConnectionForm k fun h v => u h v + a h v • LinearMap.id)
    (hc : IsSmoothMarkingCurve c) (hc' : IsSmoothMarkingCurve c')
    (hcc' : ∀ t, SameMarkedStructure (c t) (c' t)) (t : ℝ) (hs : s ∈ Q.smoothSections k)
    (hp : s p ≠ 0) : a (c' t) (markingVelocity c' t) = a (c t) (markingVelocity c t) := by
  have e := congrFun (hua.congr_marking c c' hc hc' hcc' t s hs) p
  simp only [LinearMap.add_apply, hu.congr_marking c c' hc hc' hcc' t s hs, Pi.add_apply,
    add_right_inj, LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul] at e
  exact mul_right_cancel₀ hp e

/-- If `u(v)` and the sum of `u(v)` and `a(v)` times the translation by a torsion point of the
Jacobian are both operators of a connection in the Verlinde bundle, then `a(v)` is zero, as soon as
a section vanishes near a point `p` but not at the translate of `p`. -/
theorem scalar_eq_zero_of_add_translation {χ : Fin g × Fin 2 → ZMod n}
    (Ψ : Q.BundleLift (QuantumModuli.IsTwist χ)) (hu : Q.IsConnectionForm k u)
    (hua : Q.IsConnectionForm k fun h v => u h v + a h v • LinearMap.funLeft ℂ ℂ Ψ.restrict)
    (hc : IsSmoothMarkingCurve c) (t : ℝ) (hs : s ∈ Q.smoothSections k)
    (hsp : ∀ᶠ q in nhds p, s q = 0) (hp : s (Ψ.restrict p) ≠ 0) :
    a (c t) (markingVelocity c t) = 0 := by
  have e := hua.isLocal c hc t s hs p hsp
  simp only [LinearMap.add_apply, Pi.add_apply, hu.isLocal c hc t s hs p hsp, zero_add,
    LinearMap.smul_apply, Pi.smul_apply, LinearMap.funLeft_apply, smul_eq_mul] at e
  exact (mul_eq_zero.1 e).resolve_right hp

end Checks.HitchinOperatorLaws
