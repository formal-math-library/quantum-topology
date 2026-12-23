import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Existence

/-!
# A square root of the canonical bundle

Line bundles on a curve are determined by the classes of their divisors.  The canonical class of a
smooth projective connected curve over an algebraically closed field of characteristic zero has
even degree, so it has a half, and the canonical bundle has a square root.

## Main results

* `CurveBridge.nonempty_iso_of_divisorClass_eq`, `CurveBridge.exists_canonicalRoot`.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  {f : X ⟶ Spec (.of k)} [IsSmoothProjectiveCurve f]

/-- Line bundles with rational sections of linearly equivalent divisors are isomorphic. -/
theorem nonempty_iso_of_divisorClass_eq {M N : X.Modules} (hM : HasLineFrames M)
    (hN : HasLineFrames N) {v : GenericFibre M} {w : GenericFibre N}
    {D E : letI := functionFieldAlgebra f; Place k X.functionField →₀ ℤ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hD : IsDivisorOf f M v D) (hE : IsDivisorOf f N w E)
    (h : letI := functionFieldAlgebra f; haveI := isCurveField f
      (D : CurveField.DivisorClass k X.functionField) = E) : Nonempty (M ≅ N) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨g, hg, hgD⟩ : -D + E ∈ CurveField.principalDivisors k X.functionField :=
    QuotientAddGroup.eq.1 h
  have h' := hD.smul hM hv hg
  rw [hgD, neg_add_cancel_comm] at h'
  exact nonempty_iso_of_isDivisorOf hM hN (smul_ne_zero hg hv) hw h' hE

variable (f) in
/-- **The canonical bundle has a square root.** -/
theorem exists_canonicalRoot [CharZero k] :
    ∃ L : X.Modules, Scheme.Modules.IsLocallyFreeOfRank 1 L ∧
      Nonempty (Scheme.Modules.tensorObj L L ≅ Scheme.canonicalBundle f) := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  obtain ⟨η, hη, ω, hω, hωD⟩ := exists_isDivisorOf_canonicalBundle f
  obtain ⟨c, hc⟩ := CurveField.exists_two_nsmul_eq (D := CurveField.formDivisor η)
    (d := CurveField.genus k X.functionField - 1) (by rw [CurveField.degree_formDivisor hη]; ring)
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨hL, v, hv, hvD⟩ := exists_isDivisorOf_divisorFamily f D
  obtain ⟨u, hu, huD⟩ := exists_isDivisorOf_tensorObj hL hL hv hv hvD hvD
  exact ⟨_, hL.isLocallyFreeOfRank, nonempty_iso_of_divisorClass_eq (hL.tensorObj hL)
    (hasLineFrames_canonicalBundle f) hu hω huD hωD
    (by rw [QuotientAddGroup.mk_add, ← two_nsmul]; exact hc)⟩

end ClassicalLanglands.CurveBridge
