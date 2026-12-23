/-
Cylindrical almost complex structures on the cotangent bundle of three-space without its zero
section, and the complex frames that they give.
-/
import Canon.KnotContact.Conormal
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Basic

/-!
# Cylindrical almost complex structures

`(t, (q, p)) ↦ (q, e^t p)` identifies the symplectisation of `ST*ℝ³` with `T*ℝ³` without its zero
section, the translations in `t` becoming the scalings of the fibres.

## Main definitions

* `KnotContact.IsCylindrical J`: `J` is a cylindrical almost complex structure there.
* `KnotContact.complexFrame J x`: the frame of the tangent space at `x` that is complex linear for
  `J` and is the horizontal inclusion on `ℝ³`.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The contact plane field of `ST*ℝ³`, moved to every level of the symplectisation. -/
def contactSpace (x : Phase) : Set Phase :=
  {v | ⟪x.2, v.1⟫ = 0 ∧ ⟪x.2, v.2⟫ = 0}

/-- The form `dp ∧ dq`. -/
def liouvillePairing (v w : Phase) : ℝ :=
  ⟪v.2, w.1⟫ - ⟪w.2, v.1⟫

/-- A cylindrical almost complex structure on the symplectisation of `ST*ℝ³`, read on `T*ℝ³`
without its zero section: it is smooth, sends the direction of the symplectisation to the Reeb
field, keeps the contact planes, is compatible there with `d(p dq)`, and is invariant under
translation in the symplectisation.

See more: eens-knot-contact-homology p.15
See more: ens-complete-knot-invariant p.7
Convention: `(t, (q, p)) ↦ (q, e^t p)`, so translation is scaling of the fibre and `∂/∂t` is `(0, p)`; values on the zero section are not used. -/
structure IsCylindrical (J : Phase → Phase →L[ℝ] Phase) : Prop where
  /-- It is smooth off the zero section. -/
  contDiffOn : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}
  /-- Its square is minus the identity. -/
  apply_apply : ∀ x : Phase, x.2 ≠ 0 → ∀ v, J x (J x v) = -v
  /-- It sends the direction of the symplectisation to the Reeb field. -/
  apply_radial : ∀ x : Phase, x.2 ≠ 0 → J x (0, x.2) = (‖x.2‖⁻¹ • x.2, 0)
  /-- It keeps the contact planes. -/
  mapsTo_contact : ∀ x : Phase, x.2 ≠ 0 → ∀ v ∈ contactSpace x, J x v ∈ contactSpace x
  /-- It tames the form on the contact planes. -/
  pairing_pos : ∀ x : Phase, x.2 ≠ 0 → ∀ v ∈ contactSpace x, v ≠ 0 →
    0 < liouvillePairing v (J x v)
  /-- It keeps the form on the contact planes. -/
  pairing_map : ∀ x : Phase, x.2 ≠ 0 → ∀ v ∈ contactSpace x, ∀ w ∈ contactSpace x,
    liouvillePairing (J x v) (J x w) = liouvillePairing v w
  /-- It commutes with the scalings of the fibres. -/
  apply_scale : ∀ (x : Phase) (c : ℝ), x.2 ≠ 0 → 0 < c → ∀ v : Phase,
    J (x.1, c • x.2) (v.1, c • v.2) = ((J x v).1, c • (J x v).2)

/-- The real part of a vector of `ℂ³`, as a horizontal vector. -/
def horizontalRe : (Fin 3 → ℂ) →L[ℝ] Phase :=
  (ContinuousLinearMap.inl ℝ Space Space).comp
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => Complex.reCLM.comp (ContinuousLinearMap.proj i)))

/-- The imaginary part of a vector of `ℂ³`, as a horizontal vector. -/
def horizontalIm : (Fin 3 → ℂ) →L[ℝ] Phase :=
  (ContinuousLinearMap.inl ℝ Space Space).comp
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => Complex.imCLM.comp (ContinuousLinearMap.proj i)))

/-- The frame `ℂ³ → T_x (T*ℝ³)` of an almost complex structure `J`: `a + i b` goes to
`(a, 0) + J (b, 0)`.  The horizontal space is totally real for a cylindrical `J`. -/
def complexFrame (J : Phase → Phase →L[ℝ] Phase) (x : Phase) : (Fin 3 → ℂ) →L[ℝ] Phase :=
  horizontalRe + (J x).comp horizontalIm

end KnotContact
