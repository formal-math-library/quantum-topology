/-
Holomorphic strips for almost complex structures that vary with both coordinates of the strip.
-/
import Canon.HeegaardFloer.Holomorphic.Moduli
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Continuation moduli spaces

When the almost complex structure depends on both coordinates `(s, t)` of the strip, the
holomorphic disks in a class of Whitney disks form the moduli spaces that define continuation
maps.  Translations of the strip no longer act on them, so no quotient is taken.

## Main definitions

* `FloerAnalysis.continuationModuli I J Tα Tβ x y φ`: the disks in the class `φ` that satisfy
  `∂u/∂s + J(s, t) ∂u/∂t = 0`.
-/

open scoped Manifold ContDiff

namespace FloerAnalysis

open HeegaardFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- The strip coordinate `t` of a point `z` of the closed unit disk other than `±i`, for the
identification of `HeegaardFloer.stripCoordinate`: minus the logarithm of the modulus of
`i (1 + i z) / (1 - i z) = e^{iπ(s + it)}`, divided by `π`. -/
noncomputable def stripTime (z : ℂ) : ℝ :=
  -Real.log ‖Complex.I * (1 + Complex.I * z) / (1 - Complex.I * z)‖ / Real.pi

/-- The family `J` is a smooth family of almost complex structures over the strip: for
`0 ≤ s ≤ 1`, every real `t` and every point `p` the endomorphism `J_{s,t}` of the tangent space
at `p` has square `-1`, and `(s, t, v) ↦ J_{s,t} v` is smooth on `[0, 1] × ℝ × TX`. -/
def IsAlmostComplexFamily [IsManifold I ∞ X]
    (J : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p) : Prop :=
  (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ (t : ℝ) (p : X) (v : TangentSpace I p),
      J s t p (J s t p v) = -v) ∧
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod I.tangent) I.tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle I X =>
        (⟨a.2.1, J a.1.1 a.1.2 a.2.1 a.2.2⟩ : TangentBundle I X))
      ((Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ×ˢ Set.univ)

/-- The *moduli space* `M_{J_{s,t}}(φ)` of the disks in the class `φ` of Whitney disks from `x` to
`y` that are holomorphic for a family `J_{s,t}`, `0 ≤ s ≤ 1`, of almost complex structures on the
manifold `X` depending on both coordinates of the strip: the representatives of `φ` that are
smooth inside the disk and satisfy `∂u/∂s + J_{s,t} ∂u/∂t = 0` in the coordinates `s + i t` of
the strip `[0, 1] × ℝ`, that is, `du (i v) = J_{s,t} (du v)` at the point with these coordinates.

The disk without `±i` is identified with the strip as for Whitney disks, the arc of
non-negative real part being the line `s = 1` and `-i` the end `t = -∞`.  As the equation depends
on `t`, no quotient by translations is taken.

See more: ozsvath-szabo-holomorphic-disks p.48
Convention: any smooth manifold `X`, subsets `Tα`, `Tβ` and smooth family over the whole strip; that the family is independent of `t` near each end, as in the source, is left to the statements; empty when `J` is no such family; disks are continuous at `±i`, the source's limits. -/
def continuationModuli [IsManifold I ∞ X]
    (J : ℝ → ℝ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p)
    (Tα Tβ : Set X) (x y : X) (φ : WhitneyClass Tα Tβ x y) :
    Set C(Metric.closedBall (0 : ℂ) 1, X) :=
  {u | IsAlmostComplexFamily I J ∧
    ∃ h : IsWhitneyDisk Tα Tβ x y u, Quot.mk _ ⟨u, h⟩ = φ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z Complex.I =
          J (stripCoordinate z) (stripTime z) (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) I (diskExtension u) z (1 : ℂ))}

end FloerAnalysis
