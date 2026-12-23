/-
Cauchy-Riemann operators on the strip over maps into a symmetric product, with their framings.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.Moduli
import Canon.InstantonFloer.Orientation
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Cauchy-Riemann operators on the strip

Let `X` be a manifold with charts in `ℂ^d`, with a path `J` of almost complex structures and two
subsets `Tα`, `Tβ`.  A Whitney disk is read on the strip `[0, 1] × ℝ`.  In a frame of the tangent
spaces along it that carries `ℝ^d` onto the tangent spaces of `Tβ` at `s = 0` and of `Tα` at
`s = 1`, a Cauchy-Riemann operator along the disk is `ξ ↦ ∂ξ/∂s + A ∂ξ/∂t + B ξ` on sections with
values in `ℝ^d` on the two edges.  Its framings give the orientations of its determinant line.

## Main definitions

* `HeegaardFloer.StripRep`: a map of the strip with a frame along it and a potential `B`.
* `HeegaardFloer.StripRep.IsOver`: it lies over a class of Whitney disks.
* `HeegaardFloer.StripRep.operator`: its Cauchy-Riemann operator.
* `HeegaardFloer.StripRep.IsLinearization`: this operator is the linearised equation at the map.
-/

open scoped Manifold ContDiff
open Set SingularInstanton

noncomputable section

namespace HeegaardFloer

/-- The strip `[0, 1] × ℝ`, with the coordinates `(s, t)`. -/
def strip : Set (ℝ × ℝ) :=
  Icc 0 1 ×ˢ univ

/-- The point of the unit disk with strip coordinates `(s, t)`: `-i (w - i) / (w + i)` with
`w = e^{iπ(s + it)}`, the identification used for holomorphic disks. -/
def stripPoint (p : ℝ × ℝ) : ℂ :=
  -Complex.I * (Complex.exp (Complex.I * Real.pi * (p.1 + Complex.I * p.2)) - Complex.I) /
    (Complex.exp (Complex.I * Real.pi * (p.1 + Complex.I * p.2)) + Complex.I)

variable {d : ℕ}

/-- The vectors of `ℂ^d` with real entries. -/
def realVectors (d : ℕ) : Set (Fin d → ℂ) :=
  {v | ∀ k, (v k).im = 0}

/-- The sections over the strip that decay exponentially with all derivatives and vanish off it:
the admitted right-hand sides of a Cauchy-Riemann operator. -/
def stripTargets (d : ℕ) : Set (ℝ × ℝ → Fin d → ℂ) :=
  {f | (∀ p ∉ strip, f p = 0) ∧ ContDiffOn ℝ ∞ f strip ∧
    ∀ n : ℕ, ∃ δ > 0, ∃ C : ℝ, ∀ p ∈ strip,
      ‖iteratedFDerivWithin ℝ n f strip p‖ ≤ C * Real.exp (-δ * |p.2|)}

/-- The sections over the strip that, in addition, are real on both edges: the admitted unknowns. -/
def stripSections (d : ℕ) : Set (ℝ × ℝ → Fin d → ℂ) :=
  {ξ | ξ ∈ stripTargets d ∧ ∀ t : ℝ, ξ (0, t) ∈ realVectors d ∧ ξ (1, t) ∈ realVectors d}

/-- The linear forms that evaluate a section at a point of the strip. -/
def stripForms (d : ℕ) : Set ((ℝ × ℝ → Fin d → ℂ) → ℝ) :=
  {q | ∃ (p : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), p ∈ strip ∧ q = fun ξ => ℓ (ξ p)}

/-- The section `f` moved by the time `c`. -/
def stripShift (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → Fin d → ℂ :=
  fun p => f (p.1, p.2 - c)

/-- The borders of the Cauchy-Riemann operators on the strip. -/
abbrev StripBorder (d : ℕ) : Type :=
  Border (ℝ × ℝ → Fin d → ℂ) (ℝ × ℝ → Fin d → ℂ)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The velocities at `x` of the smooth curves in the subset `T`: its tangent space, when it is a
submanifold. -/
def tangentVectors (T : Set X) (x : X) : Set (Fin d → ℂ) :=
  {v | ∃ c : ℝ → X, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ c ∧ range c ⊆ T ∧ c 0 = x ∧
    (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 (1 : ℝ)) = v}

/-- The function `f` of the strip converges, exponentially with all derivatives, to the function
`l` of `s` at the end `t → +∞` if `σ = 1`, at the end `t → -∞` if `σ = -1`. -/
def ConvergesAtEnd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ × ℝ → F)
    (l : ℝ → F) (σ : ℤˣ) : Prop :=
  ∀ n : ℕ, ∃ δ > 0, ∃ (C R : ℝ), ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
    ‖iteratedFDerivWithin ℝ n (fun q => f q - l q.1) strip p‖ ≤
      C * Real.exp (-δ * |p.2|)

variable (d X) in
/-- A map of the strip into `X`, a frame along it, the inverse of the frame and a term of order
zero.  The frame at `p` sends `v ∈ ℂ^d` to the tangent vector with those coordinates in the
preferred chart at the image of `p`. -/
def StripRep : Type _ :=
  (ℝ × ℝ → X) × (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) × (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))

namespace StripRep

/-- The map of a representative. -/
def map (r : StripRep d X) : ℝ × ℝ → X := r.1

/-- The frame of a representative. -/
def frame (r : StripRep d X) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := r.2.1

/-- The inverse of the frame of a representative. -/
def coframe (r : StripRep d X) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := r.2.2.1

/-- The term of order zero of a representative. -/
def potential (r : StripRep d X) : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := r.2.2.2

variable (r : StripRep d X) (J : ℝ → ∀ x : X,
  TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The frame read in the fixed chart at `x`. -/
def frameInChart (x : X) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) x) (r.map p) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)).comp (r.frame p)

/-- The Cauchy-Riemann operator `ξ ↦ ∂ξ/∂s + A ∂ξ/∂t + B ξ` of the representative, where `A` is
`J_s` read in the frame. -/
def operator (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if p ∈ strip then
    fderivWithin ℝ ξ strip p (1, 0) +
      r.coframe p (J p.1 (r.map p) (r.frame p (fderivWithin ℝ ξ strip p (0, 1)))) +
      r.potential p (ξ p)
  else 0

/-- At the end `σ` the representative converges, exponentially with all derivatives, to the
constant map at `x`, to a frame `l` that is smooth on `[0, 1]` and depends on `s` alone, and to
the potential of the equation linearised at the constant map. -/
def HasEnd (x : X) (σ : ℤˣ) : Prop :=
  ∃ l l' : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
    (∀ s ∈ Icc (0 : ℝ) 1, (l s).comp (l' s) = ContinuousLinearMap.id ℝ _ ∧
      (l' s).comp (l s) = ContinuousLinearMap.id ℝ _) ∧
    ContDiffOn ℝ ∞ l (Icc 0 1) ∧
    (∃ R : ℝ, ∀ p ∈ strip, R ≤ ((σ : ℤ) : ℝ) * p.2 →
      r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).source) ∧
    ConvergesAtEnd (fun p => extChartAt 𝓘(ℝ, Fin d → ℂ) x (r.map p))
      (fun _ => extChartAt 𝓘(ℝ, Fin d → ℂ) x x) σ ∧
    ConvergesAtEnd (r.frameInChart x) l σ ∧
    ConvergesAtEnd r.potential (fun s => (l' s).comp (derivWithin l (Icc 0 1) s)) σ

/-- The representative lies over the class `φ` of Whitney disks from `x` to `y`: on the strip its
map is a disk of the class, its frame is smooth and invertible and carries `ℝ^d` to the tangent
spaces of `Tβ` at `s = 0` and of `Tα` at `s = 1`, its potential is smooth, and it has its ends at
`x` and `y`. -/
def IsOver [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
    (φ : WhitneyClass Tα Tβ x y) : Prop :=
  (∃ (u : C(Metric.closedBall (0 : ℂ) 1, X)) (h : IsWhitneyDisk Tα Tβ x y u),
      Quot.mk _ ⟨u, h⟩ = φ ∧ ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p)) ∧
    (∀ p ∈ strip, (r.frame p).comp (r.coframe p) = ContinuousLinearMap.id ℝ _ ∧
      (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _) ∧
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r.map a.1, r.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (strip ×ˢ univ) ∧
    ContDiffOn ℝ ∞ r.potential strip ∧
    (∀ t : ℝ, r.frame (1, t) '' realVectors d = tangentVectors Tα (r.map (1, t)) ∧
      r.frame (0, t) '' realVectors d = tangentVectors Tβ (r.map (0, t))) ∧
    r.HasEnd x (-1) ∧ r.HasEnd y 1

/-- Beyond the time `R` at either end the representative does not depend on `t`. -/
def IsStaticBeyond (R : ℝ) : Prop :=
  ∀ s t t' : ℝ, 0 ≤ t * t' → R ≤ |t| → R ≤ |t'| →
    r.map (s, t) = r.map (s, t') ∧ r.frame (s, t) = r.frame (s, t') ∧
      r.potential (s, t) = r.potential (s, t')

/-- The representative `r` up to the time `0`, moved back by `T`, followed by `r'` moved on by
`T`. -/
def glue (r' : StripRep d X) (T : ℝ) : StripRep d X :=
  (fun p => if p.2 ≤ 0 then r.map (p.1, p.2 + T) else r'.map (p.1, p.2 - T),
    fun p => if p.2 ≤ 0 then r.frame (p.1, p.2 + T) else r'.frame (p.1, p.2 - T),
    fun p => if p.2 ≤ 0 then r.coframe (p.1, p.2 + T) else r'.coframe (p.1, p.2 - T),
    fun p => if p.2 ≤ 0 then r.potential (p.1, p.2 + T) else r'.potential (p.1, p.2 - T))

/-- The passage from coordinates in the frame of `r` to those in the frame of `r'`, along the map
of `r` moved by the time `c`. -/
def reframe (r' : StripRep d X) (c : ℝ) (ξ : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) : Fin d → ℂ :=
  r'.coframe p (r.frame (p.1, p.2 - c) (ξ (p.1, p.2 - c)))

/-- The operator of the representative is, in the interior of the strip, the derivative at the map
of the equation `∂u/∂s + J_s ∂u/∂t = 0`, written in the chart at each point: it carries `ξ` to
`∂ξ/∂s + J_s ∂ξ/∂t + (D_ξ J_s) ∂u/∂t`. -/
def IsLinearization : Prop :=
  ∀ ξ ∈ stripSections d, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    r.frame p (r.operator J ξ p) =
      fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (1, 0) +
        (show Fin d → ℂ from J p.1 (r.map p)
          (fderiv ℝ (fun p' => r.frameInChart (r.map p) p' (ξ p')) p (0, 1))) +
        fderiv ℝ (fun z => pathInChart 𝓘(ℝ, Fin d → ℂ) J (r.map p) (p.1, z))
            (extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p)) (r.frame p (ξ p))
          (fderiv ℝ (fun p' => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map p')) p (0, 1))

end StripRep

end HeegaardFloer
