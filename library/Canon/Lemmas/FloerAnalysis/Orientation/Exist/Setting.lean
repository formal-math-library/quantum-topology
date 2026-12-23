/-
The normal form of the Cauchy-Riemann operators over a diagram: constant structure, diagonal ends.
-/
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Canon.Lemmas.FloerAnalysis.TR.GaugeFamily
import Canon.Lemmas.FloerAnalysis.TR.TamedFamilyIndex

/-!
# Normal forms of Cauchy-Riemann operators on the strip

In a complex linear frame that is given on the two edges and standard at the two ends, a
Cauchy-Riemann operator over a disk is `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + S ξ`, with a potential `S` that
tends to `i diag a` and to `i diag b` at the ends, no `a k`, `b k` being a multiple of `π`.  The
potentials with given ends form a convex set.

## Main definitions

* `FloerAnalysis.Orientation.fieldOperator`: the operator of two coefficient fields.
* `FloerAnalysis.Orientation.IsPotential`: the potentials with given ends.
* `FloerAnalysis.Orientation.IsSupContinuous`: continuity of a family, uniformly on the strip.
* `FloerAnalysis.Orientation.FramedTori`: frames of the two tori, standard at the crossings.
* `FloerAnalysis.Orientation.IsGauge`: a change to such a frame along a representative.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.Orientation

variable {d : ℕ}

/-- The operator `ξ ↦ ∂ξ/∂s + A ∂ξ/∂t + B ξ`, zero off the strip. -/
def fieldOperator (A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (ξ : ℝ × ℝ → Fin d → ℂ)
    (p : ℝ × ℝ) : Fin d → ℂ :=
  open Classical in
  if p ∈ strip then
    fderivWithin ℝ ξ strip p (1, 0) + A p (fderivWithin ℝ ξ strip p (0, 1)) + B p (ξ p)
  else 0

/-- The operator `ξ ↦ ∂ξ/∂s + i ∂ξ/∂t + S ξ`. -/
abbrev modelOperator (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ :=
  fieldOperator (fun _ => Gauge.mulI d) S

/-- No component is a multiple of `π`. -/
def IsGeneric (a : Fin d → ℝ) : Prop :=
  ∀ k, ∀ n : ℤ, a k ≠ n * Real.pi

/-- The endomorphism `i diag a`. -/
def diagI (a : Fin d → ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  CR.diagTerm (fun k _ => a k) (0, 0)

/-- A smooth potential that tends exponentially with all derivatives to `i diag a` as
`t → -∞` and to `i diag b` as `t → +∞`. -/
structure IsPotential (a b : Fin d → ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ S strip
  left : ConvergesAtEnd S (fun _ => diagI a) (-1)
  right : ConvergesAtEnd S (fun _ => diagI b) 1

/-- The potential is constant beyond the time `R` at either end. -/
def IsStatic (a b : Fin d → ℝ) (R : ℝ) (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop :=
  ∀ s t : ℝ, (t ≤ -R → S (s, t) = diagI a) ∧ (R ≤ t → S (s, t) = diagI b)

/-- `S` up to the time zero, moved back by `T`, followed by `S'` moved on by `T`. -/
def glueField {F : Type*} (S S' : ℝ × ℝ → F) (T : ℝ) (p : ℝ × ℝ) : F :=
  if p.2 ≤ 0 then S (p.1, p.2 + T) else S' (p.1, p.2 - T)

/-- The family `S` is continuous on `K`, uniformly on the strip. -/
def IsSupContinuous {P F : Type*} [TopologicalSpace P] [NormedAddCommGroup F]
    (S : P → ℝ × ℝ → F) (K : Set P) : Prop :=
  ∀ τ₀ ∈ K, ∀ ε > 0, ∀ᶠ τ in 𝓝[K] τ₀, ∀ p ∈ strip, ‖S τ p - S τ₀ p‖ ≤ ε

/-- The shift of the first component of the ends by `2 π k`. -/
def shiftEnd (k : ℤ) (a : Fin d → ℝ) : Fin d → ℝ :=
  fun i => if (i : ℕ) = 0 then a i + 2 * Real.pi * k else a i

section Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

/-- Complex linear frames along two subsets that carry `ℝ^d` onto their tangent spaces, smooth
along smooth curves in them, and at the common points differ by the rotation with angles `angle`,
none a multiple of `π`. -/
structure FramedTori (Tα Tβ : Set X) where
  /-- The frame along `Tα`. -/
  frameα : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)
  /-- The frame along `Tβ`. -/
  frameβ : X → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)
  /-- The angles at the common points. -/
  angle : X → Fin d → ℝ
  bijective_α : ∀ x ∈ Tα, Function.Bijective (frameα x)
  bijective_β : ∀ x ∈ Tβ, Function.Bijective (frameβ x)
  image_α : ∀ x ∈ Tα, frameα x '' realVectors d = tangentVectors Tα x
  image_β : ∀ x ∈ Tβ, frameβ x '' realVectors d = tangentVectors Tβ x
  smooth_α : ∀ (γ : ℝ → X) (s : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s →
    MapsTo γ s Tα → ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun t => (⟨γ t, frameα (γ t) v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) s
  smooth_β : ∀ (γ : ℝ → X) (s : Set ℝ), ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ γ s →
    MapsTo γ s Tβ → ∀ v, ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun t => (⟨γ t, frameβ (γ t) v⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) s
  isGeneric : ∀ x ∈ Tα ∩ Tβ, IsGeneric (angle x)
  rotation : ∀ x ∈ Tα ∩ Tβ, ∀ v, frameα x v = frameβ x (TR.endRotation (angle x) 1 v)

/-- The field `G` changes the frame of `r` to a complex linear one that is `F`'s on the edges and
at the ends is `F`'s rotated with the speeds of the crossings, at the right end shifted by `k`. -/
structure IsGauge {Tα Tβ : Set X} (F : FramedTori (d := d) Tα Tβ) (r : StripRep d X) (x y : X)
    (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ G strip
  bijective : ∀ p ∈ strip, Function.Bijective (G p)
  map_smul_I : ∀ p ∈ strip, ∀ v,
    r.frame p (G p (Complex.I • v)) = Complex.I • r.frame p (G p v)
  edge_zero : ∀ t v, r.frame (0, t) (G (0, t) v) = F.frameβ (r.map (0, t)) v
  edge_one : ∀ t v, r.frame (1, t) (G (1, t) v) = F.frameα (r.map (1, t)) v
  left : ConvergesAtEnd (fun p => (r.frameInChart x p).comp (G p))
    (fun s => ((F.frameβ x).restrictScalars ℝ).comp (TR.endRotation (F.angle x) s)) (-1)
  right : ConvergesAtEnd (fun p => (r.frameInChart y p).comp (G p))
    (fun s => ((F.frameβ y).restrictScalars ℝ).comp
      (TR.endRotation (shiftEnd k (F.angle y)) s)) 1

/-- The potential of the operator of `r` for the complex structure, read after the change `G`. -/
def gaugePotential (r : StripRep d X) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (Ring.inverse (G p)).comp
    (fderivWithin ℝ G strip p (1, 0) +
      (r.coframe p).comp ((Gauge.mulI d).comp ((r.frame p).comp (fderivWithin ℝ G strip p (0, 1)))) +
      (r.potential p).comp (G p))

end Manifold

end FloerAnalysis.Orientation
