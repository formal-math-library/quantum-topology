/-
Framed curves of a marked surface: the vocabulary between bands and stated tangles.
-/
import Canon.Bridge.Proofs.Skein.Marked.Frames
import Canon.Skein.MarkedLink
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Framed curves of a marked surface

A system of framed curves of `(F, B)` is a framed link in the interior of `F × ℝ` together with
framed arcs that meet the boundary transversally at their ends, over points of `B`, with upward
framing there.  A band of a link of `(F, B)` is *good* when it enters the interior transversally
along its two ends; a *normal* of a good band along a line of levels is a framing transversal to
the band which points upwards at the ends.  The curves with their normals form an *axis* of the
link.

## Main definitions

* `Skein.MarkedBridge.MarkedCurves F B`, `MarkedCurves.IsIsotopic`.
* `Skein.MarkedBridge.IsGood`, `Skein.MarkedBridge.IsNormal`, `Skein.MarkedBridge.IsAxis`.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

section Bands

/-- The velocity along a rectangle. -/
def bandVel (g : ℝ × ℝ → F × ℝ) (p : ℝ × ℝ) : Vec3 :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p ((1 : ℝ), (0 : ℝ))

/-- The velocity across a rectangle. -/
def bandAcross (g : ℝ × ℝ → F × ℝ) (p : ℝ × ℝ) : Vec3 :=
  mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel g bandRect p ((0 : ℝ), (1 : ℝ))

/-- The velocity along an annulus. -/
def loopVel (g : ℝ × ℝ → F × ℝ) (p : ℝ × ℝ) : Vec3 :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p ((1 : ℝ), (0 : ℝ))

/-- The velocity across an annulus. -/
def loopAcross (g : ℝ × ℝ → F × ℝ) (p : ℝ × ℝ) : Vec3 :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p ((0 : ℝ), (1 : ℝ))

/-- A rectangle is good when at every point of its two ends it is transversal to the wall over
the boundary of the surface. -/
def IsGood (g : ℝ × ℝ → F × ℝ) : Prop :=
  ∀ p ∈ bandRect, p.1 = 0 ∨ p.1 = 1 → (bandVel g p).1 0 ≠ 0

/-- The line of levels from `s₀` to `s₁`. -/
def levelLine (s₀ s₁ t : ℝ) : ℝ := (1 - t) * s₀ + t * s₁

/-- The level of the point over `B` on the end `t` of a rectangle. -/
def endLevel (B : Set F) (g : ℝ × ℝ → F × ℝ) (t : ℝ) : ℝ :=
  Classical.epsilon fun s => s ∈ Icc (-1 : ℝ) 1 ∧ (g (t, s)).1 ∈ B

/-- The line of levels between the two points over `B`. -/
def coreLevel (B : Set F) (g : ℝ × ℝ → F × ℝ) : ℝ → ℝ :=
  levelLine (endLevel B g 0) (endLevel B g 1)

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- A normal of a rectangle along a line of levels: a field transversal to the rectangle which
points upwards at the two ends. -/
def IsNormal (g : ℝ × ℝ → F × ℝ) (σ : ℝ → ℝ) (w : ℝ → Vec3) : Prop :=
  ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞
      (fun t => (⟨g (t, σ t), w t⟩ : FramedPoint F)) (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![bandVel g (t, σ t), bandAcross g (t, σ t), w t]) ∧
    ∀ b, ∃ c > (0 : ℝ), w (endTime b) = (0, c)

end Bands

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- The conditions on the loops and arcs of a system of framed curves of `(F, B)`. -/
structure IsMarkedCurves (B : Set F) {n m : ℕ} (loop : Fin n → ℝ → FramedPoint F)
    (arc : Fin m → ℝ → FramedPoint F) : Prop where
  loops : IsFramedLinkBand loop
  smooth : ∀ i, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc i) (Icc 0 1)
  injective : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (arc i s).proj = (arc j t).proj → i = j ∧ s = t
  disjoint : ∀ i j s, ∀ t ∈ Icc (0 : ℝ) 1, (loop i s).proj ≠ (arc j t).proj
  loop_interior : ∀ i t, (𝓡∂ 2).IsInteriorPoint (loop i t).proj.1
  arc_interior : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (arc i t).proj.1
  end_boundary : ∀ i b, (𝓡∂ 2).IsBoundaryPoint (arc i (endTime b)).proj.1
  end_mem : ∀ i b, (arc i (endTime b)).proj.1 ∈ B
  transverse : ∀ i b, (arcVelocity (fun u => (arc i u).proj) (endTime b)).1 0 ≠ 0
  independent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![arcVelocity (fun u => (arc i u).proj) t, (arc i t).vector]
  vertical : ∀ i b, ∃ c > (0 : ℝ), (arc i (endTime b)).vector = (0, c)

variable (F) in
/-- A system of framed curves of `(F, B)`. -/
structure MarkedCurves (B : Set F) where
  /-- The number of loops. -/
  numLoops : ℕ
  /-- The number of arcs. -/
  numArcs : ℕ
  /-- The loops, each a point with its framing vector. -/
  loop : Fin numLoops → ℝ → FramedPoint F
  /-- The arcs, each a point with its framing vector. -/
  arc : Fin numArcs → ℝ → FramedPoint F
  isMarkedCurves : IsMarkedCurves B loop arc

namespace MarkedCurves

variable {B : Set F}

/-- One step of isotopy: a smooth family of systems of framed curves joins the first to the
second, up to numbering and direction of the components. -/
def IsStep (T T' : MarkedCurves F B) : Prop :=
  ∃ (e : Fin T.numArcs ≃ Fin T'.numArcs) (r : Fin T.numArcs → Bool)
    (e' : Fin T.numLoops ≃ Fin T'.numLoops) (r' : Fin T.numLoops → Bool)
    (Φ : Fin T.numLoops → ℝ × ℝ → FramedPoint F) (Ψ : Fin T.numArcs → ℝ × ℝ → FramedPoint F),
    (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i)) ∧
    (∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (univ ×ˢ Icc 0 1)) ∧
    (∀ s, IsMarkedCurves B (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t)) ∧
    (∀ i t, Φ i (0, t) = T.loop i t) ∧
    (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = T.arc i t) ∧
    (∀ i t, Φ i (1, t) = T'.loop (e' i) (if r' i then -t else t)) ∧
    ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (1, t) = T'.arc (e i) (if r i then 1 - t else t)

/-- Isotopy of systems of framed curves. -/
def IsIsotopic (T T' : MarkedCurves F B) : Prop := Relation.EqvGen IsStep T T'

/-- A family given on `[0, 1]` is a step. -/
theorem IsStep.of_Icc {T T' : MarkedCurves F B} (e : Fin T.numArcs ≃ Fin T'.numArcs)
    (r : Fin T.numArcs → Bool) (e' : Fin T.numLoops ≃ Fin T'.numLoops)
    (r' : Fin T.numLoops → Bool) {Φ : Fin T.numLoops → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin T.numArcs → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i) (Icc 0 1 ×ˢ univ))
    (hΨ : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ i) (Icc 0 1 ×ˢ Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, IsMarkedCurves B (fun i t => Φ i (s, t)) fun i t => Ψ i (s, t))
    (hΦ0 : ∀ i t, Φ i (0, t) = T.loop i t)
    (hΨ0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, Ψ i (0, t) = T.arc i t)
    (hΦ1 : ∀ i t, Φ i (1, t) = T'.loop (e' i) (if r' i then -t else t))
    (hΨ1 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      Ψ i (1, t) = T'.arc (e i) (if r i then 1 - t else t)) :
    T.IsStep T' := by
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  refine ⟨e, r, e', r', fun i p => Φ i (σ p.1, p.2), fun i p => Ψ i (σ p.1, p.2),
    fun i => ?_, fun i => ?_, fun s => h _ (hσ s), fun i t => ?_, fun i t ht => ?_,
    fun i t => ?_, fun i t ht => ?_⟩
  · rw [← contMDiffOn_univ]
    exact (hΦ i).comp hc.contMDiffOn fun p _ => ⟨hσ p.1, mem_univ _⟩
  · exact (hΨ i).comp hc.contMDiffOn fun p hp => ⟨hσ p.1, hp.2⟩
  · simp [σ, hΦ0]
  · simp [σ, hΨ0 i t ht]
  · simp [σ, hΦ1]
  · simp [σ, hΨ1 i t ht]

end MarkedCurves

variable {B : Set F}

/-- Framed curves along good bands with ends over `B`: the core line of each band with a normal,
and the core of each annulus with a field transversal to it. -/
def IsAxis (B : Set F) {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ) (a : Fin m → ℝ × ℝ → F × ℝ)
    (loop : Fin n → ℝ → FramedPoint F) (arc : Fin m → ℝ → FramedPoint F) : Prop :=
  IsMarkedCurves B loop arc ∧ (∀ i t, (loop i t).proj = c i (t, 0)) ∧
    (∀ i t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (loop i t).vector]) ∧
    (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc j t).proj = a j (t, coreLevel B (a j) t)) ∧
    ∀ j, IsNormal (a j) (coreLevel B (a j)) fun t => (arc j t).vector

/-- Parametrised links of `(F, B)` whose rectangles are good. -/
def IsGoodParam (B : Set F) {n m : ℕ} (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ) : Prop :=
  IsMarkedLinkParam (𝓡∂ 2) B c a ∧ ∀ j, IsGood (a j)

end Skein.MarkedBridge
