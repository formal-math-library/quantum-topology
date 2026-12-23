import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Classes
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart

/-!
# Extensions of the frame and derivatives along its orbits

Near a point of a member the frame may extend to a map smooth along the fibres.  The orbit
derivatives of the last time along the second vector are then those of the extension: the time
component of that vector, differentiated along it.

## Main definitions

* `CobordismLow.DimensionTwo.Framed.IsFrameExtension`: extensions of the frame.
* `CobordismLow.DimensionTwo.Framed.orbitSecond`, `orbitThird`: the derivatives along orbits.

## Main results

* `CobordismLow.DimensionTwo.Framed.linearIndependent_extension`, `extension_mem_tangent`: at the
  points of the members an extension is a frame of the tangent planes.
-/

open Set Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}

/-- The first `N` coordinates and the two times. -/
abbrev Coords (N : ℕ) : Type := (Fin N → ℝ) × (Fin 2 → ℝ)

/-- The last time, as a linear map of the coordinates. -/
def lastTimeLinear (N : ℕ) : Coords N →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ))

/-- A map smooth along the fibres on an open set, which is the frame on the family there. -/
def IsFrameExtension (x : StructuredFamily (fieldStructure labelType) m k a)
    (W : Set (Coords N × Canon.TopologicalSimplex a.len))
    (f : Coords N × Canon.TopologicalSimplex a.len → Fin 2 → Coords N) : Prop :=
  IsOpen W ∧ IsSmoothAlongFibres f W ∧
    ∀ q ∈ W, ∀ h : inclPoint N q ∈ x.family.total, ∀ i,
      (value x ⟨inclPoint N q, h⟩).1 i = inclLinear 2 N (f q i)

/-- The second derivative of the last time along the orbits of the second vector. -/
def orbitSecond {P : Type} (f : Coords N × P → Fin 2 → Coords N) (q : Coords N × P) : ℝ :=
  fderiv ℝ (fun z ↦ (f (z, q.2) 1).2 1) q.1 (f q 1)

/-- The third derivative of the last time along the orbits of the second vector. -/
def orbitThird {P : Type} (f : Coords N × P → Fin 2 → Coords N) (q : Coords N × P) : ℝ :=
  fderiv ℝ (fun z ↦ orbitSecond f (z, q.2)) q.1 (f q 1)

variable {x : StructuredFamily (fieldStructure labelType) m k a}
  {W : Set (Coords N × Canon.TopologicalSimplex a.len)}
  {f : Coords N × Canon.TopologicalSimplex a.len → Fin 2 → Coords N}

/-- An extension of the frame is a frame at the points of the members. -/
theorem linearIndependent_extension (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex a.len} (hq : q ∈ W)
    (h : inclPoint N q ∈ x.family.total) : LinearIndependent ℝ (f q) := by
  refine LinearIndependent.of_comp (inclLinear 2 N).toLinearMap ?_
  rw [show (inclLinear 2 N).toLinearMap ∘ f q = (value x ⟨inclPoint N q, h⟩).1 from
    funext fun i ↦ (hf.2.2 q hq h i).symm]
  exact ((x.str : TangentField labelType x.family.total).isAdmissible ⟨_, h⟩).1

/-- An extension of the frame is tangent to the members at their points. -/
theorem extension_mem_tangent (hN : IsChartBound x.family N)
    (hf : IsFrameExtension x W f)
    {q : Coords N × Canon.TopologicalSimplex a.len} (hq : q ∈ W)
    (h : inclPoint N q ∈ x.family.total) (i : Fin 2) :
    f q i ∈ Submodule.span ℝ
      (tangentConeAt ℝ {v | (v, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1) := by
  have hv := ((x.str : TangentField labelType x.family.total).isAdmissible ⟨_, h⟩).2 i
  rw [verticalTangent_inclPoint hN.zero] at hv
  obtain ⟨u, hu, hue⟩ := hv
  have e := hue.trans (hf.2.2 q hq h i)
  rwa [← (Function.LeftInverse.injective projLinear_inclLinear) e]

end CobordismLow.DimensionTwo.Framed
