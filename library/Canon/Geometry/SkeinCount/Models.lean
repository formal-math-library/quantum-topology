/-
The local models of crossings of curves with boundary.
-/
import Canon.Geometry.SkeinCount.Curve

/-!
# Local models of crossings

In `ℂ³` the Lagrangian is `ℝ³`, the vector field is along the third axis and the four-chain is
`{y₁ = y₂ = 0}`, cut along `ℝ³` into two halves which both induce the orientation of `ℝ³`.

## Main definitions

* `SkeinsOnBranes.BraneFamily.IsAdaptedChart`: coordinates carrying a brane to the model.
* `SkeinsOnBranes.hyperbolicBranches`, `SkeinsOnBranes.hyperbolicSmoothing`: the hyperbolic model.
* `SkeinsOnBranes.ellipticBranch`, `SkeinsOnBranes.ellipticSmoothing`: the elliptic model.
* `SkeinsOnBranes.tangencyCurve`: a boundary becoming tangent to the vector field.
* `SkeinsOnBranes.NodalMap.IsModelPiece`: the part of a curve in a chart is a model curve.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

/-- The real frame `x₁, y₁, x₂, y₂, x₃, y₃` of `ℂ³`. -/
def complexFrame :
    Module.Basis (Fin (Module.finrank ℝ (Fin 3 → ℂ))) ℝ (Fin 3 → ℂ) :=
  (Complex.basisOneI.smulTower (Pi.basisFun ℂ (Fin 3))).reindex <|
    ((Equiv.prodComm (Fin 2) (Fin 3)).trans finProdFinEquiv).trans <| finCongr (by
      rw [finrank_real_of_complex, Module.finrank_fin_fun])

/-- The standard frame of `ℝⁿ`. -/
def realFrame (n : ℕ) : Module.Basis (Fin (Module.finrank ℝ (Fin n → ℝ))) ℝ (Fin n → ℝ) :=
  (Pi.basisFun ℝ (Fin n)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The map `Φ` **identifies `U` with the model**: it is an orientation preserving diffeomorphism
of the open set `U` onto `ℂ³` which carries `L_s` to `ℝ³`, the vector field to multiples of
`∂/∂x₃` by numbers other than zero, and the four-chain with multiplicity one to `{y₁ = y₂ = 0}`.
This is the identification of the source: `Φ` carries the four-chain, taken once, to the union of
the half-spaces `{y₁ = y₂ = 0, y₃ ≥ 0}` and `{y₁ = y₂ = 0, y₃ ≤ 0}` and the oriented Lagrangian to
`ℝ³` (`SkeinsOnBranes.BraneFamily.isAdaptedChart_iff_exists_halves`).  The two halves `y₃ ≥ 0` and
`y₃ ≤ 0` of the chain are both oriented so that they induce the positive orientation of `ℝ³`: an
outward vector followed by `∂/∂x₁, ∂/∂x₂, ∂/∂x₃` is positive, that is, `-|y₃|, x₁, x₂, x₃` are
positive coordinates.  As the boundary of the chain is `2L_s`, the orientation of `L_s` goes to that
of `ℝ³`.  If there is such a map, then there is one for which, after a change of the coordinate `x₃`
alone that keeps the rest of the model, the vector field is `∂/∂x₃` itself, as in the source:
`SkeinsOnBranes.BraneFamily.IsAdaptedChart.exists_field_eq`.

The field may go to either direction of the third axis, so that both orientations of an elliptic
crossing relative to it occur.

See more: ekholm-shende-skeins-branes p.23
Convention: ξ may go to either direction of the third axis, up to positive factors; a boundary is oriented with the outward vector first. -/
def BraneFamily.IsAdaptedChart (B : BraneFamily σ IM M) (s : ℝ) (U : Set X)
    (Φ : X → Fin 3 → ℂ) : Prop :=
  IsOpen U ∧ BijOn Φ U univ ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U ∧
    (∀ x ∈ U, B.ambientOrientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℂ) complexFrame.orientation) Φ x) ∧
    (∀ x ∈ U, x ∈ range (B.map s) ↔ ∀ i, (Φ x i).im = 0) ∧
    (∀ m, B.map s m ∈ U → ∃ r : ℝ, r ≠ 0 ∧
      (show Fin 3 → ℂ from mfderiv IM 𝓘(ℝ, Fin 3 → ℂ) (fun m' => Φ (B.map s m')) m
        (B.vectorField s m)) = Pi.single 2 (r : ℂ)) ∧
    (∀ w, B.chainMap s w ∈ U → (Φ (B.chainMap s w) 0).im = 0 ∧ (Φ (B.chainMap s w) 1).im = 0 ∧
      B.chainWeight w = 1 ∧
      Function.Injective (mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) w)) ∧
    (∀ x ∈ U, x ∉ range (B.map s) → (Φ x 0).im = 0 → (Φ x 1).im = 0 →
      ∃! w, B.chainMap s w = x) ∧
    ∀ w, B.chainMap s w ∈ U → B.chainMap s w ∉ range (B.map s) →
      B.chainOrientation.PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 4 → ℝ) (realFrame 4).orientation)
        (fun v => ![-|(Φ (B.chainMap s v) 2).im|, (Φ (B.chainMap s v) 0).re,
          (Φ (B.chainMap s v) 1).re, (Φ (B.chainMap s v) 2).re]) w

/-- The closed upper half-plane. -/
def upperPlane : Set ℂ :=
  {z | 0 ≤ z.im}

/-- The two curves of a hyperbolic crossing at parameter `t`, on the upper half-plane: one in the
first axis, the other in the second, moved to height `-t`.

The height is `-t`, so that the smoothing exists on the side of the negative crossing. -/
def hyperbolicBranches (t : ℝ) : Bool → ℂ → Fin 3 → ℂ
  | false => fun z => ![z, 0, 0]
  | true => fun z => ![0, -z, -(t : ℂ)]

/-- The smoothed curve of a hyperbolic crossing, on the strip `0 ≤ Im ζ ≤ π`, with `r = e^{-ρ}`. -/
def hyperbolicSmoothing (r : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![r * Complex.exp z, r * Complex.exp (-z), 0]

/-- The domain of the smoothed curve of a hyperbolic crossing: the strip `0 ≤ Im ζ ≤ π`. -/
def hyperbolicDomain : Set ℂ :=
  {z | z.im ∈ Icc 0 Real.pi}

/-- The curve of an elliptic crossing at parameter `t`, on the plane. -/
def ellipticBranch (t : ℝ) (w : ℂ) : Fin 3 → ℂ :=
  ![w, -Complex.I * w, Complex.I * (t : ℂ)]

/-- The smoothed curve of an elliptic crossing, on `|w| ≥ r`, with `r = e^{-ρ}`. -/
def ellipticSmoothing (r : ℝ) (w : ℂ) : Fin 3 → ℂ :=
  ![w + (r : ℂ) ^ 2 / w, -Complex.I * (w - (r : ℂ) ^ 2 / w), 0]

/-- The domain of the smoothed curve of an elliptic crossing: the plane outside the open disc of
radius `r`. -/
def ellipticDomain (r : ℝ) : Set ℂ :=
  {w | r ≤ ‖w‖}

/-- The family of curves whose boundary becomes tangent to the third axis at parameter zero, on
the upper half-plane; `e = ±1`. -/
def tangencyCurve (e s : ℝ) (z : ℂ) : Fin 3 → ℂ :=
  ![z ^ 2, z * (z ^ 2 + (s : ℂ)), (e : ℂ) * z]

/-- The part of the curve in `U` is, in the coordinates `Φ`, **the model curve** `f` on the
domain `D`, one copy for each index: a bijective reparametrisation preserving orientation carries
one to the other. -/
def NodalMap.IsModelPiece (u : NodalMap E X) (U : Set X) (Φ : X → Fin 3 → ℂ) {ι : Type} (D : Set ℂ)
    (f : ι → ℂ → Fin 3 → ℂ) : Prop :=
  ∃ ψ : ι → ℂ → u.carrier,
    InjOn (fun p : ι × ℂ => ψ p.1 p.2) {p | p.2 ∈ D} ∧
    (⋃ i, ψ i '' D) = u.toFun ⁻¹' U ∧
    ∀ i, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (ψ i) D ∧ (∀ z ∈ D, Φ (u.toFun (ψ i z)) = f i z) ∧
      ∀ z ∈ interior D, 0 < LinearMap.det ((fderiv ℝ
        (EuclideanHalfSpace.toComplex ∘ chartAt (EuclideanHalfSpace 2) (ψ i z) ∘ ψ i) z :
          ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)

end SkeinsOnBranes
