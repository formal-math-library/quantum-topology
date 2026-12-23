import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Canon.Geometry.Hyperbolic.Isometry
import Canon.Dynamics.Recurrence

noncomputable section

open MeasureTheory Metric
open scoped RealInnerProductSpace Manifold

namespace PoincareBall

variable {n k : ℕ}

/-- The *Möbius translation* `τ_x` of the ball taking `0` to `x` (`‖x‖ < 1`):
`τ_x z = ((1 - ‖x‖²) z + (1 + 2⟪x, z⟫ + ‖z‖²) x) / (1 + 2⟪x, z⟫ + ‖x‖² ‖z‖²)`, an isometry of `Dⁿ`
extending to `S_∞`; it identifies rays from `0` with rays from `x`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def moebiusTranslation (x z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (1 + 2 * ⟪x, z⟫ + ‖x‖ ^ 2 * ‖z‖ ^ 2)⁻¹ •
    ((1 - ‖x‖ ^ 2) • z + (1 + 2 * ⟪x, z⟫ + ‖z‖ ^ 2) • x)

/-- The *visual endpoint* at `x`: the point of `S_∞` reached by the geodesic ray from `x` with
initial velocity `w ≠ 0`, `τ_x (w / ‖w‖)`. It is constant on rays `{t w : t > 0}`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualEndpoint (x w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  moebiusTranslation x (‖w‖⁻¹ • w)

/-- The *visual direction* from `x ∈ Dⁿ` to `y ∈ S_∞`: the initial velocity of the geodesic ray
from `x` to `y`, of hyperbolic length one, i.e. minus the hyperbolic gradient of the Busemann
function `log (‖x - y‖² / (1 - ‖x‖²))`. It identifies `S_∞` with the unit sphere of `T_x Dⁿ`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualDirection (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -((1 - ‖x‖ ^ 2) ^ 2 / 2) • ((‖x - y‖ ^ 2)⁻¹ • (x - y) + (1 - ‖x‖ ^ 2)⁻¹ • x)

/-- The identification `i : T_y S_∞ → T_x Dⁿ`: the derivative at `y` of `visualDirection x`
along the sphere, i.e. precomposed with the orthogonal projection of `ℝⁿ` onto `y^⊥ = T_y S_∞`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualInclusion (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (visualDirection x) y ∘L (ℝ ∙ y)ᗮ.starProjection

/-- The reverse map `p : T_x Dⁿ → T_y S_∞`: the orthogonal projection onto the image of `i`
followed by `i⁻¹`, computed as the derivative of `visualEndpoint x` at `visualDirection x y`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualProjection (x y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (visualEndpoint x) (visualDirection x y)

/-- The *visual measure* `V_x` on `S_∞`: the solid-angle measure of the unit sphere of `T_x Dⁿ`
(Mathlib's `Measure.toSphere` of Lebesgue measure) carried to `S_∞` by `visualEndpoint x`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualMeasure (x : EuclideanSpace ℝ (Fin n)) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.map
    fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 => visualEndpoint x u

/-- The *pushed-out form* `T_∞` of a `(0, k)`-tensor `T` at `x ∈ Dⁿ` (a `k`-form or quadratic
form): at `y ∈ S_∞`, `T_∞(Y₁, …, Y_k) = T(i Y₁, …, i Y_k)`. The `(0, k)` case of `pushOutTensor`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 286.
Catalogue: qt-con-pushed-out-tensor-field-on-the-sphere-at-infinity. -/
def pushOutForm (x : EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ :=
  T.compContinuousLinearMap fun _ => visualInclusion x y

/-- The *pushed-out tensor field* `T_∞` of a `(1, k)`-tensor `T` at `x ∈ Dⁿ` (a vector for
`k = 0`): at `y ∈ S_∞`, `T_∞(Y₁, …, Y_k) = p (T(i Y₁, …, i Y_k))`; for a vector `e`, `e_∞(y) = p e`.
The `(1, k)` case of `pushOutTensor`, with the covector argument taken off the output.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 286.
Catalogue: qt-con-pushed-out-tensor-field-on-the-sphere-at-infinity. -/
def pushOut (x : EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (visualProjection x y).compContinuousMultilinearMap
    (T.compContinuousLinearMap fun _ => visualInclusion x y)

/-- The *visual average* of a `(0, k)`-tensor field `ω` on `S_∞` (a `k`-form or quadratic form):
at `x ∈ Dⁿ`, the `V_x`-average over `y` of `ω_y(p ·, …, p ·)`. The `(0, k)` case of
`visualAverageTensor`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualAverageForm (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ :=
  ⨍ y, (ω y).compContinuousLinearMap (fun _ => visualProjection x y) ∂visualMeasure x

/-- The *visual average* of a `(1, k)` tensor field `T` on `S_∞` (a vector field for `k = 0`):
at `x ∈ Dⁿ`, the `V_x`-average over `y` of `i (T_y(p ·, …, p ·))`. The `(1, k)` case of
`visualAverageTensor`, with the covector argument taken off the output.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualAverage
    (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ⨍ y, (visualInclusion x y).compContinuousMultilinearMap
    ((T y).compContinuousLinearMap fun _ => visualProjection x y) ∂visualMeasure x

/-- The *pushed-out tensor* `T_∞` of a tensor `T` of type `(l, k)` at `x ∈ Dⁿ`, curried as
`(E →L[ℝ] ℝ) [×l]→L[ℝ] (E [×k]→L[ℝ] ℝ)`: at `y ∈ S_∞`,
`T_∞(β₁, …, β_l; Y₁, …, Y_k) = T(β₁ ∘ p, …, β_l ∘ p; i Y₁, …, i Y_k)`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 286.
Catalogue: qt-con-pushed-out-tensor-field-on-the-sphere-at-infinity. -/
def pushOutTensor {l : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (T : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) [×l]→L[ℝ] EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) [×l]→L[ℝ] EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ :=
  (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) fun _ => visualInclusion x y)
    |>.compContinuousMultilinearMap
      (T.compContinuousLinearMap fun _ => ContinuousLinearMap.precomp ℝ (visualProjection x y))

/-- The *visual average* `av T` of a tensor field `T` of type `(l, k)` on `S_∞`, curried as
`(E →L[ℝ] ℝ) [×l]→L[ℝ] (E [×k]→L[ℝ] ℝ)`: at `x ∈ Dⁿ`, the `V_x`-average over `y` of
`T_y(β₁ ∘ i, …, β_l ∘ i; p ·, …, p ·)`.
See more: thurston-gt3m-notes, §11.1, unnumbered (construction), p. 285.
Catalogue: qt-con-visual-average-of-a-tensor-field-on-the-sphere-at-infinity. -/
def visualAverageTensor {l : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) [×l]→L[ℝ] EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) [×l]→L[ℝ] EuclideanSpace ℝ (Fin n) [×k]→L[ℝ] ℝ :=
  ⨍ y, ((ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
      fun _ => visualProjection x y).compContinuousMultilinearMap
      ((T y).compContinuousLinearMap fun _ => ContinuousLinearMap.precomp ℝ (visualInclusion x y)))
    ∂visualMeasure x

/-- The *extension* `ex X` of a vector field `X` on `S²_∞` to the closed ball `B³`:
`(3/2) av X` on `H³ = D³` and `X` on `S²_∞` (values off `B³` are junk: `X`).
See more: thurston-gt3m-notes, p. 288, prose (definition of ex).
Catalogue: qt-def-extension-ex-x-of-a-vector-field-on-the-sphere-at-infinity. -/
def visualExtension (X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if ‖z‖ < 1 then
    (3 / 2 : ℝ) • visualAverage (fun y => ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => EuclideanSpace ℝ (Fin 3)) (X y)) z 0
  else X z

end PoincareBall

namespace VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [MetricSpace M] [ChartedSpace H M]

/-- A vector field `v` on a manifold with a metric is *`k`-quasi-isometric* if its flow changes
distances by an exponential factor with rate at most `k`: for integral curves `γ, δ` of `v` on
`[0, t]` (either sign of `t`), `e^{-k|t|} d(γ 0, δ 0) ≤ d(γ t, δ t) ≤ e^{k|t|} d(γ 0, δ 0)`.
See more: thurston-gt3m-notes, p. 290, prose.
Catalogue: qt-def-k-quasi-isometric-vector-field. -/
def IsQuasiIsometric (k : ℝ) (v : (x : M) → TangentSpace I x) : Prop :=
  ∀ (γ δ : ℝ → M) (t : ℝ), IsMIntegralCurveOn (I := I) γ v (Set.uIcc 0 t) →
    IsMIntegralCurveOn (I := I) δ v (Set.uIcc 0 t) →
      Real.exp (-(k * |t|)) * dist (γ 0) (δ 0) ≤ dist (γ t) (δ t) ∧
        dist (γ t) (δ t) ≤ Real.exp (k * |t|) * dist (γ 0) (δ 0)

end VectorField
