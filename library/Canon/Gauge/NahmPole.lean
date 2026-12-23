/-
Solutions of the Kapustin–Witten equations with a Nahm pole at the boundary.
-/
import Canon.Gauge.MatrixBundle
import Canon.Gauge.NahmPole.Chart
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# The Nahm pole boundary condition

On a four-manifold `W` with boundary a solution with a Nahm pole is a connection and a one-form
with values in the adjoint bundle on the interior.  Near each boundary point, in a suitable gauge,
the connection is `O(y^{ε-1})` and the one-form is `y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})`.

## Main definitions

* `KapustinWitten.interiorBundle P`: the restriction of the bundle to the interior.
* `KapustinWitten.Fields P`: a connection and an adjoint one-form on the interior.
* `KapustinWitten.equations g F φ i z`: the left sides of the equations.
* `KapustinWitten.IsSolution g o F`: the equations hold on the interior.
* `KapustinWitten.IsNahmPole g o t F`: the boundary condition.
-/

open Set Filter
open scoped Manifold ContDiff Bundle Matrix Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable (W : Type*) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W]

/-- The interior of the manifold as an open set. -/
def interiorOpens : TopologicalSpace.Opens W :=
  ⟨(𝓡∂ 4).interior W, ModelWithCorners.isOpen_interior (n := ∞) (by simp)⟩

variable {W} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G)

/-- The restriction of the bundle to the interior. -/
def interiorBundle : Gauge.MatrixBundle.{w} (𝓡∂ 4) (interiorOpens W) G where
  ι := P.ι
  baseSet i := Subtype.val ⁻¹' P.baseSet i
  isOpen_baseSet i := (P.isOpen_baseSet i).preimage continuous_subtype_val
  exists_mem x := P.exists_mem x.1
  transition i j x := P.transition i j x.1
  contMDiffOn_transition i j :=
    (P.contMDiffOn_transition i j).comp contMDiff_subtype_val.contMDiffOn fun _ hx => hx
  transition_mem i j x hx := P.transition_mem i j x.1 hx
  transition_self i x hx := P.transition_self i x.1 hx
  transition_mul i j k x hx := P.transition_mul i j k x.1 hx

variable {P}

open scoped Classical in
/-- The components of a local one-form on the interior in the coordinates of the chart `φ`; zero
off the interior. -/
def component (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (η : (x : interiorOpens W) → TangentSpace (𝓡∂ 4) x [⋀^Fin 1]→L[ℝ] 𝔸) (z : Coord)
    (μ : Fin 4) : 𝔸 :=
  if h : param φ z ∈ interiorOpens W then η ⟨param φ z, h⟩ ![frame φ z μ] else 0

/-- The first jet of a coordinate one-form at a point. -/
def jet (η : Coord → Fin 4 → 𝔸) (z : Coord) : OneJet 𝔸 :=
  (η z, fun μ ν => fderiv ℝ (fun v => η v ν) z (Pi.single μ 1))

variable (P) in
/-- A pair `(A, φ)` of **fields** of the Kapustin–Witten equations on a four-manifold with
boundary: a connection on the bundle over the interior and a one-form there with values in the
adjoint bundle.

See more: mazzeo-witten-nahm-pole-boundary p.3
Convention: both are smooth on the interior and unrestricted near the boundary, where the boundary condition lets them be singular. -/
structure Fields where
  /-- The connection. -/
  connection : (interiorBundle P).Connection
  /-- The one-form with values in the adjoint bundle. -/
  higgs : (interiorBundle P).adjointForms 1

/-- The component functions of the connection in a chart and a trivialisation. -/
def Fields.connectionIn (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (i : P.ι) : Coord → Fin 4 → 𝔸 :=
  component φ (F.connection.form i)

/-- The component functions of the one-form in a chart and a trivialisation. -/
def Fields.higgsIn (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4))
    (i : P.ι) : Coord → Fin 4 → 𝔸 :=
  component φ (F.higgs.1 i)

/-- The left sides of the **Kapustin–Witten equations** at parameter `t = 1` of the fields
`(A, Φ)`, a connection on the bundle and a one-form with values in the adjoint bundle, on the
four-manifold with metric `g`: in the chart `φ` and the trivialisation `i`, at the point with
coordinates `z`, the components of the two-form `F_A − Φ ∧ Φ + ⋆ d_A Φ` and the divergence
`D_μ Φ^μ`, the multiple of the volume form that is `d_A ⋆ Φ`.

See more: mazzeo-witten-nahm-pole-boundary p.3
Convention: `(φ ∧ φ)_{μν} = [φ_μ, φ_ν]`; chart oriented with `ε_{0123} = 1`, normal coordinate of a boundary chart last; the four-form is given by its multiple of the volume form; divergence of `g`'s Levi-Civita connection; values meant at interior points, fields' components zero elsewhere. -/
def equations (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (F : Fields P) (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (z : Coord) :
    (Fin 4 → Fin 4 → 𝔸) × 𝔸 :=
  jetEquations (gram g φ z) (divCoeff (gram g φ) (domain φ) z)
    (jet (F.connectionIn φ i) z) (jet (F.higgsIn φ i) z)

/-- The fields are a **solution of the Kapustin–Witten equations**: in every oriented chart and
every trivialisation the left sides vanish at the interior points.

See more: mazzeo-witten-nahm-pole-boundary p.3
Convention: the equations are asked on the interior only, where the fields live. -/
def IsSolution (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields P) : Prop :=
  ∀ φ, IsOrientedChart o φ → ∀ i : P.ι, ∀ z ∈ domain φ, 0 < z 3 → param φ z ∈ P.baseSet i →
    equations g F φ i z = 0

/-- The fields `(A, Φ)` satisfy the **Nahm pole boundary condition** of a homomorphism
`ϱ : su(2) → 𝔤`, given by the images `t₁, t₂, t₃` of a standard basis: these lie in the Lie
algebra with `[t₁, t₂] = t₃` and cyclically, and there is `ε > 0` such that near each boundary point, in an oriented product chart, a smooth gauge and
an oriented orthonormal coframe `e` of the boundary, `A = O(y^{ε-1})` and
`Φ = y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})`, where `ε > 1/2` if spin `1/2` occurs in the Lie algebra under `ϱ`,
and the parts in the centraliser of `ϱ` of the tangential `A` and of the normal component of `Φ`
tend to zero at the boundary.

See more: mazzeo-witten-nahm-pole-boundary p.4
See more: mazzeo-witten-nahm-pole-boundary p.18
Convention: `y` is the last coordinate of a product chart; `(e¹, e², e³, dy)` positive, `e` constant in `y`; gauge smooth to `y = 0`; bounds uniform in the chart; any `ϱ`, strict condition; spin `1/2` means `∑ ad(tₐ)² = -3/4`; centraliser parts via functionals killing `[tₐ, X]`; these bounds and limits suffice. -/
def IsNahmPole (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (t : Fin 3 → 𝔸) (F : Fields P) : Prop :=
  ((∀ a, t a ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) ∧
      t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧ t 2 * t 0 - t 0 * t 2 = t 1) ∧
    ∃ ε : ℝ, 0 < ε ∧
      ((∃ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X ≠ 0 ∧
          ∑ a, (t a * (t a * X - X * t a) - (t a * X - X * t a) * t a) = -(3 / 4 : ℝ) • X) →
        1 / 2 < ε) ∧
      ∀ x ∈ (𝓡∂ 4).boundary W,
    ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (u v : Coord → 𝔸)
      (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ),
      (x ∈ φ.source ∧ IsOrientedChart o φ ∧ IsProductChart g φ ∧ φ.source ⊆ P.baseSet i) ∧
      (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
        ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
      ((∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ)) ∧
        ∀ z ∈ domain φ, 0 < (e (Fin.init z)).det ∧ (e (Fin.init z))ᵀ * e (Fin.init z) =
          (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
      (∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
        ‖v z * F.connectionIn φ i z μ * u z +
            v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤ C * z 3 ^ (ε - 1) ∧
        ‖v z * F.higgsIn φ i z μ * u z -
            (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) μ‖ ≤
          C * z 3 ^ (ε - 1)) ∧
      ∀ ℓ : 𝔸 →L[ℝ] ℝ,
        (∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), ℓ (t a * X - X * t a) = 0) →
        ∀ z₀ ∈ domain φ, z₀ 3 = 0 →
          (∀ a : Fin 3, Tendsto (fun z => ℓ (v z * F.connectionIn φ i z a.castSucc * u z +
              v z * fderiv ℝ u z (Pi.single a.castSucc 1)))
            (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)) ∧
          Tendsto (fun z => ℓ (v z * F.higgsIn φ i z 3 * u z))
            (𝓝[domain φ ∩ {z | 0 < z 3}] z₀) (𝓝 0)

end KapustinWitten

end
