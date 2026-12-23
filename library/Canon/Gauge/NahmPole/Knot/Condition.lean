/-
Links in the boundary of a four-manifold and the Nahm pole condition modified along them.
-/
import Canon.Gauge.NahmPole
import Canon.Gauge.NahmPole.Knot.IteratedEdge
import Canon.Gauge.NahmPole.Knot.Model
import Canon.Gauge.PrincipalTriple

/-!
# Links in the boundary and the Nahm pole condition along them

A link in the boundary of a four-manifold is given by its components.  Near a point of a
component there is a chart in which the component is the axis `x¹ = x² = y = 0`, and the
distance to the link is there comparable to `√((x¹)² + (x²)² + y²)`.  Off the link the fields
have the Nahm pole, and near a component they are asymptotic to the model solution of its label.

## Main definitions

* `KapustinWitten.IsBoundaryLink K`: `K` are the components of a link in the boundary.
* `KapustinWitten.IsKnotDistance K ρ`: `ρ` is a distance to the link, up to bounded factors.
* `KapustinWitten.IsKnotPole g o t K d H F`: the Nahm pole condition modified along the link `K`,
  oriented by `d`.
-/

open Set
open scoped Manifold ContDiff Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]

/-- The distance of the coordinate point `z` to the axis `x¹ = x² = y = 0`. -/
def axisDist (z : Coord) : ℝ :=
  Real.sqrt (z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2)

variable [IsManifold (𝓡∂ 4) ∞ W]

/-- The sets `K j` are the components of an **embedded link in the boundary** of the
four-manifold: pairwise disjoint, closed, connected subsets of the boundary, each of which is,
near each of its points, the axis `x¹ = x² = y = 0` of a smooth chart.

See more: mazzeo-witten-nahm-pole-boundary p.5
Convention: a link is given by its components, numbered, and may be empty; a component is a connected one-dimensional submanifold closed in `W`: a circle, or, for non-compact `W`, also a properly embedded line such as `K = ℝ ⊂ ∂ℝ⁴₊` of the model; orientations are not part of it. -/
def IsBoundaryLink {k : ℕ} (K : Fin k → Set W) : Prop :=
  Pairwise (fun i j => Disjoint (K i) (K j)) ∧
    ∀ j, IsClosed (K j) ∧ IsConnected (K j) ∧ K j ⊆ (𝓡∂ 4).boundary W ∧
      ∀ x ∈ K j, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W,
        x ∈ φ.source ∧ IsStraightAlong φ (K j)

/-- The function `ρ` is a **distance to the link** `K`, as it enters weights: it is continuous,
positive off the link and zero on it, and near each point of the link it is bounded above and
below by constant multiples of the distance to the axis in a chart straightening the link.

See more: standard textbooks
Convention: a distance is meant up to bounded positive factors, as weighted spaces see it no finer; no smoothness is asked; for the empty link, any positive continuous function. -/
def IsKnotDistance {k : ℕ} (K : Fin k → Set W) (ρ : W → ℝ) : Prop :=
  Continuous ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ x, ρ x = 0 ↔ x ∈ ⋃ j, K j) ∧
    ∀ x ∈ ⋃ j, K j, ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W, ∃ c C : ℝ,
      x ∈ φ.source ∧ IsStraightAlong φ (⋃ j, K j) ∧ 0 < c ∧
        ∀ z ∈ domain φ, c * axisDist z ≤ ρ (param φ z) ∧ ρ (param φ z) ≤ C * axisDist z

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- In the oriented product chart `φ`, a smooth gauge and the oriented orthonormal coframe `e` of
the boundary, the fields differ by `O(y^{ε-1})` from the fields `(A₀, Φ₀)` of the half-space,
whose one-form is read in the coframe `e`. -/
def IsModelledBy (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields P)
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
    (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ)
    (A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ) : Prop :=
  (IsOrientedChart o φ ∧ IsProductChart g φ ∧ φ.source ⊆ P.baseSet i) ∧
    ((∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ)) ∧
      ∀ z ∈ domain φ, 0 < (e (Fin.init z)).det ∧ (e (Fin.init z))ᵀ * e (Fin.init z) =
        (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
    ∃ (u v : Coord → Matrix n n ℂ) (C : ℝ),
      (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
        ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
      ∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
        ‖v z * F.connectionIn φ i z μ * u z + v z * fderiv ℝ u z (Pi.single μ 1) - A₀ z μ‖ ≤
          C * z 3 ^ (ε - 1) ∧
        ‖v z * F.higgsIn φ i z μ * u z -
            (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • Φ₀ z a.castSucc) (Φ₀ z 3) :
              Fin 4 → Matrix n n ℂ) μ‖ ≤
          C * z 3 ^ (ε - 1)

/-- The fields `(A, Φ)` satisfy the **Nahm pole boundary condition modified along the link** `K`,
each component `K j` oriented by the direction `d j`, with labels `H`, for a principal triple `t`
and labels of knots: there is `ε > 0` such that near each boundary point off the link, in an
oriented product chart, a smooth gauge and an oriented orthonormal coframe `e` of the boundary,
`A = O(y^{ε-1})` and `Φ = y⁻¹ ∑ tₐ eᵃ + O(y^{ε-1})`, and near each point of the component `K j`,
in such a chart in which the component is the axis, `∂₀` points along `d j` on it and `e` is the
identity on it, the fields differ by `O(y^{ε-1})` from the model solution of the label `H j`, its
one-form read in the coframe `e`.

See more: mazzeo-witten-nahm-pole-boundary p.5
Convention: components are oriented by vectors `d j` (unused off `K j`): `∂₀` of the chart is a positive multiple, the knot direction of the model; near the link asymptotic means `O(y^{ε-1}) = O(R^{ε-1} s^{ε-1})`, `R` the distance, `s = y/R`; `t` is principal, so conditions for other triples are void. -/
def IsKnotPole (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (t : Fin 3 → Matrix n n ℂ) {k : ℕ} (K : Fin k → Set W)
    (d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x) (H : Fin k → Matrix n n ℂ) (F : Fields P) :
    Prop :=
  (Gauge.IsPrincipalTriple G t ∧ ∀ j, IsKnotLabel G t (H j)) ∧ ∃ ε : ℝ, 0 < ε ∧
    (∀ x ∈ (𝓡∂ 4).boundary W, x ∉ ⋃ j, K j →
      ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
        (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ),
        x ∈ φ.source ∧ IsModelledBy g o F φ i e ε (fun _ _ => 0)
          fun z μ => (z 3)⁻¹ • (Fin.snoc t 0 : Fin 4 → Matrix n n ℂ) μ) ∧
    ∀ j, ∀ x ∈ K j,
      ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι)
        (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (A₀ Φ₀ : Coord → Fin 4 → Matrix n n ℂ),
        x ∈ φ.source ∧ IsStraightAlong φ (K j) ∧ (∀ l, l ≠ j → Disjoint φ.source (K l)) ∧
        (∀ z ∈ domain φ, param φ z ∈ K j → e (Fin.init z) = 1) ∧
        (∀ z ∈ domain φ, param φ z ∈ K j →
          ∃ c : ℝ, 0 < c ∧ d j (param φ z) = c • frame φ z 0) ∧
        IsModelKnotSolution G t (H j) A₀ Φ₀ ∧ IsModelledBy g o F φ i e ε A₀ Φ₀

end KapustinWitten

end
