import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Sign.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.VectorBundle.Riemannian


noncomputable section

open scoped RealInnerProductSpace Manifold

namespace EllipticSpace

def antipodalSetoid (n : ℕ) : Setoid (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  r x y := (y : EuclideanSpace ℝ (Fin (n + 1))) = x ∨ (y : EuclideanSpace ℝ (Fin (n + 1))) = -x
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) fun h => Or.inr (by rw [h, neg_neg])
      trans := fun h₁ h₂ => by
        rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rw [h₂, h₁] <;>
          simp only [neg_neg, true_or, or_true] }

end EllipticSpace

def EllipticSpace (n : ℕ) : Type :=
  Quotient (EllipticSpace.antipodalSetoid n)

namespace EllipticSpace

variable {n : ℕ}

instance : TopologicalSpace (EllipticSpace n) :=
  inferInstanceAs (TopologicalSpace (Quotient (antipodalSetoid n)))

def angularDist : EllipticSpace n → EllipticSpace n → ℝ :=
  Quotient.lift₂ (fun x y => Real.arccos |⟪(x : EuclideanSpace ℝ (Fin (n + 1))), y⟫|)
    fun x₁ y₁ x₂ y₂ hx hy => by
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        simp only [hx, hy, inner_neg_left, inner_neg_right, abs_neg, neg_neg]

end EllipticSpace

namespace SpaceForm

/-- The quadratic form `κ x₀² + x₁² + ⋯ + xₙ²` on `ℝ^{n+1}`, whose restriction to the model space
of the geometry of curvature sign `κ` gives its metric. For `κ = -1` it is the Lorentzian form of
the hyperboloid model; for `κ = 1` it is the Euclidean form, which restricts to the round metric
of the unit sphere; for `κ = 0` it is the form `x₁² + ⋯ + xₙ²`, which restricts to the Euclidean
metric of the hyperplane `x₀ = 1`.

See more: thurston-gt3m-notes p.18
See more: thurston-gt3m-notes p.25
See more: thurston-gt3m-notes p.26
Convention: one form `κ x₀² + x₁² + ⋯ + xₙ²` for the three geometries, the special coordinate first: `κ = -1` is the page's `dx²` (its `x_{n+1}` is `x₀`); `κ = 1`, `κ = 0` are the forms that restrict to the round metric of the unit sphere and to the flat metric of the hyperplane `x₀ = 1`. Any `n`. -/
def metricForm (κ : SignType) (n : ℕ) : QuadraticForm ℝ (Fin (n + 1) → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun i : Fin (n + 1) => if i = 0 then (κ : ℝ) else 1

/-- The sheet `x₀² + κ (x₁² + ⋯ + xₙ²) = 1` of `ℝ^{n+1}`, with `0 < x₀` unless `κ = 1`: the upper
sheet of the hyperboloid for `κ = -1`, the hyperplane `x₀ = 1` for `κ = 0`, the unit sphere for
`κ = 1`. It is an auxiliary set; the space forms, as Riemannian manifolds and with elliptic space
as the quotient of the sphere, are `SpaceForm.model`. -/
def quadricSheet (κ : SignType) (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | x 0 ^ 2 + (κ : ℝ) * ∑ i : Fin n, x i.succ ^ 2 = 1 ∧ (κ ≠ 1 → 0 < x 0)}

end SpaceForm

def poincareBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.ball 0 1

namespace PoincareBall

variable (n : ℕ)

def IsHyperbolicSubspace (k : ℕ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∃ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      Module.finrank ℝ W = k ∧ S = poincareBall n ∩ W) ∨
    ∃ V : Submodule ℝ (EuclideanSpace ℝ (Fin n)), ∃ c ∈ V, ∃ r : ℝ, 0 < r ∧
      Module.finrank ℝ V = k + 1 ∧ ‖c‖ ^ 2 = 1 + r ^ 2 ∧
        S = poincareBall n ∩ V ∩ Metric.sphere c r

def IsHyperbolicLine (L : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsHyperbolicSubspace n 1 L

def riemannianMetric (x : poincareBall n) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  ((2 / (1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2)) ^ 2 : ℝ) • innerSL ℝ

def metric : Bundle.RiemannianMetric (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) :
    (⟨poincareBall n, Metric.isOpen_ball⟩ : TopologicalSpace.Opens _) → Type) where
  inner x := riemannianMetric n x
  symm x (v w : EuclideanSpace ℝ (Fin n)) := by
    change riemannianMetric n x v w = riemannianMetric n x w v
    simp only [riemannianMetric, smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  pos x (v : EuclideanSpace ℝ (Fin n)) hv := by
    have h : 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n)), mem_ball_zero_iff.1 x.2]
    change 0 < riemannianMetric n x v v
    simp only [riemannianMetric, smul_apply, smul_eq_mul]
    rw [innerSL_apply_apply]
    exact mul_pos (by positivity) (real_inner_self_pos.2 hv)
  continuousAt x := by
    change ContinuousAt (fun v : EuclideanSpace ℝ (Fin n) => riemannianMetric n x v v) 0
    fun_prop
  isVonNBounded x := by
    have h : 0 < 1 - ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      nlinarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n)), mem_ball_zero_iff.1 x.2]
    have key (c : ℝ) (hc : 0 < c) : Bornology.IsVonNBounded ℝ
        {v : EuclideanSpace ℝ (Fin n) | c * ⟪v, v⟫ < 1} := by
      refine (NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin n)) (1 + 1 / c)).subset
        fun v hv => ?_
      rw [Set.mem_ofPred_eq, real_inner_self_eq_norm_sq] at hv
      have h₁ : ‖v‖ ^ 2 < 1 / c := by rw [lt_div_iff₀ hc]; linarith
      rw [mem_ball_zero_iff]
      nlinarith [sq_nonneg (‖v‖ - 1)]
    change Bornology.IsVonNBounded ℝ
      {v : EuclideanSpace ℝ (Fin n) | riemannianMetric n x v v < 1}
    simp only [riemannianMetric, smul_apply, smul_eq_mul]
    exact key _ (by positivity)

def sphereAtInfinity : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere 0 1

def idealBoundary (S : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  closure S ∩ sphereAtInfinity n

def IsParallel (L₁ L₂ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsHyperbolicLine n L₁ ∧ IsHyperbolicLine n L₂ ∧ Disjoint L₁ L₂ ∧
    (idealBoundary n L₁ ∩ idealBoundary n L₂).Nonempty

def IsUltraparallel (L₁ L₂ : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsHyperbolicLine n L₁ ∧ IsHyperbolicLine n L₂ ∧ Disjoint L₁ L₂ ∧
    Disjoint (idealBoundary n L₁) (idealBoundary n L₂)

def horosphere (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  poincareBall n ∩ Metric.sphere ((1 - r) • ξ) r

def IsHorosphere (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ξ ∈ sphereAtInfinity n, ∃ r ∈ Set.Ioo (0 : ℝ) 1, S = horosphere n ξ r

def horoball (ξ : EuclideanSpace ℝ (Fin n)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  poincareBall n ∩ Metric.ball ((1 - r) • ξ) r

def IsHoroball (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ ξ ∈ sphereAtInfinity n, ∃ r ∈ Set.Ioo (0 : ℝ) 1, B = horoball n ξ r

end PoincareBall
