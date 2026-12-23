/-
The Spin^c structure of a generator of a pointed Heegaard diagram.
-/
import Canon.EulerStructure.VectorFieldClass
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.IntegralCurve.Basic

/-!
# The `Spin^c` structure of a generator

Let a closed three-manifold be split by a Heegaard surface with lower circles `α` and upper
circles `β`, and let `z` be a point of the surface off the circles.  A generator, a `g`-tuple
`x` of intersection points of the circles, gives a `Spin^c` structure `s_z(x)`, a class of
nowhere vanishing vector fields: take the gradient field of a Morse function compatible with the
diagram and change it in balls about the trajectories through the points of `x` and through `z`.

## Main definitions

* `HeegaardFloer.IsGeneratorSpinClass H₁ H₂ α β z x s`: the class `s` is `s_z(x)`.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace HeegaardFloer

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ}

namespace IsGeneratorSpinClass

/-- The vector field `w` has the standard zero of index `k` at `p`: in a smooth chart centred at
`p` it is `(ε₀ x₀, ε₁ x₁, ε₂ x₂)`, where `εᵢ = -1` for `i < k` and `εᵢ = 1` for the others, as
the gradient of a Morse function near a critical point of index `k`. -/
def HasStandardZero (w : ∀ q : M, TangentSpace (𝓡 3) q) (p : M) (k : ℕ) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ e.source ∧ e p = 0 ∧
    ∀ q ∈ e.source, (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) e q (w q)) =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * (e q i)

/-- The vector field `w` is the gradient-like field of a Morse function compatible with the
diagram: it is smooth; its zeros are `a₀` and `a i` inside `H₁`, standard of index `0` and `1`,
and `b j` and `b₀` inside `H₂`, standard of index `2` and `3`; a smooth function increases
strictly along `w` away from them and takes a constant value on the surface, less inside `H₁` and
more inside `H₂`; the `i`-th lower circle is the set of points of the surface whose backward
trajectory tends to `a i`, and the `j`-th upper circle that of those whose forward trajectory
tends to `b j`. -/
def IsCompatibleField (H₁ H₂ : Set M) (α β : Fin g → Circle → M)
    (w : ∀ q : M, TangentSpace (𝓡 3) q) : Prop :=
  ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) ∧
  ∃ (a₀ b₀ : M) (a b : Fin g → M) (f : M → ℝ) (c : ℝ),
    insert a₀ (range a) ⊆ H₁ \ H₂ ∧ insert b₀ (range b) ⊆ H₂ \ H₁ ∧
      Function.Injective a ∧ Function.Injective b ∧ a₀ ∉ range a ∧ b₀ ∉ range b ∧
      (∀ q, w q = 0 ↔ q ∈ insert a₀ (range a) ∪ insert b₀ (range b)) ∧
      (HasStandardZero w a₀ 0 ∧ (∀ i, HasStandardZero w (a i) 1) ∧
        (∀ j, HasStandardZero w (b j) 2) ∧ HasStandardZero w b₀ 3) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ q, w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q))) ∧
      ((∀ q ∈ H₁ ∩ H₂, f q = c) ∧ (∀ q ∈ H₁ \ H₂, f q < c) ∧ ∀ q ∈ H₂ \ H₁, c < f q) ∧
      (∀ i, range (α i) = {q ∈ H₁ ∩ H₂ | ∃ γ : ℝ → M,
        IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ atBot (𝓝 (a i))}) ∧
      ∀ j, range (β j) = {q ∈ H₁ ∩ H₂ | ∃ γ : ℝ → M,
        IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ atTop (𝓝 (b j))}

/-- The set `B` is a closed ball in a smooth chart. -/
def IsChartBall (B : Set M) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ), 0 < r ∧
    Metric.closedBall c r ⊆ e.target ∧ B = e.symm '' Metric.closedBall c r

end IsGeneratorSpinClass

open IsGeneratorSpinClass in
/-- The class `s` of nowhere vanishing vector fields is the *`Spin^c` structure* `s_z(x)` of the
tuple `x` of points of the Heegaard surface `H₁ ∩ H₂`, for the lower circles `α`, the upper
circles `β` and the point `z`: for a gradient-like field `w` of a Morse function compatible with
the diagram, `s` is the class of a continuous field without zeros equal to `w` outside disjoint
closed balls, one about the trajectory through each point of `x` and one about the trajectory
through `z`.

See more: ozsvath-szabo-holomorphic-disks p.16 ; ozsvath-szabo-holomorphic-disks p.5
Convention: a relation between data and `s`, for any sets, circles and points; `w` is any gradient-like field with standard zeros (any metric), `∇f` from `H₁` to `H₂`; that each generator of a pointed diagram of a closed oriented manifold has exactly one such `s` is a fact of the source, not part of it. -/
def IsGeneratorSpinClass (H₁ H₂ : Set M) (α β : Fin g → Circle → M) (z : M) (x : Fin g → M)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : Prop :=
  ∃ w : ∀ q : M, TangentSpace (𝓡 3) q, IsCompatibleField H₁ H₂ α β w ∧
    ∃ (B₀ : Set M) (B : Fin g → Set M) (γ₀ : ℝ → M) (γ : Fin g → ℝ → M),
      IsChartBall B₀ ∧ (∀ k, IsChartBall (B k)) ∧
      (∀ k, Disjoint B₀ (B k)) ∧ Pairwise (fun k l => Disjoint (B k) (B l)) ∧
      (IsMIntegralCurve γ₀ w ∧ γ₀ 0 = z ∧ closure (range γ₀) ⊆ interior B₀) ∧
      (∀ k, IsMIntegralCurve (γ k) w ∧ γ k 0 = x k ∧ closure (range (γ k)) ⊆ interior (B k)) ∧
      ∃ (v : ∀ q : M, TangentSpace (𝓡 3) q)
        (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v),
        (∀ q ∉ B₀ ∪ ⋃ k, B k, v q = w q) ∧ Manifold.VectorFieldClass.mk v hv = s

end HeegaardFloer
