/-
Banach spaces of holonomy perturbations whose weights grow faster than the data.
-/
import Canon.InstantonFloer.Homology

/-!
# Tame holonomy perturbations

A Banach space of holonomy perturbations is given by cylinder functions `F₀, F₁, …` and weights
`C₀, C₁, …`: its elements are the sequences `π` with `∑ Cᵢ |πᵢ| < ∞`, and the perturbation of `π`
is `∑ πᵢ Fᵢ`.  The weights have to grow fast.  How fast is said here by the closed curves of the
cylinder functions: each order `m` has a size, a bound of the derivatives up to `m` of the curves,
of the other data, and of the metric and the model connection along the curves, and the weights grow
faster than all powers of the sizes.  For every sequence of cylinder functions there are such
weights.

## Main definitions

* `SingularInstanton.IsCylinderSize`: the sizes of the data of a cylinder function.
* `SingularInstanton.IsTameSpace`: cylinder functions with weights that grow fast.
* `SingularInstanton.IsTame`: the elements of the Banach spaces that they give.
-/

open scoped Quaternion ContDiff
open Metric

noncomputable section

namespace SingularInstanton

/-- The derivatives of the function `f` of the orders up to `m` are bounded by `s` on the
set `U`. -/
def HasDerivBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (U : Set E) (m : ℕ) (s : ℝ) (f : E → F) : Prop :=
  ∀ k ≤ m, ∀ p ∈ U, ‖iteratedFDeriv ℝ k f p‖ ≤ s

/-- The number `s` bounds the data `(q, h, μ)` of a cylinder function in the order `m`, for the
metric with Gram matrix `G` and the model connection `A₀`:

* it bounds the number of the closed curves;
* it bounds the derivatives up to the order `m` of `h` on the unit ball, of `μ`, and of the maps
  `q j`, of `A₀` and of `G` along them on the open solid torus;
* the density `μ` vanishes at distance less than `1 / s` from the unit circle, and the curves agree
  for all times `|τ| ≤ 1 / s`, so that the gradient of the cylinder function is smooth;
* the maps `q j` shorten no vector by more than the factor `1 / s`, and along them the determinant
  of `G` is at least `1 / s`. -/
def IsCylinderSize (G : Gram) (A₀ : Form) {l : ℕ}
    (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]) (h : (Fin l → ℍ[ℝ]) → ℝ)
    (μ : EuclideanSpace ℝ (Fin 2) → ℝ) (m : ℕ) (s : ℝ) : Prop :=
  l ≤ s ∧ HasDerivBound (closedBall 0 1) m s h ∧ HasDerivBound Set.univ m s μ ∧
    (∀ y, 1 - s⁻¹ ≤ ‖y‖ → μ y = 0) ∧
    (∀ j j' τ y, |τ| ≤ s⁻¹ → ‖y‖ ≤ 1 → q j τ y = q j' τ y) ∧
    (∀ j, HasDerivBound {p : ℝ × EuclideanSpace ℝ (Fin 2) | ‖p.2‖ < 1} m s fun p =>
      (q j p.1 p.2, fun a => A₀ a (q j p.1 p.2), fun a b => G (q j p.1 p.2) a b)) ∧
    (∀ j, ∀ p v : ℝ × EuclideanSpace ℝ (Fin 2), ‖p.2‖ < 1 →
      ‖v‖ ≤ s * ‖fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => q j p.1 p.2) p v‖) ∧
    ∀ j τ y, ‖y‖ < 1 → 1 ≤ s * (G (q j τ y)).det

/-- The cylinder functions `F i` over `V` and the positive weights `C i` give a Banach space of tame
perturbations: the data of the functions `F i` have sizes of all orders, and for each order the
weights grow faster than all powers of the sizes and of the index. -/
def IsTameSpace (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (F : ℕ → Form → ℝ) (C : ℕ → ℝ) : Prop :=
  (∀ i, 0 < C i) ∧ ∃ (l : ℕ → ℕ) (q : ∀ i, Fin (l i) → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
    (h : ∀ i, (Fin (l i) → ℍ[ℝ]) → ℝ) (μ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ),
    (∀ i, IsCylinder V (q i) (h i) (μ i) ∧ F i = cylinderFunctional (q i) (h i) (μ i)) ∧
      ∀ m, ∃ s : ℕ → ℝ, (∀ i, IsCylinderSize G A₀ (q i) (h i) (μ i) m (s i)) ∧
        ∀ n, ∃ K, ∀ i, (i + s i) ^ n ≤ K * C i

/-- The function `f` of singular connections is a tame holonomy perturbation.  Here `V` is the
complement of a link with an arc in the 3-sphere, `G` the Gram matrix of an orbifold metric along
the link and `A₀` a model singular connection, which records the bundle data; the singular
connections are the points of the configuration space of `A₀`.  For each of them `f` has the value
of the sum `f_π = ∑ πᵢ Fᵢ`, for an element `π` of a Banach space of sequences with the norm
`∑ Cᵢ |πᵢ|`, where the `Fᵢ` are cylinder functions and the weights `Cᵢ` grow faster than all powers
of the sizes of their data.  All cylinder functions have such weights
(`SingularInstanton.exists_forall_isTameSpace`), and some tame perturbation makes all critical
points non-degenerate and all trajectories regular
(`SingularInstanton.IsOrbifoldMetric.exists_isTame`).  Tame perturbations are holonomy
perturbations, elements of Banach spaces whose functions and gradients converge with all
derivatives, as the source requires (`SingularInstanton.IsTame.exists_isHolonomyPerturbation`).

Convention: `Y = S³`, trivial `SU(2)` bundle off `K` and an arc; smooth connections in place of a Sobolev class; the source leaves the immersions `qᵢ` and the weights of `P` to a suitable choice: here the solid tori miss the arc, and those of one function agree near `p × D²`, for a smooth gradient; how fast the weights grow is said by the sizes of the data: faster than all their powers.

The solid tori of the functions `Fᵢ` are immersed in the complement of the link and miss the arc:
off the arc the bundle is trivial, and the holonomy lies in `SU(2)`.
Connections of the Sobolev classes `L²_k`, `k ≥ 3`, give the same critical points: those of class
`L²_k` are the smooth ones up to gauge transformations
(`SingularInstanton.IsTame.criticalSet_subset_sobolevCriticalSet`,
`SingularInstanton.IsTame.exists_gaugeTransform_eq`), and they are all non-degenerate and
irreducible exactly when the smooth ones are
(`SingularInstanton.IsTame.forall_mem_criticalSet_iff`).

See more: kronheimer-mrowka-unknot-detector p.30
See more: kronheimer-mrowka-unknot-detector p.31 -/
def IsTame (V : Set ℍ[ℝ]) (G : Gram) (A₀ : Form) (f : Form → ℝ) : Prop :=
  (∃ (n : ℕ) (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
    V = Γ.complement ∧ IsOrbifoldMetric Γ G ∧ IsSingularModel Γ A₀) ∧
  ∃ F C, IsTameSpace V G A₀ F C ∧ ∃ π ∈ perturbationSequences C,
    ∀ B ∈ configurationSpace V G A₀, f B = ∑' i, π i * F i B

end SingularInstanton
