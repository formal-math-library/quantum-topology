/-
Heegaard diagrams given by gradient-like flows.
-/
import Canon.HeegaardFloer.SpinClass

/-!
# Heegaard diagrams of gradient-like flows

A self-indexing Morse function on a closed three-manifold with one minimum, `g` critical points of
index one, `g` of index two and one maximum, and a gradient-like field of it, give a Heegaard
splitting along the level `3 / 2` and, on that level, the circles in which the saddles' invariant
manifolds meet it.

## Main definition

* `Export.IsDiagramOfFlow H₁ H₂ α β`: the circles and the splitting are given by such a function
  and field.
-/

open scoped Manifold ContDiff
open Set Filter Topology

namespace Export

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ}

namespace IsDiagramOfFlow

/-- Some smooth chart `e` centred at `p` puts both `f` and `w` in normal form: with `εᵢ = -1` for
`i < k` and `εᵢ = 1` for the others, `f` is `k + ε₀ x₀² + ε₁ x₁² + ε₂ x₂²` and `w` is
`(ε₀ x₀, ε₁ x₁, ε₂ x₂)`.  So `p` is a non-degenerate critical point of `f` of index `k` and of
value `k`, and `w` is a positive multiple of the Euclidean gradient of `f` in the chart. -/
def HasMorseZero (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡 3) q) (p : M) (k : ℕ) : Prop :=
  ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ e.source ∧ e p = 0 ∧ ∀ q ∈ e.source,
    f q = k + ∑ i : Fin 3, (if (i : ℕ) < k then -1 else 1) * e q i ^ 2 ∧
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 3) (𝓡 3) e q (w q)) =
      WithLp.toLp 2 fun i : Fin 3 => (if (i : ℕ) < k then -1 else 1) * e q i

/-- The smooth function `f` is a self-indexing Morse function with a minimum `a₀`, the critical
points `a i` of index one, `b j` of index two and a maximum `b₀`, no two of them equal and no
others, and `w` is a gradient-like field of it: smooth, in normal form with `f` at each of these
points, and with `f` increasing along it at every other point. -/
def IsSelfIndexingPair (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡 3) q) (a₀ b₀ : M)
    (a b : Fin g → M) : Prop :=
  ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) ∧
    Function.Injective a ∧ Function.Injective b ∧
    HasMorseZero f w a₀ 0 ∧ (∀ i, HasMorseZero f w (a i) 1) ∧
    (∀ j, HasMorseZero f w (b j) 2) ∧ HasMorseZero f w b₀ 3 ∧
    ∀ q ∉ insert a₀ (range a) ∪ insert b₀ (range b),
      0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q))

end IsDiagramOfFlow

open IsDiagramOfFlow in
/-- The pieces `H₁`, `H₂` and the families of circles `α`, `β` are the *Heegaard splitting and
diagram of a gradient-like flow* on the closed manifold `M`. There are a self-indexing Morse
function `f` with one minimum, one maximum and `g` saddles of each of the indices one and two, and
a gradient-like field `w` of it, with `H₁` the part where `f ≤ 3 / 2` and `H₂` the part where
`3 / 2 ≤ f`. The circle `α i` is where the level `3 / 2` meets the trajectories out of the `i`-th
saddle of index one, and `β j` where it meets the trajectories into the `j`-th saddle of index
two, which leave it for the reversed flow.

See more: ozsvath-szabo-holomorphic-disks p.5 ; ozsvath-szabo-holomorphic-disks p.16
Convention: the function and field are not part of the data; a gradient-like field, in normal form in a Morse chart at each critical point, stands for the gradient in some metric, the function increasing along it; the circles are the images of the given maps; no orientation of `M` or of the surface enters. -/
def IsDiagramOfFlow (H₁ H₂ : Set M) (α β : Fin g → Circle → M) : Prop :=
  CompactSpace M ∧ T2Space M ∧
  ∃ (f : M → ℝ) (w : ∀ q : M, TangentSpace (𝓡 3) q) (a₀ b₀ : M) (a b : Fin g → M),
    IsSelfIndexingPair f w a₀ b₀ a b ∧ H₁ = {q | f q ≤ 3 / 2} ∧ H₂ = {q | 3 / 2 ≤ f q} ∧
      (∀ i, range (α i) = {q | f q = 3 / 2 ∧ ∃ γ : ℝ → M,
        IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ atBot (𝓝 (a i))}) ∧
      ∀ j, range (β j) = {q | f q = 3 / 2 ∧ ∃ γ : ℝ → M,
        IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ atTop (𝓝 (b j))}

end Export
