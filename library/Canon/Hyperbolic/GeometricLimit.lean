/-
Geometric limits of sequences of groups of isometries of hyperbolic 3-space, and of sequences of
complete hyperbolic manifolds with base points.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.Hyperbolic.CuspModel
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Geometric limits of groups of isometries and of hyperbolic manifolds

* `Hyperbolic.IsGeometricLimit Γ Λ`: the sequence `Γ 0, Γ 1, …` of groups of isometries of `H³`
  converges geometrically to the group `Λ`.
* `Hyperbolic.IsQuasiIsometry K c f`: the map `f` between metric spaces is a
  `(K, c)`-quasi-isometry.
* `Hyperbolic.ConvergesQuasiIsometrically x y`: the metric spaces `X n` with base points `x n`
  converge in the quasi-isometric topology to the metric space `Y` with base point `y`.
* `Hyperbolic.CompleteStructure.manifoldDist S`: the distance function of the complete hyperbolic
  manifold with structure `S`.
* `Hyperbolic.CompleteStructure.ConvergesGeometrically S x T y`: the complete hyperbolic manifolds
  with structures `S n` and base points `x n` converge geometrically to the complete hyperbolic
  manifold with structure `T` and base point `y`.
-/

namespace Hyperbolic

open Filter Topology

/-- The sequence `Γ 0, Γ 1, …` of groups of isometries of hyperbolic 3-space converges
geometrically to the group `Λ`, the geometric limit of the sequence: each element of `Λ` is the
limit of a sequence of isometries `δ i ∈ Γ i`, and whenever isometries `δ n ∈ Γ (j n)`, taken
from a subsequence `Γ (j 0), Γ (j 1), …` of the groups, converge to an isometry, the limit is in
`Λ`. Here a sequence of isometries converges to an isometry `γ` when its values at each point
`p` of `H³` converge to `γ p`.

See more: thurston-gt3m-notes p.241
Convention: the Lie group is the group of all isometries of H³, in which a sequence converges when its values at every point of H³ converge; the groups are not required to be closed or discrete. -/
def IsGeometricLimit (Γ : ℕ → Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (Λ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) : Prop :=
  (∀ γ ∈ Λ, ∃ δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace, (∀ i, δ i ∈ Γ i) ∧
      ∀ p, Tendsto (fun i => δ i p) atTop (𝓝 (γ p))) ∧
    ∀ (j : ℕ → ℕ) (δ : ℕ → UpperHalfSpace ≃ᵢ UpperHalfSpace)
      (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace), StrictMono j → (∀ n, δ n ∈ Γ (j n)) →
      (∀ p, Tendsto (fun n => δ n p) atTop (𝓝 (γ p))) → γ ∈ Λ

/-- The map `f` between metric spaces is a `(K, c)`-quasi-isometric embedding: it is a bijection,
and for all distinct points `x`, `y` the distance of `f x` and `f y` is at least
`K⁻¹ d(x, y) - c` and at most `K d(x, y) + c`. -/
def IsQuasiIsometricEmbedding {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (K c : ℝ) (f : α → β) : Prop :=
  Function.Bijective f ∧
    ∀ x y : α, x ≠ y → K⁻¹ * dist x y - c ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ K * dist x y + c

/-- The map `f` between metric spaces is a `(K, c)`-quasi-isometry: it is a `(K, c)`-quasi-isometric
embedding, that is, a bijection such that for all distinct points `x`, `y` the distance of `f x`
and `f y` is at least `K⁻¹ d(x, y) - c` and at most `K d(x, y) + c`, and there is a map `g` in the
other direction that is a `(K, c)`-quasi-isometric embedding and an approximate inverse of `f`:
every point `x` is within `c` of `g (f x)`, and every point `y` is within `c` of `f (g y)`.

See more: purcell-hyperbolic-knot-theory p.131
Convention: the source takes K > 1 and c > 0; the same conditions are imposed here for all real K and c, and distances may vanish between distinct points. -/
def IsQuasiIsometry {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (K c : ℝ) (f : α → β) : Prop :=
  IsQuasiIsometricEmbedding K c f ∧ ∃ g : β → α, IsQuasiIsometricEmbedding K c g ∧
    (∀ x, dist (g (f x)) x ≤ c) ∧ ∀ y, dist (f (g y)) y ≤ c

/-- The metric spaces `X n` with base points `x n` converge in the quasi-isometric topology to
the metric space `Y` with base point `y`, a geometric limit of the sequence: for all `ε > 0` and
`r > 0` there is `N` such that for every `n > N` there is a `(1 + 1 / n, ε)`-quasi-isometry from
the closed ball of radius `r` about `x n` in `X n` to the closed ball of radius `r` about `y` in
`Y`, both balls with the distances of the ambient spaces.

See more: purcell-hyperbolic-knot-theory p.131
Convention: the quasi-isometries are not required to send the base point x n to y, as in the source; distances may vanish between distinct points. -/
def ConvergesQuasiIsometrically {X : ℕ → Type*} [∀ n, PseudoMetricSpace (X n)] {Y : Type*}
    [PseudoMetricSpace Y] (x : ∀ n, X n) (y : Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∃ N : ℕ, ∀ n : ℕ, N < n →
    ∃ f : Metric.closedBall (x n) r → Metric.closedBall y r,
      IsQuasiIsometry (1 + 1 / (n : ℝ)) ε f

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

/-- The distance function of the complete hyperbolic manifold `X` with structure `S`: the
distance of two points `x` and `y` of `X` is the infimum of the hyperbolic distances of the pairs
of points of `H³` of which the first projects to `x` and the second to `y`. -/
noncomputable def manifoldDist (S : CompleteStructure X) (x y : X) : ℝ :=
  ⨅ p : {p : UpperHalfSpace × UpperHalfSpace // S.proj p.1 = x ∧ S.proj p.2 = y},
    dist p.1.1 p.1.2

/-- The distance of the images of two points of `H³` in the manifold is at most their distance
in `H³`. -/
theorem manifoldDist_proj_le (S : CompleteStructure X) (p q : UpperHalfSpace) :
    S.manifoldDist (S.proj p) (S.proj q) ≤ dist p q :=
  ciInf_le ⟨0, by rintro _ ⟨a, rfl⟩; exact dist_nonneg⟩
    (⟨(p, q), rfl, rfl⟩ :
      {p' : UpperHalfSpace × UpperHalfSpace // S.proj p'.1 = S.proj p ∧ S.proj p'.2 = S.proj q})

/-- The distance function of a complete hyperbolic manifold has no negative values. -/
theorem manifoldDist_nonneg (S : CompleteStructure X) (x y : X) : 0 ≤ S.manifoldDist x y := by
  obtain ⟨p, rfl⟩ := S.proj_surj x
  obtain ⟨q, rfl⟩ := S.proj_surj y
  have : Nonempty {p' : UpperHalfSpace × UpperHalfSpace //
      S.proj p'.1 = S.proj p ∧ S.proj p'.2 = S.proj q} := ⟨⟨(p, q), rfl, rfl⟩⟩
  exact le_ciInf fun _ => dist_nonneg

/-- The complete hyperbolic manifold `X` with structure `S` as a metric space, with the distance
function `S.manifoldDist`: the distance of a point to itself is zero, the distance is symmetric
and satisfies the triangle inequality. This is not an instance; the uniform structure and the
topology that come with it are those generated by the distance. -/
@[reducible]
noncomputable def pseudoMetricSpace (S : CompleteStructure X) : PseudoMetricSpace X where
  dist := S.manifoldDist
  dist_self x := by
    obtain ⟨p, rfl⟩ := S.proj_surj x
    exact le_antisymm ((S.manifoldDist_proj_le p p).trans (dist_self p).le)
      (S.manifoldDist_nonneg _ _)
  dist_comm x y :=
    Equiv.iInf_congr ⟨fun p => ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩,
      fun p => ⟨(p.1.2, p.1.1), p.2.2, p.2.1⟩, fun _ => rfl, fun _ => rfl⟩
      fun p => dist_comm _ _
  dist_triangle x y z := by
    obtain ⟨p, rfl⟩ := S.proj_surj x
    obtain ⟨q, rfl⟩ := S.proj_surj y
    obtain ⟨r, rfl⟩ := S.proj_surj z
    have : Nonempty {p' : UpperHalfSpace × UpperHalfSpace //
        S.proj p'.1 = S.proj p ∧ S.proj p'.2 = S.proj q} := ⟨⟨(p, q), rfl, rfl⟩⟩
    have : Nonempty {p' : UpperHalfSpace × UpperHalfSpace //
        S.proj p'.1 = S.proj q ∧ S.proj p'.2 = S.proj r} := ⟨⟨(q, r), rfl, rfl⟩⟩
    refine le_ciInf_add_ciInf fun a b => ?_
    obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 (a.2.2.trans b.2.1.symm)
    have h1 : S.manifoldDist (S.proj p) (S.proj r) ≤ dist a.1.1 (γ⁻¹ b.1.2) := by
      have := S.manifoldDist_proj_le a.1.1 (γ⁻¹ b.1.2)
      rwa [a.2.1, S.proj_apply_of_mem (S.Γ.inv_mem hγ), b.2.2] at this
    have h2 : dist a.1.2 (γ⁻¹ b.1.2) = dist b.1.1 b.1.2 := by
      rw [← hγq, ← γ.dist_eq a.1.2 (γ⁻¹ b.1.2), IsometryEquiv.apply_inv_self]
    calc S.manifoldDist (S.proj p) (S.proj r) ≤ dist a.1.1 (γ⁻¹ b.1.2) := h1
      _ ≤ dist a.1.1 a.1.2 + dist a.1.2 (γ⁻¹ b.1.2) := dist_triangle _ _ _
      _ = dist a.1.1 a.1.2 + dist b.1.1 b.1.2 := by rw [h2]

/-- The complete hyperbolic manifolds `X n`, with structures `S n` and base points `x n`, converge
geometrically to the complete hyperbolic manifold `Y` with structure `T` and base point `y`, which
is then a geometric limit of the sequence: as metric spaces with base points, each with the
distance function of its hyperbolic structure, they converge in the quasi-isometric topology.

See more: purcell-hyperbolic-knot-theory p.131
See more: purcell-hyperbolic-knot-theory p.132
Convention: this is the convergence of metric spaces with base points of the source for complete hyperbolic manifolds, each a metric space by the distance of its structure: the infimum of the distances in H³ between the points over two given points. -/
def ConvergesGeometrically {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {Y : Type*}
    [TopologicalSpace Y] (S : ∀ n, CompleteStructure (X n)) (x : ∀ n, X n)
    (T : CompleteStructure Y) (y : Y) : Prop :=
  @ConvergesQuasiIsometrically X (fun n => (S n).pseudoMetricSpace) Y T.pseudoMetricSpace x y

end CompleteStructure

end Hyperbolic
