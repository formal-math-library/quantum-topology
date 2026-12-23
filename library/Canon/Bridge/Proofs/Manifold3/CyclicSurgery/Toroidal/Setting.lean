/-
A manifold split along tori into the piece at its boundary torus and the far sides of the tori.
-/
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.DehnFilling
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.SlopeDistance
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Toroidal manifolds with one boundary torus

In the toroidal case of the cyclic surgery theorem a manifold bounded by one torus is the union of
the piece `P` at this torus and, for each further torus of `P`, a closed far side, glued along a
two-sided collar.  The far sides are replaced by solid tori one after the other, so nothing is
asked of the piece or of the far sides beyond this picture.

## Main definitions

* `Manifold3.CyclicSurgery.TorusSplit`, with `Manifold3.CyclicSurgery.TorusSplit.farTorus`: the
  picture and the torus in a far side.
* `Manifold3.CyclicSurgery.BoundsCyclicSlopes`: the distance bound for one torus of a space.
-/

open Set Topology

namespace Manifold3.CyclicSurgery

/-- Two slopes of the torus `τ` of `X` with fillings of cyclic fundamental group are at distance
at most one, unless `X` has a Seifert fibration. -/
def BoundsCyclicSlopes (X : Type) [TopologicalSpace X] (τ : C(Circle × Circle, X)) : Prop :=
  ∀ r₁ r₂ : ℤ × ℤ, IsCoprime r₁.1 r₁.2 → IsCoprime r₂.1 r₂.2 →
    ∀ (W₁ W₂ : Type) [TopologicalSpace W₁] [TopologicalSpace W₂],
      IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r₁.1, u ^ r₁.2)) W₁ →
      IsDehnFilling X (fun _ : Unit => range τ) (fun _ u => τ (u ^ r₂.1, u ^ r₂.2)) W₂ →
      ∀ (x₁ : W₁) (x₂ : W₂), IsCyclic (FundamentalGroup W₁ x₁) →
        IsCyclic (FundamentalGroup W₂ x₂) →
        slopeDistance r₁ r₂ ≤ 1 ∨ Nonempty (SeifertFibration X)

/-- The manifold `M` bounded by the torus of `TM` is the piece `P` with its torus `0` at that
torus and, beyond each further torus of `P`, a closed far side; each of these tori has a collar
whose nonpositive heights lie in the piece and whose nonnegative ones in the far side. -/
structure TorusSplit {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    (TM : BoundaryTori M 1) {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ} (T : BoundaryTori P (k + 1)) where
  /-- The inclusion of the piece. -/
  incl : C(P, M)
  isClosedEmbedding_incl : IsClosedEmbedding incl
  /-- The torus `0` of the piece is the boundary torus. -/
  incl_torus_zero : ∀ x, incl (T.torus 0 x) = TM.torus 0 x
  /-- The far sides. -/
  far : Fin k → Set M
  isClosed_far : ∀ i, IsClosed (far i)
  pairwise_disjoint_far : Pairwise (Function.onFun Disjoint far)
  range_union_far : range incl ∪ ⋃ i, far i = univ
  range_inter_far : ∀ i, range incl ∩ far i = incl '' range (T.torus i.succ)
  /-- The collars of the tori. -/
  collar : Fin k → (Circle × Circle) × ℝ → M
  isOpenEmbedding_collar : ∀ i, IsOpenEmbedding (collar i)
  collar_zero : ∀ i x, collar i (x, 0) = incl (T.torus i.succ x)
  collar_mem_range_iff : ∀ i p, collar i p ∈ range incl ↔ p.2 ≤ 0
  collar_mem_far_iff : ∀ i p, collar i p ∈ far i ↔ 0 ≤ p.2

namespace TorusSplit

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {TM : BoundaryTori M 1} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ} {T : BoundaryTori P (k + 1)}

/-- A torus of the piece as a torus of its far side. -/
def farTorus (S : TorusSplit TM T) (i : Fin k) : C(Circle × Circle, S.far i) where
  toFun x := ⟨S.collar i (x, 0), (S.collar_mem_far_iff i (x, 0)).2 le_rfl⟩
  continuous_toFun := ((S.isOpenEmbedding_collar i).continuous.comp
    (continuous_id.prodMk continuous_const)).subtype_mk _

end TorusSplit

end Manifold3.CyclicSurgery
