/-
Branches of a tree of places, squeezed into the chart of their root.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.Picture
import Canon.Lemmas.Clasper.TreeSurgery.PlaceSystem
import Canon.Lemmas.Clasper.TreeSurgery.SupportedIsotopy

/-!
# Pictures of branches

The branch at a place consists of the place and of the places beyond its edge.  A picture of a
branch is an isotopy, supported in the charts beyond the edge, after which the tubes of the branch
and the lines through its disk-leaves form a rooted picture in the chart of the place.

## Main definitions

* `Clasper.TreeSurgery.PlaceSystem.branch`, `sideRegion`: the places and the part of the manifold.
* `Clasper.TreeSurgery.PlaceSystem.HasBranchPicture`: the picture.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Clasper.TreeSurgery.PlaceSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {ι V : Type*} (S : PlaceSystem o ι V)

/-- The places of a branch: its root and the places beyond the edge of the root. -/
def branch (x : ι) : Set ι := {y | y = x ∨ S.con y ∈ S.side x}

/-- The root of a branch belongs to it. -/
theorem self_mem_branch (x : ι) : x ∈ S.branch x := Or.inl rfl

/-- The part of the manifold covered by the charts beyond the edge at a place. -/
def sideRegion (x : ι) : Set M :=
  ⋃ y ∈ {y | S.con y ∈ S.side x}, S.chart y '' diskLeafDomain

/-- After an isotopy supported beyond the edge at `x` the tubes of the branch at `x` and the set
`L`, which the chart of every place `y` meets in the vertical lines over `F y`, form a rooted
picture of degree `k` in the chart of `x`: the lines over `F x` are the lines at the root, and the
other lines of the chart in the heights less than `96/100` lie over the band. -/
def HasBranchPicture (L : Set M) (F : ι → Finset ℂ) (x : ι) (k : ℕ) : Prop :=
  ∃ (τ : S.branch x → ℝ × ℂ → ℝ × ℂ) (Z : Set ℂ) (f : ℝ × ℂ → ℝ × ℂ)
    (Ψ : SupportedIsotopy I M),
    RootedSlab.IsRootPicture k τ ⟨x, S.self_mem_branch x⟩ Z f ∧ Ψ.support ⊆ S.sideRegion x ∧
      (∀ (y : S.branch x) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → τ y (t, w) ∈ diskLeafDomain ∧
        Ψ.toFun 1 (S.chart y (stdTube (t, w))) = S.chart x (τ y (t, w))) ∧
      ∀ q ∈ diskLeafDomain, |q.1| < 96 / 100 →
        (Ψ.invFun 1 (S.chart x q) ∈ L ↔ q.2 ∈ Z ∪ (F x : Set ℂ))

end Clasper.TreeSurgery.PlaceSystem
