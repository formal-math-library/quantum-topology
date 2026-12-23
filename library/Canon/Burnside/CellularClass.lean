/-
The classes of the cells of the realisation of a spatial refinement.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Burnside.Realization
import Canon.Lemmas.Burnside.ChainLength

/-!
# Cellular cochains of the realisation of a spatial refinement

The realisation of a `k`-dimensional spatial refinement of a diagram `F` on the cube `2^n` has,
besides the base point, one cell for every element of the sets of `F`, of dimension `k` plus the
weight of the vertex of the element (Proposition 6.1 of Lawson, Lipshitz and Sarkar).  The cell
of `x ∈ F(v)` consists of the points of the homotopy colimit that start in the box of `x`.

* `Burnside.SpatialRefinement.skeleton R m`: the union of the base point and of the cells over
  the vertices of weight less than `m`.
* `Burnside.SpatialRefinement.cell R v x`: the closed cell of `x ∈ F(v)`.
* `Burnside.SpatialRefinement.RepresentsCellular R m c z`: the cellular cochain `c` with values
  in `𝔽₂` on the cells over the vertices of weight `m` represents the class `z`.
-/

universe u

open CategoryTheory HomotopyCoherentDiagram AlgebraicTopology

namespace Burnside

namespace SpatialRefinement

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- The stage `m` of the filtration by cells of the space of the realisation: the base point and
the points `(fₗ, …, f₁; t₁, …, tₗ; a)` whose sequence starts at a vertex of weight less
than `m`. -/
def skeleton (R : SpatialRefinement F k) (m : ℕ) : Set R.realization.space.right :=
  {z | z = R.realization.space.pt ∨
    ∃ (v : Cube n) (y : CubePlus n) (p : Quiver.Path (CubePlus.vertex v) y)
      (t : Fin p.length → unitInterval) (a : BoxMap.Wedge (F.obj ⟨v⟩).carrier k),
      v.weight < m ∧ z = Hocolim.mk (CubePlus.extend R.diagram) p t a}

/-- The closed cell of `x ∈ F(v)`: the points `(fₗ, …, f₁; t₁, …, tₗ; a)` whose sequence starts
at `v` and whose point `a` lies in the box of `x`. -/
def cell (R : SpatialRefinement F k) (v : Cube n) (x : (F.obj ⟨v⟩).carrier) :
    Set R.realization.space.right :=
  {z | ∃ (y : CubePlus n) (p : Quiver.Path (CubePlus.vertex v) y)
      (t : Fin p.length → unitInterval) (b : Fin k → unitInterval),
      z = Hocolim.mk (CubePlus.extend R.diagram) p t (BoxMap.Wedge.mk x b)}

/-- A stage of the filtration and a cell of the next dimension lie in the next stage. -/
theorem skeleton_union_cell_subset (R : SpatialRefinement F k) {m : ℕ} {v : Cube n}
    (hv : v.weight = m) (x : (F.obj ⟨v⟩).carrier) :
    R.skeleton m ∪ R.cell v x ⊆ R.skeleton (m + 1) := by
  rintro z ((rfl | ⟨u, y, p, t, a, hu, rfl⟩) | ⟨y, p, t, b, rfl⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨u, y, p, t, a, hu.trans (Nat.lt_succ_self m), rfl⟩
  · exact Or.inr ⟨v, y, p, t, BoxMap.Wedge.mk x b, hv ▸ Nat.lt_succ_self m, rfl⟩

/-- **The cellular cochain `c` represents the class `z`.**  Here `c` is a value in `𝔽₂` on every
element of the sets of `F` at the vertices of weight `m`, that is on every cell of dimension
`k + m`, and `z` is a class of degree `k + m` of the space `|R|` of the realisation.  The
condition is that some class `w` of the stage `m + 1` of the filtration by cells relative to the
stage `m` has the same restriction as `z` to the stage `m + 1` relative to the base point, and
that the restriction of `w` to the union of the stage `m` with the cell of `x` is zero exactly
when the value of `c` at `x` is `0`.  Over `𝔽₂` a cell has one nonzero class, so `c` is then the
cellular cochain of `w`.

See more: lawson-lipshitz-sarkar-burnside p.53
See more: lipshitz-sarkar-steenrod-square p.5
Convention: coefficients are `𝔽₂`, where no orientations of the cells enter. -/
def RepresentsCellular (R : SpatialRefinement F k) (m : ℕ)
    (c : ∀ v : {v : Cube n // v.weight = m}, (F.obj ⟨v.1⟩).carrier → ZMod 2)
    (z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)) : Prop :=
  ∃ w : relativeCohomology (ZMod 2) (R.skeleton (m + 1)) (ZMod 2)
      (Subtype.val ⁻¹' R.skeleton m) (k + m),
    relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
        (ContinuousMap.id (R.skeleton (m + 1)))
        (show Set.MapsTo (ContinuousMap.id (R.skeleton (m + 1)))
            (Subtype.val ⁻¹' {R.realization.space.pt}) (Subtype.val ⁻¹' R.skeleton m) from
          fun _ h => Or.inl h) w =
      relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(R.skeleton (m + 1), R.realization.space.right))
        (show Set.MapsTo (Subtype.val : R.skeleton (m + 1) → R.realization.space.right)
            (Subtype.val ⁻¹' {R.realization.space.pt}) {R.realization.space.pt} from
          fun _ h => h) z ∧
    ∀ (v : {v : Cube n // v.weight = m}) (x : (F.obj ⟨v.1⟩).carrier),
      relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
          (⟨Set.inclusion (R.skeleton_union_cell_subset v.2 x), continuous_inclusion _⟩ :
            C(↥(R.skeleton m ∪ R.cell v.1 x), R.skeleton (m + 1)))
          (show Set.MapsTo (Set.inclusion (R.skeleton_union_cell_subset v.2 x))
              (Subtype.val ⁻¹' R.skeleton m) (Subtype.val ⁻¹' R.skeleton m) from fun _ h => h)
          w = 0 ↔
        c v x = 0

end SpatialRefinement

end Burnside
