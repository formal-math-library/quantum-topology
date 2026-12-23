/-
The Crane–Yetter invariant of a smooth 4-manifold in the normalisation of Bärenz and Barrett.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.CraneYetter.Invariant
import Canon.EulerStructure.Canonical

/-!
# The Crane–Yetter invariant of a closed smooth 4-manifold

The state sum `CY_C` of Crane, Kauffman and Yetter is a number for each triangulation.  Bärenz
and Barrett compare it with their dichromatic invariants after multiplying it by the power
`1 - χ` of the dimension `N` of the category.  The product is the invariant in their
normalisation; that it is their invariant `ĈY_C` of a full inclusion in a modular category is a
theorem.

## Main definitions

* `HandleCalculus.IsCraneYetterInvariant k θ W o z`: the scalar `z` is `CY_C(W) * N ^ (1 - χ)`,
  read from some triangulation of class `C¹` of the oriented smooth manifold `(W, o)`.
-/

open CategoryTheory TensorCat
open scoped Manifold

universe w v u w'

noncomputable section

namespace HandleCalculus

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the **Crane–Yetter invariant** of the oriented closed 4-manifold `(W, o)` in
the normalisation of Bärenz and Barrett, `CY_C(W) * N ^ (1 - χ(W))`, for the category `C` with
the twist `θ` of dimension `N`:
some triangulation of class `C¹` of `W` has a state sum `s` of Crane, Kauffman and Yetter
(`CraneYetter.IsStateSum`) with `z = s * N ^ (1 - χ(W))`.  Every closed oriented smooth
four-manifold has exactly one such scalar, whatever the triangulation, for every premodular category
(`HandleCalculus.Inclusion.exists_forall_isCraneYetterInvariant_iff`).

The source defines its invariant as the generalised dichromatic invariant `I_F(W)` of a full
pivotal inclusion `F` of `C` in a modular category.  For every such `F`, with the braiding and the
twist that `C` inherits, and every closed connected oriented smooth `W`, the relation holds exactly
if `z` is `I_F(W)`: `HandleCalculus.exists_isCraneYetterInvariant_iff_isInvariant`.

See more: barenz-barrett-dichromatic-state-sum p.41
Convention: the normalised state sum, defined without a dichromatic invariant: that it equals the invariant of a full inclusion in a modular category is a theorem, not assumed. A relation, read from some `C¹` triangulation. `CY_C` has Crane–Kauffman–Yetter's factor `N ^ (n₀ - n₁)`. -/
def IsCraneYetterInvariant (θ : 𝟭 C ≅ 𝟭 C) (W : Type w') [TopologicalSpace W] [ChartedSpace H W]
    [IsManifold I 1 W] (o : Manifold.Orientation I W) (z : k) : Prop :=
  ∃ (T : TriangulationB W) (s : k), T.IsOfClass I 1 ∧ CraneYetter.IsStateSum k θ W o T s ∧
    z = s * premodularDim k θ ^ (1 - AlgebraicTopology.eulerCharacteristic W)

end HandleCalculus

end
