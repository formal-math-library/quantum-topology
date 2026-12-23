/-
The Crane–Yetter invariant with the normalisation of Bärenz and Barrett.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.CraneYetter.Invariant
import Canon.EulerStructure.Canonical

/-!
# The normalised Crane–Yetter invariant

Bärenz and Barrett multiply the state sum `CY_C(M)` of Crane, Kauffman and Yetter for a ribbon
fusion category `C` by the power `1 - χ(M)` of the dimension `N = dim Ω_C` of `C`, with `χ` the
Euler characteristic. The product, which they write with a hat, is the dichromatic invariant of a
full inclusion of `C` in a modular category; on the four-sphere it is `1`.

The state sum is read on the triangulations of class `C¹` of the smooth manifold. That it is the
same on all of them is a theorem, so the invariant is a relation between a manifold and a scalar.

## Main definitions

* `CraneYetter.IsNormalisedInvariant k θ M o z`: the scalar `z` is the normalised Crane–Yetter
  invariant of the oriented manifold `(M, o)`.
-/

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w v u w'

namespace CraneYetter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The scalar `z` is the Crane–Yetter invariant of the oriented manifold `(M, o)` in the
normalisation of Bärenz and Barrett, for the category `C` with the twist `θ`:
`z = CY * N ^ (1 - χ(M))`, where `CY` is a state sum of Crane, Kauffman and Yetter of a
triangulation of class `C¹` of `M`, `N` is the dimension of `C` and `χ` is the Euler
characteristic.

See more: barenz-barrett-dichromatic-state-sum p.41
Convention: CY is `CraneYetter.IsStateSum` on a C¹ triangulation; a relation, as independence of the triangulation is a theorem; no z where no state sum exists: C not pre-modular, N = 0, or M not closed of dimension four; the hat's value, for any ribbon fusion C, not only one given inside a modular category. -/
def IsNormalisedInvariant (θ : 𝟭 C ≅ 𝟭 C) (M : Type w') [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (o : Manifold.Orientation I M) (z : k) : Prop :=
  ∃ (T : TriangulationB M) (stateSum : k), T.IsOfClass I 1 ∧ IsStateSum k θ M o T stateSum ∧
    z = stateSum * premodularDim k θ ^ (1 - AlgebraicTopology.eulerCharacteristic M)

end CraneYetter
