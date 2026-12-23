import Canon.AlgebraicTopology.HQFT.Basic
import Canon.AlgebraicTopology.HQFT.GradedStateSum
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Topology.EilenbergMacLane.Pointed
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The state sum HQFT of a spherical graded fusion category

* `HQFT.exists_stateSumHQFT`.
-/

universe u w w' v₁ u₁ v'

open CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

namespace HQFT

/-- **The state sum HQFT.**  An additive spherical `G`-fusion category over an algebraically
closed field whose neutral component has non-zero dimension, with chosen representatives of the
simple objects of each degree, gives a 3-dimensional HQFT with target a pointed `K(G, 1)` whose value on
every closed X-manifold `(M, g)` is the state sum invariant `τ_C(M, g)`: the state sum of every
triangulation with holonomies, which therefore exists and depends on no choice.  When `G` is
trivial this theory is the theory of Turaev–Viro and Barrett–Westbury of `C`, computed with the
chosen simple objects.

See more: turaev-virelizier-3-dimensional-homotopy p.2
Convention: as on p.7 of the source a G-fusion category has simple objects in every degree. Otherwise the sum is not invariant: moving one vertex round a loop of empty degree turns the value 1 of the 3-sphere into 0 for Vec with all objects in neutral degree, so no theory has these values.
Catalogue: qt-thm-w-state-sum-hqft-with-target-k-g-1-from-a-spherica -/
theorem exists_stateSumHQFT {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
    {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (γ : Grading G C)
    (hγ : γ.IsGFusion k)
    (n : G → ℕ) (S : ∀ a, Fin (n a) → C) (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0) :
    ∃ H : HQFT.{u} X x 2 k, (∀ (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M)
      (h₁ : IsEmpty W.xBase₁.M),
      IsGradedStateSum k γ T.fundamentalGroupEquiv W.orientation.toOrientation W.charMap
        (H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)))) ∧
      (Subsingleton G →
        DefectTQFT.IsTuraevViroTheory (fun i => ⟨S 1 i, (hS 1).end_scalar i⟩) H) :=
  sorry

end HQFT
