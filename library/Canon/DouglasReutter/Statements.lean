import Canon.Bordism.FundamentalChain
import Canon.CraneYetter.Invariant
import Canon.DouglasReutter.Delooping
import Canon.DouglasReutter.Invariant
import Canon.EulerStructure.Canonical
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Crane–Yetter invariant as a state sum of Douglas and Reutter

The delooping of a ribbon fusion category is a spherical prefusion 2-category with one object,
and its state sum invariant of closed oriented 4-manifolds in the sense of Douglas and Reutter
is the invariant of Crane, Kauffman and Yetter of the ribbon category.

* `DouglasReutter.isStateSum_eq_craneYetter`: the statement.

The delooping enters as a property (`DouglasReutter.IsRibbonDelooping`) of a pivotal structure
on a semistrict monoidal 2-category: the statement says that a spherical prefusion 2-category
with this property exists and makes its claim for every one.  The invariant of a closed smooth
4-manifold is the state sum (`DouglasReutter.IsStateSum`) of a triangulation of class `C¹`
(`TriangulationB.IsOfClass`) with the signs that induce the orientation of the manifold
(`TriangulationB.Orientation.IsFundamental`); that such triangulations and signs exist, that
the state sums have values, and that all the values agree is part of what is asserted.
-/

namespace DouglasReutter

open CategoryTheory Bicategory SemistrictMonoidal
open scoped Manifold ContDiff

/-- **The Crane–Yetter–Kauffman invariant is a state sum of Douglas and Reutter.**  Let `k` be
an algebraically closed field of characteristic zero and `C` a pre-modular category over `k`:
a semisimple ribbon category, with twist `θ`, that has finitely many classes of simple
objects.  There is a spherical prefusion 2-category that is a delooping of `C` with `θ`: a
semistrict monoidal 2-category with a single object and a pivotal structure, whose braided
category of 1-endomorphisms of the unit object is equivalent to `C` by an equivalence that
takes the twist to the twist.  Let `M` with the pivotal structure `S` be any such 2-category.
Then `M` has a simplicial skeleton.  Let `W` be a closed smooth 4-manifold with an orientation
`o`.  Then `W` has a triangulation of class `C¹`.  Every triangulation `T` of `W` of class
`C¹`, with its vertices in the order of their numbering, has an orientation that induces `o`:
signs on its 4-simplices whose signed sum is a fundamental cycle of `(W, o)`.  For every such
orientation `oT` of `T` and every simplicial skeleton `Ω` of `M`, the state sum of Douglas and
Reutter of `(T, oT)` has a value, and so does the state sum of Crane, Kauffman and Yetter of
every triangulation `T'` of `W` of class `C¹`; and every value `z` of the former is equal to
every value `z'` of the latter.

Catalogue: qt-prop-agreement-with-the-crane-yetter-kauffman-invariant

Convention: the manifold is smooth, presented by its triangulations of class C¹ with the vertices ordered by their numbering; the delooping, unfolded, has one object and is taken in the semistrict form of the source, up to a braided equivalence that respects the twists; its existence is asserted
First proved or stated (we believe): Douglas, Reutter (2018), Fusion 2-categories and a state-sum invariant for 4-manifolds. -/
theorem isStateSum_eq_craneYetter (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type 1) [Category.{0} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : TensorCat.IsPremodular k θ) :
    (∃ (B : Type 1) (_ : Bicategory.{0, 1} B) (_ : Bicategory.Strict B)
        (_ : ∀ a b : B, Preadditive (a ⟶ b)) (_ : ∀ a b : B, Linear k (a ⟶ b))
        (M : SemistrictMonoidal B) (P : M.PlanarPivotal) (S : Pivotal P),
        M.IsPrefusion k ∧ S.IsSpherical ∧ IsRibbonDelooping k θ S) ∧
      ∀ (B : Type 1) [Bicategory.{0, 1} B] [Bicategory.Strict B]
        [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
        (M : SemistrictMonoidal B) (P : M.PlanarPivotal) (S : Pivotal P)
        (h : M.IsPrefusion k), S.IsSpherical → IsRibbonDelooping k θ S →
        Nonempty (Skeleton M) ∧
          ∀ (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
            [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
            [CompactSpace W] [BoundarylessManifold (𝓡∂ 4) W]
            (o : Manifold.Orientation (𝓡∂ 4) W),
            (∃ T : TriangulationB W, T.IsOfClass (𝓡∂ 4) 1) ∧
              ∀ T : TriangulationB W, T.IsOfClass (𝓡∂ 4) 1 →
                (∃ oT : T.Orientation 4, oT.IsFundamental o) ∧
                  ∀ oT : T.Orientation 4, oT.IsFundamental o → ∀ Ω : Skeleton M,
                    (∃ z : k, IsStateSum h S Ω oT z) ∧
                      ∀ T' : TriangulationB W, T'.IsOfClass (𝓡∂ 4) 1 →
                        (∃ z' : k, CraneYetter.IsStateSum k θ W o T' z') ∧
                          ∀ z z' : k, IsStateSum h S Ω oT z →
                            CraneYetter.IsStateSum k θ W o T' z' → z = z' :=
  sorry

end DouglasReutter
