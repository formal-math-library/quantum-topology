import Canon.DerivedGeometry.ClassicalPoints
import Canon.DerivedGeometry.DerivedStack
import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.QuotientPrestack

/-!
# The classifying stack of an affine group scheme

For an affine group scheme `G = Spec H` over `k` the classifying prestack takes an algebra to
the groupoid with one point, the trivial torsor, with group of automorphisms the group of points
of `G`.  Its étale sheafification, extended to animated algebras, is the classifying stack
`pt/G`; it comes with the point given by the trivial torsor.

## Main definitions

* `DerivedGeometry.IsClassifyingStack k H η`: `η` exhibits a prestack as `pt/G`;
* `DerivedGeometry.trivialTorsor k H`: the trivial torsor over `k`;
* `DerivedGeometry.IsTrivialTorsorPoint k H η π`: the map `π : pt ⟶ pt/G` is the trivial torsor.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace DerivedGeometry

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The classifying prestack `BG` of `G = Spec H`, given by its points over ordinary algebras: over
`R` one point, with automorphisms `G(R)`.  Maps from these points to a prestack are the maps from
the bar construction of `G` (`MainEquivalence.isLocalAlong_barToClassifying`), so they generate its
realisation.  The classifying stack is the sheafification.

See more: standard textbooks
See more: gaitsgory-sheaves-of-categories p.16 (the classifying prestack)
Convention: a prestack is given here by points that generate it: `BG` is the realisation of the bar construction with terms the ordinary tensor powers of `H`. For flat `H`, so always over a field, these are the powers of `G` in prestacks; for other `H`, outside the source, they are a default. -/
noncomputable abbrev classifyingPoints : Over (animatedAlgebras k) :=
  (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints

variable {Z : Prestack k} (η : classifyingPoints k H ⟶ Z.obj)

/-- A map `η` from the classifying prestack of `G = Spec H` *exhibits `Z` as the classifying stack
`pt/G`* if it is universal among maps to derived stacks: `Z` is the étale sheafification of the
classifying prestack, extended from ordinary to animated algebras.  So it sees the torsors that are
trivial étale locally, which for smooth `G` are all torsors.  Its points over ordinary algebras are
the torsors of `G`, for `G` of finite type over a field of characteristic zero
(`SatakeTheory.DerivedFoundations.isEquivalenceOver_torsors`).

See more: standard textbooks
Convention: the classifying prestack is given on ordinary algebras, one point with automorphisms `G(R)`; its left Kan extension to animated algebras realises the bar construction of `G` with classical powers of `H` (derived ones for flat `H`); sheafifying is mapping to derived stacks universally. The topology is the étale one: for smooth `G`, so in characteristic 0, the source's case, this gives the fppf one; else a default. -/
def IsClassifyingStack : Prop :=
  SSet.IsUniversalMapTo IsDerivedStack η

/-- The trivial torsor over `k`, as a point of the classifying prestack.

See more: standard textbooks -/
noncomputable def trivialTorsor : (classifyingPoints k H).left _⦋0⦌ :=
  ComposableArrows.mk₀
    (⟨CommAlgCat.of k k, PUnit.unit⟩ :
      ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)))

/-- A map `π` from the point to `Z` *is the trivial torsor*, the tautological map `pt ⟶ pt/G`, if an
edge of points joins the image of the trivial torsor over `k` to the value of `π` at the ground
ring.  For a `ℚ`-algebra `k` this holds exactly when the value of `π` at each ordinary algebra is
the trivial torsor there (`DerivedGeometry.isTrivialTorsorPoint_iff_forall_edge`), and there is
exactly one such map up to natural equivalence (`DerivedGeometry.exists_isTrivialTorsorPoint_iff`).

See more: standard textbooks
Convention: the ground ring is the animated algebra of the ground dg algebra, the discrete k up to an equivalence, and k being initial such an edge is invertible and fixes π up to homotopy. This holds for `ℚ`-algebras `k`, the source's case, where it is `pt ⟶ BG ⟶ pt/G` up to homotopy. For other `k` it is a default. -/
def IsTrivialTorsorPoint (π : Prestack.point k ⟶ Z) : Prop :=
  Nonempty (SSet.Edge (η.left.app _ (trivialTorsor k H))
    ((Prestack.Hom.points π).app _ ((toAnimated k).app _ (algebraVertex (groundSemifree k)))))

end DerivedGeometry
