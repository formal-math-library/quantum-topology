import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.DG.GroundAlgebra
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.PointPrestack

/-!
# Cohomology of D-modules on the point

The de Rham prestack of the point again has one point over every algebra, so a D-module on the
point is a complex of `k`-modules, its value at the ground ring.  We say when a module is the
cohomology of this complex in a given degree.

## Main definition

* `DerivedGeometry.Prestack.HasPointCohomology x i V`: the complex of the D-module `x` on the
  point has cohomology `V` in degree `i`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory SSet

noncomputable section

namespace DerivedGeometry.Prestack

variable (k : Type u) [CommRing k]

/-- The dg point of `(Spec k)_dR` over the ground ring. -/
def groundDeRhamPoint : (dgPoints (deRham (point k)) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨(⟨((animatedAlgebras.reducedPoints k).app _ ((toAnimated k).app _
        (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)),
      (toAnimated k).app _ (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩)), rfl⟩,
    algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩), rfl⟩

variable {k} [Algebra ℚ k]

/-- The tuple of modules, of length one, that is the value of a D-module on the point at the
ground ring: its complex of `k`-modules. -/
def pointTuple (x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌) : SemifreeTuple k :=
  tupleOf ((underlyingEvaluation (deRham (point k)) (groundDeRhamPoint k)).app _ x).1.1

/-- A D-module `x` on the point has cohomology `V` in degree `i`: the complex of `k`-modules of
`x` has homology `V` in degree `-i`, linearly over `k`.

See more: standard notion (cohomology of an object of D-mod(pt) = Vect)
Convention: cohomological degrees for x, homological ones in the dg modules; a D-module on the point is the complex at the ground ring, D-modules there being Vect. -/
def HasPointCohomology (x : (QCoh (deRham (point k)) : SSet.{u + 1}) _⦋0⦌) (i : ℤ)
    (V : ModuleCat.{u} k) : Prop :=
  ∀ a, ∃ e : ((pointTuple x).obj a).toDGModule.homology (-i) ≃+ V,
    ∀ (c : k) (h : ((pointTuple x).obj a).toDGModule.homology (-i)),
      e (algebraMap k (CommDGAlgCat.zeroHomology (pointTuple x).alg.1) c • h) = c • e h

end DerivedGeometry.Prestack

end
