import Canon.DerivedGeometry.ComponentsInvariant
import Canon.DerivedGeometry.HomotopyAlgebra.PiZero
import Canon.DerivedGeometry.InvariantAlgebra
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The homotopy groups of animated algebras

The connected components of the space of an animated algebra at one variable form a commutative
algebra (`HomotopyAlgebra.PiZero`), functorially in the animated algebra.  The classes of maps from a sphere into that space
form an algebra over it, by constant maps, and those classes that lie over `0` at the base point
form the homotopy group, a module over the algebra of components.

## Main definitions

* `DerivedGeometry.animatedAlgebras.homotopyGroup n σ i`: the module `π_n` at a vertex of a
  simplex.
* `DerivedGeometry.animatedAlgebras.homotopyGroupMap n σ h`: the maps between them.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedAlgebras

variable {k : Type u} [CommRing k]

/-- The sphere of dimension `n`, as the boundary of the simplex of dimension `n + 1`. -/
abbrev sphere (n : ℕ) : SSet.{u} :=
  (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex)

/-- The base point of a sphere: the first vertex of the simplex. -/
def basePoint (n : ℕ) : (sphere.{u} n) _⦋0⦌ :=
  ⟨stdSimplex.const (n + 1) 0 (op ⦋0⦌), by
    intro h
    obtain ⟨i, hi⟩ := h (Fin.last (n + 1))
    exact (Fin.last_pos).ne hi⟩

variable (n : ℕ) {m : SimplexCategoryᵒᵖ} (σ : (animatedAlgebras k).obj m)

/-- The algebras of classes of maps from the sphere along a simplex of animated algebras. -/
abbrev sphereClasses : ComposableArrows (CommAlgCat.{u} k) m.unop.len :=
  (invariantAlgebra (isProductInvariant_homotopyClassesFunctor (sphere.{u} n))).app m σ

/-- Classes of constant maps, as maps of algebras along a simplex. -/
abbrev sphereConstants : piZeroChain σ ⟶ sphereClasses n σ :=
  invariantAlgebraHom _ _ (constantClasses (sphere.{u} n)) σ

/-- Evaluation at the base point, as maps of algebras along a simplex. -/
abbrev sphereEvaluation : sphereClasses n σ ⟶ piZeroChain σ :=
  invariantAlgebraHom _ _ (evaluateClasses (basePoint.{u} n)) σ

/-- The homotopy group `π_n`, as a module over `π₀`, of the animated algebra at the vertex `i` of
a simplex `σ` (take a vertex for `σ` for one animated algebra): the classes of maps from the
`n`-sphere to the space at one variable whose value at the base point lies in the component of
`0`, with `π₀` acting through the classes of constant maps. For `n ≥ 1` it is the homotopy group
`π_n` of this space at a vertex over `0`, with `π₀` acting by multiplication:
`DerivedGeometry.animatedAlgebras.exists_pi_addEquiv_homotopyGroup`. In degree zero it is the
algebra `π₀` as a module over itself:
`DerivedGeometry.animatedAlgebras.exists_homotopyGroup_zero_linearEquiv`. The library's own notion
`PointedSSet.homotopyGroup` (components of iterated loop spaces) is the same:
`PointedSSet.exists_homotopyGroup_equiv`.

See more: standard textbooks
Convention: the sphere is the boundary of the simplex of dimension n + 1 and classes are free homotopy classes; they are added and multiplied pointwise by the operations of the animated algebra, and for n = 0 this gives π₀ itself. -/
def homotopyGroup (i : Fin (m.unop.len + 1)) : ModuleCat.{u} ((piZeroChain σ).obj i) :=
  (ModuleCat.restrictScalars ((sphereConstants n σ).app i).hom.toRingHom).obj
    (ModuleCat.of ((sphereClasses n σ).obj i) (RingHom.ker ((sphereEvaluation n σ).app i).hom))

/-- The map of homotopy groups between two vertices of a simplex of animated algebras, semilinear
over the map of `π₀`. In positive degrees it is the map that the map of the spaces at one variable
induces on their homotopy groups:
`DerivedGeometry.animatedAlgebras.exists_lineMap_homotopyGroupMap_eq`. In degree zero it is the map
of `π₀`: `DerivedGeometry.animatedAlgebras.exists_homotopyGroup_zero_linearEquiv`.

See more: standard textbooks -/
def homotopyGroupMap {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    homotopyGroup n σ i →ₛₗ[((piZeroChain σ).map (homOfLE h)).hom.toRingHom]
      homotopyGroup n σ j where
  toFun x := ⟨((sphereClasses n σ).map (homOfLE h)).hom x.1, by
    have hn := congrArg (fun g => g.hom x.1) ((sphereEvaluation n σ).naturality (homOfLE h))
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
    rw [RingHom.mem_ker, hn, RingHom.mem_ker.1 x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' a x := by
    have hn := congrArg (fun g => g.hom a) ((sphereConstants n σ).naturality (homOfLE h))
    simp only [CommAlgCat.hom_comp, AlgHom.comp_apply] at hn
    refine Subtype.ext ((map_mul _ _ _).trans ?_)
    exact congrArg (· * _) hn.symm

end DerivedGeometry.animatedAlgebras

end
