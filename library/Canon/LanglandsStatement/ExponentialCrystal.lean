import Canon.DerivedGeometry.AffineLinePrestack
import Canon.DerivedGeometry.AmpleSheaf
import Canon.DerivedGeometry.ClassicalDeRham
import Canon.DerivedGeometry.DG.EdgeMap
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.RingTheory.Nilpotent.Exp

/-!
# The exponential crystal on the affine line

The exponential crystal `e = (O, d + dt)` on the affine line over a ring containing `ℚ`: a
quasi-coherent sheaf on the de Rham prestack of the affine line.  A point of the latter over an
algebra `A` is an element `x̄` of `(π₀ A)_red`.  The value of `e` there is a line in degree zero
with a frame for each lift `x` of `x̄` to `π₀ A`, the frame of `x + n` being `exp n` times that of
`x` for nilpotent `n`: this is the parallel transport of the section `1`, by Taylor's formula.

## Main definitions

* `LanglandsStatement.reducedClass`: the class in the reduced algebra of a dg point of a cycle.
* `LanglandsStatement.IsFrame`: a cycle trivialises a dg module up to quasi-isomorphism.
* `LanglandsStatement.IsExponentialDModule`: `e` is the D-module `(O, d + dt)`, as a crystal.
* `LanglandsStatement.IsExponentialCrystal`: `e` is the exponential crystal, with its addition law.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry CommDGAlgCat InfinityCat

namespace LanglandsStatement

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The module of a sheaf at a dg point is a module over the algebra of the point. -/
theorem sectionMap_moduleFamilyToAlgebra {Y : Prestack k}
    (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    Prestack.sectionMap Y F ≫ moduleFamilyToAlgebra k = Prestack.dgPoints.algebra Y := by
  obtain ⟨⟨⟨s, t⟩, h, hc⟩, hF⟩ := F
  replace h : ((ihom (Prestack.dgPoints Y : SSet.{u + 1})).map (moduleFamilyProj k)).app _ s =
      (MonoidalClosed.curry (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1})).app _ t := h
  have h' : (homVertexEquiv _ _).symm s ≫ moduleFamilyProj k =
      lift (𝟙 _) (SSet.const t) ≫ Prestack.dgPoints.algebra Y ▷ NFin.{u + 1} := by
    have e := homVertexEquiv_symm_app_eq_lift_comp_uncurry
      (MonoidalClosed.curry (Prestack.dgPoints.algebra Y ▷ NFin.{u + 1})) t
    rw [MonoidalClosed.uncurry_curry] at e
    exact Eq.trans (congrArg (homVertexEquiv _ _).symm h) e
  have h'' := congrArg (· ≫ fst _ _) h'
  simp only [moduleFamilyProj, Category.assoc, lift_fst, whiskerRight_fst, lift_fst_assoc,
    Category.id_comp] at h''
  exact h''

/-- The class in the reduced algebra of a dg point of the de Rham prestack of a cycle of degree
zero of the algebra of the point.

See more: standard textbooks
Convention: the reduced algebra of a dg point is the quotient of its π₀ by the nilradical, over which it gives a point of the classical prestack. -/
def reducedClass {X : ClassicalPrestack k} (y : (Prestack.dgPoints X.deRham : SSet.{u + 1}) _⦋0⦌)
    (a : zeroCycles (simplexAlgebra y.1.2 0).1) :
    X.p.obj ((y.1.1.1.1 : ComposableArrows X.obj 0).obj 0) :=
  have hx : (CommAlgCat.nilradicalReduction k).obj
      ((animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0) =
      X.p.obj ((y.1.1.1.1 : ComposableArrows X.obj 0).obj 0) := by
    rw [show (toAnimated k).app _ y.1.2 = y.1.1.1.2 from y.2.symm]
    exact (congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0) y.1.1.2).symm
  (eqToHom hx).hom (Ideal.Quotient.mk _
    (show (animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0 from
      π₀.mk (componentPoint (a := ⟨1⟩)
        (MvPolynomial.aeval fun _ => a : MvPolynomial (Fin 1) k →ₐ[k] _))))

/-- A cycle of the algebra of the tuple that a sheaf gives at a dg point, as a cycle of the algebra
of the point. -/
def tupleCycle {Y : Prestack k} (F : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌)
    (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) {M : SemifreeTuple k}
    (hM : tupleOf ((Prestack.sectionMap Y F).app _ y) = M) (a : zeroCycles M.alg.1) :
    zeroCycles (simplexAlgebra y.1.2 0).1 :=
  ((degreeZeroCycles (k := k)).map (eqToHom (show M.alg.1 = (simplexAlgebra y.1.2 0).1 by
    rw [← hM]
    exact congrArg (fun σ => (simplexAlgebra σ 0).1)
      (show (moduleFamilyToAlgebra k).app _ ((Prestack.sectionMap Y F).app _ y) = y.1.2 from
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (sectionMap_moduleFamilyToAlgebra F) _) y)))).hom a

/-- The module at a vertex of the family in the position `j`, at level zero of the forms. -/
abbrev levelModule (M : SemifreeTuple k) (j : Fin M.index.card) :
    DGModule ((tensorForms M.alg.1).obj (op ⦋0⦌)).obj :=
  (M.level (op ⦋0⦌)).obj j

/-- The exponential of a nilpotent element of an algebra over a ring containing `ℚ`. -/
abbrev nilpotentExp {R : Type u} [CommRing R] [Algebra k R] (n : R) : R :=
  letI : Module ℚ R := Module.compHom R (algebraMap ℚ k)
  IsNilpotent.exp n

/-- A cycle `v` of degree zero is a frame of a dg module if multiplication by it is a
quasi-isomorphism from the algebra.

See more: standard textbooks -/
def IsFrame {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) (v : N.cycles 0) : Prop :=
  ∀ n : ℤ,
    (∀ z ∈ N.cycles n, ∃ r ∈ R.obj.deg n, R.obj.d r = 0 ∧ r • v.1 - z ∈ N.boundaries n) ∧
      ∀ r ∈ R.obj.deg n, R.obj.d r = 0 → r • v.1 ∈ N.boundaries n →
        ∃ b ∈ R.obj.deg (n + 1), R.obj.d b = r

/-- The exponential D-module `(O, d + dt)` on the affine line, as a crystal `e`, a sheaf on the de Rham
prestack: at each dg point `y`, given by an element `x̄` of the reduced algebra, each lift `a` of `x̄`
gives a frame `s a` of the value, with `s (a + n) = exp n • s a` for nilpotent `n`, compatibly with
the maps of points.

See more: standard textbooks
Convention: the sign is that of d + dt, the D-module with ∂ 1 = 1; as a crystal it lies in degree zero. -/
def IsExponentialDModule
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  let Y := (ClassicalPrestack.affineLine k).deRham
  ∃ s : ∀ (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) (M : SemifreeTuple k)
      (hM : tupleOf ((Prestack.sectionMap Y e).app _ y) = M) (j : Fin M.index.card)
      (_ : {a : zeroCycles M.alg.1 // reducedClass y (tupleCycle e y hM a) =
        ClassicalPrestack.affineLine.coord k
          ((y.1.1.1.1 : ComposableArrows (ClassicalPrestack.affineLine k).obj 0).obj 0)}),
      (levelModule M j).cycles 0,
    (∀ y M hM j, (∀ a, IsFrame (levelModule M j) (s y M hM j a)) ∧
      ∀ a b, IsNilpotent (toZeroHomology M.alg.1 (b.1 - a.1)) →
        (QuotientAddGroup.mk (s y M hM j b) : (levelModule M j).homology 0) =
          nilpotentExp (k := k) (toZeroHomology _
            (((degreeZeroCycles (k := k)).map ((constIncl M.alg.1).app (op ⦋0⦌))).hom
              (show zeroCycles M.alg.1 from b.1 - a.1))) •
            (QuotientAddGroup.mk (s y M hM j a) : (levelModule M j).homology 0)) ∧
    ∀ (ε : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋1⦌),
      let S : (moduleFamily k) _⦋1⦌ := (Prestack.sectionMap Y e).app _ ε
      let M : SemifreeTuple k := tupleOf ((moduleFamily k).δ 1 S)
      let M' : SemifreeTuple k := tupleOf ((moduleFamily k).δ 0 S)
      let f : M.level (op ⦋0⦌) ⟶ M'.level (op ⦋0⦌) := moduleEdgeMap S
      ∀ (hM : tupleOf ((Prestack.sectionMap Y e).app _
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 1 ε)) = M)
        (hM' : tupleOf ((Prestack.sectionMap Y e).app _
            ((Prestack.dgPoints Y : SSet.{u + 1}).δ 0 ε)) = M')
        (i : Fin M.index.card) (j : Fin M'.index.card), f.indexHom i = some j →
        ∀ a b, ((degreeZeroCycles (k := k)).map ((constIncl M'.alg.1).app (op ⦋0⦌))).hom b.1 =
            ((degreeZeroCycles (k := k)).map f.algHom).hom
              (((degreeZeroCycles (k := k)).map ((constIncl M.alg.1).app (op ⦋0⦌))).hom a.1) →
          (f.maps j).single i 0 (s _ M hM i a).1 (s _ M hM i a).2.1 -
              (s _ M' hM' j b).1 ∈ (levelModule M' j).boundaries 0

variable (k) in
/-- The addition of the affine line, a map from the affine plane. -/
def addition : FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)) ⟶
    forget (CommAlgCat.{u} k) where
  app A := ↾fun x : A × A => x.1 + x.2
  naturality _ _ f := by
    ext x
    exact (map_add f.hom x.1 x.2).symm

/-- The exponential D-module `exp` on the additive group, as a crystal `e`, normalised so that its
pullback along the addition is its exterior square `e ⊠ e`: the tensor product of its pullbacks
along the two coordinates of the plane.  That such a crystal exists is part of the theorem on the
vacuum coefficient.  Here `k` is any field of characteristic zero; in the source it is algebraically
closed.

See more: glc-i-construction-functor p.12
Convention: normalised as in the source by add^*exp ≃ exp ⊠ exp: crystals pull back without shift, so the crystal is in degree zero; the source's add^* of D-modules shifts by -1, so its exp is this one shifted by -1, an object of the heart shifted by -1; the sign is that of d + dt, the D-module with ∂ 1 = 1. -/
def IsExponentialCrystal {k : Type u} [Field k] [CharZero k]
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  let pull (f : FunctorToTypes.prod (forget (CommAlgCat.{u} k)) (forget (CommAlgCat.{u} k)) ⟶
      forget (CommAlgCat.{u} k)) :=
    ((Prestack.underlyingPullback
      (ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap f))).app _ e).1
  IsExponentialDModule e ∧
    IsTensorOf (Prestack.qcohProj _) ![pull FunctorToTypes.prod.fst, pull FunctorToTypes.prod.snd]
      (pull (addition k))

end LanglandsStatement

end
