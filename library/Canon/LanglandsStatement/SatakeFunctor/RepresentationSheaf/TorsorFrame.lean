import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.DG.EdgeMap
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf.PowerRepresentation
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology

/-!
# Frames at the points of a prestack under a classifying prestack

For a map from the classifying prestack of a power `Gⁿ` to a prestack, a frame at a dg point is a
trivial torsor with an edge from its image to the point.  The algebra of the torsor then maps to
the components at the point, and acts on the homology there.

## Main definitions

* `LanglandsStatement.powerClassifying k H n`: the classifying prestack of `Gⁿ`;
* `LanglandsStatement.TorsorFrame η y`: a frame at `y`, with `toComponents` and `IsScalars`;
* `LanglandsStatement.IsFreelyGenerated N w`: cycles that freely generate a dg module.
-/

universe u

open CategoryTheory Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry CommDGAlgCat InfinityCat SSet
open scoped TensorProduct

noncomputable section

namespace LanglandsStatement

/-- Cycles of degree zero freely generate a dg module if multiplication by them is a
quasi-isomorphism from the free module on them.

See more: standard textbooks -/
def IsFreelyGenerated {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {m : ℕ}
    (N : DGModule R.obj) (w : Fin m → N.cycles 0) : Prop :=
  ∀ n : ℤ,
    (∀ z ∈ N.cycles n, ∃ r : Fin m → R.obj.carrier,
      (∀ i, r i ∈ R.obj.deg n ∧ R.obj.d (r i) = 0) ∧ ∑ i, r i • (w i).1 - z ∈ N.boundaries n) ∧
      ∀ r : Fin m → R.obj.carrier, (∀ i, r i ∈ R.obj.deg n ∧ R.obj.d (r i) = 0) →
        ∑ i, r i • (w i).1 ∈ N.boundaries n →
          ∀ i, ∃ b ∈ R.obj.deg (n + 1), R.obj.d b = r i

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [HopfAlgebra k H] (n : ℕ)

/-- The classifying prestack of `Gⁿ`, as points over animated algebras. -/
abbrev powerClassifying : Over (animatedAlgebras k) :=
  (ClassicalPrestack.classifying (powerGroup k H n)).animatedPoints

variable {k H n}

/-- The components of the spaces of a discrete algebra are the algebra. -/
def componentsAlgebraIso :
    (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙ AlgebraPresheaf.toAlgebra k ≅
      𝟭 (CommAlgCat.{u} k) :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents
      (fun A => (AlgebraPresheaf.IsProductPreserving k).isoMk
        ((animatedAlgebras.componentsPointsIso k).app A))
      (fun g => ObjectProperty.hom_ext _
        ((animatedAlgebras.componentsPointsIso k).hom.naturality g)) :
      (AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ≅ AlgebraPresheaf.toPresheaves k)
    (AlgebraPresheaf.toAlgebra k) ≪≫ AlgebraPresheaf.toAlgebraPointsIso k

variable [Algebra ℚ k] {Y : Prestack k} (η : powerClassifying k H n ⟶ Y.obj)

/-- A frame at a dg point: a trivial torsor with an edge from its image to the point. -/
structure TorsorFrame (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) : Type (u + 1) where
  /-- The trivial torsor, over an algebra. -/
  torsor : PowerTorsor k H n
  /-- The edge to the point. -/
  edge : SSet.Edge (η.left.app _ (ComposableArrows.mk₀ torsor)) y.1.1

variable {η}

omit [Algebra ℚ k] in
/-- The components of discrete algebras, as a map of nerves. -/
theorem ofAlgebraFunctor_piZero :
    animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k =
      nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
          AlgebraPresheaf.toAlgebra k) :=
  (congrArg (animatedAlgebras.ofAlgebraFunctor k ≫ ·) (piZero_eq k)).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k))
        (ofAlgebraFunctor_componentsModel k)).trans rfl))

omit [Algebra ℚ k] in
/-- The components of a map from the classifying prestack at a trivial torsor. -/
theorem piZero_torsor (o : PowerTorsor k H n) :
    ((Y.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌)
        (η.left.app _ (ComposableArrows.mk₀ o))).obj 0 =
      ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
          AlgebraPresheaf.toAlgebra k).obj o.base := by
  have h : η.left ≫ Y.proj ≫ animatedAlgebras.piZero k =
      (ClassicalPrestack.classifying (powerGroup k H n)).pointsProjection ≫
        nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
          (animatedAlgebras.isProductPreserving_componentsPoints k) ⋙
            AlgebraPresheaf.toAlgebra k) := by
    rw [← Category.assoc, ← ofAlgebraFunctor_piZero, ← Category.assoc]
    exact congrArg (· ≫ animatedAlgebras.piZero k) (Over.w η)
  have e := congrArg (fun z : ComposableArrows (CommAlgCat.{u} k) 0 => z.obj 0)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (ComposableArrows.mk₀ o))
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at e ⊢
  exact e

omit [Algebra ℚ k] in
/-- The components of the algebra of a dg point. -/
theorem piZero_dgPoint (y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ((Y.proj ≫ animatedAlgebras.piZero k).app (op ⦋0⦌) y.1.1).obj 0 =
      (animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0 :=
  congrArg (fun A : (animatedAlgebras k) _⦋0⦌ => (animatedAlgebras.piZeroChain A).obj 0) y.2

/-- The algebra of a frame maps to the components of the algebra of the point.

See more: standard textbooks -/
def TorsorFrame.toComponents {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (e : TorsorFrame η y) :
    e.torsor.base ⟶ (animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0 :=
  componentsAlgebraIso.inv.app e.torsor.base ≫
    eqToHom (piZero_torsor (η := η) e.torsor).symm ≫
      nerve.homEquiv (e.edge.map (Y.proj ≫ animatedAlgebras.piZero k)) ≫
        eqToHom (piZero_dgPoint y)

variable {E : (Prestack.QCoh Y : SSet.{u + 1}) _⦋0⦌} {M : SemifreeTuple k}

/-- The algebra of a frame acts on the homology of the module at the point through `c` if `c`
takes each element to the class of a cycle whose component is its image, whichever such cycle is
taken.

See more: standard textbooks
Convention: such a map exists and is the only one, components being homology classes of degree zero. -/
def TorsorFrame.IsScalars {y : (Prestack.dgPoints Y : SSet.{u + 1}) _⦋0⦌} (e : TorsorFrame η y)
    (hM : tupleOf ((Prestack.sectionMap Y E).app _ y) = M)
    (c : e.torsor.base →ₐ[k] ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology) : Prop :=
  ∀ r : e.torsor.base,
    let HasComponent : zeroCycles M.alg.1 → Prop := fun a =>
      (show (animatedAlgebras.piZeroChain ((toAnimated k).app _ y.1.2)).obj 0 from
        π₀.mk (componentPoint (a := ⟨1⟩)
          (MvPolynomial.aeval fun _ => tupleCycle E y hM a : MvPolynomial (Fin 1) k →ₐ[k] _))) =
        e.toComponents.hom r
    let class₀ : zeroCycles M.alg.1 → ((tensorForms M.alg.1).obj (op ⦋0⦌)).zeroHomology := fun a =>
      toZeroHomology _
        (((degreeZeroCycles (k := k)).map ((constIncl M.alg.1).app (op ⦋0⦌))).hom a)
    (∃ a, HasComponent a ∧ c r = class₀ a) ∧ ∀ a, HasComponent a → c r = class₀ a

/-- The extension of `φ` by the scalars `c`: it takes `r ⊗ v` to `c r • φ v`. -/
def scalarExtension {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
    {N : Type u} [AddCommGroup N] [Module A N] {W : Type u} [AddCommGroup W] [Module k W]
    (c : R →ₐ[k] A) (φ : W →+ N) (hφ : ∀ (a : k) v, φ (a • v) = algebraMap k A a • φ v) :
    R ⊗[k] W →+ N :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun r => AddMonoidHom.mk' (fun v => c r • φ v) fun v w => by
        rw [map_add, smul_add])
      fun r r' => AddMonoidHom.ext fun v => by
        simp [add_smul])
    fun a r v => by
      change c (a • r) • φ v = c r • φ (a • v)
      rw [hφ, map_smul, smul_smul, Algebra.smul_def, mul_comm]

end LanglandsStatement

end
