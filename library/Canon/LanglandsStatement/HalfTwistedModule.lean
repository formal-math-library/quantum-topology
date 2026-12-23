import Canon.DerivedGeometry.ExteriorProduct
import Canon.InfinityCat.ModuleTensorProduct
import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.TwistedCohomology

/-!
# Half-twisted D-modules as a module over complexes

Complexes, the sheaves on the point, act on the D-modules on the gerbe of square roots of a line
through pullback from the point, and preserve the half-twisted ones.

## Main definitions

* `LanglandsStatement.halfTwistedModule L`: the module of half-twisted D-modules.
* `LanglandsStatement.moduleObjectFamily q f`: the marked entry of an object of a module.
* `LanglandsStatement.IsVectLinear c`: a functor to complexes is linear over complexes.
* `LanglandsStatement.IsCompactlyCorepresented c`: a functor to complexes is corepresented by a
  compact object.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k]

section Object

variable {V B : SSet.{u}} (qB : B ⟶ NFin.{u}) (f : V ⟶ B)

/-- The marked entry of an object of the module of a monoidal functor, over the empty set of
acting points, as an object of the target. -/
def moduleObjectFamily :
    (fibre (functorModule.toBase qB f) (NMarked.pt.{u} 0) : SSet.{u}) ⟶ B :=
  (fibre (functorModule.toBase qB f) (NMarked.pt.{u} 0)).ι ≫ Limits.pullback.fst _ _ ≫
    selfModule.arrow qB ≫ arrowEnd B 0

end Object

variable [Algebra ℚ k] {X : ClassicalPrestack k} (L : StackLine X)

/-- The half-twisted D-modules as a module over complexes: the objects of the module of all
D-modules on the gerbe whose marked entry, the acting complexes being forgotten, is half-twisted.

See more: glc-i-construction-functor p.9
Convention: complexes are the sheaves on the point, acting by pullback and tensor product; the marked entry is read after the coCartesian edge that forgets the acting points. -/
def halfTwistedModule : (Prestack.sheafModule (squareRootGerbe L).deRham : SSet.{u + 1}).Subcomplex :=
  let Z := (squareRootGerbe L).deRham
  let q := Prestack.qcohProj Z
  let f := Prestack.pullback (Prestack.toPoint Z)
  InfinityCat.fullSubcomplex _ {w | ∀ (n : ℕ) (e : (Prestack.sheafModule Z : SSet.{u + 1}) _⦋1⦌),
    (functorModule.toBase q f).app _ e = (NMarked.forgetEdge Unit n).edge →
    IsCoCartesianEdge (functorModule.toBase q f) e →
    (Prestack.sheafModule Z : SSet.{u + 1}).δ 1 e = w →
    ∀ y : (fibre (functorModule.toBase q f) (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) _⦋0⦌,
      y.1 = (Prestack.sheafModule Z : SSet.{u + 1}).δ 0 e →
        ∃ F : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, F.1.1 = (moduleObjectFamily q f).app _ y}

/-- The structure map of the half-twisted D-modules, as a module, to the marked sets. -/
def halfTwistedModule.toBase : (halfTwistedModule L : SSet.{u + 1}) ⟶ NMarked.{u + 1} Unit :=
  (halfTwistedModule L).ι ≫ functorModule.toBase _ _

/-- The complexes that act. -/
def halfTwistedModule.toAlgebra :
    (halfTwistedModule L : SSet.{u + 1}) ⟶ Prestack.QCohTensor (Prestack.point k) :=
  (halfTwistedModule L).ι ≫ functorModule.toAlgebra _ _

variable {L}

/-- A functor from half-twisted D-modules to complexes is linear over complexes: it underlies a
linear functor of modules that preserves colimits.

See more: glc-i-construction-functor p.12
Convention: the two functors are compared on objects with no acting complexes, on which they agree up to natural equivalence. -/
def IsVectLinear
    (c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)) : Prop :=
  ∃ Λ : (halfTwistedModule L : SSet.{u + 1}) ⟶ selfModule (Prestack.qcohProj (Prestack.point k)),
    IsCocontinuousModuleFunctor.{u} (halfTwistedModule.toBase L) (halfTwistedModule.toAlgebra L)
        (selfModule.toBase _) (selfModule.toAlgebra _) Λ ∧
      ∃ (h : Λ ≫ selfModule.toBase _ = halfTwistedModule.toBase L)
        (o : (fibre (halfTwistedModule.toBase L) (NMarked.pt.{u + 1} 0) : SSet.{u + 1}) ⟶
          halfTwisted L),
        o ≫ (halfTwisted L).ι ≫ (Prestack.QCoh _).ι =
            (fibre (halfTwistedModule.toBase L) (NMarked.pt.{u + 1} 0)).ι ≫
              (halfTwistedModule L).ι ≫ Limits.pullback.fst _ _ ≫ selfModule.arrow _ ≫
                arrowEnd _ 0 ∧
          AreNaturallyEquivalent
            (fibreMap Λ h (NMarked.pt.{u + 1} 0) ≫ (fibre _ (NMarked.pt.{u + 1} 0)).ι ≫
              selfModule.arrow _ ≫ arrowEnd _ 0)
            (o ≫ c ≫ (Prestack.QCoh _).ι)

/-- A functor from half-twisted D-modules to complexes is corepresented by a compact object `A`:
it is right adjoint to the functor that tensors `A` with complexes.

See more: glc-i-construction-functor p.12
Convention: this is corepresentability enriched in complexes, the right adjoint of tensoring with A being the complex of maps out of A. -/
def IsCompactlyCorepresented
    (c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)) : Prop :=
  ∃ (A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌)
    (Ψ : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) ⟶ halfTwisted L),
    SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} A ∧
      IsTensorWith A.1
        (Prestack.underlyingPullback (Prestack.toPoint (squareRootGerbe L).deRham))
        (Ψ ≫ (halfTwisted L).ι) ∧
      IsRightAdjointOn Ψ (𝟙 _) c

end LanglandsStatement

end
