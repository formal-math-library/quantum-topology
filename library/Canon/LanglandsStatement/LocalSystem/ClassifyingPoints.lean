import Canon.ClassicalLanglands.Curve
import Canon.Lemmas.LanglandsSpectral.LS.Proofs.FieldPointsOver

/-!
# Points of the stack of local systems as the bundles that they classify

A bundle with connection over a field `K` is classified by a map `X_dR × Spec K ⟶ pt/G`, that is, by
a point of the stack of local systems.

## Main definitions

* `LanglandsStatement.IsClassifyingPoints η e`: `e` sends each bundle to the point classifying it.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry InfinityCat
open InfinityCat.mappingFibration InfinityCat.LeftLocalization SSet.ArrowRetraction
open ClassicalLanglands LanglandsSpectral

namespace LanglandsStatement

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k}

/-- The map `e` *sends each bundle with connection over a field to the point of `Maps(X_dR, pt/G)`
that classifies it*.  Here `η` exhibits `BG` as `pt/G`, and a torsor is a point of `pt/G` by the map
`ψ` that extends `η` from the trivial torsors to all.  Let `A` be a bundle with connection over a
field `K`, and `x` a point of `X_dR` over an algebra `S` of finite type, which is a point of `X`
over the reduction of `S`.  The connection gives the fibre of `A` at `x`, a torsor over `K ⊗ S`, and
the value at `x` of the map `X_dR × Spec K ⟶ pt/G` that is the point `e A` is this torsor,
naturally in `A` and `x` (`IsClassifyingFamily`).

Convention: `f` is `e` with the fields as discrete animated algebras instead of constant simplicial ones, and `IsComparedFieldPoints` compares the two; `ρ` moves points of `X_dR` along maps of algebras. -/
def IsClassifyingPoints (η : classifyingPoints k H ⟶ BG.obj)
    (e : (nerve (fieldBundles X H).FullSubcategory : SSet.{u + 1}) ⟶
      Limits.pullback (localSystems X BG).proj (fieldConstants k)) : Prop :=
  ∃ (ψ : (ClassicalPrestack.torsors k H).animatedPoints ⟶ BG.obj)
    (ρ : arrowTriples (schemeDeRham X).obj.hom (𝟙 _) ⟶ (schemeDeRham X).obj.left)
    (hρ : ρ ≫ (schemeDeRham X).obj.hom = arrowTriples.hom (schemeDeRham X).obj.hom (𝟙 _))
    (f : Over.mk (nerveMap (propertyAlgebras (fieldBundles X H)) ≫
      animatedAlgebras.ofAlgebraFunctor k) ⟶ (localSystems X BG).obj),
    AreNaturallyEquivalentOver BG.obj.hom
        (ClassicalPrestack.animatedPointsMap (classifyingToTorsors k H) ≫ ψ).left η.left ∧
      constTriple (schemeDeRham X).obj.hom (𝟙 _) ≫ ρ =
        Limits.pullback.fst (schemeDeRham X).obj.hom (𝟙 _) ∧
      IsComparedFieldPoints ψ f e ∧
      IsClassifyingFamily (propertyAlgebras (fieldBundles X H)) (ReductionPoint.forget X) ψ ρ hρ
        (LanglandsStatement.classicalPointsMap X) (propertyTorsors (fieldBundles X H)) f

end LanglandsStatement

end
