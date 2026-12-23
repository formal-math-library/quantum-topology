import Canon.DerivedGeometry.IntegralTransforms.Proofs.RegularBimodule.TupleHomotopies
import Canon.InfinityCat.EnvelopingAlgebra.Commutative
import Canon.Lemmas.InfinityCat.CommutativeModules.Insertion

/-!
# The algebra of the constant tuples

The constant tuples of a perfect stack `X` over `S` are a commutative algebra in the modules over
the sheaves on `S`: the sheaves on `X`, linear over the sheaves on `S` by pullback.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.1.

## Main definitions

* `FurtherNotions.BimoduleTuples.constantAlgebra`: the algebra.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT FieldTheoryResults.SurfaceTFT

noncomputable section

namespace FurtherNotions.BimoduleTuples

/-- A section of a map to pointed finite sets is an algebra if it sends inert maps to coCartesian
edges. -/
theorem isOperadMap_of_section {T : SSet.{u}} {q : T ⟶ NFin.{u}} {F : NFin.{u} ⟶ T}
    (h : F ≫ q = 𝟙 _) (hc : ∀ {a b : FinPtd.{u}} (φ : a ⟶ b), FinPtd.IsInert φ →
      IsCoCartesianEdge q (F.app _ (nerve.edgeMk φ).edge)) : IsOperadMap (𝟙 NFin.{u}) q F := by
  refine ⟨h, fun e he => ?_⟩
  obtain ⟨a, b, φ, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨(congrArg NFin.IsInertEdge (ConcreteCategory.congr_hom (NatTrans.congr_app h _) _)).mpr
    he.1, hc φ he.1⟩

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))

/-- The constant tuples are a map of operads. -/
theorem isOperadMap_chains_everywhere (X : PerfectOver S) :
    IsOperadMap (𝟙 NFin.{u + 2}) (baseProj hS Φ hΦ hpure)
      (chains (everywhere X) ≫ tupleModules hS Φ hΦ hpure) := by
  have hp : tupleModules hS Φ hΦ hpure ≫ baseProj hS Φ hΦ hpure =
      spanDiagramsOver.forwardCorrespondences (quasicategory_sheaves (S := S)) ≫
        correspondencesProj S :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (moduleMap_proj hS Φ hΦ hpure))
  have h : (chains (everywhere X) ≫ tupleModules hS Φ hΦ hpure) ≫ baseProj hS Φ hΦ hpure = 𝟙 _ :=
    (Category.assoc _ _ _).trans ((congrArg (chains (everywhere X) ≫ ·) hp).trans rfl)
  refine isOperadMap_of_section h fun φ hφ => ?_
  refine (congrArg (IsCoCartesianEdge (baseProj hS Φ hΦ hpure)) ?_).mp
    (isCoCartesianEdge_tupleModules_of_pure hS Φ hΦ hpure ((everywhere X).map φ) hφ
      fun _ _ _ => (inferInstance : IsIso (𝟙 X)))
  exact congrArg ((tupleModules hS Φ hΦ hpure).app _) (ComposableArrows.ext₁ rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **The algebra of the constant tuples** of `X` in the modules over the sheaves on `S`. -/
def constantAlgebra (X : PerfectOver S) : (commutativeAlgebras (baseProj hS Φ hΦ hpure)) _⦋0⦌ :=
  algebraOfOperadMap (isOperadMap_chains_everywhere hS Φ hΦ hpure X)

end FurtherNotions.BimoduleTuples

end
