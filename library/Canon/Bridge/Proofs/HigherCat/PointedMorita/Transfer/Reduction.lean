import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.CubeCells
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Pointed.Existence
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.CompositeZigzags
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Duals
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Transfer.Final

/-!
# Pointed Morita categories from cubes and composite algebras

The pointed Morita category exists and is `n`-dualizable once uple Segal `Γ`-objects of composite
algebras in compatible pointed rows exist and, for every good symmetric monoidal quasicategory,
the homotopy fibres over the boundaries of cubes have adjoints for their cells of degree one.

## Main results

* `HigherCat.Bridge.exists_and_forall_isPointedMoritaGamma_of_cubes`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open Canon (MultiSimplex)

namespace HigherCat.Bridge

/-- Existence and dualizability of pointed Morita categories, from composite algebras in the
pointed rows and adjoints over the boundaries of cubes. -/
theorem exists_and_forall_isPointedMoritaGamma_of_cubes {n : ℕ} (hn : 1 ≤ n) {m : ℕ}
    (S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m))
    (hK : IsCompatibleWithColimitsGamma (nerve (DeltaCat.{u} 1)ᵒᵖ) S)
    (hY : ∀ (𝒱 𝒱' : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u})
      (π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}) (π' : 𝒱' ⟶ (Functor.const _).obj NFin.{u})
      (U : 𝒱' ⟶ 𝒱), IsRowPresentation π S →
      (∀ l, IsPointedObjects (π.app l) (π'.app l) (U.app l)) →
      IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π' →
      ∃ Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m),
        IsAlgRows π' n Y ∧ ∀ k, IsNUpleSegal (Y.obj k))
    (hcube : ∀ T : Canon.SymmetricMonoidalQuasicategory.{u},
      (∀ p, Canon.HasGoodEnRelativeTensorProducts (T.underlyingEn p)) →
        ∀ r k : ℕ, r + k = n → 2 ≤ k → ∀ x,
          AdmitsAdjointCells (((underlyingSegal (k + 1)).obj (fibre
            ((joinStage k (MultiSimplex.one r) cubeFacet cubeFacetMap).restriction
              ((T.gridDiagram (r + k)).obj (Canon.SegalGamma.mk 1))) x)).cells 1)) :
    (∃ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsPointedMoritaGamma S n Alg) ∧
      ∀ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m), IsPointedMoritaGamma S n Alg →
        IsSymmetricMonoidalComplete Alg ∧ IsKDualizable n Alg ∧
          ∀ x : (Alg.obj (1 : ℕ)).Obj, IsKDualizableObject n Alg x :=
  ⟨exists_isPointedMoritaGamma_of_algRows n S hK hY,
    fun _ hAlg => isKDualizable_of_isPointedMoritaGamma_of_moritaGamma hn
      (fun T hgood =>
        admitsAdjointCells_deloopingSpace_moritaGamma T hn (hgood n) (hasCompositeZigzags hn))
      (fun T hgood _ hj hjn =>
        admitsAdjointCells_underlyingSegal_moritaGamma_of_cubes T hn (hgood n)
          (hcube T hgood) hj hjn)
      hAlg⟩

end HigherCat.Bridge
