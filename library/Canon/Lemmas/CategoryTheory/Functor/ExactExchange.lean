import Canon.Lemmas.CategoryTheory.Functor.DerivedExchange
import Canon.Lemmas.CategoryTheory.Functor.RightDeformation
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Exchange maps of derived functors next to exact functors

Let `F : A ⥤ B` and `F' : A' ⥤ B'` have right derived functors and let `G : B ⥤ B'` and
`G' : A ⥤ A'` be exact. A map `F ⋙ G ⟶ G' ⋙ F'` induces a map of derived functors, invertible if
the given map is so on resolutions that are adapted to both functors.

## Main results

* `CategoryTheory.Functor.exactExchange`, `CategoryTheory.Functor.exactExchange_fac`
* `CategoryTheory.Functor.isIso_exactExchange`
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CategoryTheory.Functor

open Limits

/-- A natural map is invertible at an object. -/
structure IsIsoAt {C D : Type*} [Category* C] [Category* D] {S T : C ⥤ D} (τ : S ⟶ T) (K : C) :
    Prop where
  isIso : IsIso (τ.app K)

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [Abelian B'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory A'] [HasDerivedCategory B'] {F : A ⥤ B} {F' : A' ⥤ B'} {G : B ⥤ B'}
  {G' : A ⥤ A'} [F.Additive] [F'.Additive] [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
  {RF : DerivedCategory A ⥤ DerivedCategory B} {RF' : DerivedCategory A' ⥤ DerivedCategory B'}
  (η : F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF)
  (η' : F'.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶ DerivedCategory.Q ⋙ RF')
  [(RF ⋙ G.mapDerivedCategory).IsRightDerivedFunctor
    (whiskerRight η G.mapDerivedCategory ≫ (associator _ _ _).hom)
    (HomologicalComplex.quasiIso A (.up ℤ))] (b : F ⋙ G ⟶ G' ⋙ F')

/-- The map of derived functors induced by a map of functors, next to exact functors. -/
def exactExchange : RF ⋙ G.mapDerivedCategory ⟶ G'.mapDerivedCategory ⋙ RF' :=
  derivedExchange (HomologicalComplex.quasiIso A (.up ℤ)) η η' G'.mapDerivedCategoryFactors
    G.mapDerivedCategoryFactors (NatTrans.mapHomologicalComplex b (.up ℤ))

/-- The defining property of the exchange map. -/
lemma exactExchange_fac (K : CochainComplex A ℤ) :
    G.mapDerivedCategory.map (η.app K) ≫ (exactExchange η η' b).app (DerivedCategory.Q.obj K) =
      G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex b (.up ℤ)).app K) ≫
          η'.app ((G'.mapHomologicalComplex (.up ℤ)).obj K) ≫
            RF'.map (G'.mapDerivedCategoryFactors.inv.app K) :=
  derivedExchange_fac (HomologicalComplex.quasiIso A (.up ℤ)) η η' G'.mapDerivedCategoryFactors
    G.mapDerivedCategoryFactors (NatTrans.mapHomologicalComplex b (.up ℤ)) K

/-- The exchange map is invertible if the given map is so on resolutions adapted to both functors. -/
theorem isIso_exactExchange {ρ : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (a : 𝟭 _ ⟶ ρ)
    (ha : ∀ K, QuasiIso (a.app K)) (hη : ∀ K, IsIsoAt η (ρ.obj K))
    (hb : ∀ K, IsIsoAt (NatTrans.mapHomologicalComplex b (.up ℤ)) (ρ.obj K))
    (hη' : ∀ K, IsIsoAt η' ((G'.mapHomologicalComplex (.up ℤ)).obj (ρ.obj K))) :
    IsIso (exactExchange η η' b) := by
  have hρ (K : CochainComplex A ℤ) :
      IsIso ((exactExchange η η' b).app (DerivedCategory.Q.obj (ρ.obj K))) := by
    have := (hη K).isIso
    have := (hb K).isIso
    have := (hη' K).isIso
    exact isIso_derivedExchange_app _ η η' _ _ _ _
  have (M : DerivedCategory A) : IsIso ((exactExchange η η' b).app M) := by
    have := Localization.essSurj DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
    have := ha (DerivedCategory.Q.objPreimage M)
    exact (NatTrans.isIso_app_iff_of_iso _ ((DerivedCategory.Q.objObjPreimageIso M).symm ≪≫
      asIso (DerivedCategory.Q.map (a.app (DerivedCategory.Q.objPreimage M))))).2 (hρ _)
  exact NatIso.isIso_of_isIso_app _

/-- The map to a resolved functor is invertible where the functor inverts the resolution. -/
theorem isIsoAt_resolutionUnit {P : CochainComplex A ℤ ⥤ CochainComplex B ℤ}
    {ρ : CochainComplex A ℤ ⥤ CochainComplex A ℤ} (a : 𝟭 _ ⟶ ρ)
    [Localization.Lifting DerivedCategory.Q (HomologicalComplex.quasiIso A (.up ℤ))
      (ρ ⋙ P ⋙ DerivedCategory.Q) RF] (K : CochainComplex A ℤ) (h : QuasiIso (P.map (a.app K))) :
    IsIsoAt (resolutionUnit (L := DerivedCategory.Q) (F := P ⋙ DerivedCategory.Q)
      (HomologicalComplex.quasiIso A (.up ℤ)) a RF) K := by
  have : IsIso ((resolutionUnit (L := DerivedCategory.Q) (F := P ⋙ DerivedCategory.Q)
      (HomologicalComplex.quasiIso A (.up ℤ)) a RF).app K) := by
    rw [resolutionUnit_app, comp_map]
    infer_instance
  exact ⟨this⟩

end CategoryTheory.Functor
