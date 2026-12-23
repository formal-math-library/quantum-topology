import Canon.HigherFusion.Condensation.Envelope
import Canon.Lemmas.HigherFusion.Condensation.CellShapeLocal
import Canon.Lemmas.HigherFusion.Condensation.CellsYoneda

/-!
# Functors out of the free cells

Composition with a map of targets on the spaces of maps out of a functor of shapes, and its
compatibility with the strict maps that simplices classify.

## Main definitions

* `HigherFusion.Condensation.mapsFromPostcomp A f`: composition with `f`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {N n : ℕ}

/-- Composition with a map of targets, on the spaces of maps out of a functor of shapes. -/
def mapsFromPostcomp (A : (Fin N → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} N)
    {C D : NUpleSimplicialSpace.{u} N} (f : C ⟶ D) : mapsFrom A C ⟶ mapsFrom A D where
  app K := coherentNat.postcomp (A.obj K.unop) f
  naturality _ _ φ := (coherentNat.precomp_postcomp (A.map φ.unop) f).symm

/-- Restrictions along composable maps of shapes compose. -/
theorem mapsFromPrecomp_comp {A B E : (Fin N → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} N}
    (α : A ⟶ B) (β : B ⟶ E) (C : NUpleSimplicialSpace.{u} N) :
    mapsFromPrecomp (α ≫ β) C = mapsFromPrecomp β C ≫ mapsFromPrecomp α C := by
  ext K : 2
  exact coherentNat.precomp_comp _ _ _

/-- Restriction commutes with composition. -/
theorem mapsFromPrecomp_postcomp {A B : (Fin N → SimplexCategory) ⥤ NUpleSimplicialSpace.{u} N}
    (α : A ⟶ B) {C D : NUpleSimplicialSpace.{u} N} (f : C ⟶ D) :
    mapsFromPostcomp B f ≫ mapsFromPrecomp α D = mapsFromPrecomp α C ≫ mapsFromPostcomp A f := by
  ext K : 2
  exact coherentNat.precomp_postcomp _ _

/-- Classifying a simplex commutes with maps. -/
theorem toMapsFromCells_naturality {C D : NUpleSimplicialSpace.{u} N} (f : C ⟶ D) :
    f ≫ toMapsFromCells D = toMapsFromCells C ≫ mapsFromPostcomp _ f := by
  ext K L y
  refine Subtype.ext (funext fun m => funext fun σ => ?_)
  ext J p
  obtain ⟨p, t, l⟩ := p
  change (D.map ((p : ULift.{u} (σ.left.unop ⟶ K.unop)).down.op ≫ σ.hom)).app J
      ((SSet.yonedaEquiv.symm ((f.app K).app L y)).app J l) =
    (f.app _).app J ((C.map ((p : ULift.{u} (σ.left.unop ⟶ K.unop)).down.op ≫ σ.hom)).app J
      ((SSet.yonedaEquiv.symm y).app J l))
  rw [← SSet.yonedaEquiv_symm_comp, NatTrans.comp_app_apply]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality
    ((p : ULift.{u} (σ.left.unop ⟶ K.unop)).down.op ≫ σ.hom)) J)
    ((SSet.yonedaEquiv.symm y).app J l)).symm

end HigherFusion.Condensation
