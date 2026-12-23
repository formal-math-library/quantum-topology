import Canon.AlgebraicGeometry.EtaleCohomology.Cohomology
import Canon.Lemmas.ComplementaryLemmas.EtaleAction.Restriction

/-!
# The pullback on étale cohomology with constant coefficients

For an isomorphism `φ : X ⟶ Y` of schemes and an abelian group `A`, restriction along `φ` is an
exact functor of étale sheaves that takes the constant sheaf `A` on `Y` to that on `X`. So it gives
maps `Hʳ(Y, A) → Hʳ(X, A)`.

## Main definitions

* `ComplementaryLemmas.EtaleAction.constantMap`: the maps `Hʳ(Y, A) → Hʳ(X, A)`.

## Main results

* `ComplementaryLemmas.EtaleAction.constantMap_id_app`, `ComplementaryLemmas.EtaleAction.constantMap_comp_app`:
  they respect identities and composition.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

noncomputable section

namespace ComplementaryLemmas.EtaleAction

variable {X Y Z : Scheme.{u}} (φ : X ⟶ Y) [IsIso φ] (r : ℕ)

/-- Global sections. -/
abbrev sections (X : Scheme.{u}) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙
    (CategoryTheory.evaluation _ AddCommGrpCat.{u}).obj (op (Etale.mk (𝟙 X)))

/-- The morphism `φ` between the étale `Y`-schemes `X` and `Y`. -/
def etaleHom : φ.etaleCompose.obj (Etale.mk (𝟙 X)) ⟶ Etale.mk (𝟙 Y) :=
  MorphismProperty.Over.homMk φ (by
    change φ ≫ 𝟙 Y = 𝟙 X ≫ φ
    simp) trivial

/-- The pullback of global sections: `F(Y) → F(X) = (φ^*F)(X)`. -/
def sectionsMap : sections Y ⟶ restrict φ ⋙ sections X where
  app F := F.obj.map (etaleHom φ).op
  naturality _ _ f := (f.hom.naturality _).symm

/-- The restriction of a constant sheaf is constant. -/
def constantIso : constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙ restrict φ ≅
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} :=
  Functor.isoWhiskerLeft (Functor.const _)
    (φ.etaleCompose.pushforwardContinuousSheafificationCompatibility AddCommGrpCat.{u}
      X.smallEtaleTopology Y.smallEtaleTopology).symm

/-- The pullback `Hʳ(Y, A) → Hʳ(X, A)` with constant coefficients `A`. -/
def constantMap : constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u} ⋙ Y.etaleCohomology r ⟶
    constantSheaf X.smallEtaleTopology AddCommGrpCat.{u} ⋙ X.etaleCohomology r :=
  coefficientMap (restrict φ) (sectionsMap φ) r (constantIso φ).hom

theorem toSheafify_constantIso_inv (A : AddCommGrpCat.{u}) :
    toSheafify X.smallEtaleTopology ((Functor.const _).obj A) ≫ ((constantIso φ).inv.app A).hom =
      Functor.whiskerLeft φ.etaleCompose.op
        (toSheafify Y.smallEtaleTopology ((Functor.const _).obj A)) :=
  φ.etaleCompose.toSheafify_pullbackSheafificationCompatibility AddCommGrpCat.{u}
    X.smallEtaleTopology Y.smallEtaleTopology ((Functor.const _).obj A)

theorem constantIso_id_inv_app (A : AddCommGrpCat.{u}) : (constantIso (𝟙 X)).inv.app A =
    restrictId.inv.app ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A) := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ ((restrict (𝟙 X)).obj
    ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{u}).obj A)).property ?_)
  refine (toSheafify_constantIso_inv (𝟙 X) A).trans ?_
  ext V : 2
  exact (Category.id_comp _).symm.trans
    ((toSheafify X.smallEtaleTopology ((Functor.const _).obj A)).naturality
      (etaleComposeId.hom.app V.unop).op)

theorem constantMap_id_app (A : AddCommGrpCat.{u}) : (constantMap (𝟙 X) r).app A = 𝟙 _ := by
  refine coefficientMap_app_of_id r restrictId.inv (sectionsMap (𝟙 X)) (fun F ↦ ?_) _ A ?_
  · change F.obj.map _ = F.obj.map _
    exact congrArg (fun f ↦ F.obj.map (Quiver.Hom.op f)) (MorphismProperty.Over.Hom.ext rfl)
  · rw [← constantIso_id_inv_app]
    exact (constantIso (𝟙 X)).inv_hom_id_app A

theorem constantIso_comp_inv_app (ψ : Y ⟶ Z) [IsIso ψ] (A : AddCommGrpCat.{u}) :
    (constantIso φ).inv.app A ≫ (restrict φ).map ((constantIso ψ).inv.app A) ≫
      (restrictComp φ ψ).hom.app ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj A) =
        (constantIso (φ ≫ ψ)).inv.app A := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ ((restrict (φ ≫ ψ)).obj
    ((constantSheaf Z.smallEtaleTopology AddCommGrpCat.{u}).obj A)).property ?_)
  refine Eq.trans ?_ (toSheafify_constantIso_inv (φ ≫ ψ) A).symm
  ext V : 2
  have h1 := NatTrans.congr_app (toSheafify_constantIso_inv φ A) V
  have h2 := NatTrans.congr_app (toSheafify_constantIso_inv ψ A) (φ.etaleCompose.op.obj V)
  have h3 := (toSheafify Z.smallEtaleTopology ((Functor.const _).obj A)).naturality
    ((etaleComposeComp φ ψ).inv.app V.unop).op
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h2).trans ?_)
  exact h3.symm.trans (Category.id_comp _)

theorem constantMap_comp_app (ψ : Y ⟶ Z) [IsIso ψ] (A : AddCommGrpCat.{u}) :
    (constantMap (φ ≫ ψ) r).app A = (constantMap ψ r).app A ≫ (constantMap φ r).app A := by
  refine coefficientMap_comp_app (restrict ψ) (sectionsMap ψ) r (sectionsMap φ)
    (restrictComp φ ψ).hom (sectionsMap (φ ≫ ψ)) (fun F ↦ ?_) _ _ _ A ?_
  · change F.obj.map _ = F.obj.map _ ≫ F.obj.map _ ≫ F.obj.map _
    rw [← F.obj.map_comp, ← F.obj.map_comp]
    refine congrArg (fun f ↦ F.obj.map (Quiver.Hom.op f)) (MorphismProperty.Over.Hom.ext ?_)
    change φ ≫ ψ = (𝟙 _ ≫ φ) ≫ ψ
    simp
  · have h := (constantIso (φ ≫ ψ)).inv_hom_id_app A
    rw [← constantIso_comp_inv_app φ ψ A, Category.assoc, Category.assoc] at h
    exact ((Iso.inv_comp_eq ((restrict φ).mapIso ((constantIso ψ).app A))).1
      ((Iso.inv_comp_eq ((constantIso φ).app A)).1 h)).trans
        (congrArg (_ ≫ ·) (Category.comp_id _))

end ComplementaryLemmas.EtaleAction
