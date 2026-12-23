import Canon.CategoryTheory.Bicategory.Monoidal.Basic
import Canon.HigherFusion.FusionTwo.EndAssociatorNat
import Canon.Lemmas.HigherFusion.FusionTwo.EndMonoidal.AssociatorAxioms
import Canon.Lemmas.HigherFusion.FusionTwo.Module.ChangeInverse
import Canon.Lemmas.Bicategory.PointwiseEquivalence

/-!
# The associator of `End_C(M)`

Composition of linear module 2-functors is associative up to the adjoint equivalence with identity
components.

## Main definitions

* `HigherFusion.LinearModuleEnd.tensorAssociator`: composition with its associator.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace HigherFusion

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] (T : D × D ⥤ᵖ D)

/-- The unit constraint of the tensor bracketed to the right. -/
theorem tensorRightAssoc_mapId_hom (X : (D × D) × D) :
    ((tensorRightAssoc T).mapId X).hom =
      T.map₂ (f := 𝟙 X.1.1 ×ₘ T.map (𝟙 X.1.2 ×ₘ 𝟙 X.2))
          (g := 𝟙 X.1.1 ×ₘ 𝟙 (T.obj (X.1.2, X.2))) (𝟙 (𝟙 X.1.1) ×ₘ (T.mapId (X.1.2, X.2)).hom) ≫
        (T.mapId (X.1.1, T.obj (X.1.2, X.2))).hom := by
  let R := ((Pseudofunctor.id D).prod T).comp T
  let Y : D × (D × D) := (X.1.1, (X.1.2, X.2))
  have e : ((tensorRightAssoc T).mapId X).hom = R.map₂ (𝟙 (𝟙 Y)) ≫ (R.mapId Y).hom := rfl
  rw [e, R.map₂_id]
  exact Category.id_comp _

/-- The composition constraint of the tensor bracketed to the right. -/
theorem tensorRightAssoc_mapComp_hom {X Y Z : (D × D) × D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ((tensorRightAssoc T).mapComp f g).hom =
      T.map₂ (f := (f.1.1 ≫ g.1.1) ×ₘ T.map ((f.1.2 ≫ g.1.2) ×ₘ (f.2 ≫ g.2)))
          (g := (f.1.1 ≫ g.1.1) ×ₘ (T.map (f.1.2 ×ₘ f.2) ≫ T.map (g.1.2 ×ₘ g.2)))
          (𝟙 (f.1.1 ≫ g.1.1) ×ₘ (T.mapComp (f.1.2 ×ₘ f.2) (g.1.2 ×ₘ g.2)).hom) ≫
        (T.mapComp (f.1.1 ×ₘ T.map (f.1.2 ×ₘ f.2)) (g.1.1 ×ₘ T.map (g.1.2 ×ₘ g.2))).hom := by
  let R := ((Pseudofunctor.id D).prod T).comp T
  let u : ((X.1.1, (X.1.2, X.2)) : D × (D × D)) ⟶ (Y.1.1, (Y.1.2, Y.2)) :=
    f.1.1 ×ₘ (f.1.2 ×ₘ f.2)
  let v : ((Y.1.1, (Y.1.2, Y.2)) : D × (D × D)) ⟶ (Z.1.1, (Z.1.2, Z.2)) :=
    g.1.1 ×ₘ (g.1.2 ×ₘ g.2)
  have e : ((tensorRightAssoc T).mapComp f g).hom = R.map₂ (𝟙 (u ≫ v)) ≫ (R.mapComp u v).hom := rfl
  rw [e, R.map₂_id]
  exact Category.id_comp _

end HigherFusion

namespace HigherFusion.ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {A : ModuleTwoCategory MC M}
  (E F G : ModuleTwoFunctor A A)

/-- The identity is the composite of the associativity transformation and the opposite one. -/
def assocUnitIso : 𝟙 ((E.comp F).comp G) ≅
    (assocTransformation E F G : (E.comp F).comp G ⟶ E.comp (F.comp G)) ≫
      assocTransformationInv E F G :=
  isoMk
    (assocTransUnit E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor)
    fun c m => by
      rw [comp_comparison_hom, id_comparison]
      exact ChangeComparison.core_cancel (assocχIso E F G c m) (A.actIdIso c _) _
        (A.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
        (A.toActionData.mergeRight_id_left c _)
        (A.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id

/-- The identity is the composite of the opposite associativity transformation and the
associativity transformation. -/
def assocCounitIso :
    (assocTransformationInv E F G : E.comp (F.comp G) ⟶ (E.comp F).comp G) ≫
      assocTransformation E F G ≅ 𝟙 (E.comp (F.comp G)) :=
  (isoMk
    (assocTransCounit E.toPseudofunctor F.toPseudofunctor G.toPseudofunctor)
    fun c m => by
      rw [comp_comparison_hom, id_comparison]
      exact ChangeComparison.core_cancel (assocχIso E F G c m).symm (A.actIdIso c _) _
        (A.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom _
        (A.toActionData.mergeRight_id_left c _)
        (A.actHomIso (Iso.refl (𝟙 c)) (λ_ _)).hom_inv_id :
    𝟙 (E.comp (F.comp G)) ≅ assocTransformationInv E F G ≫ assocTransformation E F G).symm

end HigherFusion.ModuleTwoFunctor

namespace HigherFusion.LinearModuleEnd

open ModuleTwoFunctor

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)

/-- The associativity transformation between the two triple composites. -/
def assocHom : tensorLeftAssoc (tensor k A) ⟶ tensorRightAssoc (tensor k A) where
  app X := InducedBicategory.mkHom (assocTransformation X.1.1.1 X.1.2.1 X.2.1)
  naturality f := InducedBicategory.isoMk (assocNatIso f.1.1.hom f.1.2.hom f.2.hom)
  naturality_naturality η := InducedBicategory.hom₂_ext
    (Subtype.ext (assocTransNat_natural η.1.1.hom.1 η.1.2.hom.1 η.2.hom.1))
  naturality_id X := InducedBicategory.hom₂_ext (Subtype.ext (by
    rw [tensorRightAssoc_mapId_hom]
    refine Eq.trans ?_ ((assocTransNat_id X.1.1.1.toPseudofunctor X.1.2.1.toPseudofunctor
      X.2.1.toPseudofunctor).trans ?_)
    · refine Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_
      exact rfl
    · refine Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_
      exact rfl))
  naturality_comp f g := InducedBicategory.hom₂_ext (Subtype.ext (by
    rw [tensorRightAssoc_mapComp_hom]
    refine Eq.trans ?_ ((assocTransNat_comp f.1.1.hom.trans g.1.1.hom.trans f.1.2.hom.trans
      g.1.2.hom.trans f.2.hom.trans g.2.hom.trans).trans ?_)
    · refine Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_
      exact rfl
    · refine Pseudofunctor.StrongTrans.homCategory.ext fun m => ?_
      exact rfl))

/-- The associativity transformation is an equivalence. -/
theorem assocHom_isEquivalence : Bicategory.IsEquivalence (assocHom k A) :=
  Pseudofunctor.StrongTrans.isEquivalence_of_app _ fun X =>
    ⟨InducedBicategory.mkHom (assocTransformationInv X.1.1.1 X.1.2.1 X.2.1),
      ⟨InducedBicategory.isoMk (assocUnitIso X.1.1.1 X.1.2.1 X.2.1)⟩,
      ⟨InducedBicategory.isoMk (assocCounitIso X.1.1.1 X.1.2.1 X.2.1)⟩⟩

/-- Composition of linear module 2-functors with its associator: an adjoint equivalence from
`(FG)H` to `F(GH)`, pseudonatural in the three 2-functors, whose component transformations have
identity components.

Convention: composition is diagrammatic; the inverse of the associator is any inverse equivalence, unique up to isomorphism.
Original citation: Gurski, Coherence in three-dimensional category theory.
See more: Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 11.5.1 and Proposition
11.5.25 (associator of composition)
-/
noncomputable def tensorAssociator : TensorAssociator (LinearModuleEnd k A) where
  tensor := tensor k A
  associator := Bicategory.Equivalence.mkOfAdjointifyCounit
    (assocHom_isEquivalence k A).choose_spec.1.some
    (assocHom_isEquivalence k A).choose_spec.2.some

end HigherFusion.LinearModuleEnd
