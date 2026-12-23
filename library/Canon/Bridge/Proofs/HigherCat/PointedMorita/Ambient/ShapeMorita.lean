import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.RestrictComposite
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.SectionFamilies
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.ReversalNatural
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.LevelInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.ParameterValue
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.FamilyStable

/-!
# Restriction of composite algebras along maps of shapes

For a symmetric monoidal quasicategory with good relative tensor products, restriction along a map
of shapes carries families of composite algebras of algebras of a shape to such families, so it
induces maps of their spaces, natural in finite pointed sets and in the indices.  Along a
monomorphism of shapes these maps are Kan fibrations of Kan complexes at every index.

## Main definitions

* `Canon.moritaFamilyIso`
* `Canon.SymmetricMonoidalQuasicategory.shapeMoritaMap`

## Main results

* `Canon.SymmetricMonoidalQuasicategory.fibration_shapeMoritaMap`
* `Canon.SymmetricMonoidalQuasicategory.kanComplex_moritaGamma_shapeAlgebras`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

open MultiSimplex

variable {n : ℕ} {J : Type} [SmallCategory J] {F : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} {j : J}

/-- Where composite algebras stay composite along the maps of parameters, the space of composite
algebras at an index is that of families of levels. -/
noncomputable def moritaFamilyIso (h : HasStableFamilies F j) (v : MultiSimplex (n + 1)) :
    (moritaSpace F).obj (j, op v) ≅ NerveSection.familySpace
      (levelProjection ((firstIndices n).obj v) (v (Fin.last n))) (F.obj j)
      IsStablyCompositeLevel :=
  NatIso.ofComponents
    (fun q ↦
      { hom := ↾fun s ↦ ⟨s.1.pullback (toMoritaDomain v q.unop),
          (isMoritaFamily_iff_isFamily s.1).1 s.2.toConst⟩
        inv := ↾fun t ↦ ⟨t.1.pullback (ofMoritaDomain v q.unop),
          h _ ((isMoritaFamily_iff_isFamily _).2 t.2)⟩
        hom_inv_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
        inv_hom_id := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl })
    fun {q q'} a ↦ by
      refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      refine Subtype.ext (NerveSection.ext (funext fun m ↦ funext fun x ↦ ?_))
      show ((F.map (𝟙 j)).app _).app m (s.1.app _) = _
      rw [F.map_id]
      refine eq_of_heq (NerveSection.app_heq s.1 (Prod.ext ?_ (Prod.ext ?_ ?_)))
      · show (x.1.1 ⋙ (Over.map (𝟙 _)).op) = x.1.1
        rw [Over.mapId_eq]
        rfl
      · exact SSet.stdSimplex.objEquiv.injective
          (Category.comp_id (SSet.stdSimplex.objEquiv x.1.2))
      · rfl

/-- A map of spaces of composite algebras is a map of spaces of families of levels. -/
theorem moritaSpaceMap_moritaFamilyIso {G : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (β : F ⟶ G)
    (h : ∀ ⦃j : J⦄ ⦃v : MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : NerveSection (moritaProjection v q) (F.obj j)), IsMoritaFamily F s →
        IsMoritaFamily G (s.push (β.app j)))
    (hF : HasStableFamilies F j) (hG : HasStableFamilies G j) (v : MultiSimplex (n + 1))
    (hP : ∀ t : NerveSection (levelProjection ((firstIndices n).obj v) (v (Fin.last n))) (F.obj j),
      IsStablyCompositeLevel t → IsStablyCompositeLevel (t.push (β.app j))) :
    (moritaSpaceMap β h).app (j, op v) ≫ (moritaFamilyIso hG v).hom =
      (moritaFamilyIso hF v).hom ≫ NerveSection.pushFamily (β.app j) hP :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

/-- A map of spaces of composite algebras which is a fibration of spaces of families of levels is
a fibration. -/
theorem fibration_moritaSpaceMap {G : J ⥤ (MultiSimplex n)ᵒᵖ ⥤ SSet.{u}} (β : F ⟶ G)
    (h : ∀ ⦃j : J⦄ ⦃v : MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
      (s : NerveSection (moritaProjection v q) (F.obj j)), IsMoritaFamily F s →
        IsMoritaFamily G (s.push (β.app j)))
    (hF : HasStableFamilies F j) (hG : HasStableFamilies G j) (v : MultiSimplex (n + 1))
    (hP : ∀ t : NerveSection (levelProjection ((firstIndices n).obj v) (v (Fin.last n))) (F.obj j),
      IsStablyCompositeLevel t → IsStablyCompositeLevel (t.push (β.app j)))
    (hfib : Fibration (NerveSection.pushFamily (β.app j) hP)) :
    Fibration ((moritaSpaceMap β h).app (j, op v)) := by
  rw [fibration_iff] at hfib ⊢
  exact ((fibrations SSet.{u}).arrow_mk_iso_iff (Arrow.isoMk (moritaFamilyIso hF v)
    (moritaFamilyIso hG v) (moritaSpaceMap_moritaFamilyIso β h hF hG v hP).symm)).2 hfib

/-- The spaces of composite algebras are Kan complexes where composite algebras stay composite
along the maps of parameters. -/
theorem kanComplex_moritaSpace (hF : ∀ c, SSet.Quasicategory ((F.obj j).obj c))
    (h : HasStableFamilies F j) (v : MultiSimplex (n + 1)) :
    SSet.KanComplex ((moritaSpace F).obj (j, op v)) :=
  have := kanComplex_levelFamilySpace hF ((firstIndices n).obj v) (v (Fin.last n))
  isFibrant_of_fibration (moritaFamilyIso h v).hom

namespace SymmetricMonoidalQuasicategory

open NerveSection
open SegalGamma (gridsAt)

variable (S : SymmetricMonoidalQuasicategory.{u}) {r : ℕ} {X X' X'' : SSet.{0}}
  (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn 1)) (hn : 1 ≤ n)

include hgood hn

variable {p : X ⟶ nerve (MultiSimplex r)ᵒᵖ}

/-- Restriction along a map of shapes keeps stably composite algebras. -/
theorem isStablyComposite_push_shapeRestrict (φ : X' ⟶ X) {j : SegalGamma} {k : MultiSimplex n}
    {s : NerveSection (nerveMap (Over.forget k).op) (((S.shapeAlgebras p).gridDiagram n).obj j)}
    (hs : s.IsStablyComposite) :
    (s.push (Functor.whiskerLeft (gridsAt n j) (S.shapeRestrict p φ))).IsStablyComposite :=
  ⟨fun e h he ↦ SSet.isEquivalenceEdge_mk'_app (hs.1 e h he) _, fun _ h ↦
    S.isCompositeAlgebra_push_shapeRestrict hn (S.hasGoodEnRelativeTensorProducts_of_one hgood n)
      (s := s.pullback (nerveMap (Over.map h).op))
      (fun e _ he ↦ hs.1 (e ⋙ (Over.map h).op) (isStronglyCocartesian_forget_op _ _) he) φ
      (hs.2 h)⟩

/-- Restriction along a map of shapes keeps families of composite algebras. -/
theorem isMoritaFamily_push_shapeRestrict (φ : X' ⟶ X) ⦃j : SegalGamma⦄
    ⦃v : MultiSimplex (n + 1)⦄ ⦃q : SimplexCategory⦄
    (s : NerveSection (moritaProjection v q) (((S.shapeAlgebras p).gridDiagram n).obj j))
    (hs : IsMoritaFamily ((S.shapeAlgebras p).gridDiagram n) s) :
    IsMoritaFamily ((S.shapeAlgebras (φ ≫ p)).gridDiagram n)
      (s.push ((gridDiagramMap (S.shapeAlgebras p) (S.shapeAlgebras (φ ≫ p))
        (S.shapeRestrict p φ) n).app j)) := by
  refine ⟨fun i r e h he ↦ SSet.isEquivalenceEdge_mk'_app (hs.1 i r e h he) _,
    fun e ha hb ↦ SSet.isEquivalenceEdge_mk'_app (hs.2.1 e ha hb) _, fun j' f v' g i r ↦ ?_⟩
  rw [NerveSection.transport_push]
  exact S.isCompositeAlgebra_push_shapeRestrict hn
    (S.hasGoodEnRelativeTensorProducts_of_one hgood n) ((hs.transport f g (𝟙 q)).1 i r) φ
    (hs.2.2 f g i r)

variable (p n) in
/-- Restriction of composite algebras along a map of shapes. -/
noncomputable def shapeMoritaMap (φ : X' ⟶ X) :
    (S.shapeAlgebras p).moritaGamma n ⟶ (S.shapeAlgebras (φ ≫ p)).moritaGamma n :=
  moritaSpaceMap (gridDiagramMap (S.shapeAlgebras p) (S.shapeAlgebras (φ ≫ p))
    (S.shapeRestrict p φ) n) (S.isMoritaFamily_push_shapeRestrict hgood hn φ)

/-- Restrictions along composable maps of shapes compose. -/
theorem shapeMoritaMap_comp (φ : X' ⟶ X) (ψ : X'' ⟶ X') :
    S.shapeMoritaMap n hgood hn p φ ≫ S.shapeMoritaMap n hgood hn (φ ≫ p) ψ =
      S.shapeMoritaMap n hgood hn p (ψ ≫ φ) :=
  rfl

/-- Algebras of a shape have stable families of composite algebras. -/
theorem hasStableFamilies_shapeAlgebras (j : SegalGamma) :
    HasStableFamilies ((S.shapeAlgebras p).gridDiagram n) j :=
  (S.shapeAlgebras p).hasStableFamilies_gridDiagram_of_good hn
    (S.hasGoodEnRelativeTensorProducts_shapeAlgebras hgood p n) j

/-- The spaces of composite algebras of algebras of a shape are Kan complexes. -/
theorem kanComplex_moritaGamma_shapeAlgebras (x : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) :
    SSet.KanComplex (((S.shapeAlgebras p).moritaGamma n).obj x) :=
  kanComplex_moritaSpace (fun _ ↦ (S.shapeAlgebras p).isQuasicategory _)
    (S.hasStableFamilies_shapeAlgebras hgood hn x.1) x.2.unop

/-- Restriction along a monomorphism of shapes is a Kan fibration of spaces of composite
algebras at every index. -/
theorem fibration_shapeMoritaMap (φ : X' ⟶ X) [Mono φ]
    (x : SegalGamma × (MultiSimplex (n + 1))ᵒᵖ) :
    Fibration ((S.shapeMoritaMap n hgood hn p φ).app x) := by
  obtain ⟨j, ⟨v⟩⟩ := x
  have hP : ∀ t : NerveSection (levelProjection ((firstIndices n).obj v) (v (Fin.last n)))
      (((S.shapeAlgebras p).gridDiagram n).obj j), IsStablyCompositeLevel t →
        IsStablyCompositeLevel (t.push (sectionRestrict p (gridsAt n j ⋙ S.gridDiagram r) φ
          fun _ he ↦ app_mem_inertEdges p φ he)) :=
    fun _ hs i ↦ S.isStablyComposite_push_shapeRestrict hgood hn φ (hs i)
  have hfib : Fibration (pushFamily (sectionRestrict p (gridsAt n j ⋙ S.gridDiagram r) φ
      fun _ he ↦ app_mem_inertEdges p φ he) hP) :=
    fibration_pushFamily_sectionRestrict (F := gridsAt n j ⋙ S.gridDiagram r)
      (fun _ _ ↦ S.isQuasicategory _) φ (fun _ he ↦ app_mem_inertEdges p φ he) _
      fun t ht ↦ isStablyCompositeLevel_invariant (fun _ ↦ (S.shapeAlgebras p).isQuasicategory _)
        t ht
  exact fibration_moritaSpaceMap (gridDiagramMap (S.shapeAlgebras p) (S.shapeAlgebras (φ ≫ p))
    (S.shapeRestrict p φ) n) (S.isMoritaFamily_push_shapeRestrict hgood hn φ)
    (S.hasStableFamilies_shapeAlgebras hgood hn j) (S.hasStableFamilies_shapeAlgebras hgood hn j)
    v hP hfib

end SymmetricMonoidalQuasicategory

end Canon
