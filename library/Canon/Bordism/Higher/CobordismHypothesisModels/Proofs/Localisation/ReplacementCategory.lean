import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.SimplicialCategory
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.LocalisedHom
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.Lemmas.InfinityCat.CoherentInverse
import Canon.Lemmas.InfinityCat.CoherentQuasicategory

/-!
# The simplicial category of cobar constructions

For a functor `U : A ⥤ (I ⥤ SSet)` whose values are diagrams of Kan complexes, the objects of `A`
with the natural maps of the cobar constructions of their values form a simplicial category with
Kan mapping objects.  Its coherent nerve is a quasicategory, and the map to it from the nerve of
`A` sends the maps that `U` turns into levelwise weak equivalences to invertible edges.

## Main definitions and results

* `CobordismGeneral.Models.ReplacedObj U`: the objects.
* `CobordismGeneral.Models.toCoherentNerve U`: the map from the nerve of `A`.
* `CobordismGeneral.Models.isInvertibleEdge_toCoherentNerve`.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat

namespace CobordismGeneral.Models

variable {A : Type (u + 1)} [Category.{v} A] {I : Type} [SmallCategory I]

/-- An object of `A`, seen through the cobar construction of its value. -/
structure ReplacedObj (U : A ⥤ I ⥤ SSet.{u}) : Type (u + 1) where
  /-- The object. -/
  obj : A

variable {U : A ⥤ I ⥤ SSet.{u}}

namespace ReplacedObj

/-- The cobar construction of the value. -/
def space (X : ReplacedObj U) : SpaceDiagram I :=
  ⟨Canon.InjectiveReplacement.obj (U.obj X.obj)⟩

instance : Category.{u} (ReplacedObj U) where
  Hom X Y := X.space ⟶ Y.space
  id X := 𝟙 X.space
  comp f g := f ≫ g

noncomputable instance : SimplicialCategory (ReplacedObj U) where
  Hom X Y := X.space ⟶[SSet.{u}] Y.space
  id X := eId SSet.{u} X.space
  comp X Y Z := eComp SSet.{u} X.space Y.space Z.space
  id_comp X Y := e_id_comp SSet.{u} X.space Y.space
  comp_id X Y := e_comp_id SSet.{u} X.space Y.space
  assoc W X Y Z := e_assoc SSet.{u} W.space X.space Y.space Z.space
  homEquiv {X Y} := eHomEquiv SSet.{u} (X := X.space) (Y := Y.space)
  homEquiv_id X := eHomEquiv_id SSet.{u} X.space
  homEquiv_comp {X Y Z} f g :=
    eHomEquiv_comp SSet.{u} (X := X.space) (Y := Y.space) (Z := Z.space) f g

/-- The simplicial functor to diagrams. -/
noncomputable def forget (U : A ⥤ I ⥤ SSet.{u}) :
    EnrichedFunctor SSet.{u} (ReplacedObj U) (SpaceDiagram I) where
  obj X := X.space
  map X Y := 𝟙 (X.space ⟶[SSet.{u}] Y.space)
  map_id X := Category.comp_id _
  map_comp X Y Z := by
    exact (Category.comp_id _).trans ((congrArg (· ≫ _)
      (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)).symm

/-- The mapping objects are Kan complexes. -/
theorem kanComplex (hU : IsKanSaturated U) (X Y : ReplacedObj U) :
    SSet.KanComplex (SimplicialCategory.sHom X Y) :=
  Canon.mapSpace.kanComplex (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan Y.obj))

end ReplacedObj

/-- The functor to the category of cobar constructions. -/
noncomputable def replace (U : A ⥤ I ⥤ SSet.{u}) : A ⥤ ReplacedObj U where
  obj a := ⟨a⟩
  map f := Canon.InjectiveReplacement.map (U.map f)
  map_id a := by
    change Canon.InjectiveReplacement.map (U.map (𝟙 a)) = 𝟙 _
    rw [U.map_id]
    exact Canon.InjectiveReplacement.map_id _
  map_comp f g := by
    change Canon.InjectiveReplacement.map (U.map (f ≫ g)) = _ ≫ _
    rw [U.map_comp]
    exact Canon.InjectiveReplacement.map_comp _ _

/-- The coherent nerve of the cobar constructions is a quasicategory. -/
theorem quasicategory_coherentNerve (hU : IsKanSaturated U) :
    SSet.Quasicategory (SimplicialNerve (ReplacedObj U)) :=
  have (X Y : ReplacedObj U) : SSet.KanComplex (SimplicialCategory.sHom X Y) :=
    ReplacedObj.kanComplex hU X Y
  inferInstance

/-- Maps in one component of the mapping object are joined by an edge. -/
theorem exists_edge_of_component (hU : IsKanSaturated U) {X Y : ReplacedObj U}
    (f g : X.space.diagram ⟶ Y.space.diagram)
    (h : SSet.π₀.mk (Canon.mapSpace.ofHom f) = SSet.π₀.mk (Canon.mapSpace.ofHom g)) :
    ∃ e : (SimplicialCategory.sHom X Y) _⦋1⦌,
      (SimplicialCategory.sHom X Y).δ 1 e = SimplicialCategory.homEquiv' X Y f ∧
        (SimplicialCategory.sHom X Y).δ 0 e = SimplicialCategory.homEquiv' X Y g := by
  have : SSet.KanComplex (Canon.mapSpace X.space.diagram Y.space.diagram) :=
    ReplacedObj.kanComplex hU X Y
  obtain ⟨E⟩ := Canon.nonempty_edge_of_π₀_mk_eq h
  exact ⟨E.edge, E.src_eq, E.tgt_eq⟩

/-- Maps of `A` that are levelwise weak equivalences have homotopy inverses in the simplicial
category of cobar constructions. -/
theorem exists_invStruct_replace (hU : IsKanSaturated U) {a b : A} (f : a ⟶ b)
    (hf : diagramEquivalences U f) :
    ∃ e : SSet.Edge (X := SimplicialNerve (ReplacedObj U))
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm ((replace U).obj a)))
        ((CoherentNerve.ofNerve _).app _ (nerveEquiv.symm ((replace U).obj b))),
      e.edge = (CoherentNerve.ofNerve _).app (op ⦋1⦌)
          (ComposableArrows.mk₁ ((replace U).map f)) ∧ Nonempty e.InvStruct := by
  have hW : ∀ j, Canon.IsWeakEquivalence
      ((Canon.InjectiveReplacement.map (U.map f)).app j) := fun j ↦
    (Bridge.isWeakEquivalence_iff _).2 (Bridge.isWeakEquivalence_obj_map hf j)
  obtain ⟨g, hfg, hgf⟩ := Canon.mapSpace.exists_inverse_of_precomp
    (Canon.InjectiveReplacement.map (U.map f))
    (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan a))
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hW
      (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan a)))
    (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise hW
      (Canon.InjectiveReplacement.isInjectivelyFibrant (hU.kan b)))
  obtain ⟨s, hs₁, hs₀⟩ := exists_edge_of_component hU (X := (replace U).obj a)
    (Y := (replace U).obj a) (𝟙 _) (Canon.InjectiveReplacement.map (U.map f) ≫ g) hfg.symm
  obtain ⟨t, ht₁, ht₀⟩ := exists_edge_of_component hU (X := (replace U).obj b)
    (Y := (replace U).obj b) (𝟙 _) (g ≫ Canon.InjectiveReplacement.map (U.map f)) hgf.symm
  exact CoherentNerve.exists_invStruct_of_homotopies ((replace U).map f) g s hs₁ hs₀ t ht₁ ht₀

/-- The map from the nerve of `A` to the coherent nerve of the cobar constructions. -/
noncomputable def toCoherentNerve {A : Type (u + 1)} [Category.{u} A] (U : A ⥤ I ⥤ SSet.{u}) :
    nerve A ⟶ SimplicialNerve (ReplacedObj U) :=
  nerveMap (replace U) ≫ CoherentNerve.ofNerve (ReplacedObj U)

/-- The map from the nerve inverts the levelwise weak equivalences. -/
theorem isInvertibleEdge_toCoherentNerve {A : Type (u + 1)} [Category.{u} A] {U : A ⥤ I ⥤ SSet.{u}}
    (hU : IsKanSaturated U) (e : (nerve A) _⦋1⦌)
    (he : diagramEquivalences U (e : ComposableArrows A 1).hom) :
    (SimplicialNerve (ReplacedObj U)).IsInvertibleEdge ((toCoherentNerve U).app _ e) := by
  obtain ⟨a, b, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨E, hE, ⟨hinv⟩⟩ := exists_invStruct_replace hU f he
  have h : (toCoherentNerve U).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = E.edge := by
    refine Eq.trans ?_ hE.symm
    refine congrArg ((CoherentNerve.ofNerve (ReplacedObj U)).app (op ⦋1⦌)) ?_
    exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  exact ⟨hinv.ofEq h.symm⟩

end CobordismGeneral.Models
