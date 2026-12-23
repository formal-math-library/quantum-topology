import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.NerveSpans
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.StringLabels

/-!
# Labels of strings: 2-morphisms

Labels on the strings of a diagram of categories make transformations the 2-morphisms between the
1-morphisms labelled by functors, with their two compositions.

## Main results

* `FurtherProofs.CatC.homMk_twoLabel_comp`, `FurtherProofs.CatC.bijective_homMk_twoLabel`:
  the classes of 2-morphisms.
* `FurtherProofs.CatC.exists_isEquivalentObj_oneLabel`: every 1-morphism has a label.
* `FurtherProofs.CatC.IsStringLabelling.exists_composition`: composition of functors.
-/

open CategoryTheory Bicategory HigherCat Simplicial Opposite HigherCat.NUpleSimplicialSpace
open HigherFusion
open TensorCat (IsHomotopyDiscrete)

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1}}
    {o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)}
    {L : ∀ A B : CatCObj, (A ⟶ B) ⥤ Strings ![o A, o B]}
    {t : CatCProducts → (column Q (2 : ℕ)).obj (op ⦋0⦌)}
    [Quiver.IsThin ((column Q (1 : ℕ)).obj (op ⦋0⦌))]

/-- The identity transformation labels the identity 2-morphism. -/
theorem homMk_twoLabel_id {A B : CatCObj} (F : A ⟶ B) :
    hoCat.homMk (twoLabel L (𝟙 F)) = 𝟙 (hoCat.mk (oneLabel L F)) :=
  homMk_objMap_eq_id (n := 0) (labelMap o A B)
    ((congrArg (fun f => hoCat.homMk (chainArrow f)) ((L A B).map_id F)).trans
      ((toHoCat (Cat.of (Strings ![o A, o B]))).map_id _))

/-- Composition of transformations is composition of 2-morphisms. -/
theorem homMk_twoLabel_comp {A B : CatCObj} {F G H : A ⟶ B} (η : F ⟶ G) (θ : G ⟶ H) :
    hoCat.homMk (twoLabel L η) ≫ hoCat.homMk (twoLabel L θ) =
      hoCat.homMk (twoLabel L (η ≫ θ)) :=
  homMk_objMap_comp (n := 0) (labelMap o A B)
    (((toHoCat (Cat.of (Strings ![o A, o B]))).map_comp _ _).symm.trans
      (congrArg (fun f => hoCat.homMk (chainArrow f)) ((L A B).map_comp η θ).symm))

/-- The classes of 2-morphisms are those of exactly one transformation. -/
theorem bijective_homMk_twoLabel (hd : ∀ x y : (column Q (1 : ℕ)).obj (op ⦋0⦌), (x ⟶ y) → x = y)
    {A B : CatCObj} [(L A B).IsEquivalence] (F G : A ⟶ B) :
    Function.Bijective fun η : F ⟶ G => hoCat.homMk (twoLabel L η) := by
  have : IsIso (labelMap o A B) := isIso_edgesMap hd (o A) (o B)
  have h := HoCatSanity.hoCat.map_comp_map_inv (labelMap o A B)
  have : (hoCat.map (labelMap o A B)).IsEquivalence := (CategoryTheory.Equivalence.mk _ _
    (eqToIso h.1.symm) (eqToIso h.2)).isEquivalence_functor
  rw [show (fun η : F ⟶ G => hoCat.homMk (twoLabel L η)) = (hoCat.map (labelMap o A B)).map ∘
    (fun f => hoCat.homMk (chainArrow f)) ∘ (L A B).map from
      funext fun η => (hoCat.map_map_homMk (labelMap o A B) _).symm]
  exact ((Functor.FullyFaithful.ofFullyFaithful _).map_bijective _ _).comp
    ((bijective_homMk_chainArrow _ _).comp
      ((Functor.FullyFaithful.ofFullyFaithful (L A B)).map_bijective F G))

/-- Every 1-morphism is equivalent to that of a functor. -/
theorem exists_isEquivalentObj_oneLabel
    (hd : ∀ x y : (column Q (1 : ℕ)).obj (op ⦋0⦌), (x ⟶ y) → x = y)
    {A B : CatCObj} [(L A B).IsEquivalence]
    (x : ((catCCells (nerveGamma Q)).homSpace (objLabel o A) (objLabel o B)).Obj) :
    ∃ F : A ⟶ B, IsEquivalentObj
      ((catCCells (nerveGamma Q)).homSpace (objLabel o A) (objLabel o B)) (oneLabel L F) x := by
  have : IsIso (labelMap o A B) := isIso_edgesMap hd (o A) (o B)
  obtain ⟨s, hs⟩ := chainVertex_surjective (objMap (inv (labelMap o A B)) x)
  refine ⟨(L A B).objPreimage s, ?_⟩
  have h := IsEquivalentObj.map (labelMap o A B)
    (isEquivalentObj_chainVertex_iff.2 ⟨(L A B).objObjPreimageIso s⟩)
  rw [hs] at h
  have h' : objMap (labelMap o A B) (objMap (inv (labelMap o A B)) x) = x :=
    congrArg (fun t => objMap t x) (IsIso.inv_hom_id (labelMap o A B))
  rw [h'] at h
  exact h

/-- The spaces of 2-morphisms are homotopy discrete. -/
theorem isHomotopyDiscrete_twoLabel
    (hd : ∀ x y : (column Q (1 : ℕ)).obj (op ⦋0⦌), (x ⟶ y) → x = y)
    {A B : CatCObj} (F G : A ⟶ B) :
    IsHomotopyDiscrete (((catCCells (nerveGamma Q)).homSpace (objLabel o A) (objLabel o B)).homSpace
      (oneLabel L F) (oneLabel L G)).core := by
  have : IsIso (labelMap o A B) := isIso_edgesMap hd (o A) (o B)
  exact isHomotopyDiscrete_objMap (isDwyerKanEquivalence_of_isIso (labelMap o A B))
    (isHomotopyDiscrete_core_homSpace_chainVertex _ _)

/-- The triangles of strings between labelled points, as composition witnesses. -/
def labelTriangles (o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)) (A B C : CatCObj) :
    chainNerve.obj (Cat.of (Strings ![o A, o B, o C])) ⟶
      (catCCells (nerveGamma Q)).compSpace (objLabel o A) (objLabel o B) (objLabel o C) :=
  trianglesMap (o A) (o B) (o C)

theorem labelTriangles_compFirst (A B C : CatCObj) :
    labelTriangles o A B C ≫
        (catCCells (nerveGamma Q)).compFirst (objLabel o A) (objLabel o B) (objLabel o C) =
      chainNerve.map (firstEdge (o A) (o B) (o C)).toCatHom ≫ labelMap o A B :=
  trianglesMap_compFirst (o A) (o B) (o C)

theorem labelTriangles_compSecond (A B C : CatCObj) :
    labelTriangles o A B C ≫
        (catCCells (nerveGamma Q)).compSecond (objLabel o A) (objLabel o B) (objLabel o C) =
      chainNerve.map (secondEdge (o A) (o B) (o C)).toCatHom ≫ labelMap o B C :=
  trianglesMap_compSecond (o A) (o B) (o C)

theorem labelTriangles_compComposite (A B C : CatCObj) :
    labelTriangles o A B C ≫
        (catCCells (nerveGamma Q)).compComposite (objLabel o A) (objLabel o B) (objLabel o C) =
      chainNerve.map (longEdge (o A) (o B) (o C)).toCatHom ≫ labelMap o A C :=
  trianglesMap_compComposite (o A) (o B) (o C)

/-- Composition of 1-morphisms is that of functors and horizontal composition. -/
theorem IsStringLabelling.exists_composition (h : IsStringLabelling Q o L t) (A B C : CatCObj) :
    ∃ (t : (A ⟶ B) × (B ⟶ C) →
        ((catCCells (nerveGamma Q)).compSpace (objLabel o A) (objLabel o B) (objLabel o C)).Obj)
      (a : ∀ p, (hoCat.map ((catCCells (nerveGamma Q)).compFirst _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (oneLabel L p.1))
      (b : ∀ p, (hoCat.map ((catCCells (nerveGamma Q)).compSecond _ _ _)).obj (hoCat.mk (t p)) ≅
        hoCat.mk (oneLabel L p.2))
      (c : ∀ p, (hoCat.map ((catCCells (nerveGamma Q)).compComposite _ _ _)).obj
        (hoCat.mk (t p)) ≅ hoCat.mk (oneLabel L (p.1 ≫ p.2))),
      ∀ {p q : (A ⟶ B) × (B ⟶ C)} (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2),
        ∃ u : hoCat.mk (t p) ⟶ hoCat.mk (t q),
          (hoCat.map ((catCCells (nerveGamma Q)).compFirst _ _ _)).map u ≫ (a q).hom =
              (a p).hom ≫ hoCat.homMk (twoLabel L η) ∧
            (hoCat.map ((catCCells (nerveGamma Q)).compSecond _ _ _)).map u ≫ (b q).hom =
              (b p).hom ≫ hoCat.homMk (twoLabel L θ) ∧
            (hoCat.map ((catCCells (nerveGamma Q)).compComposite _ _ _)).map u ≫ (c q).hom =
              (c p).hom ≫ hoCat.homMk (twoLabel L ((η ▷ p.2) ≫ (q.1 ◁ θ))) := by
  have key := (h.composition A B C).imp fun T => Exists.imp fun a => Exists.imp fun b =>
    Exists.imp fun c h {p q : (A ⟶ B) × (B ⟶ C)}
      (s : (p.1 ⟶ q.1) × (p.2 ⟶ q.2)) => h s.1 s.2
  exact (exists_span_chainNerve (labelTriangles o A B C) (labelMap o A B)
    (labelMap o B C) (labelMap o A C) (labelTriangles_compFirst A B C)
    (labelTriangles_compSecond A B C) (labelTriangles_compComposite A B C) key).imp fun t =>
      Exists.imp fun a => Exists.imp fun b => Exists.imp fun c h _ _ η θ => h (η, θ)

end FurtherProofs.CatC
