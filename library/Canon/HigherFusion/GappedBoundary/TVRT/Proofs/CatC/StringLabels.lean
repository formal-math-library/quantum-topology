import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Nerve
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Segal
import Canon.Lemmas.FurtherProofs.CatC.Labels

/-!
# Labels of strings

Labels on the cells of the space of a diagram of strings are labels on the strings themselves:
categories label points, and the categories of functors between them are those of the strings with
given ends.

## Main definitions

* `FurtherProofs.CatC.IsStringLabelling Q o L t`: labels on the strings of a diagram.
* `FurtherProofs.CatC.objLabel`, `oneLabel`, `twoLabel`: the cells with these labels.
-/

open CategoryTheory Bicategory HigherCat Simplicial Opposite
open BraidedDualizability.BrTensModel.Universe HigherCat.NUpleSimplicialSpace HigherFusion
open TensorCat (foldMorphism swapMorphism)

noncomputable section

namespace FurtherProofs.CatC

variable (Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{1, 1})

/-- Change of the finite pointed set. -/
abbrev columnMap {m m' : SegalGamma} (f : m ⟶ m') (b : SimplexCategoryᵒᵖ) :
    (column Q m).obj b ⥤ (column Q m').obj b :=
  (((Functor.curry.obj Q).map f).app b).toFunctor

/-- Labels make the strings of `Q` the cells of `Cat_ℂ`: a point `o A` for every category `A`, the
functors from `A` to `B` as the strings from `o A` to `o B`, and for every product `E` of `A` and
`B` a point over `⟨2⟩` whose three images are `o A`, `o B` and `o E`. -/
structure IsStringLabelling (o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌))
    (L : ∀ A B : CatCObj, (A ⟶ B) ⥤ Strings ![o A, o B])
    (t : CatCProducts → (column Q (2 : ℕ)).obj (op ⦋0⦌)) : Prop where
  /-- Strings between labelled points are functors, their morphisms transformations. -/
  isEquivalence (A B : CatCObj) : (L A B).IsEquivalence
  /-- Identities label degenerate strings. -/
  one_id (A : CatCObj) : Nonempty (((L A A).obj (𝟙 A)).obj ≅
    (restrictFunctor (column Q (1 : ℕ)) (SimplexCategory.σ 0)).obj (o A))
  /-- Composition of strings is composition of functors, naturally. -/
  composition (A B C : CatCObj) :
    ∃ (T : (A ⟶ B) × (B ⟶ C) → Strings ![o A, o B, o C])
      (a : ∀ p, (firstEdge _ _ _).obj (T p) ≅ (L A B).obj p.1)
      (b : ∀ p, (secondEdge _ _ _).obj (T p) ≅ (L B C).obj p.2)
      (c : ∀ p, (longEdge _ _ _).obj (T p) ≅ (L A C).obj (p.1 ≫ p.2)),
      ∀ {p q : (A ⟶ B) × (B ⟶ C)} (η : p.1 ⟶ q.1) (θ : p.2 ⟶ q.2), ∃ u : T p ⟶ T q,
        (firstEdge _ _ _).map u ≫ (a q).hom = (a p).hom ≫ (L A B).map η ∧
          (secondEdge _ _ _).map u ≫ (b q).hom = (b p).hom ≫ (L B C).map θ ∧
            (longEdge _ _ _).map u ≫ (c q).hom =
              (c p).hom ≫ (L A C).map ((η ▷ p.2) ≫ (q.1 ◁ θ))
  /-- Every point is equivalent to that of a category. -/
  obj_essSurj (x : (column Q (1 : ℕ)).obj (op ⦋0⦌)) :
    ∃ (A : CatCObj) (f : Strings ![o A, x]), IsInvertibleString (column Q (1 : ℕ)) f.obj
  /-- Vector spaces are the unit. -/
  unit : ∃ (e : (column Q (0 : ℕ)).obj (op ⦋0⦌))
    (f : Strings ![(columnMap Q (SegalGamma.unitHom (1 : ℕ)) _).obj e, o catCVect]),
      IsInvertibleString (column Q (1 : ℕ)) f.obj
  /-- The factors of a product. -/
  first (τ : CatCProducts) : (columnMap Q (SegalGamma.segalMorphism 2 0) _).obj (t τ) = o τ.1
  second (τ : CatCProducts) : (columnMap Q (SegalGamma.segalMorphism 2 1) _).obj (t τ) = o τ.2.1
  /-- The product. -/
  total (τ : CatCProducts) : (columnMap Q foldMorphism _).obj (t τ) = o τ.2.2.1
  /-- Functors on the factors and on the products with a comparison label strings over `⟨2⟩`. -/
  product (τ τ' : CatCProducts) :
    ∃ (U : CatCProductHom τ τ' → Strings ![t τ, t τ'])
      (a : ∀ p, (columnMap Q (SegalGamma.segalMorphism 2 0) _).obj (U p).obj ≅
        ((L _ _).obj p.1).obj)
      (b : ∀ p, (columnMap Q (SegalGamma.segalMorphism 2 1) _).obj (U p).obj ≅
        ((L _ _).obj p.2.1).obj)
      (c : ∀ p, (columnMap Q foldMorphism _).obj (U p).obj ≅ ((L _ _).obj p.2.2.1).obj),
      ∀ {p q : CatCProductHom τ τ'} (s : CatCProductHomTwo p q), ∃ u : (U p).obj ⟶ (U q).obj,
        (columnMap Q (SegalGamma.segalMorphism 2 0) _).map u ≫ (a q).hom =
            (a p).hom ≫ ((L _ _).map s.1.1).hom ∧
          (columnMap Q (SegalGamma.segalMorphism 2 1) _).map u ≫ (b q).hom =
              (b p).hom ≫ ((L _ _).map s.1.2.1).hom ∧
            (columnMap Q foldMorphism _).map u ≫ (c q).hom =
              (c p).hom ≫ ((L _ _).map s.1.2.2).hom
  /-- The symmetry exchanges the factors. -/
  exchange (β : CatCExchanges) :
    ∃ e : Strings ![(columnMap Q swapMorphism _).obj (t β.1),
        t ⟨β.1.2.1, β.1.1, β.1.2.2.1, β.2.1⟩],
      Nonempty ((columnMap Q (SegalGamma.segalMorphism 2 0) _).obj e.obj ≅
        ((L _ _).obj (𝟙 β.1.2.1)).obj) ∧
      Nonempty ((columnMap Q (SegalGamma.segalMorphism 2 1) _).obj e.obj ≅
        ((L _ _).obj (𝟙 β.1.1)).obj) ∧
      Nonempty ((columnMap Q foldMorphism _).obj e.obj ≅ ((L _ _).obj (𝟙 β.1.2.2.1)).obj)

variable {Q} {o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)}
    {L : ∀ A B : CatCObj, (A ⟶ B) ⥤ Strings ![o A, o B]}
    {t : CatCProducts → (column Q (2 : ℕ)).obj (op ⦋0⦌)}

/-- The object labelled by a category. -/
def objLabel (o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)) (A : CatCObj) :
    (catCCells (nerveGamma Q)).Obj :=
  point (column Q (1 : ℕ)) (o A)

section

variable [Quiver.IsThin ((column Q (1 : ℕ)).obj (op ⦋0⦌))] (L)

/-- The strings between labelled points, as 1-morphisms. -/
def labelMap (o : CatCObj → (column Q (1 : ℕ)).obj (op ⦋0⦌)) (A B : CatCObj) :
    chainNerve.obj (Cat.of (Strings ![o A, o B])) ⟶
      (catCCells (nerveGamma Q)).homSpace (objLabel o A) (objLabel o B) :=
  edgesMap (o A) (o B)

/-- The 1-morphism labelled by a functor. -/
def oneLabel {A B : CatCObj} (F : A ⟶ B) :
    ((catCCells (nerveGamma Q)).homSpace (objLabel o A) (objLabel o B)).Obj :=
  objMap (labelMap o A B) (chainVertex ((L A B).obj F))

/-- The 2-morphism labelled by a transformation. -/
def twoLabel {A B : CatCObj} {F G : A ⟶ B} (η : F ⟶ G) :
    (((catCCells (nerveGamma Q)).homSpace (objLabel o A) (objLabel o B)).homSpace
      (oneLabel L F) (oneLabel L G)).Obj :=
  objMap (homSpaceMap (n := 0) (labelMap o A B) _ _) (chainArrow ((L A B).map η))

end

end FurtherProofs.CatC
