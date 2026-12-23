/-
Symmetric monoidal models of the 3-category of conformal nets.
-/
import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.HoMonoidalBraided
import Canon.FieldTheoryResults.ConformalNets.Presentation
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Symmetric monoidal models of the 3-category of conformal nets

A presentation labels the cells of a `Γ`-object by nets, defects, sectors and intertwiners and
compares compositions with fusion. A symmetric monoidal model compares in addition the three
symmetric monoidal categories of nets, defects and sectors, with their spatial tensor products,
with the symmetric monoidal categories of objects, 1-cells and 2-cells of the `Γ`-object.

## Main definitions

* `StatementNotions.ConformalNets.levelFunctor`: the space of cells at a level of the first
  direction.
* `StatementNotions.ConformalNets.CellFunctors`: functors on the three categories of cells that
  extend given labels.
* `StatementNotions.ConformalNets.IsInducedBraided`: the braided functor that a map of `Γ`-objects
  induces.
* `StatementNotions.ConformalNets.CellFunctors.IsSpatiallyMonoidal`: such functors carry the
  spatial tensor products to those of the `Γ`-object.
* `StatementNotions.ConformalNets.CNModel`: symmetric monoidal models of the 3-category.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open ConformalNet FieldTheoryResults.ConformalNets
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)

noncomputable section

namespace StatementNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The first index of an (n+1)-uple simplicial space `X`, set to `a`: the n-uple simplicial space
`(k_2, …, k_{n+1}) ↦ X_{a, k_2, …, k_{n+1}}`, functorial in `X`. At `⦋0⦌` it is the space of
objects, at `⦋1⦌` that of arrows.

See more: calaque-scheimbauer-infinity-n-cobordisms p.12 -/
def levelFunctor (n : ℕ) (a : SimplexCategory) :
    NUpleSimplicialSpace.{0} (n + 1) ⥤ NUpleSimplicialSpace.{0} n :=
  (Functor.whiskeringLeft _ _ _).obj
      ((prodOpEquiv SimplexCategory).inverse ⋙ (consFunctor n).op) ⋙
    Functor.curry ⋙ (evaluation _ _).obj (op a)

/-- A map of simplices changes the first index, naturally. -/
def levelMap (n : ℕ) {a b : SimplexCategory} (f : a ⟶ b) : levelFunctor n b ⟶ levelFunctor n a :=
  Functor.whiskerLeft _ (Functor.whiskerLeft _ ((evaluation _ _).map f.op))

/-- An object, as an object of the space of objects. -/
def constPoint {n : ℕ} (Y : NUpleSimplicialSpace.{0} (n + 1)) (y : Y.Obj) :
    ((levelFunctor n ⦋0⦌).obj Y).Obj :=
  (Y.map (toZero ((consFunctor n).obj (⦋0⦌, zeroIndex n))).op).app (op ⦋0⦌) y

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3)

/-- Objects at `(0, 0)`, 1-cells at `(1, 0)`, 2-cells at `(1, 1)`, with higher cells. -/
abbrev cellSpace (a b : SimplexCategory) : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  (A ⋙ levelFunctor 2 a) ⋙ levelFunctor 1 b

/-- The source (`i = 0`) or target (`i = 1`) of 1-cells, natural in `Γ`. -/
def defectEnd (i : Fin 2) : cellSpace A ⦋1⦌ ⦋0⦌ ⟶ cellSpace A ⦋0⦌ ⦋0⦌ :=
  Functor.whiskerRight (Functor.whiskerLeft A (levelMap 2 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)))
    (levelFunctor 1 ⦋0⦌)

/-- The source (`i = 0`) or target (`i = 1`) of 2-cells, natural in `Γ`. -/
def sectorEnd (i : Fin 2) : cellSpace A ⦋1⦌ ⦋1⦌ ⟶ cellSpace A ⦋1⦌ ⦋0⦌ :=
  Functor.whiskerLeft (A ⋙ levelFunctor 2 ⦋1⦌) (levelMap 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))

/-- An intertwiner, as a morphism of sectors over identities. -/
def intertwinerHom {X Y : FiniteNet} {D E : Defect X Y} {H K : DefectSector D E}
    (f : Sector.Hom H.sector K.sector) :
    (⟨X, Y, D, E, H⟩ : SectorObj) ⟶ ⟨X, Y, D, E, K⟩ where
  src := NetIso.id X.net
  tgt := NetIso.id Y.net
  upper := DefectIsoOver.id D.net
  lower := DefectIsoOver.id E.net
  toCLM := f.toCLM
  comm_white := f.comm_white
  comm_black := f.comm_black
  comm_upper := f.comm_upper
  comm_lower := f.comm_lower

variable {A}

/-- Functors from the groupoid of nets, the groupoid of defects and the category of sectors to
the homotopy categories of objects, 1-cells and 2-cells of `A⟨1⟩` that extend given labels: on
objects and on intertwiners they are the labels.

See more: bdh-conformal-nets-v p.10
See more: bdh-conformal-nets-iv p.6
Convention: morphisms of objects and of 1-cells in the Γ-object are its invertible cells, as the source's morphisms of nets and of defects are isomorphisms; those of 2-cells are its 3-cells with invertible cells on the ends. -/
structure CellFunctors (ℓ : CellLabels A) where
  /-- The functor on nets. -/
  nets : FiniteNet ⥤ hoCat ((cellSpace A ⦋0⦌ ⦋0⦌).obj (1 : ℕ))
  /-- The functor on defects. -/
  defects : DefectObj ⥤ hoCat ((cellSpace A ⦋1⦌ ⦋0⦌).obj (1 : ℕ))
  /-- The functor on sectors. -/
  sectors : SectorObj ⥤ hoCat ((cellSpace A ⦋1⦌ ⦋1⦌).obj (1 : ℕ))
  /-- A net goes to its label. -/
  nets_obj : ∀ X, nets.obj X = hoCat.mk (constPoint _ (constPoint _ (ℓ.obj X)))
  /-- A defect goes to its label. -/
  defects_obj : ∀ D : DefectObj, defects.obj D =
    hoCat.mk (constPoint _ (objMap (homSpaceArrow _ (ℓ.obj D.src) (ℓ.obj D.tgt)) (ℓ.one D.defect)))
  /-- A sector goes to its label. -/
  sectors_obj : ∀ H : SectorObj, sectors.obj H =
    hoCat.mk (objMap (doubleArrowMap _ (ℓ.one H.upper) (ℓ.one H.lower)) (ℓ.two H.sector))
  /-- An intertwiner goes to the class of its label. -/
  sectors_map : ∀ {X Y : FiniteNet} {D E : Defect X Y} {H K : DefectSector D E}
    (f : Sector.Hom H.sector K.sector),
    HEq (sectors.map (intertwinerHom f))
      (hoCat.homMk (objMap (homSpaceMap (doubleArrowMap _ (ℓ.one D) (ℓ.one E)) _ _) (ℓ.three f)))

open Functor.LaxMonoidal (μ) in
/-- A braided structure on the functor of homotopy categories of a map of `Γ`-objects is the
induced one: at the two images of every object over `⟨2⟩` its tensorator is the comparison of the
second `Γ`-object at the image of that object, followed back by the image of the comparison of
the first.

See more: calaque-scheimbauer-infinity-n-cobordisms p.22
Convention: Definition 3.6 read on homotopy categories as in Example 3.8, relative to given comparisons; the unit comparison is then determined by the tensorator. -/
def IsInducedBraided {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    [MonoidalCategory (hoCat (B.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B.obj (1 : ℕ)))]
    [MonoidalCategory (hoCat (B'.obj (1 : ℕ)))] [SymmetricCategory (hoCat (B'.obj (1 : ℕ)))]
    (C : InducedComparisons B) (C' : InducedComparisons B') (θ : B ⟶ B')
    (F : (hoCat.map (θ.app (1 : ℕ))).Braided) : Prop :=
  ∀ T : hoCat (B.obj (2 : ℕ)),
    letI := F
    μ (hoCat.map (θ.app (1 : ℕ))) _ _ ≫
        (hoCat.map (θ.app (1 : ℕ))).map (C.tensorIso.hom.app T) =
      (eqToHom (Bridge.hoCat_map_app_obj θ _ T) ⊗ₘ eqToHom (Bridge.hoCat_map_app_obj θ _ T)) ≫
        C'.tensorIso.hom.app ((hoCat.map (θ.app (2 : ℕ))).obj T) ≫
          eqToHom (Bridge.hoCat_map_app_obj θ _ T).symm

/-- For symmetric monoidal structures that `A` induces on the three homotopy categories, the
three functors are symmetric monoidal from the spatial tensor products to them, and they commute
with sources and targets up to monoidal natural isomorphisms, the functors of sources and targets
of cells carrying their induced structures. So units, products, associators and symmetries of
nets, defects, sectors and their morphisms go to those of `A`.

See more: bdh-conformal-nets-iv p.7
See more: bdh-conformal-nets-iv p.8
See more: bdh-conformal-nets-iv p.9
Convention: the symmetric monoidal structures of the Γ-object on its homotopy categories are fixed up to braided monoidal identity functors only, so some induced ones are asked for. -/
def CellFunctors.IsSpatiallyMonoidal {ℓ : CellLabels A} (F : CellFunctors ℓ)
    (T : SpatialTensor) : Prop :=
  letI := T.monoidalNet
  letI := T.symmetricNet
  letI := T.monoidalDefect
  letI := T.symmetricDefect
  letI := T.monoidalSector
  letI := T.symmetricSector
  letI := T.srcBraided
  letI := T.tgtBraided
  letI := T.upperBraided
  letI := T.lowerBraided
  ∃ (_ : MonoidalCategory (hoCat ((cellSpace A ⦋0⦌ ⦋0⦌).obj (1 : ℕ))))
    (_ : SymmetricCategory (hoCat ((cellSpace A ⦋0⦌ ⦋0⦌).obj (1 : ℕ))))
    (_ : MonoidalCategory (hoCat ((cellSpace A ⦋1⦌ ⦋0⦌).obj (1 : ℕ))))
    (_ : SymmetricCategory (hoCat ((cellSpace A ⦋1⦌ ⦋0⦌).obj (1 : ℕ))))
    (_ : MonoidalCategory (hoCat ((cellSpace A ⦋1⦌ ⦋1⦌).obj (1 : ℕ))))
    (_ : SymmetricCategory (hoCat ((cellSpace A ⦋1⦌ ⦋1⦌).obj (1 : ℕ))))
    (C₀ : InducedComparisons (cellSpace A ⦋0⦌ ⦋0⦌)) (C₁ : InducedComparisons (cellSpace A ⦋1⦌ ⦋0⦌))
    (C₂ : InducedComparisons (cellSpace A ⦋1⦌ ⦋1⦌)),
  ∃ (_ : F.nets.Braided) (_ : F.defects.Braided) (_ : F.sectors.Braided)
    (s₀ : (hoCat.map ((defectEnd A 0).app (1 : ℕ))).Braided)
    (t₀ : (hoCat.map ((defectEnd A 1).app (1 : ℕ))).Braided)
    (s₁ : (hoCat.map ((sectorEnd A 0).app (1 : ℕ))).Braided)
    (t₁ : (hoCat.map ((sectorEnd A 1).app (1 : ℕ))).Braided),
    (IsInducedBraided C₁ C₀ _ s₀ ∧ IsInducedBraided C₁ C₀ _ t₀ ∧
        IsInducedBraided C₂ C₁ _ s₁ ∧ IsInducedBraided C₂ C₁ _ t₁) ∧
      (∃ e : F.defects ⋙ hoCat.map ((defectEnd A 0).app (1 : ℕ)) ≅
          DefectObj.srcFunctor ⋙ F.nets, NatTrans.IsMonoidal e.hom) ∧
      (∃ e : F.defects ⋙ hoCat.map ((defectEnd A 1).app (1 : ℕ)) ≅
          DefectObj.tgtFunctor ⋙ F.nets, NatTrans.IsMonoidal e.hom) ∧
      (∃ e : F.sectors ⋙ hoCat.map ((sectorEnd A 0).app (1 : ℕ)) ≅
          SectorObj.upperFunctor ⋙ F.defects, NatTrans.IsMonoidal e.hom) ∧
      ∃ e : F.sectors ⋙ hoCat.map ((sectorEnd A 1).app (1 : ℕ)) ≅
          SectorObj.lowerFunctor ⋙ F.defects, NatTrans.IsMonoidal e.hom

set_option genInjectivity false in
set_option genSizeOfSpec false in
/-- A symmetric monoidal model of the 3-category of conformal nets: a symmetric monoidal complete
3-fold Segal space whose cells and compositions are presented by nets, defects, sectors and
intertwiners, and whose symmetric monoidal product is the spatial tensor product at every level:
the symmetric monoidal groupoids of nets and of defects and the symmetric monoidal category of
sectors map by symmetric monoidal functors, extending the labels, to the symmetric monoidal
homotopy categories of objects, 1-cells and 2-cells, compatibly with sources and targets as
symmetric monoidal functors. So units, products, associators and symmetries of nets, defects,
sectors and their morphisms are those of the spatial tensor product.

See more: bdh-conformal-nets-v p.10
See more: bdh-conformal-nets-iv p.5
See more: bdh-conformal-nets-iv p.9
Convention: footnote 1's Γ-object modelling the dicategory object in SMC: the underlying comparison is a presentation; the symmetric monoidal structures are compared on the three categories of cells with their source and target functors, and coherence of higher order is that of the Γ-object. -/
structure CNModel (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) extends CNPresentation A where
  /-- The spatial tensor products of nets, defects and sectors. -/
  tensor : SpatialTensor
  /-- Functors on the three categories of cells that are symmetric monoidal, compatibly with
  sources and targets. -/
  cells : {F : CellFunctors toCNPresentation.toCellLabels // F.IsSpatiallyMonoidal tensor}

end StatementNotions.ConformalNets
