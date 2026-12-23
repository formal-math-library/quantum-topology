import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.Lax
import Canon.Lemmas.ComplementaryLemmas.OrderedDiagram.Elements
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Models.FurtherNotions.InfinityCat.PowerSets.OperadMap

/-!
# The elements of diagrams of power sets

For a functor to the families of sets the products of the infinity-categories of subsets form a
strict diagram.  Its elements are the families of subsets, ordered by inclusion.

## Main definitions and results

* `ComplementaryLemmas.subsetsCat` and `ComplementaryLemmas.subsetsOrder`
* `ComplementaryLemmas.elementsIso`: the elements are the families of subsets.
* `ComplementaryLemmas.pointValue_eq`: the value of an element.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- The product of the infinity-categories of subsets of a family of sets. -/
def subsetsCat : TypeProd ⥤ CatObj.{0} :=
  PowerSets.functor ⋙ CoherentNerve.underlying PresentableFamily.subcategory.{0, 0}.inclusion ⋙
    CoherentNerve.underlying CatFamily.product

/-- The families of subsets of a family of sets, ordered by inclusion. -/
def subsetsOrder : TypeProd ⥤ PartOrd.{0} where
  obj X := PartOrd.of (∀ c, Set (X.mem c))
  map f := PartOrd.ofHom ⟨fun s j => PowerSets.image f j fun i => s i.1,
    fun _ _ h j => PowerSets.image_mono f j fun i => h i.1⟩
  map_id X := PartOrd.ext fun s => funext fun j => PowerSets.image_id X j fun i => s i.1
  map_comp f g := PartOrd.ext fun s => funext fun k => PowerSets.image_comp f g k fun i => s i.1

section Elements

variable {I : Type} [Category.{0} I] (H : I ⥤ TypeProd)

/-- The chains of families of subsets. -/
def subsetsCatIso (i : I) :
    ((H ⋙ subsetsCat).obj i).carrier ≅ nerve (OrderedElements.Fibre (H ⋙ subsetsOrder) i) :=
  piNerveIso (Q := fun c => Set ((H.obj i).mem c))
    { toFun := fun s => ⟨s⟩
      invFun := fun y => y.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl } (fun h => ⟨h⟩) fun h => h.down

/-- The maps of subsets are images. -/
theorem subsetsCatIso_map {i j : I} (f : i ⟶ j) (x : ((H ⋙ subsetsCat).obj i).carrier _⦋0⦌) :
    (nerveEquiv ((subsetsCatIso H j).hom.app _ ((show ((H ⋙ subsetsCat).obj i).carrier ⟶
      ((H ⋙ subsetsCat).obj j).carrier from (H ⋙ subsetsCat).map f).app _ x))).val =
        (H ⋙ subsetsOrder).map f (nerveEquiv ((subsetsCatIso H i).hom.app _ x)).val :=
  rfl

variable {D : SSet.uliftFunctor.{1, 0}.obj (nerve I) ⟶ CatInfty.{0}}
  (h : D = strictDiagram (H ⋙ subsetsCat))

/-- The elements of a diagram of power sets are the families of subsets. -/
def elementsIso : catElements D ≅ nerve (OrderedElements (H ⋙ subsetsOrder)) :=
  eqToIso (congrArg catElements h) ≪≫
    asIso (OrderedDiagram.toOrdered (subsetsCatIso H) (subsetsCatIso_map H))

/-- They lie over the objects of `I`. -/
theorem elementsIso_π :
    (elementsIso H h).hom ≫ nerveMap (OrderedElements.π _) = catElements.proj D := by
  subst h
  exact congrArg (· ≫ nerveMap (OrderedElements.π _)) (Category.id_comp _)

/-- The value of an element at a vertex, with its infinity-category. -/
def pointValue {K : SSet.{0}} {D : SSet.uliftFunctor.{1, 0}.obj K ⟶ CatInfty.{0}}
    (x : (catElements D) _⦋0⦌) : Σ X : CatObj.{0}, X.carrier _⦋0⦌ :=
  ⟨_, catValue x ⟨0⟩ (nerveEquiv.symm (OrderedDiagram.unitStage _))⟩

/-- A family of subsets as an object of the product of the infinity-categories of subsets. -/
def subsetsPoint (X : TypeProd) (s : ∀ c, Set (X.mem c)) : (subsetsCat.obj X).carrier _⦋0⦌ :=
  fun c => (nerveEquiv.symm (s c) : (nerve (Set (X.mem c))) _⦋0⦌)

/-- Different families are different objects. -/
theorem subsetsPoint_injective (X : TypeProd) : Function.Injective (subsetsPoint X) :=
  fun _ _ h => funext fun c => nerveEquiv.symm.injective (congrFun h c)

/-- The value of an element is its family of subsets. -/
theorem pointValue_eq (x : (catElements D) _⦋0⦌) : pointValue x =
    ⟨subsetsCat.obj (H.obj (nerveEquiv ((elementsIso H h).hom.app _ x)).base),
      subsetsPoint _ (nerveEquiv ((elementsIso H h).hom.app _ x)).val⟩ := by
  subst h
  let b : I := (OrderedDiagram.chain x).obj 0
  let z : ((H ⋙ subsetsCat).obj b).carrier _⦋0⦌ :=
    catValue x ⟨0⟩ (nerveEquiv.symm (OrderedDiagram.unitStage (ULift.up.{0} (0 : Fin 1))))
  exact congrArg (Sigma.mk _) (funext fun c => (nerveEquiv.symm_apply_apply _).symm)

end Elements

end ComplementaryLemmas

end
