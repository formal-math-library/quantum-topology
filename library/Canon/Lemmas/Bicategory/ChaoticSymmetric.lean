/-
Symmetric monoidal structures on the one-object bicategory of a monoid in which all 1-cells are
isomorphic: the 1-cell data are arbitrary and every law holds.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Symmetric
import Canon.Lemmas.Bicategory.ChaoticMonoid

/-!
# Symmetric monoidal structures on the chaotic bicategory of a monoid

The bicategory `MonoidalSingleObj (ChaoticMonoid M)` of a monoid `M` has one object, the elements
of `M` as 1-cells and exactly one 2-cell between any two 1-cells. Every equation between 2-cells
holds in it, so a symmetric monoidal structure is given by its 1-cell data alone, with no
condition: here a function `t : M → M → M`, the tensor product of 1-cells, and elements `a`,
`b`, the components of the associator and of the braiding. Two such structures differ only in their
1-cells, which is what a condition on 1-cells, such as strictness of a homomorphism, can see.
As in `ChaoticMonoid`, only the product and the element `1` of `M` are used.

* `ChaoticSymmetric.cell x`: the 1-cell `x`.
* `ChaoticSymmetric.sm t a b`: the symmetric monoidal structure with tensor `t`, associator
  component `a` and braiding component `b`.
-/

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ChaoticSymmetric

variable {M : Type} [Mul M] [One M]

/-- The 1-cell `x` of the chaotic bicategory of `M`. -/
def cell {X Y : MonoidalSingleObj (ChaoticMonoid M)} (x : M) : X ⟶ Y := ChaoticMonoid.mk x

/-- The element of `M` that a 1-cell is. -/
def elt {X Y : MonoidalSingleObj (ChaoticMonoid M)} (f : X ⟶ Y) : M :=
  ChaoticMonoid.as (show ChaoticMonoid M from f)

/-- Parallel 2-cells of the chaotic bicategory are equal. -/
theorem twoCell_eq {X Y : MonoidalSingleObj (ChaoticMonoid M)} {f g : X ⟶ Y} (x y : f ⟶ g) :
    x = y :=
  rfl

/-- The 2-cell between two 1-cells of the chaotic bicategory. -/
def twoCellIso {X Y : MonoidalSingleObj (ChaoticMonoid M)} (f g : X ⟶ Y) : f ≅ g :=
  ChaoticMonoid.iso _ _

/-- Components determine a strong transformation into the chaotic bicategory. -/
def trans {B : Type*} [Bicategory B] (F G : B ⥤ᵖ MonoidalSingleObj (ChaoticMonoid M))
    (app : ∀ x, F.obj x ⟶ G.obj x) : F ⟶ G where
  app := app
  naturality _ := twoCellIso _ _
  naturality_naturality _ := twoCell_eq _ _
  naturality_id _ := twoCell_eq _ _
  naturality_comp _ _ := twoCell_eq _ _

/-- Any two families of 1-cells are the components of an equivalence of pseudofunctors into the
chaotic bicategory. -/
def equiv {B : Type*} [Bicategory B] (F G : B ⥤ᵖ MonoidalSingleObj (ChaoticMonoid M))
    (f : ∀ x, F.obj x ⟶ G.obj x) (g : ∀ x, G.obj x ⟶ F.obj x) : F ≌ G where
  hom := trans F G f
  inv := trans G F g
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => twoCellIso _ _) (fun _ => twoCell_eq _ _)
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => twoCellIso _ _) (fun _ => twoCell_eq _ _)
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun _ => twoCell_eq _ _)

/-- The tensor with a given function on 1-cells. -/
def tensor (t : M → M → M) : MonoidalSingleObj (ChaoticMonoid M) ×
    MonoidalSingleObj (ChaoticMonoid M) ⥤ᵖ MonoidalSingleObj (ChaoticMonoid M) where
  obj _ := MonoidalSingleObj.star _
  map f := cell (t (elt f.1) (elt f.2))
  map₂ _ := (twoCellIso _ _).hom
  mapId _ := twoCellIso _ _
  mapComp _ _ := twoCellIso _ _
  map₂_id _ := twoCell_eq _ _
  map₂_comp _ _ := twoCell_eq _ _
  map₂_whisker_left _ _ _ _ := twoCell_eq _ _
  map₂_whisker_right _ _ := twoCell_eq _ _
  map₂_associator _ _ _ := twoCell_eq _ _
  map₂_left_unitor _ := twoCell_eq _ _
  map₂_right_unitor _ := twoCell_eq _ _

variable (t : M → M → M) (a b : M)

/-- The tensor `t` with the associator of component `a`. -/
def assoc : TensorAssociator (MonoidalSingleObj (ChaoticMonoid M)) :=
  ⟨tensor t, equiv _ _ (fun _ => cell a) (fun _ => cell 1)⟩

/-- The pentagonator. -/
def pentagonator : Pentagonator (assoc t a) :=
  ⟨fun _ _ _ _ => twoCellIso _ _, fun _ _ _ _ => twoCell_eq _ _⟩

/-- The associahedron condition (SM1). -/
theorem associahedron : (pentagonator t a).Associahedron := fun _ _ _ _ _ => twoCell_eq _ _

/-- The unit and the unitors, of component `1`. -/
def unit : TensorUnit (assoc t a) :=
  ⟨MonoidalSingleObj.star _, equiv _ _ (fun _ => cell 1) (fun _ => cell 1),
    equiv _ _ (fun _ => cell 1) (fun _ => cell 1)⟩

/-- The 2-unitors. -/
def twoUnitors : TwoUnitors (unit t a) :=
  ⟨fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _, fun _ _ => twoCellIso _ _,
    fun _ _ => twoCell_eq _ _, fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _⟩

/-- The braiding, of component `b`. -/
def braiding : Braiding (assoc t a) := equiv _ _ (fun _ => cell b) (fun _ => cell 1)

/-- The hexagonators. -/
def hexagonators : Hexagonators (braiding t a b) :=
  ⟨fun _ _ _ => twoCellIso _ _, fun _ _ _ => twoCell_eq _ _, fun _ _ _ => twoCellIso _ _,
    fun _ _ _ => twoCell_eq _ _⟩

/-- The syllepsis. -/
def syllepsis : Syllepsis (braiding t a b) :=
  ⟨fun _ _ => twoCellIso _ _, fun _ _ => twoCell_eq _ _⟩

/-- The symmetric monoidal structure with tensor `t`, associator component `a` and braiding
component `b`. -/
def sm : SymmetricMonoidalBicategory (assoc t a) (pentagonator t a) (associahedron t a) (unit t a)
    (twoUnitors t a) where
  braiding := braiding t a b
  hexagonators := hexagonators t a b
  shuffleOneThree := fun _ _ _ _ => twoCell_eq _ _
  shuffleThreeOne := fun _ _ _ _ => twoCell_eq _ _
  shuffleTwoTwo := fun _ _ _ _ => twoCell_eq _ _
  breenPolytope := fun _ _ _ => twoCell_eq _ _
  syllepsis := syllepsis t a b
  compatR := fun _ _ _ => twoCell_eq _ _
  compatS := fun _ _ _ => twoCell_eq _ _
  symmetric := fun _ _ => twoCell_eq _ _

end CategoryTheory.Bicategory.ChaoticSymmetric
