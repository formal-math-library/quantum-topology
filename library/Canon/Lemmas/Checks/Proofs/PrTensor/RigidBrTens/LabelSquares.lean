import Canon.HigherCat.LoopGamma
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.CompletionMap
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCells
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.LabelMap
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Labels

/-!
# Labels along a map of spaces

When a map of 4-uple spaces carries the strict cells of a sub-4-category to those of `BrTens`, the
map of completions that it induces carries the labels of all cells to the labels there.

## Main definitions and results

* `mapHomOfEq`, `homToMapOfEq_comp_homSpaceMapOfEq`: maps on strict morphisms and on spaces of
  arrows.
* `StrictCells4.LiesOver`: a map carries cells to cells; `LiesOver.labelObj` to
  `LiesOver.labelFour`: it carries labels to labels.
* `completionMap_app_comp`: the maps that read labels in completions are natural.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace
open Canon (MultiSimplicialSpace GammaSpace MultiSimplex)
open Canon.MultiSimplicialSpace (Hom mapHom Object)
open PrTensor (SubBrTens topObj topOne topTwo topThree)

namespace BraidedDualizability.BrTensModel

section Squares

variable {n : ℕ}

section

variable {W' W : MultiSimplicialSpace.{u} (n + 1)} {x' y' : W'.Object} {x y : W.Object}

/-- The map that `g` induces on strict morphisms, with given names for the images of the ends. -/
def mapHomOfEq (g : W' ⟶ W) (hx : x'.map g = x) (hy : y'.map g = y) :
    Hom x' y' ⟶ Hom x y :=
  mapHom g x' y' ≫ eqToHom (by rw [hx, hy])

/-- It sends a strict morphism to the one over which it lies. -/
theorem map_mapHomOfEq_eq {g : W' ⟶ W} {hx : x'.map g = x} {hy : y'.map g = y}
    {c' : (Hom x' y').Object} {c : (Hom x y).Object}
    (h : (g.app (op ((MultiSimplex.cons n).obj (⦋1⦌, MultiSimplex.zero n)))).app (op ⦋0⦌) c'.1 =
      c.1) : c'.map (mapHomOfEq g hx hy) = c := by
  subst hx hy
  exact Subtype.ext h

/-- It sends a simplex of strict morphisms to the one over which it lies. -/
theorem app_mapHomOfEq_eq {g : W' ⟶ W} {hx : x'.map g = x} {hy : y'.map g = y}
    {k : (MultiSimplex n)ᵒᵖ} {d : SimplexCategoryᵒᵖ} {c' : ((Hom x' y').obj k).obj d}
    {c : ((Hom x y).obj k).obj d}
    (h : (g.app (op ((MultiSimplex.cons n).obj (⦋1⦌, k.unop)))).app d c'.1 = c.1) :
    ((mapHomOfEq g hx hy).app k).app d c' = c := by
  subst hx hy
  exact Subtype.ext h

variable {V' V : NUpleSimplicialSpace.{u} (n + 1)} {φ' : W' ⟶ V'} {F : V' ⟶ V} {g : W' ⟶ W}
  {φ : W ⟶ V}

/-- A square of maps gives a square of maps from strict morphisms to arrows. -/
theorem homToMap_comp_homSpaceMapOfEq (h : φ' ≫ F = g ≫ φ) (hx : x'.map g = x)
    (hy : y'.map g = y) (ex : objMap F (objMap φ' x') = objMap φ x)
    (ey : objMap F (objMap φ' y') = objMap φ y) :
    homToMap φ' x' y' ≫ homSpaceMapOfEq F ex ey = mapHomOfEq g hx hy ≫ homToMap φ x y := by
  subst hx hy
  have key : ∀ (t : W' ⟶ V) (_ : φ' ≫ F = t) (ex : objMap F (objMap φ' x') = objMap t x')
      (ey : objMap F (objMap φ' y') = objMap t y'),
      homToMap φ' x' y' ≫ homSpaceMapOfEq F ex ey = homToMap t x' y' := by
    rintro _ rfl _ _
    exact (IsLabelMap.homToMap_comp φ' F x' y').symm
  refine (key _ h ex ey).trans ((IsLabelMap.mapHom_comp_homToMap g φ x' y').symm.trans ?_)
  exact congrArg (· ≫ homToMap φ _ _) (Category.comp_id _).symm

/-- A square of maps gives a square of maps from strict morphisms to arrows between named images. -/
theorem homToMapOfEq_comp_homSpaceMapOfEq (h : φ' ≫ F = g ≫ φ) (hx : x'.map g = x)
    (hy : y'.map g = y) {a' b' : V'.Obj} {a b : V.Obj} (ha' : MapsObj φ' x' a')
    (hb' : MapsObj φ' y' b') (ha : MapsObj φ x a) (hb : MapsObj φ y b) (ea : objMap F a' = a)
    (eb : objMap F b' = b) :
    homToMapOfEq φ' ha' hb' ≫ homSpaceMapOfEq F ea eb =
      mapHomOfEq g hx hy ≫ homToMapOfEq φ ha hb := by
  subst ha' hb' ha hb
  exact homToMap_comp_homSpaceMapOfEq h hx hy ea eb

end

/-- A square of maps carries the image of an object to that of its image. -/
theorem objMap_of_comp_eq {W' W : MultiSimplicialSpace.{u} n} {V' V : NUpleSimplicialSpace.{u} n}
    {φ' : W' ⟶ V'} {F : V' ⟶ V} {g : W' ⟶ W} {φ : W ⟶ V} (h : φ' ≫ F = g ≫ φ) {c' : W'.Object}
    {c : W.Object} (hc : c'.map g = c) {l' : V'.Obj} {l : V.Obj} (hl' : MapsObj φ' c' l')
    (hl : MapsObj φ c l) : objMap F l' = l := by
  subst hl' hl hc
  exact congrArg (objMap · c') h

end Squares

/-- A map of spaces carries the cells of a sub-4-category to those of `BrTens`. -/
structure StrictCells4.LiesOver {k : Type u} [Field k] {S : SubBrTens k}
    {X' X : GammaSpace.{u + 1} 4} (K' : StrictCells4 S X')
    (K : StrictCells4 (⊤ : SubBrTens k) X) (g : X'.level 1 ⟶ X.level 1) : Prop where
  /-- Objects. -/
  obj (A : S.Obj) : (K'.obj A).map g = K.obj (topObj A)
  /-- 1-morphisms. -/
  one {A B : S.Obj} (C : S.One A B) :
    (g.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, MultiSimplex.zero 3)))).app (op ⦋0⦌) (K'.one C).1 =
      (K.one (topOne C)).1
  /-- 2-morphisms. -/
  two {A B : S.Obj} {C D : S.One A B} (M : S.Two C D) :
    (g.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj
      (⦋1⦌, MultiSimplex.zero 2))))).app (op ⦋0⦌) (K'.two M).1.1 = (K.two (topTwo M)).1.1
  /-- 3-morphisms. -/
  three {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} (f : S.Three M N) :
    (g.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, MultiSimplex.zero 1)))))).app (op ⦋0⦌) (K'.three f).1.1.1 =
        (K.three (topThree f)).1.1.1
  /-- 4-morphisms. -/
  four {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D} {f f' : S.Three M N} (η : f.1 ⟶ f'.1) :
    (g.app (op ((MultiSimplex.cons 3).obj (⦋1⦌, (MultiSimplex.cons 2).obj (⦋1⦌,
      (MultiSimplex.cons 1).obj (⦋1⦌, (MultiSimplex.cons 0).obj (⦋1⦌,
        MultiSimplex.zero 0))))))).app (op ⦋0⦌) (K'.four η).1.1.1.1 =
          (K.four (F := topThree f) (F' := topThree f') η).1.1.1.1

namespace StrictCells4.LiesOver

variable {k : Type u} [Field k] {S : SubBrTens k} {X' X : Canon.GammaSpace.{u + 1} 4}
  {K' : StrictCells4 S X'} {K : StrictCells4 (⊤ : SubBrTens k) X}
  {g : X'.level 1 ⟶ X.level 1} {V' V : NUpleSimplicialSpace.{u + 1} 4} {φ' : X'.level 1 ⟶ V'}
  {φ : X.level 1 ⟶ V} {F : V' ⟶ V}

/-- The image of a 1-morphism. -/
theorem map_one (hK : K'.LiesOver K g) {A B : S.Obj} (C : S.One A B) :
    (K'.one C).map (mapHomOfEq g (hK.obj A) (hK.obj B)) = K.one (topOne C) :=
  map_mapHomOfEq_eq (hK.one C)

/-- The image of a 2-morphism. -/
theorem map_two (hK : K'.LiesOver K g) {A B : S.Obj} {C D : S.One A B} (M : S.Two C D) :
    (K'.two M).map (mapHomOfEq (mapHomOfEq g (hK.obj A) (hK.obj B)) (hK.map_one C)
      (hK.map_one D)) = K.two (topTwo M) :=
  map_mapHomOfEq_eq (app_mapHomOfEq_eq (hK.two M))

/-- The image of a 3-morphism. -/
theorem map_three (hK : K'.LiesOver K g) {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}
    (f : S.Three M N) :
    (K'.three f).map (mapHomOfEq (mapHomOfEq (mapHomOfEq g (hK.obj A) (hK.obj B)) (hK.map_one C)
      (hK.map_one D)) (hK.map_two M) (hK.map_two N)) = K.three (topThree f) :=
  map_mapHomOfEq_eq (app_mapHomOfEq_eq (app_mapHomOfEq_eq (hK.three f)))

/-- The image of a 4-morphism. -/
theorem map_four (hK : K'.LiesOver K g) {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}
    {f f' : S.Three M N} (η : f.1 ⟶ f'.1) :
    (K'.four η).map (mapHomOfEq (mapHomOfEq (mapHomOfEq (mapHomOfEq g (hK.obj A) (hK.obj B))
      (hK.map_one C) (hK.map_one D)) (hK.map_two M) (hK.map_two N)) (hK.map_three f)
        (hK.map_three f')) = K.four (F := topThree f) (F' := topThree f') η :=
  map_mapHomOfEq_eq (app_mapHomOfEq_eq (app_mapHomOfEq_eq (app_mapHomOfEq_eq (hK.four η))))

/-- Labels of objects. -/
theorem labelObj (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) (A : S.Obj) :
    objMap F (K'.labelObj φ' A) = K.labelObj φ (topObj A) :=
  (congrArg (fun t : X'.level 1 ⟶ V ↦ objMap t (K'.obj A)) h).trans
    (congrArg (objMap φ) (hK.obj A))

/-- Strict 1-morphisms are sent to arrows compatibly. -/
theorem square_one (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) (A B : S.Obj) :
    homToMapOfEq φ' (K'.mapsObj_labelObj φ' A) (K'.mapsObj_labelObj φ' B) ≫
        homSpaceMapOfEq F (hK.labelObj h A) (hK.labelObj h B) =
      mapHomOfEq g (hK.obj A) (hK.obj B) ≫
        homToMapOfEq φ (K.mapsObj_labelObj φ (topObj A)) (K.mapsObj_labelObj φ (topObj B)) :=
  homToMapOfEq_comp_homSpaceMapOfEq h _ _ _ _ _ _ _ _

/-- Labels of 1-morphisms. -/
theorem labelOne (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) {A B : S.Obj} (C : S.One A B) :
    objMap (homSpaceMapOfEq F (hK.labelObj h A) (hK.labelObj h B)) (K'.labelOne φ' C) =
      K.labelOne φ (topOne C) :=
  objMap_of_comp_eq (hK.square_one h A B) (hK.map_one C) (K'.mapsObj_labelOne φ' C)
    (K.mapsObj_labelOne φ (topOne C))

/-- Strict 2-morphisms are sent to arrows compatibly. -/
theorem square_two (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) {A B : S.Obj} (C D : S.One A B) :
    homToMapOfEq (homToMapOfEq φ' (K'.mapsObj_labelObj φ' A) (K'.mapsObj_labelObj φ' B))
          (K'.mapsObj_labelOne φ' C) (K'.mapsObj_labelOne φ' D) ≫
        homSpaceMapOfEq (homSpaceMapOfEq F (hK.labelObj h A) (hK.labelObj h B))
          (hK.labelOne h C) (hK.labelOne h D) =
      mapHomOfEq (mapHomOfEq g (hK.obj A) (hK.obj B)) (hK.map_one C) (hK.map_one D) ≫
        homToMapOfEq (homToMapOfEq φ (K.mapsObj_labelObj φ (topObj A))
          (K.mapsObj_labelObj φ (topObj B))) (K.mapsObj_labelOne φ (topOne C))
            (K.mapsObj_labelOne φ (topOne D)) :=
  homToMapOfEq_comp_homSpaceMapOfEq (hK.square_one h A B) _ _ _ _ _ _ _ _

/-- Labels of 2-morphisms. -/
theorem labelTwo (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) {A B : S.Obj} {C D : S.One A B}
    (M : S.Two C D) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq F (hK.labelObj h A) (hK.labelObj h B))
        (hK.labelOne h C) (hK.labelOne h D)) (K'.labelTwo φ' M) =
      K.labelTwo φ (topTwo M) :=
  objMap_of_comp_eq (hK.square_two h C D) (hK.map_two M) (K'.mapsObj_labelTwo φ' M)
      (K.mapsObj_labelTwo φ (topTwo M))

/-- Strict 3-morphisms are sent to arrows compatibly. -/
theorem square_three (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) {A B : S.Obj} {C D : S.One A B}
    (M N : S.Two C D) :
    homToMapOfEq (homToMapOfEq (homToMapOfEq φ' (K'.mapsObj_labelObj φ' A)
          (K'.mapsObj_labelObj φ' B)) (K'.mapsObj_labelOne φ' C) (K'.mapsObj_labelOne φ' D))
            (K'.mapsObj_labelTwo φ' M) (K'.mapsObj_labelTwo φ' N) ≫
        homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq F (hK.labelObj h A) (hK.labelObj h B))
          (hK.labelOne h C) (hK.labelOne h D)) (hK.labelTwo h M) (hK.labelTwo h N) =
      mapHomOfEq (mapHomOfEq (mapHomOfEq g (hK.obj A) (hK.obj B)) (hK.map_one C) (hK.map_one D))
          (hK.map_two M) (hK.map_two N) ≫
        homToMapOfEq (homToMapOfEq (homToMapOfEq φ (K.mapsObj_labelObj φ (topObj A))
          (K.mapsObj_labelObj φ (topObj B))) (K.mapsObj_labelOne φ (topOne C))
            (K.mapsObj_labelOne φ (topOne D))) (K.mapsObj_labelTwo φ (topTwo M))
              (K.mapsObj_labelTwo φ (topTwo N)) :=
  homToMapOfEq_comp_homSpaceMapOfEq (hK.square_two h C D) _ _ _ _ _ _ _ _

/-- Labels of 3-morphisms. -/
theorem labelThree (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) {A B : S.Obj} {C D : S.One A B}
    {M N : S.Two C D} (f : S.Three M N) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq F (hK.labelObj h A) (hK.labelObj h B))
        (hK.labelOne h C) (hK.labelOne h D)) (hK.labelTwo h M) (hK.labelTwo h N))
      (K'.labelThree φ' f) = K.labelThree φ (topThree f) :=
  objMap_of_comp_eq (hK.square_three h M N) (hK.map_three f) (K'.mapsObj_labelThree φ' f)
    (K.mapsObj_labelThree φ (topThree f))

/-- Labels of 4-morphisms. -/
theorem labelFour (hK : K'.LiesOver K g) (h : φ' ≫ F = g ≫ φ) {A B : S.Obj} {C D : S.One A B}
    {M N : S.Two C D} {f f' : S.Three M N} (η : f.1 ⟶ f'.1) :
    objMap (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq (homSpaceMapOfEq F (hK.labelObj h A)
        (hK.labelObj h B)) (hK.labelOne h C) (hK.labelOne h D)) (hK.labelTwo h M) (hK.labelTwo h N))
          (hK.labelThree h f) (hK.labelThree h f')) (K'.labelFour φ' η) =
      K.labelFour φ (F := topThree f) (G := topThree f') η :=
  objMap_of_comp_eq (homToMapOfEq_comp_homSpaceMapOfEq (hK.square_three h M N) (hK.map_three f)
    (hK.map_three f') (K'.mapsObj_labelThree φ' f) (K'.mapsObj_labelThree φ' f')
      (K.mapsObj_labelThree φ (topThree f)) (K.mapsObj_labelThree φ (topThree f'))
        (hK.labelThree h f) (hK.labelThree h f')) (hK.map_four η)
    (K'.mapsObj_labelFour φ' η) (K.mapsObj_labelFour φ (F := topThree f) (G := topThree f') η)

/-- The cells in the globular parts lie over each other too. -/
theorem globular (hK : K'.LiesOver K g) :
    K'.globular.LiesOver K.globular (globularMap g) where
  obj A := Subtype.ext (hK.obj A)
  one C := Subtype.ext (hK.one C)
  two M := Subtype.ext (hK.two M)
  three f := Subtype.ext (hK.three f)
  four η := Subtype.ext (hK.four η)

end StrictCells4.LiesOver

/-- The map of diagrams over Segal's category. -/
def ofGammaMap {n : ℕ} {X' X : GammaSpace.{u} n} (θ : X' ⟶ X) :
    HigherCat.Bridge.ofGammaSpace X' ⟶ HigherCat.Bridge.ofGammaSpace X :=
  Functor.whiskerLeft HigherCat.Bridge.toCanonGamma (Functor.curry.map θ)

/-- A square of completions gives a square of label maps. -/
theorem completionMap_app_comp {n : ℕ} {X' X : GammaSpace.{u} n} (θ : X' ⟶ X)
    {B' B : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    {i' : HigherCat.Bridge.ofGammaSpace X' ⋙ underlyingSegal n ⟶ B'}
    {i : HigherCat.Bridge.ofGammaSpace X ⋙ underlyingSegal n ⟶ B} {F : B' ⟶ B}
    (h : i' ≫ F = Functor.whiskerRight (ofGammaMap θ) (underlyingSegal n) ≫ i)
    (m : HigherCat.SegalGamma) :
    (completionMap i').app m ≫ F.app m =
      globularMap ((ofGammaMap θ).app m) ≫ (completionMap i).app m := by
  have e : i'.app m ≫ F.app m = (underlyingSegal n).map ((ofGammaMap θ).app m) ≫ i.app m :=
    NatTrans.congr_app h m
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.app m) ?_).trans (Category.assoc _ _ _))))
  exact ((globularToUnderlying n).naturality ((ofGammaMap θ).app m)).symm

end BraidedDualizability.BrTensModel
