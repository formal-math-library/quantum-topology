/-
The functor on disks read from data on a part of an operadic nerve.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor
import Canon.Lemmas.PrOperad.Reading.Laws

/-!
# The functor on families read from data

* `readMap`: morphisms of families and classes of paths to morphisms of families of categories
  and their isomorphisms.
* `readFunctor`: the resulting functor on families, whose values are the products of the
  categories, with `readFunctor_map_id` and `readFunctor_mapId`.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] (D : CellMap k (P.sub : SSet.{w + 2}))

/-- Morphisms of families and classes of paths, read as morphisms and isomorphisms. -/
def readMap (X Y : {X : C' // P.mem X}) :
    FundamentalGroupoid (X.1 ⟶ Y.1) ⥤ (readObj D X ⟶ readObj D Y) where
  obj f := readHom D f.as
  map c := Quotient.lift (readPath D) (fun _ _ h => readPath_congr D h) c
  map_id f := readPath_refl D f.as
  map_comp c c' := Quotient.inductionOn₂ c c' fun σ γ => readPath_trans D σ γ

/-- The functors of morphisms of families of categories. -/
def famHomFunctor (A B : PrOp.Fam.{w} k) : (A ⟶ B) ⥤ (A.total ⥤ B.total) where
  obj f := Hom.functor f
  map a := a.1.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The comparison for a composite as an isomorphism of functors. -/
def readCompIso {X Y Z : {X : C' // P.mem X}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1)
    (h : X.1 ⟶ Z.1) (w : f ≫ g = h) :
    Hom.functor (readHom D h) ≅ Hom.functor (readHom D f) ⋙ Hom.functor (readHom D g) :=
  (readComp D f g h w).1

theorem functor_readHom_id (X : {X : C' // P.mem X}) :
    Hom.functor (readHom D (𝟙 X.1)) = 𝟭 (readObj D X).total :=
  congrArg Hom.functor (readHom_id D)

/-- The functor on families read from data: the products of the categories, the functors of the
morphisms and the isomorphisms of the classes of paths. -/
def readFunctor : DiskFunctor.{w, w + 1} P.continuous_comp P.mem where
  obj X := Cat.of (readObj D X).total
  map X Y := readMap D X Y ⋙ famHomFunctor _ _
  mapId X := eqToIso (functor_readHom_id D X)
  mapComp f g h w := readCompIso D f g h w
  mapComp_left α g _ _ w w' x :=
    (congrArg (cellApp · x) (readComp_natural_left D α g w w')).trans
      (congrArg (_ ≫ ·) (cellApp_whiskerRight _ _ x))
  mapComp_right f _ _ β _ _ w w' x :=
    (congrArg (cellApp · x) (readComp_natural_right D f β w w')).trans
      (congrArg (_ ≫ ·) (cellApp_whiskerLeft _ _ x))
  mapComp_assoc f g l fg gl e h₁ h₂ h₃ h₄ x := readComp_assoc D f g l fg gl e h₁ h₂ h₃ h₄ x
  mapId_comp {X Y} g x := by
    refine (congrArg₂ (· ≫ ·) ((congrArg (cellApp · x) (readComp_id_left D g)).trans
      (cellApp_eqToHom _ x)) ((congrArg (Hom.functor (readHom D g)).map
        (eqToHom_app (functor_readHom_id D X) x)).trans (eqToHom_map _ _))).trans ?_
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  mapComp_id {X Y} f x := by
    refine (congrArg₂ (· ≫ ·) ((congrArg (cellApp · x) (readComp_id_right D f)).trans
      (cellApp_eqToHom _ x)) (eqToHom_app (functor_readHom_id D Y)
        ((Hom.functor (readHom D f)).obj x))).trans ?_
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

theorem readFunctor_map_id (X : {X : C' // P.mem X}) :
    ((readFunctor D).map X X).obj ⟨𝟙 X.1⟩ = 𝟭 _ :=
  functor_readHom_id D X

theorem readFunctor_mapId (X : {X : C' // P.mem X}) :
    (readFunctor D).mapId X = eqToIso (readFunctor_map_id D X) :=
  rfl

theorem readFunctor_map_mk {X Y : {X : C' // P.mem X}} {f g : X.1 ⟶ Y.1}
    (γ : Path f g) (x : (readObj D X).total) :
    (((readFunctor D).map X Y).map (X := ⟨f⟩) (Y := ⟨g⟩)
      (Path.Homotopic.Quotient.mk γ)).app x = cellApp (readPath D γ) x :=
  rfl

end FactorizationHomology.Bridge

end
