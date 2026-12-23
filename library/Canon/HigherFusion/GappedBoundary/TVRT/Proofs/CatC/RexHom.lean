/-
The categories of right exact displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexMaps

/-!
# The categories of right exact displayed functors

Right exact displayed functors and their transformations form categories, in which functors are
composed and restricted.

## Main definitions

* `FurtherProofs.CatC.Displayed.RexHom V V'`: the category of right exact displayed functors.
* `FurtherProofs.CatC.Displayed.RexHom.refl`, `RexHom.trans`: identities and composites.
* `FurtherProofs.CatC.Displayed.RexHom.restrict`: restriction along a map of finite pointed sets.
* `FurtherProofs.CatC.Displayed.RexHom.fib`: the functors over a map of finite pointed sets.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m m' : SegalGamma} {P : Type} [Preorder P] {V V' V'' : Displayed m P}

theorem IsRexMap.id (V : Displayed m P) : IsRexMap (𝟙 V : V ⟶ V) where
  isCocart h := h
  preservesFiniteColimits i r := inferInstanceAs (PreservesFiniteColimits (𝟭 (V.Fib i r)))
  map_scal _ _ := rfl

theorem IsRexMap.comp {F : V ⟶ V'} {G : V' ⟶ V''} (hF : IsRexMap F) (hG : IsRexMap G) :
    IsRexMap (F ≫ G) where
  isCocart h := hG.isCocart (hF.isCocart h)
  preservesFiniteColimits i r := by
    have := hF.preservesFiniteColimits i r
    have := hG.preservesFiniteColimits i r
    exact comp_preservesFiniteColimits (Map.fib F i r) (Map.fib G i r)
  map_scal x z := (congrArg G.map (hF.map_scal x z)).trans (hG.map_scal _ z)

theorem IsRexMap.restrict {F : V ⟶ V'} (hF : IsRexMap F) (f : m ⟶ m') :
    IsRexMap ((restrictFunctor f OrderHom.id).map F) where
  isCocart {_ _ _ _ _ _ _ _ _ a} ha := fun {n} h' _ g' z =>
    hF.isCocart (a := a) (fun {n} h' _ g' z => ha (n := n) h' g' z) (n := n) h' g' z
  preservesFiniteColimits i r := hF.preservesFiniteColimits i (f ≫ r)
  map_scal x z := hF.map_scal x z

/-- The right exact displayed functors between two displayed categories. -/
structure RexHom (V V' : Displayed m P) : Type 1 where
  /-- The displayed functor. -/
  map : V ⟶ V'
  /-- It is right exact. -/
  isRexMap : IsRexMap map

namespace RexHom

instance : Category (RexHom V V') where
  Hom F G := Trans F.map G.map
  id F :=
    { app := fun x => V'.id (F.map.obj x)
      naturality := fun a => (V'.id_comp _).trans (V'.comp_id _).symm }
  comp {F G H} s t :=
    { app := fun x => V'.comp (s.app x) (t.app x)
      naturality := fun {i j h k l r g x y} a => by
        refine (V'.assoc (s.app x) (t.app x) (H.map.map a)).trans ?_
        refine (congrArg (V'.comp (s.app x)) (t.naturality a)).trans ?_
        refine (V'.assoc (s.app x) (G.map.map a) (t.app (r := r ≫ g) y)).symm.trans ?_
        refine (congrArg (fun b : V'.Hom h g (F.map.obj x) (G.map.obj y) =>
          V'.comp b (t.app (r := r ≫ g) y)) (s.naturality a)).trans ?_
        exact V'.assoc (F.map.map a) (s.app (r := r ≫ g) y) (t.app (r := r ≫ g) y) }
  id_comp s := Trans.ext (funext fun _ => funext fun _ => funext fun _ => funext fun x =>
    V'.id_comp (s.app x))
  comp_id s := Trans.ext (funext fun _ => funext fun _ => funext fun _ => funext fun x =>
    V'.comp_id (s.app x))
  assoc s t u := Trans.ext (funext fun _ => funext fun _ => funext fun _ => funext fun x =>
    V'.assoc (s.app x) (t.app x) (u.app x))

variable (V) in
/-- The identity. -/
def refl : RexHom V V :=
  ⟨𝟙 V, IsRexMap.id V⟩

/-- Composition of right exact displayed functors and of their transformations. -/
def trans : RexHom V V' ⥤ RexHom V' V'' ⥤ RexHom V V'' where
  obj F :=
    { obj := fun G => ⟨F.map ≫ G.map, F.isRexMap.comp G.isRexMap⟩
      map := fun t =>
        { app := fun x => t.app (F.map.obj x)
          naturality := fun a => t.naturality (F.map.map a) } }
  map {F F'} s :=
    { app := fun G =>
        { app := fun x => G.map.map (s.app x)
          naturality := fun {i j h k l r g x y} a => by
            refine (G.map.map_comp (s.app x) (F'.map.map a)).symm.trans ?_
            refine (congrArg G.map.map (s.naturality a)).trans ?_
            exact G.map.map_comp (F.map.map a) (s.app (r := r ≫ g) y) }
      naturality := fun G G' t => Trans.ext (funext fun _ => funext fun _ => funext fun _ =>
        funext fun x => t.naturality (s.app x)) }
  map_id F := by
    ext G : 2
    exact Trans.ext (funext fun _ => funext fun _ => funext fun _ => funext fun x => G.map.map_id _)
  map_comp s t := by
    ext G : 2
    exact Trans.ext (funext fun _ => funext fun _ => funext fun _ => funext fun x =>
      G.map.map_comp (s.app x) (t.app x))

/-- Restriction along a map of finite pointed sets. -/
def restrict (f : m ⟶ m') :
    RexHom V V' ⥤ RexHom (V.restrict f OrderHom.id) (V'.restrict f OrderHom.id) where
  obj F := ⟨(restrictFunctor f OrderHom.id).map F.map, F.isRexMap.restrict f⟩
  map t :=
    { app := fun x => t.app x
      naturality := fun a => t.naturality a }

/-- The functors between the categories of objects over `i` and `r`. -/
def fib (i : P) {k : SegalGamma} (r : m ⟶ k) : RexHom V V' ⥤ V.Fib i r ⥤ V'.Fib i r where
  obj F := Map.fib F.map i r
  map t :=
    { app := fun x => t.app x
      naturality := fun _ _ a => (t.naturality a).symm }

end RexHom

end FurtherProofs.CatC.Displayed
