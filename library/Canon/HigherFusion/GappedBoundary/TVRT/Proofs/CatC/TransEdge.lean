/-
Composition and restriction of transformations of displayed functors and of their maps of edges.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.MapEdgeRex
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexHom

/-!
# Transformations of displayed functors and maps of edges

Transformations compose and restrict, and so do the maps of edges that they give.

## Main definitions

* `FurtherProofs.CatC.Displayed.Trans.id`, `Trans.comp`, `Trans.restrict`, `Trans.fib`
* `FurtherProofs.CatC.Displayed.edgeRestrictIso`: the edge of a restriction is the restriction of
  the edge.
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m m' : SegalGamma} {P : Type} [Preorder P]

section

variable {V V' : Displayed m P} {F G H : Map V V'}

/-- The identity transformation. -/
@[simps]
def Trans.id (F : Map V V') : Trans F F where
  app x := V'.id (F.obj x)
  naturality _ := (V'.id_comp _).trans (V'.comp_id _).symm

/-- Composition of transformations. -/
@[simps]
def Trans.comp (t : Trans F G) (t' : Trans G H) : Trans F H where
  app x := V'.comp (t.app x) (t'.app x)
  naturality {_ _ _ _ _ r g x y} a :=
    (V'.assoc (t.app x) (t'.app x) (H.map a)).trans
      ((congrArg (V'.comp (t.app x)) (t'.naturality a)).trans
        ((V'.assoc (t.app x) (G.map a) (t'.app (r := r ≫ g) y)).symm.trans
          ((comp_congr (t.naturality a) (t'.app (r := r ≫ g) y)).trans
            (V'.assoc (F.map a) (t.app (r := r ≫ g) y) (t'.app (r := r ≫ g) y)))))

/-- Restriction of transformations. -/
@[simps]
def Trans.restrict (t : Trans F G) (f : m ⟶ m') :
    Trans ((restrictFunctor f OrderHom.id).map F) ((restrictFunctor f OrderHom.id).map G) where
  app x := t.app x
  naturality a := t.naturality a

/-- A transformation over one map of finite pointed sets. -/
def Trans.fib (t : Trans F G) (i : P) {k : SegalGamma}
    (r : m ⟶ k) : F.fib i r ⟶ G.fib i r where
  app x := t.app x
  naturality _ _ a := (t.naturality a).symm

end

section

variable {V V' : Displayed m (Fin 1)} {F G H : Map V V'}

theorem transMap_injective :
    Function.Injective (transMap (F := F) (G := G)) := fun _ t' h =>
  (existsUnique_transMap (isVertical_transMap t')).unique h rfl

theorem transMap_id (F : Map V V') : transMap (Trans.id F) = 𝟙 (mapEdge F) :=
  Map.ext_of_heq (fun _ => rfl) fun {i j _ _ _ _ _ _ _} a => by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact heq_of_eq (V'.id_comp a)
    | 1, 1 => rfl
    | 1, 0 => exact a.elim

theorem transMap_comp (t : Trans F G) (t' : Trans G H) :
    transMap (t.comp t') = transMap t' ≫ transMap t :=
  Map.ext_of_heq (fun _ => rfl) fun {i j _ _ _ _ _ x _} a => by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => exact heq_of_eq (V'.assoc (t.app (i := 0) x) (t'.app (i := 0) x) a)
    | 1, 1 => rfl
    | 1, 0 => exact a.elim

/-- The edge of a restriction is the restriction of the edge. -/
def edgeRestrict (F : Map V V') (f : m ⟶ m') :
    mapEdge ((restrictFunctor f OrderHom.id).map F) ⟶ (mapEdge F).restrict f OrderHom.id where
  obj {i k r} x := match i with
    | 0 => x
    | 1 => x
  map {i j h k l r g x y} a := match i, j with
    | 0, 0 => a
    | 0, 1 => a
    | 1, 1 => a
    | 1, 0 => a.elim
  map_id {i k r} x := match i with
    | 0 => rfl
    | 1 => rfl
  map_comp {i j l h h' k k' k'' r g g' x y z} a b := by
    match i, j, l with
    | 0, 0, 0 => rfl
    | 0, 0, 1 => rfl
    | 0, 1, 1 => rfl
    | 1, 1, 1 => rfl
    | 0, 1, 0 => exact b.elim
    | 1, 0, 0 => exact a.elim
    | 1, 0, 1 => exact a.elim
    | 1, 1, 0 => exact b.elim

instance (F : Map V V') (f : m ⟶ m') : IsIso (edgeRestrict F f) := by
  refine isIso_of_bijective _ (fun {i k r} => ?_) (fun {i j h k l r g x y} => ?_)
  · match i with
    | 0 => exact Function.bijective_id
    | 1 => exact Function.bijective_id
  · match i, j with
    | 0, 0 => exact Function.bijective_id
    | 0, 1 => exact Function.bijective_id
    | 1, 1 => exact Function.bijective_id
    | 1, 0 => exact absurd h (by decide)

/-- The edge of a restriction is the restriction of the edge. -/
noncomputable def edgeRestrictIso (F : Map V V') (f : m ⟶ m') :
    mapEdge ((restrictFunctor f OrderHom.id).map F) ≅ (mapEdge F).restrict f OrderHom.id :=
  asIso (edgeRestrict F f)

theorem isVertical_edgeRestrict (F : Map V V') (f : m ⟶ m') : IsVertical (edgeRestrict F f) :=
  fun i => match i with
    | 0 => ⟨rfl, rfl⟩
    | 1 => ⟨rfl, rfl⟩

theorem edgeRestrict_naturality (t : Trans F G) (f : m ⟶ m') :
    edgeRestrict G f ≫ (restrictFunctor f OrderHom.id).map (transMap t) =
      transMap (t.restrict f) ≫ edgeRestrict F f :=
  Map.ext_of_heq (fun {i _ _} _ => match i with
    | 0 => rfl
    | 1 => rfl) fun {i j _ _ _ _ _ _ _} a => by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 1 => rfl
    | 1, 0 => exact a.elim

end

end FurtherProofs.CatC.Displayed
