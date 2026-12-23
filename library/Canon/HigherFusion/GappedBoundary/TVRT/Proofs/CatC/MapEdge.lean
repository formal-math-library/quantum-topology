/-
The edge of a displayed functor.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.GlueObjects
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexMaps

/-!
# Edges of displayed functors

A displayed functor between displayed categories over `⟨m⟩` gives an edge between them: a morphism
along the edge from `x` to `y` is a morphism from the image of `x` to `y`.

## Main definitions

* `FurtherProofs.CatC.Displayed.mapEdge F`: the edge of a displayed functor.
* `FurtherProofs.CatC.Displayed.transMap`: transformations give maps of edges.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {V V' : Displayed m (Fin 1)}

/-- The objects of the edge of a displayed functor. -/
def edgeOb (V V' : Displayed m (Fin 1)) : Fin 2 → ∀ {k : SegalGamma}, (m ⟶ k) → Type
  | 0, _, r => V.Ob 0 r
  | 1, _, r => V'.Ob 0 r

/-- The morphisms of the edge of a displayed functor. -/
def edgeHom (F : Map V V') : ∀ {i j : Fin 2}, i ≤ j → ∀ {k l : SegalGamma} {r : m ⟶ k} (g : k ⟶ l),
    edgeOb V V' i r → edgeOb V V' j (r ≫ g) → Type
  | 0, 0, _, _, _, _, g, x, y => V.Hom (le_refl 0) g x y
  | 0, 1, _, _, _, _, g, x, y => V'.Hom (le_refl 0) g (F.obj x) y
  | 1, 1, _, _, _, _, g, x, y => V'.Hom (le_refl 0) g x y
  | 1, 0, _, _, _, _, _, _, _ => Empty

/-- The identities of the edge of a displayed functor. -/
def edgeId (F : Map V V') : ∀ {i : Fin 2} {k : SegalGamma} {r : m ⟶ k} (x : edgeOb V V' i r),
    edgeHom F (le_refl i) (𝟙 k) x x
  | 0, _, _, x => V.id x
  | 1, _, _, x => V'.id x

/-- The composition of the edge of a displayed functor. -/
def edgeComp (F : Map V V') : ∀ {i j l : Fin 2} {h : i ≤ j} {h' : j ≤ l} {k k' k'' : SegalGamma}
    {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''} {x : edgeOb V V' i r} {y : edgeOb V V' j (r ≫ g)}
    {z : edgeOb V V' l (r ≫ g ≫ g')}, edgeHom F h g x y → edgeHom F h' (r := r ≫ g) g' y z →
      edgeHom F (h.trans h') (g ≫ g') x z
  | 0, 0, 0, _, _, _, _, _, _, _, _, _, _, _, a, b => V.comp a b
  | 0, 0, 1, _, _, _, _, _, _, _, _, _, _, _, a, b => V'.comp (F.map a) b
  | 0, 1, 1, _, _, _, _, _, _, _, _, _, _, _, a, b => V'.comp a b
  | 1, 1, 1, _, _, _, _, _, _, _, _, _, _, _, a, b => V'.comp a b
  | 1, 0, _, _, _, _, _, _, _, _, _, _, _, _, a, _ => a.elim
  | 0, 1, 0, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 1, 1, 0, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim

/-- The scalars of the edge of a displayed functor. -/
def edgeScal (F : Map V V') : ∀ {i : Fin 2} {r : m ⟶ (1 : ℕ)} (x : edgeOb V V' i r),
    ℂ → edgeHom F (le_refl i) (𝟙 _) x x
  | 0, _, x => V.scal x
  | 1, _, x => V'.scal x

/-- The edge of a displayed functor. -/
def mapEdge (F : Map V V') : Displayed m (Fin 2) where
  Ob := edgeOb V V'
  Hom := edgeHom F
  id := edgeId F
  comp := edgeComp F
  scal := edgeScal F
  id_comp {i j h k k' r g x y} a := by
    match i, j with
    | 0, 0 => exact V.id_comp a
    | 0, 1 => exact (comp_congr (F.map_id x) a).trans (V'.id_comp a)
    | 1, 1 => exact V'.id_comp a
    | 1, 0 => exact a.elim
  comp_id {i j h k k' r g x y} a := by
    match i, j with
    | 0, 0 => exact V.comp_id a
    | 0, 1 => exact V'.comp_id a
    | 1, 1 => exact V'.comp_id a
    | 1, 0 => exact a.elim
  assoc {i j l n h h' h'' k k' k'' k₃ r g g' g'' x y z w} a b c := by
    match i, j with
    | 1, 0 => exact a.elim
    | 0, 0 =>
      match l, n with
      | 0, 0 => exact V.assoc a b c
      | 0, 1 => exact (comp_congr (F.map_comp a b) c).trans (V'.assoc (F.map a) (F.map b) c)
      | 1, 1 => exact V'.assoc (F.map a) b c
      | 1, 0 => exact c.elim
    | 0, 1 | 1, 1 =>
      match l, n with
      | 1, 1 => exact V'.assoc a b c
      | 1, 0 => exact c.elim
      | 0, _ => exact b.elim

/-- A displayed category over a point is its vertex. -/
theorem vertex_obj (V : Displayed m (Fin 1)) (i : Fin 1) : (vertex i).obj V = V :=
  congrArg (fun t => V.restrict (𝟙 m) t) (Subsingleton.elim (OrderHom.const (Fin 1) i) OrderHom.id)

theorem vertex_zero_mapEdge (F : Map V V') : (vertex 0).obj (mapEdge F) = V :=
  vertex_obj V 0

theorem vertex_one_mapEdge (F : Map V V') : (vertex 1).obj (mapEdge F) = V' :=
  vertex_obj V' 0

/-- A transformation gives a map of edges in the other direction. -/
def transMap {F G : Map V V'} (t : Trans F G) : mapEdge G ⟶ mapEdge F where
  obj x := x
  map {i j h k l r g x y} a := match i, j with
    | 0, 0 => a
    | 0, 1 => V'.comp (t.app x) a
    | 1, 1 => a
    | 1, 0 => a.elim
  map_id {i k r} x := match i with
    | 0 => rfl
    | 1 => rfl
  map_comp {i j l h h' k k' k'' r g g' x y z} a b := by
    match i, j, l with
    | 0, 0, 0 => rfl
    | 0, 0, 1 =>
      exact (V'.assoc (t.app x) (G.map a) b).symm.trans ((comp_congr (t.naturality a) b).trans
        (V'.assoc (F.map a) (t.app (r := r ≫ g) y) b))
    | 0, 1, 1 => exact (V'.assoc (t.app x) a b).symm
    | 1, 1, 1 => rfl
    | 0, 1, 0 => exact b.elim
    | 1, 0, 0 => exact a.elim
    | 1, 0, 1 => exact a.elim
    | 1, 1, 0 => exact b.elim

theorem isVertical_transMap {F G : Map V V'} (t : Trans F G) : IsVertical (transMap t) := fun i =>
  match i with
  | 0 => ⟨rfl, rfl⟩
  | 1 => ⟨rfl, rfl⟩

end FurtherProofs.CatC.Displayed
