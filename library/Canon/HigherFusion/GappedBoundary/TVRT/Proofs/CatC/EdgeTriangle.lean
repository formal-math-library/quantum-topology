/-
The triangle of two composable displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.TransEdge

/-!
# The triangle of two displayed functors

Displayed functors `V ⟶ V'` and `V' ⟶ V''` give a displayed category over `[2]` whose edges are
those of the two functors and of their composite. Transformations act on it.

## Main definitions

* `FurtherProofs.CatC.Displayed.triangle F G`: the displayed category over `[2]`.
* `FurtherProofs.CatC.Displayed.firstFace`, `lastFace`, `longFace`: its edges.
* `FurtherProofs.CatC.Displayed.triangleMap s t`: the action of transformations.
-/

open CategoryTheory HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m : SegalGamma} {V V' V'' : Displayed m (Fin 1)}

/-- The objects of the triangle of two displayed functors. -/
def triangleOb (V V' V'' : Displayed m (Fin 1)) : Fin 3 → ∀ {k : SegalGamma}, (m ⟶ k) → Type
  | 0, _, r => V.Ob 0 r
  | 1, _, r => V'.Ob 0 r
  | 2, _, r => V''.Ob 0 r

/-- The morphisms of the triangle of two displayed functors. -/
def triangleHom (F : Map V V') (G : Map V' V'') : ∀ {i j : Fin 3}, i ≤ j → ∀ {k l : SegalGamma}
    {r : m ⟶ k} (g : k ⟶ l), triangleOb V V' V'' i r → triangleOb V V' V'' j (r ≫ g) → Type
  | 0, 0, _, _, _, _, g, x, y => V.Hom (le_refl 0) g x y
  | 0, 1, _, _, _, _, g, x, y => V'.Hom (le_refl 0) g (F.obj x) y
  | 0, 2, _, _, _, _, g, x, y => V''.Hom (le_refl 0) g (G.obj (F.obj x)) y
  | 1, 1, _, _, _, _, g, x, y => V'.Hom (le_refl 0) g x y
  | 1, 2, _, _, _, _, g, x, y => V''.Hom (le_refl 0) g (G.obj x) y
  | 2, 2, _, _, _, _, g, x, y => V''.Hom (le_refl 0) g x y
  | 1, 0, _, _, _, _, _, _, _ => Empty
  | 2, 0, _, _, _, _, _, _, _ => Empty
  | 2, 1, _, _, _, _, _, _, _ => Empty

/-- The identities of the triangle of two displayed functors. -/
def triangleId (F : Map V V') (G : Map V' V'') : ∀ {i : Fin 3} {k : SegalGamma} {r : m ⟶ k}
    (x : triangleOb V V' V'' i r), triangleHom F G (le_refl i) (𝟙 k) x x
  | 0, _, _, x => V.id x
  | 1, _, _, x => V'.id x
  | 2, _, _, x => V''.id x

/-- The scalars of the triangle of two displayed functors. -/
def triangleScal (F : Map V V') (G : Map V' V'') : ∀ {i : Fin 3} {r : m ⟶ (1 : ℕ)}
    (x : triangleOb V V' V'' i r), ℂ → triangleHom F G (le_refl i) (𝟙 _) x x
  | 0, _, x => V.scal x
  | 1, _, x => V'.scal x
  | 2, _, x => V''.scal x

/-- The composition of the triangle of two displayed functors. -/
def triangleComp (F : Map V V') (G : Map V' V'') : ∀ {i j l : Fin 3} {h : i ≤ j} {h' : j ≤ l}
    {k k' k'' : SegalGamma} {r : m ⟶ k} {g : k ⟶ k'} {g' : k' ⟶ k''}
    {x : triangleOb V V' V'' i r} {y : triangleOb V V' V'' j (r ≫ g)}
    {z : triangleOb V V' V'' l (r ≫ g ≫ g')}, triangleHom F G h g x y →
      triangleHom F G h' (r := r ≫ g) g' y z → triangleHom F G (h.trans h') (g ≫ g') x z
  | 0, 0, 0, _, _, _, _, _, _, _, _, _, _, _, a, b => V.comp a b
  | 0, 0, 1, _, _, _, _, _, _, _, _, _, _, _, a, b => V'.comp (F.map a) b
  | 0, 0, 2, _, _, _, _, _, _, _, _, _, _, _, a, b => V''.comp (G.map (F.map a)) b
  | 0, 1, 1, _, _, _, _, _, _, _, _, _, _, _, a, b => V'.comp a b
  | 0, 1, 2, _, _, _, _, _, _, _, _, _, _, _, a, b => V''.comp (G.map a) b
  | 0, 2, 2, _, _, _, _, _, _, _, _, _, _, _, a, b => V''.comp a b
  | 1, 1, 1, _, _, _, _, _, _, _, _, _, _, _, a, b => V'.comp a b
  | 1, 1, 2, _, _, _, _, _, _, _, _, _, _, _, a, b => V''.comp (G.map a) b
  | 1, 2, 2, _, _, _, _, _, _, _, _, _, _, _, a, b => V''.comp a b
  | 2, 2, 2, _, _, _, _, _, _, _, _, _, _, _, a, b => V''.comp a b
  | 1, 0, _, _, _, _, _, _, _, _, _, _, _, _, a, _ => a.elim
  | 2, 0, _, _, _, _, _, _, _, _, _, _, _, _, a, _ => a.elim
  | 2, 1, _, _, _, _, _, _, _, _, _, _, _, _, a, _ => a.elim
  | 0, 1, 0, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 0, 2, 0, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 0, 2, 1, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 1, 1, 0, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 1, 2, 0, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 1, 2, 1, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 2, 2, 0, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim
  | 2, 2, 1, _, _, _, _, _, _, _, _, _, _, _, _, b => b.elim

/-- The triangle of two displayed functors. -/
def triangle (F : Map V V') (G : Map V' V'') : Displayed m (Fin 3) where
  Ob := triangleOb V V' V''
  Hom := triangleHom F G
  id := triangleId F G
  comp := triangleComp F G
  scal := triangleScal F G
  id_comp {i j h k k' r g x y} a := by
    match i, j with
    | 0, 0 => exact V.id_comp a
    | 0, 1 => exact (comp_congr (F.map_id x) a).trans (V'.id_comp a)
    | 0, 2 =>
      exact (comp_congr ((congrArg G.map (F.map_id x)).trans (G.map_id _)) a).trans (V''.id_comp a)
    | 1, 1 => exact V'.id_comp a
    | 1, 2 => exact (comp_congr (G.map_id x) a).trans (V''.id_comp a)
    | 2, 2 => exact V''.id_comp a
    | 1, 0 | 2, 0 | 2, 1 => exact a.elim
  comp_id {i j h k k' r g x y} a := by
    match i, j with
    | 0, 0 => exact V.comp_id a
    | 0, 1 | 1, 1 => exact V'.comp_id a
    | 0, 2 | 1, 2 | 2, 2 => exact V''.comp_id a
    | 1, 0 | 2, 0 | 2, 1 => exact a.elim
  assoc {i j l n h h' h'' k k' k'' k₃ r g g' g'' x y z w} a b c := by
    match i, j with
    | 1, 0 | 2, 0 | 2, 1 => exact a.elim
    | 0, 0 =>
      match l, n with
      | 0, 0 => exact V.assoc a b c
      | 0, 1 => exact (comp_congr (F.map_comp a b) c).trans (V'.assoc (F.map a) (F.map b) c)
      | 0, 2 =>
        exact (comp_congr ((congrArg G.map (F.map_comp a b)).trans (G.map_comp _ _)) c).trans
          (V''.assoc (G.map (F.map a)) (G.map (F.map b)) c)
      | 1, 1 => exact V'.assoc (F.map a) b c
      | 1, 2 =>
        exact (comp_congr (G.map_comp (F.map a) b) c).trans
          (V''.assoc (G.map (F.map a)) (G.map b) c)
      | 2, 2 => exact V''.assoc (G.map (F.map a)) b c
      | 1, 0 | 2, 0 | 2, 1 => exact c.elim
    | 0, 1 | 1, 1 =>
      match l, n with
      | 0, _ => exact b.elim
      | 1, 1 => exact V'.assoc a b c
      | 1, 2 => exact (comp_congr (G.map_comp a b) c).trans (V''.assoc (G.map a) (G.map b) c)
      | 2, 2 => exact V''.assoc (G.map a) b c
      | 1, 0 | 2, 0 | 2, 1 => exact c.elim
    | 0, 2 | 1, 2 | 2, 2 =>
      match l, n with
      | 0, _ | 1, _ => exact b.elim
      | 2, 2 => exact V''.assoc a b c
      | 2, 0 | 2, 1 => exact c.elim

/-- The first edge of the triangle. -/
def firstFace (F : Map V V') (G : Map V' V'') : mapEdge F ⟶
    (triangle F G).restrict (𝟙 m) (SimplexCategory.δ (2 : Fin 3)).toOrderHom where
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

instance (F : Map V V') (G : Map V' V'') : IsIso (firstFace F G) := by
  refine isIso_of_bijective _ (fun {i k r} => ?_) (fun {i j h k l r g x y} => ?_)
  · match i with
    | 0 => exact Function.bijective_id
    | 1 => exact Function.bijective_id
  · match i, j with
    | 0, 0 => exact Function.bijective_id
    | 0, 1 => exact Function.bijective_id
    | 1, 1 => exact Function.bijective_id
    | 1, 0 => exact absurd h (by decide)

/-- The isomorphism. -/
noncomputable def firstFaceIso (F : Map V V') (G : Map V' V'') : mapEdge F ≅
    (triangle F G).restrict (𝟙 m) (SimplexCategory.δ (2 : Fin 3)).toOrderHom :=
  asIso (firstFace F G)

theorem isVertical_firstFace (F : Map V V') (G : Map V' V'') : IsVertical (firstFace F G) :=
  fun i => match i with
    | 0 => ⟨rfl, rfl⟩
    | 1 => ⟨rfl, rfl⟩

/-- The last edge of the triangle. -/
def lastFace (F : Map V V') (G : Map V' V'') : mapEdge G ⟶
    (triangle F G).restrict (𝟙 m) (SimplexCategory.δ (0 : Fin 3)).toOrderHom where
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

instance (F : Map V V') (G : Map V' V'') : IsIso (lastFace F G) := by
  refine isIso_of_bijective _ (fun {i k r} => ?_) (fun {i j h k l r g x y} => ?_)
  · match i with
    | 0 => exact Function.bijective_id
    | 1 => exact Function.bijective_id
  · match i, j with
    | 0, 0 => exact Function.bijective_id
    | 0, 1 => exact Function.bijective_id
    | 1, 1 => exact Function.bijective_id
    | 1, 0 => exact absurd h (by decide)

/-- The isomorphism. -/
noncomputable def lastFaceIso (F : Map V V') (G : Map V' V'') : mapEdge G ≅
    (triangle F G).restrict (𝟙 m) (SimplexCategory.δ (0 : Fin 3)).toOrderHom :=
  asIso (lastFace F G)

theorem isVertical_lastFace (F : Map V V') (G : Map V' V'') : IsVertical (lastFace F G) :=
  fun i => match i with
    | 0 => ⟨rfl, rfl⟩
    | 1 => ⟨rfl, rfl⟩

/-- The long edge of the triangle. -/
def longFace (F : Map V V') (G : Map V' V'') : mapEdge (F ≫ G : V ⟶ V'') ⟶
    (triangle F G).restrict (𝟙 m) (SimplexCategory.δ (1 : Fin 3)).toOrderHom where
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

instance (F : Map V V') (G : Map V' V'') : IsIso (longFace F G) := by
  refine isIso_of_bijective _ (fun {i k r} => ?_) (fun {i j h k l r g x y} => ?_)
  · match i with
    | 0 => exact Function.bijective_id
    | 1 => exact Function.bijective_id
  · match i, j with
    | 0, 0 => exact Function.bijective_id
    | 0, 1 => exact Function.bijective_id
    | 1, 1 => exact Function.bijective_id
    | 1, 0 => exact absurd h (by decide)

/-- The isomorphism. -/
noncomputable def longFaceIso (F : Map V V') (G : Map V' V'') : mapEdge (F ≫ G : V ⟶ V'') ≅
    (triangle F G).restrict (𝟙 m) (SimplexCategory.δ (1 : Fin 3)).toOrderHom :=
  asIso (longFace F G)

theorem isVertical_longFace (F : Map V V') (G : Map V' V'') : IsVertical (longFace F G) :=
  fun i => match i with
    | 0 => ⟨rfl, rfl⟩
    | 1 => ⟨rfl, rfl⟩

/-- The horizontal composite of transformations. -/
def Trans.hcomp {F F' : Map V V'} {G G' : Map V' V''} (s : Trans F F') (t : Trans G G') :
    Trans (F ≫ G : V ⟶ V'') (F' ≫ G' : V ⟶ V'') where
  app x := V''.comp (G.map (s.app x)) (t.app (F'.obj x))
  naturality {i j h k l r g x y} a := by
    refine (V''.assoc (G.map (s.app x)) (t.app (F'.obj x)) (G'.map (F'.map a))).trans ?_
    refine (congrArg (V''.comp (G.map (s.app x))) (t.naturality (F'.map a))).trans ?_
    refine (V''.assoc (G.map (s.app x)) (G.map (F'.map a))
      (t.app (r := r ≫ g) (F'.obj y))).symm.trans ?_
    refine (comp_congr ((G.map_comp (s.app x) (F'.map a)).symm.trans
      ((congrArg G.map (s.naturality a)).trans (G.map_comp (F.map a) (s.app (r := r ≫ g) y))))
        (t.app (r := r ≫ g) (F'.obj y))).trans ?_
    exact V''.assoc (G.map (F.map a)) (G.map (s.app (r := r ≫ g) y)) (t.app (r := r ≫ g) (F'.obj y))

/-- Transformations act on triangles. -/
def triangleMap {F F' : Map V V'} {G G' : Map V' V''} (s : Trans F F') (t : Trans G G') :
    triangle F' G' ⟶ triangle F G where
  obj x := x
  map {i j h k l r g x y} a := match i, j with
    | 0, 0 => a
    | 1, 1 => a
    | 2, 2 => a
    | 0, 1 => V'.comp (s.app x) a
    | 1, 2 => V''.comp (t.app x) a
    | 0, 2 => V''.comp ((s.hcomp t).app x) a
    | 1, 0 => a.elim
    | 2, 0 => a.elim
    | 2, 1 => a.elim
  map_id {i k r} x := match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  map_comp {i j l h h' k k' k'' r g g' x y z} a b := by
    match i, j with
    | 1, 0 | 2, 0 | 2, 1 => exact a.elim
    | 0, 0 =>
      match l with
      | 0 => rfl
      | 1 =>
        exact (V'.assoc (s.app x) (F'.map a) b).symm.trans ((comp_congr (s.naturality a) b).trans
          (V'.assoc (F.map a) (s.app (r := r ≫ g) y) b))
      | 2 =>
        exact (V''.assoc ((s.hcomp t).app x) (G'.map (F'.map a)) b).symm.trans
          ((comp_congr ((s.hcomp t).naturality a) b).trans
            (V''.assoc (G.map (F.map a)) ((s.hcomp t).app (r := r ≫ g) y) b))
    | 1, 1 =>
      match l with
      | 0 => exact b.elim
      | 1 => rfl
      | 2 =>
        exact (V''.assoc (t.app x) (G'.map a) b).symm.trans ((comp_congr (t.naturality a) b).trans
          (V''.assoc (G.map a) (t.app (r := r ≫ g) y) b))
    | 2, 2 =>
      match l with
      | 0 | 1 => exact b.elim
      | 2 => rfl
    | 0, 1 =>
      match l with
      | 0 => exact b.elim
      | 1 => exact (V'.assoc (s.app x) a b).symm
      | 2 =>
        have h : V''.comp ((s.hcomp t).app x) (G'.map a) =
            V''.comp (G.map (V'.comp (s.app x) a)) (t.app (r := r ≫ g) y) := by
          refine (V''.assoc (G.map (s.app x)) (t.app (F'.obj x)) (G'.map a)).trans ?_
          refine (congrArg (V''.comp (G.map (s.app x))) (t.naturality a)).trans ?_
          refine (V''.assoc (G.map (s.app x)) (G.map a) (t.app (r := r ≫ g) y)).symm.trans ?_
          exact comp_congr (G.map_comp (s.app x) a).symm (t.app (r := r ≫ g) y)
        exact (V''.assoc ((s.hcomp t).app x) (G'.map a) b).symm.trans ((comp_congr h b).trans
          (V''.assoc (G.map (V'.comp (s.app x) a)) (t.app (r := r ≫ g) y) b))
    | 1, 2 =>
      match l with
      | 0 | 1 => exact b.elim
      | 2 => exact (V''.assoc (t.app x) a b).symm
    | 0, 2 =>
      match l with
      | 0 | 1 => exact b.elim
      | 2 => exact (V''.assoc ((s.hcomp t).app x) a b).symm

theorem hasPushes_triangle (F : Map V V') (G : Map V' V'') : (triangle F G).HasPushes := by
  intro i j h k r x
  match i, j with
  | 0, 0 => exact ⟨x, (triangle F G).id x, isPush_id x⟩
  | 1, 1 => exact ⟨x, (triangle F G).id x, isPush_id x⟩
  | 2, 2 => exact ⟨x, (triangle F G).id x, isPush_id x⟩
  | 0, 1 =>
    refine ⟨F.obj x, V'.id (F.obj x), fun {l} h' {k'} g z => ?_⟩
    match l with
    | 0 => exact absurd h' (by decide)
    | 1 => exact isPush_id (W := V') (F.obj x) (le_refl 0) g z
    | 2 =>
      exact (congrArg Function.Bijective (funext fun b => comp_congr (G.map_id (F.obj x)) b)).mpr
        (isPush_id (W := V'') (G.obj (F.obj x)) (le_refl 0) g z)
  | 1, 2 =>
    refine ⟨G.obj x, V''.id (G.obj x), fun {l} h' {k'} g z => ?_⟩
    match l with
    | 0 | 1 => exact absurd h' (by decide)
    | 2 => exact isPush_id (W := V'') (G.obj x) (le_refl 0) g z
  | 0, 2 =>
    refine ⟨G.obj (F.obj x), V''.id (G.obj (F.obj x)), fun {l} h' {k'} g z => ?_⟩
    match l with
    | 0 | 1 => exact absurd h' (by decide)
    | 2 => exact isPush_id (W := V'') (G.obj (F.obj x)) (le_refl 0) g z
  | 1, 0 | 2, 0 | 2, 1 => exact absurd h (by decide)

theorem isVertical_triangleMap {F F' : Map V V'} {G G' : Map V' V''} (s : Trans F F')
    (t : Trans G G') : IsVertical (triangleMap s t) := fun i => match i with
  | 0 => ⟨rfl, rfl⟩
  | 1 => ⟨rfl, rfl⟩
  | 2 => ⟨rfl, rfl⟩

theorem firstFace_naturality {F F' : Map V V'} {G G' : Map V' V''} (s : Trans F F')
    (t : Trans G G') : firstFace F' G' ≫ (restrictFunctor (𝟙 m)
      (SimplexCategory.δ (2 : Fin 3)).toOrderHom).map (triangleMap s t) =
        transMap s ≫ firstFace F G :=
  Map.ext_of_heq (fun {i _ _} _ => match i with
    | 0 => rfl
    | 1 => rfl) fun {i j _ _ _ _ _ _ _} a => by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 1 => rfl
    | 1, 0 => exact a.elim

theorem lastFace_naturality {F F' : Map V V'} {G G' : Map V' V''} (s : Trans F F')
    (t : Trans G G') : lastFace F' G' ≫ (restrictFunctor (𝟙 m)
      (SimplexCategory.δ (0 : Fin 3)).toOrderHom).map (triangleMap s t) =
        transMap t ≫ lastFace F G :=
  Map.ext_of_heq (fun {i _ _} _ => match i with
    | 0 => rfl
    | 1 => rfl) fun {i j _ _ _ _ _ _ _} a => by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 1 => rfl
    | 1, 0 => exact a.elim

theorem longFace_naturality {F F' : Map V V'} {G G' : Map V' V''} (s : Trans F F')
    (t : Trans G G') : longFace F' G' ≫ (restrictFunctor (𝟙 m)
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom).map (triangleMap s t) =
        transMap (s.hcomp t) ≫ longFace F G :=
  Map.ext_of_heq (fun {i _ _} _ => match i with
    | 0 => rfl
    | 1 => rfl) fun {i j _ _ _ _ _ _ _} a => by
    match i, j with
    | 0, 0 => rfl
    | 0, 1 => rfl
    | 1, 1 => rfl
    | 1, 0 => exact a.elim

end FurtherProofs.CatC.Displayed
