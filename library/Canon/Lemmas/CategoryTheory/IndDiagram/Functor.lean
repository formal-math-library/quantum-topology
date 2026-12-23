/-
Functors on ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Basic
import Mathlib.CategoryTheory.Functor.Currying

/-!
# Functors on filtered diagrams

* `CategoryTheory.IndDiagram.map Φ`: a functor `M ⥤ N` applied to diagrams in `M`.
* `CategoryTheory.IndDiagram.map₂ T`: a functor `M ⥤ N ⥤ P` applied to pairs of diagrams.
-/

universe v u u₁ u₂

namespace CategoryTheory.IndDiagram

variable {M : Type u} [Category.{v} M] {N : Type u₁} [Category.{v} N] {P : Type u₂} [Category.{v} P]

section One

variable (Φ : M ⥤ N)

/-- A functor applied to the members of a diagram. -/
def mapObj (X : IndDiagram M) : IndDiagram N where
  J := X.J
  F := X.F ⋙ Φ

/-- A functor applied to the representatives of a map to a diagram. -/
def mapPoint {m : M} {Y : IndDiagram M} : Point m Y → Point (Φ.obj m) (mapObj Φ Y) :=
  Point.map (Z := mapObj Φ Y) (fun k => k) (fun _ f => Φ.map f)
    fun u f => ⟨u, Φ.map_comp f (Y.F.map u)⟩

theorem mapPoint_pre {m m' : M} {Y : IndDiagram M} (g : m' ⟶ m) (x : Point m Y) :
    mapPoint Φ (Point.pre g x) = Point.pre (Φ.map g) (mapPoint Φ x) := by
  induction x using Point.ind with
  | h k f => exact congrArg Point.mk (Φ.map_comp g f)

/-- A functor applied to the representatives of a morphism of diagrams. -/
def mapHom {X Y : IndDiagram M} (s : X ⟶ Y) : mapObj Φ X ⟶ mapObj Φ Y :=
  Hom.mk (fun j => mapPoint Φ (Hom.at' s j)) fun u =>
    (mapPoint_pre Φ _ _).symm.trans (congrArg (mapPoint Φ) (Hom.pre_at' s u))

theorem rep_mapHom {X Y : IndDiagram M} {s : X ⟶ Y} {j : X.J} {k : Y.J}
    {f : X.F.obj j ⟶ Y.F.obj k} (hf : Rep s f) :
    Rep (X := mapObj Φ X) (Y := mapObj Φ Y) (mapHom Φ s) (Φ.map f) :=
  congrArg (mapPoint Φ) hf

/-- A functor applied to diagrams. -/
def map : IndDiagram M ⥤ IndDiagram N where
  obj := mapObj Φ
  map := mapHom Φ
  map_id X := hom_ext fun j => (rep_mapHom Φ (Rep.id X j)).eq (Rep.id _ j) (Φ.map_id _)
  map_comp s t := hom_ext fun j => by
    obtain ⟨k, f, hf⟩ := exists_rep s j
    obtain ⟨l, g, hg⟩ := exists_rep t k
    exact (rep_mapHom Φ (hf.comp hg)).eq ((rep_mapHom Φ hf).comp (rep_mapHom Φ hg))
      (Φ.map_comp _ _)

end One

section Two

variable (T : M ⥤ N ⥤ P)

/-- A functor of two variables applied to the pairs of members of two diagrams. -/
abbrev mapObj₂ (X : IndDiagram M) (Y : IndDiagram N) : IndDiagram P where
  J := X.J × Y.J
  F := X.F.prod Y.F ⋙ Functor.uncurry.obj T

/-- A functor of two variables applied to the representatives of a map in the second variable. -/
def mapPointRight (X : IndDiagram M) (j : X.J) {n : N} {Y : IndDiagram N} :
    Point n Y → Point ((T.obj (X.F.obj j)).obj n) (mapObj₂ T X Y) :=
  Point.map (Z := mapObj₂ T X Y) (fun k => (j, k)) (fun _ g => (T.obj (X.F.obj j)).map g)
    fun u g => ⟨(𝟙 j, u), by simp⟩

/-- A functor of two variables applied to the representatives of a map in the first variable. -/
def mapPointLeft (Y : IndDiagram N) (k : Y.J) {m : M} {X : IndDiagram M} :
    Point m X → Point ((T.obj m).obj (Y.F.obj k)) (mapObj₂ T X Y) :=
  Point.map (Z := mapObj₂ T X Y) (fun j => (j, k)) (fun _ f => (T.map f).app (Y.F.obj k))
    fun u f => ⟨(u, 𝟙 k), by simp⟩

/-- A functor of two variables applied to a morphism of diagrams in the second variable. -/
def mapHomRight (X : IndDiagram M) {Y Y' : IndDiagram N} (t : Y ⟶ Y') :
    mapObj₂ T X Y ⟶ mapObj₂ T X Y' :=
  Hom.mk (fun i => mapPointRight T X i.1 (Hom.at' t i.2)) fun {i i'} u => by
    obtain ⟨l, g, hg⟩ := exists_rep t i'.2
    have hg' : Hom.at' t i.2 = Point.mk (Y.F.map u.2 ≫ g) :=
      (Hom.pre_at' t u.2).symm.trans (congrArg (Point.pre _) hg)
    rw [hg, hg']
    refine Eq.trans (congrArg (Point.mk (Y := mapObj₂ T X Y') (k := (i'.1, l))) ?_)
      (Point.mk_map (Y := mapObj₂ T X Y') (k := (i.1, l)) (k' := (i'.1, l))
        ((T.obj (X.F.obj i.1)).map (Y.F.map u.2 ≫ g)) (u.1, 𝟙 l))
    simp

/-- A functor of two variables applied to a morphism of diagrams in the first variable. -/
def mapHomLeft {X X' : IndDiagram M} (s : X ⟶ X') (Y : IndDiagram N) :
    mapObj₂ T X Y ⟶ mapObj₂ T X' Y :=
  Hom.mk (fun i => mapPointLeft T Y i.2 (Hom.at' s i.1)) fun {i i'} u => by
    obtain ⟨l, f, hf⟩ := exists_rep s i'.1
    have hf' : Hom.at' s i.1 = Point.mk (X.F.map u.1 ≫ f) :=
      (Hom.pre_at' s u.1).symm.trans (congrArg (Point.pre _) hf)
    rw [hf, hf']
    refine Eq.trans (congrArg (Point.mk (Y := mapObj₂ T X' Y) (k := (l, i'.2))) ?_)
      (Point.mk_map (Y := mapObj₂ T X' Y) (k := (l, i.2)) (k' := (l, i'.2))
        ((T.map (X.F.map u.1 ≫ f)).app (Y.F.obj i.2)) (𝟙 l, u.2))
    simp

theorem rep_mapHomRight (X : IndDiagram M) (j : X.J) {Y Y' : IndDiagram N} {t : Y ⟶ Y'} {k : Y.J}
    {l : Y'.J} {g : Y.F.obj k ⟶ Y'.F.obj l} (hg : Rep t g) :
    Rep (X := mapObj₂ T X Y) (Y := mapObj₂ T X Y') (j := (j, k)) (k := (j, l)) (mapHomRight T X t)
      ((T.obj (X.F.obj j)).map g) :=
  congrArg (mapPointRight T X j) hg

theorem rep_mapHomLeft {X X' : IndDiagram M} {s : X ⟶ X'} {j : X.J} {l : X'.J}
    {f : X.F.obj j ⟶ X'.F.obj l} (hf : Rep s f) (Y : IndDiagram N) (k : Y.J) :
    Rep (X := mapObj₂ T X Y) (Y := mapObj₂ T X' Y) (j := (j, k)) (k := (l, k)) (mapHomLeft T s Y)
      ((T.map f).app (Y.F.obj k)) :=
  congrArg (mapPointLeft T Y k) hf

/-- A functor of two variables applied to diagrams. -/
def map₂ : IndDiagram M ⥤ IndDiagram N ⥤ IndDiagram P where
  obj X :=
    { obj := mapObj₂ T X
      map := mapHomRight T X
      map_id := fun Y => hom_ext fun i =>
        (rep_mapHomRight T X i.1 (Rep.id Y i.2)).eq (Rep.id _ i) (Functor.map_id _ _)
      map_comp := fun t t' => hom_ext fun i => by
        obtain ⟨k, f, hf⟩ := exists_rep t i.2
        obtain ⟨l, g, hg⟩ := exists_rep t' k
        exact (rep_mapHomRight T X i.1 (hf.comp hg)).eq
          ((rep_mapHomRight T X i.1 hf).comp (rep_mapHomRight T X i.1 hg))
          (Functor.map_comp _ _ _) }
  map s :=
    { app := mapHomLeft T s
      naturality := fun Y Y' t => hom_ext fun i => by
        obtain ⟨k, f, hf⟩ := exists_rep s i.1
        obtain ⟨l, g, hg⟩ := exists_rep t i.2
        exact ((rep_mapHomRight T _ i.1 hg).comp (rep_mapHomLeft T hf Y' l)).eq
          ((rep_mapHomLeft T hf Y i.2).comp (rep_mapHomRight T _ k hg)) ((T.map f).naturality g) }
  map_id X := NatTrans.ext <| funext fun Y => hom_ext fun i =>
    (rep_mapHomLeft T (Rep.id X i.1) Y i.2).eq (Rep.id (mapObj₂ T X Y) i)
      (NatTrans.congr_app (T.map_id _) _)
  map_comp s s' := NatTrans.ext <| funext fun Y => hom_ext fun i => by
    obtain ⟨k, f, hf⟩ := exists_rep s i.1
    obtain ⟨l, g, hg⟩ := exists_rep s' k
    exact (rep_mapHomLeft T (hf.comp hg) Y i.2).eq
      ((rep_mapHomLeft T hf Y i.2).comp (rep_mapHomLeft T hg Y i.2))
      (NatTrans.congr_app (T.map_comp f g) _)

theorem rep_uncurry_map {X X' : IndDiagram M} {Y Y' : IndDiagram N} {s : X ⟶ X'} {t : Y ⟶ Y'}
    {i : X.J} {i' : X'.J} {f : X.F.obj i ⟶ X'.F.obj i'} (hf : Rep s f) {j : Y.J} {j' : Y'.J}
    {g : Y.F.obj j ⟶ Y'.F.obj j'} (hg : Rep t g) :
    Rep (X := mapObj₂ T X Y) (Y := mapObj₂ T X' Y') (j := (i, j)) (k := (i', j'))
      ((Functor.uncurry.obj (map₂ T)).map (Prod.mkHom s t))
      ((Functor.uncurry.obj T).map (Prod.mkHom f g)) :=
  (rep_mapHomLeft T hf Y j).comp (rep_mapHomRight T X' i' hg)

end Two

end CategoryTheory.IndDiagram
