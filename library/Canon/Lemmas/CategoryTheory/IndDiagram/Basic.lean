/-
Filtered diagrams as objects of the ind-completion of a category.
-/
import Mathlib.CategoryTheory.Filtered.Basic

/-!
# Ind-objects as filtered diagrams

The ind-completion of a category `M` has a model whose objects are the small filtered diagrams in
`M`.  A morphism from `(J, F)` to `(K, G)` gives, for every index `j`, a morphism from `F j` to some
`G k` up to passing to later indices, compatibly in `j`.  Functors and natural isomorphisms extend
to this model index by index, so the equations between them do as well.

* `CategoryTheory.IndDiagram M`: the category of small filtered diagrams in `M`.
* `CategoryTheory.IndDiagram.Rep s f`: the morphism `f : F j ⟶ G k` represents `s` at `j`.
* `CategoryTheory.IndDiagram.level`: morphisms given by one morphism at each index.
-/

universe v u

namespace CategoryTheory

/-- A small filtered diagram in the category `M`. -/
structure IndDiagram (M : Type u) [Category.{v} M] where
  /-- The indices. -/
  J : Type v
  [category : SmallCategory J]
  [isFiltered : IsFiltered J]
  /-- The diagram. -/
  F : J ⥤ M

namespace IndDiagram

variable {M : Type u} [Category.{v} M]

instance (X : IndDiagram M) : SmallCategory X.J := X.category

instance (X : IndDiagram M) : IsFiltered X.J := X.isFiltered

/-- A morphism from an object to a later member of a diagram represents the same map to the
diagram. -/
def Later (m : M) (Y : IndDiagram M) (p q : Σ k : Y.J, m ⟶ Y.F.obj k) : Prop :=
  ∃ u : p.1 ⟶ q.1, q.2 = p.2 ≫ Y.F.map u

/-- The maps from an object to a diagram. -/
def Point (m : M) (Y : IndDiagram M) : Type v :=
  Quot (Later m Y)

namespace Point

variable {m m' m'' : M} {X Y Z : IndDiagram M}

/-- The map represented by a morphism to a member of the diagram. -/
def mk {k : Y.J} (f : m ⟶ Y.F.obj k) : Point m Y :=
  Quot.mk _ ⟨k, f⟩

theorem mk_map {k k' : Y.J} (f : m ⟶ Y.F.obj k) (u : k ⟶ k') :
    (mk (f ≫ Y.F.map u) : Point m Y) = mk f :=
  (Quot.sound ⟨u, rfl⟩).symm

/-- Every map from an object to a diagram is represented by a morphism. -/
theorem ind {P : Point m Y → Prop} (h : ∀ k (f : m ⟶ Y.F.obj k), P (mk f)) (x : Point m Y) : P x :=
  Quot.ind (fun p => h p.1 p.2) x

/-- A map to a diagram after a morphism. -/
def pre (g : m' ⟶ m) : Point m Y → Point m' Y :=
  Quot.map (fun p => ⟨p.1, g ≫ p.2⟩) fun p q ⟨u, hu⟩ => ⟨u, by simp [hu]⟩

@[simp]
theorem pre_mk (g : m' ⟶ m) {k : Y.J} (f : m ⟶ Y.F.obj k) :
    pre g (mk f : Point m Y) = mk (g ≫ f) :=
  rfl

@[simp]
theorem pre_id (x : Point m Y) : pre (𝟙 m) x = x := by
  induction x using ind with
  | h k f => simp

theorem pre_pre (g : m' ⟶ m) (h : m'' ⟶ m') (x : Point m Y) : pre h (pre g x) = pre (h ≫ g) x := by
  induction x using ind with
  | h k f => simp

section Map

variable {N : Type*} [Category.{v} N] {n : N} {Z : IndDiagram N} (φ : Y.J → Z.J)
  (γ : ∀ k, (m ⟶ Y.F.obj k) → (n ⟶ Z.F.obj (φ k)))
  (h : ∀ {k k' : Y.J} (u : k ⟶ k') (f : m ⟶ Y.F.obj k),
    ∃ v : φ k ⟶ φ k', γ k' (f ≫ Y.F.map u) = γ k f ≫ Z.F.map v)

/-- A map to a diagram gives a map to another one when its representatives do. -/
def map : Point m Y → Point n Z :=
  Quot.map (fun p => ⟨φ p.1, γ p.1 p.2⟩) (by
    rintro ⟨k, f⟩ ⟨k', f'⟩ ⟨u, hu⟩
    dsimp only at u hu
    subst hu
    exact h u f)

@[simp]
theorem map_mk {k : Y.J} (f : m ⟶ Y.F.obj k) : map φ γ h (mk f) = mk (γ k f) :=
  rfl

end Map

end Point

/-- A morphism of diagrams: a compatible family of maps from the members of the first to the
second. -/
@[ext]
structure Hom (X Y : IndDiagram M) where
  /-- The map from the member at an index. -/
  at' (j : X.J) : Point (X.F.obj j) Y
  /-- The maps are compatible. -/
  pre_at' {j j' : X.J} (u : j ⟶ j') : Point.pre (X.F.map u) (at' j') = at' j

/-- A map from an object to a diagram followed by a morphism of diagrams. -/
def Hom.post {X Y : IndDiagram M} (s : Hom X Y) {m : M} : Point m X → Point m Y :=
  Quot.lift (fun p => Point.pre p.2 (s.at' p.1)) (by
    rintro ⟨k, f⟩ ⟨k', f'⟩ ⟨u, hu⟩
    dsimp only at u hu
    subst hu
    dsimp only
    rw [← Point.pre_pre, s.pre_at'])

@[simp]
theorem Hom.post_mk {X Y : IndDiagram M} (s : Hom X Y) {m : M} {k : X.J} (f : m ⟶ X.F.obj k) :
    s.post (Point.mk f) = Point.pre f (s.at' k) :=
  rfl

theorem Hom.post_pre {X Y : IndDiagram M} (s : Hom X Y) {m m' : M} (g : m' ⟶ m) (x : Point m X) :
    s.post (Point.pre g x) = Point.pre g (s.post x) := by
  induction x using Point.ind with
  | h k f => simp [Point.pre_pre]

/-- The category of small filtered diagrams in `M`, a model of the ind-completion. -/
instance : Category (IndDiagram M) where
  Hom := Hom
  id X := ⟨fun j => Point.mk (𝟙 (X.F.obj j)), fun {j j'} u => by
    rw [Point.pre_mk, Category.comp_id, ← Point.mk_map (𝟙 _) u, Category.id_comp]⟩
  comp s t := ⟨fun j => t.post (s.at' j), fun u => by rw [← Hom.post_pre, s.pre_at']⟩
  id_comp s := by
    ext j
    simp
  comp_id {X Y} s := by
    ext j
    change Hom.post _ (s.at' j) = s.at' j
    induction s.at' j using Point.ind with
    | h k f => simp
  assoc {W X Y Z} s t r := by
    ext j
    change r.post (t.post (s.at' j)) = Hom.post _ (s.at' j)
    induction s.at' j using Point.ind with
    | h k f => simp [Hom.post_pre]

/-- A morphism from the member at `j` to a member of the second diagram represents the morphism `s`
of diagrams at `j`. -/
def Rep {X Y : IndDiagram M} (s : X ⟶ Y) {j : X.J} {k : Y.J} (f : X.F.obj j ⟶ Y.F.obj k) : Prop :=
  Hom.at' s j = Point.mk f

theorem exists_rep {X Y : IndDiagram M} (s : X ⟶ Y) (j : X.J) :
    ∃ (k : Y.J) (f : X.F.obj j ⟶ Y.F.obj k), Rep s f := by
  obtain ⟨⟨k, f⟩, h⟩ := Quot.exists_rep (Hom.at' s j)
  exact ⟨k, f, h.symm⟩

namespace Rep

variable {X Y Z : IndDiagram M}

theorem id (X : IndDiagram M) (j : X.J) : Rep (𝟙 X) (𝟙 (X.F.obj j)) :=
  rfl

theorem comp {s : X ⟶ Y} {t : Y ⟶ Z} {j : X.J} {k : Y.J} {l : Z.J} {f : X.F.obj j ⟶ Y.F.obj k}
    {g : Y.F.obj k ⟶ Z.F.obj l} (hf : Rep s f) (hg : Rep t g) : Rep (s ≫ t) (f ≫ g) :=
  (congrArg (Hom.post t) hf).trans (congrArg (Point.pre f) hg)

theorem congr {s t : X ⟶ Y} (h : s = t) {j : X.J} {k : Y.J} {f : X.F.obj j ⟶ Y.F.obj k}
    (hf : Rep t f) : Rep s f :=
  h ▸ hf

/-- Two morphisms with the same representative at an index agree there. -/
theorem eq {s t : X ⟶ Y} {j : X.J} {k : Y.J} {f g : X.F.obj j ⟶ Y.F.obj k} (hf : Rep s f)
    (hg : Rep t g) (h : f = g) : Hom.at' s j = Hom.at' t j :=
  hf.trans ((congrArg Point.mk h).trans hg.symm)

end Rep

theorem hom_ext {X Y : IndDiagram M} {s t : X ⟶ Y} (h : ∀ j, Hom.at' s j = Hom.at' t j) : s = t :=
  Hom.ext (funext h)

/-- An object, as a diagram with one index. -/
abbrev ofObj (m : M) : IndDiagram M where
  J := Discrete PUnit
  F := (Functor.const _).obj m

section Level

variable {X Y : IndDiagram M} (φ : X.J → Y.J) (η : ∀ j, X.F.obj j ⟶ Y.F.obj (φ j))
  (h : ∀ {j j' : X.J} (u : j ⟶ j'), ∃ v : φ j ⟶ φ j', X.F.map u ≫ η j' = η j ≫ Y.F.map v)

/-- The morphism given by one morphism at each index. -/
def level : X ⟶ Y :=
  Hom.mk (fun j => Point.mk (η j)) fun u => by
    obtain ⟨v, hv⟩ := h u
    rw [Point.pre_mk, hv, Point.mk_map]

end Level

end IndDiagram

end CategoryTheory
