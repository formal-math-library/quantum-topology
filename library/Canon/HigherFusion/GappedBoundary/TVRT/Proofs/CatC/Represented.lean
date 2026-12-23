/-
The displayed category represented by a unit object.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Composites
import Canon.Lemmas.FurtherProofs.CatC.Displayed

/-!
# Represented displayed categories

A string of 1-morphisms of a diagram of 2-categories over Segal's category `Γ` represents a
displayed category: its objects over the vertex `i` and a map of finite pointed sets are the
1-morphisms from the unit to the image of the vertex, and a morphism over the edge from `i` to `j`
is a 2-morphism out of the composite with the edge. Restriction of strings is restriction of
displayed categories, by definition.

## Main definitions

* `FurtherProofs.CatC.Skeleton Q m P`: the vertices, edges and triangles of a string.
* `FurtherProofs.CatC.Skeleton.restrict`: restriction of strings.
* `FurtherProofs.CatC.Skeleton.represented`: the displayed category.
-/

open CategoryTheory HigherCat Simplicial Opposite

noncomputable section

namespace FurtherProofs.CatC

variable {Q : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{0, 0}} {m k l : SegalGamma}

/-- A triangle whose sides are equal to given ones. -/
@[simps]
def Triangle.ofEq (V : Simplices Q 2 m) {a b c : Simplices Q 1 m} (h₁ : side₀₁.obj V = a)
    (h₂ : side₁₂.obj V = b) (h₃ : side₀₂.obj V = c) : Triangle a b c :=
  ⟨V, eqToIso h₁, eqToIso h₂, eqToIso h₃⟩

theorem Triangle.push_ofEq (g : m ⟶ k) (V : Simplices Q 2 m) {a b c : Simplices Q 1 m}
    (h₁ : side₀₁.obj V = a) (h₂ : side₁₂.obj V = b) (h₃ : side₀₂.obj V = c) :
    (Triangle.ofEq V h₁ h₂ h₃).push g = Triangle.ofEq ((Images.push g).obj V)
      (congrArg (Images.push g).obj h₁) (congrArg (Images.push g).obj h₂)
      (congrArg (Images.push g).obj h₃) :=
  congr (congr (congrArg (Triangle.mk _) (eqToIso_map (Images.push g) _))
    (eqToIso_map (Images.push g) _)) (eqToIso_map (Images.push g) _)

variable [IsStringGamma Q]

variable (Q) in
/-- The vertices, edges and triangles of a string of 1-morphisms over a preorder. -/
@[ext]
structure Skeleton (m : SegalGamma) (P : Type) [Preorder P] : Type where
  /-- The vertices. -/
  pt : P → Simplices Q 0 m
  /-- The edges. -/
  edge : ∀ {i j : P}, i ≤ j → Simplices Q 1 m
  /-- The triangles. -/
  tri : ∀ {i j l : P}, i ≤ j → j ≤ l → Simplices Q 2 m
  vertex_zero : ∀ {i j : P} (h : i ≤ j), (vertex 0).obj (edge h) = pt i
  vertex_one : ∀ {i j : P} (h : i ≤ j), (vertex 1).obj (edge h) = pt j
  side₀₁_tri : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), side₀₁.obj (tri h h') = edge h
  side₁₂_tri : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), side₁₂.obj (tri h h') = edge h'
  side₀₂_tri : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), side₀₂.obj (tri h h') = edge (h.trans h')
  edge_refl : ∀ i, edge (le_refl i) = one.obj (pt i)
  tri_refl : ∀ i, tri (le_refl i) (le_refl i) = (face (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)).obj (pt i)
  map_left : ∀ {i j : P} (h : i ≤ j), (Triangle.ofEq (tri (le_refl i) h) (side₀₁_tri _ _)
    (side₁₂_tri _ _) (side₀₂_tri _ _)).map (Triangle.left (vertex_zero h)) (eqToHom (edge_refl i))
      (𝟙 _) = 𝟙 _
  map_right : ∀ {i j : P} (h : i ≤ j), (Triangle.ofEq (tri h (le_refl j)) (side₀₁_tri _ _)
    (side₁₂_tri _ _) (side₀₂_tri _ _)).map (Triangle.right (vertex_one h)) (𝟙 _)
      (eqToHom (edge_refl j)) = 𝟙 _
  isTetra : ∀ {i j l o : P} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ o), IsTetra
    (Triangle.ofEq (tri h h') (side₀₁_tri _ _) (side₁₂_tri _ _) (side₀₂_tri _ _))
    (Triangle.ofEq (tri (h.trans h') h'') (side₀₁_tri _ _) (side₁₂_tri _ _) (side₀₂_tri _ _))
    (Triangle.ofEq (tri h' h'') (side₀₁_tri _ _) (side₁₂_tri _ _) (side₀₂_tri _ _))
    (Triangle.ofEq (tri h (h'.trans h'')) (side₀₁_tri _ _) (side₁₂_tri _ _) (side₀₂_tri _ _))

namespace Skeleton

variable {P P' : Type} [Preorder P] [Preorder P'] (x : Skeleton Q m P)

/-- The triangles with their sides. -/
abbrev triangle {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    Triangle (x.edge h) (x.edge h') (x.edge (h.trans h')) :=
  Triangle.ofEq (x.tri h h') (x.side₀₁_tri _ _) (x.side₁₂_tri _ _) (x.side₀₂_tri _ _)

theorem push_map_left {i j : P} (h : i ≤ j) (r : m ⟶ k) :
    ((x.triangle (le_refl i) h).push r).map (Triangle.left (u := (Images.push r).obj (x.edge h))
      (p := (Images.push r).obj (x.pt i)) (congrArg (Images.push r).obj (x.vertex_zero h)))
        (eqToHom (congrArg (Images.push r).obj (x.edge_refl i))) (𝟙 _) = 𝟙 _ := by
  have := congrArg (Images.push r).map (x.map_left h)
  rwa [← Triangle.push_map, Triangle.push_left, eqToHom_map, CategoryTheory.Functor.map_id] at this

theorem push_map_right {i j : P} (h : i ≤ j) (r : m ⟶ k) :
    ((x.triangle h (le_refl j)).push r).map (Triangle.right (u := (Images.push r).obj (x.edge h))
      (p := (Images.push r).obj (x.pt j)) (congrArg (Images.push r).obj (x.vertex_one h)))
        (𝟙 _) (eqToHom (congrArg (Images.push r).obj (x.edge_refl j))) = 𝟙 _ := by
  have := congrArg (Images.push r).map (x.map_right h)
  rwa [← Triangle.push_map, Triangle.push_right, eqToHom_map, CategoryTheory.Functor.map_id] at this

/-- Restriction along a map of finite pointed sets and a monotone map. -/
@[simps]
def restrict (f : m ⟶ k) (t : P' →o P) : Skeleton Q k P' where
  pt i := (Images.push f).obj (x.pt (t i))
  edge h := (Images.push f).obj (x.edge (t.monotone h))
  tri h h' := (Images.push f).obj (x.tri (t.monotone h) (t.monotone h'))
  vertex_zero h := congrArg (Images.push f).obj (x.vertex_zero (t.monotone h))
  vertex_one h := congrArg (Images.push f).obj (x.vertex_one (t.monotone h))
  side₀₁_tri h h' := congrArg (Images.push f).obj (x.side₀₁_tri (t.monotone h) (t.monotone h'))
  side₁₂_tri h h' := congrArg (Images.push f).obj (x.side₁₂_tri (t.monotone h) (t.monotone h'))
  side₀₂_tri h h' := congrArg (Images.push f).obj (x.side₀₂_tri (t.monotone h) (t.monotone h'))
  edge_refl i := congrArg (Images.push f).obj (x.edge_refl (t i))
  tri_refl i := congrArg (Images.push f).obj (x.tri_refl (t i))
  map_left h := by
    have := x.push_map_left (t.monotone h) f
    rwa [Triangle.push_ofEq] at this
  map_right h := by
    have := x.push_map_right (t.monotone h) f
    rwa [Triangle.push_ofEq] at this
  isTetra h h' h'' := by
    have := (x.isTetra (t.monotone h) (t.monotone h') (t.monotone h'')).push f
    rwa [Triangle.push_ofEq, Triangle.push_ofEq, Triangle.push_ofEq, Triangle.push_ofEq] at this

/-- The images of the triangles, with their sides. -/
abbrev pushTriangle (r : m ⟶ k) {i j l : P} (h : i ≤ j) (h' : j ≤ l) :
    Triangle ((Images.push r).obj (x.edge h)) ((Images.push r).obj (x.edge h'))
      ((Images.push r).obj (x.edge (h.trans h'))) :=
  (x.restrict r OrderHom.id).triangle h h'

variable (b : ∀ k, Simplices Q 0 k) (sc : ℂ → (one.obj (b (1 : ℕ)) ⟶ one.obj (b (1 : ℕ))))

theorem vertex_eq_zero {r : m ⟶ k} {u : Simplices Q 1 k} {i j : P} (h : i ≤ j)
    (hu : (vertex 1).obj u = (Images.push r).obj (x.pt i)) :
    (vertex 1).obj u = (vertex 0).obj ((Images.push r).obj (x.edge h)) :=
  hu.trans (congrArg (Images.push r).obj (x.vertex_zero h)).symm

/-- The displayed category represented by a unit object. -/
def represented : Displayed m P where
  Ob i k r := {u : Simplices Q 1 k //
    (vertex 0).obj u = b k ∧ (vertex 1).obj u = (Images.push r).obj (x.pt i)}
  Hom h k l r g u w := (Images.push g).obj (comp u.1 ((Images.push r).obj (x.edge h))
    (x.vertex_eq_zero h u.2.2)) ⟶ w.1
  id {i k r} u := unitor (p := (Images.push r).obj (x.pt i)) u.2.2
    (congrArg (Images.push r).obj (x.edge_refl i)) (x.vertex_eq_zero (le_refl i) u.2.2)
  comp {i j l h h' k k' k'' r g g' u w z} a b :=
    (Images.push g').map (extend (x.pushTriangle r h h') _ g a) ≫ b
  scal {i r} u z := unitor (p := (Images.push r).obj (x.pt i)) u.2.2
    (congrArg (Images.push r).obj (x.edge_refl i)) (x.vertex_eq_zero (le_refl i) u.2.2) ≫
      (Triangle.left u.2.1).map (Triangle.left u.2.1) (sc z) (𝟙 u.1)
  id_comp {i j h k k' r g u w} a := by
    have := extend_unitor (hu := x.vertex_eq_zero (le_refl i) u.2.2)
      (p := (Images.push r).obj (x.pt i)) (x.pushTriangle r (le_refl i) h)
      (congrArg (Images.push r).obj (x.edge_refl i)) u.2.2
      (congrArg (Images.push r).obj (x.vertex_zero h)) ((x.restrict r OrderHom.id).map_left h)
    refine (congrArg (fun t => (Images.push g).map t ≫ a) this).trans ?_
    exact (congrArg (· ≫ a) ((Images.push g).map_id _)).trans (Category.id_comp a)
  comp_id {i j h k k' r g u w} a :=
    extend_comp_unitor (x.vertex_eq_zero h u.2.2) g (p := (Images.push r).obj (x.pt j))
      (x.pushTriangle r h (le_refl j)) (congrArg (Images.push r).obj (x.edge_refl j))
      (congrArg (Images.push r).obj (x.vertex_one h)) ((x.restrict r OrderHom.id).map_right h) a
      w.2.2 _
  assoc {i j l n h h' h'' k k' k'' k₃ r g g' g'' u w z y} a b c := by
    have := extend_extend (hu := x.vertex_eq_zero h u.2.2) g
      ((x.restrict r OrderHom.id).isTetra h h' h'') g' a (x.vertex_eq_zero h' w.2.2) b
    rw [Triangle.push_ofEq] at this
    refine (congrArg (fun t => (Images.push g'').map t ≫ c) this).trans ?_
    exact (congrArg (· ≫ c) ((Images.push g'').map_comp _ _)).trans (Category.assoc _ _ _)

theorem represented_restrict (f : m ⟶ k) (t : P' →o P) :
    (x.restrict f t).represented b sc = (x.represented b sc).restrict f t :=
  Displayed.ext (rfl) (HEq.rfl) (HEq.rfl) (HEq.rfl) (HEq.rfl)

end Skeleton

end FurtherProofs.CatC

end
