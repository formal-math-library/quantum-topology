import Canon.Bridge.Proofs.TensorCat.TC.Universe.HigherCategory.TensorMorita.Model
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.DiscreteLift

/-!
# Anchored cells

A vertex of a diagram of triple simplicial spaces is anchored when its restrictions to the vertices
in each of the first two directions are degenerate in the later ones. The anchored vertices form a
diagram of sets, which maps to the classifications in those directions. All cells that the axioms of
a model ask for are anchored, as their ends are cells of lower dimension; they are cells of the
diagram of anchored vertices with the same faces.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace Canon

open MultiSimplicialSpace

namespace GammaSpace

variable (X : GammaSpace.{w} 3)

/-- The vertices of a diagram of triple simplicial spaces. -/
abbrev vertexSets : SegalGamma × (MultiSimplex 3)ᵒᵖ ⥤ Type w :=
  X ⋙ (evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌)

/-- A vertex is anchored when it is constant along the first two directions. -/
def IsAnchored {γ : SegalGamma} {k : MultiSimplex 3} (x : X.vertexSets.obj (γ, op k)) : Prop :=
  ∀ i ∈ ({0, 1} : Set (Fin 3)), IsConstantAlong X.vertexSets i (γ := γ) (k := k) x

/-- The anchored vertices, as a diagram of discrete simplicial sets. -/
abbrev anchored : GammaSpace.{w} 3 :=
  constantPart X.vertexSets {0, 1} ⋙ Functor.const SimplexCategoryᵒᵖ

/-- Anchored vertices are vertices. -/
def anchoredInclusion : X.anchored ⟶ X :=
  { app := fun p ↦ ofVertices (T := (constantPart X.vertexSets {0, 1}).obj p) (X := X.obj p)
      Subtype.val
    naturality := fun p q u ↦ by
      refine hom_ext_of_discreteSSet fun x ↦ ?_
      refine Eq.trans (ofVertices_app_zero (X := X.obj q) Subtype.val
        (((constantPart X.vertexSets {0, 1}).map u) x)) ?_
      exact (congrArg ((X.map u).app (op ⦋0⦌)) (ofVertices_app_zero Subtype.val x)).symm }

variable {X} {γ : SegalGamma} {m : ℕ}

theorem isAnchored_iff {k : MultiSimplex 3} (x : X.vertexSets.obj (γ, op k)) :
    X.IsAnchored x ↔ IsConstantAlong X.vertexSets 0 x ∧ IsConstantAlong X.vertexSets 1 x :=
  ⟨fun h ↦ ⟨h 0 (by simp), h 1 (by simp)⟩, fun h i hi ↦ by
    rcases hi with rfl | rfl
    exacts [h.1, h.2]⟩

/-- A vertex over a multi-index with no later directions is anchored. -/
theorem isAnchored_of_vanishing {k : MultiSimplex 3} (x : X.vertexSets.obj (γ, op k))
    (h₁ : k 1 = ⦋0⦌) (h₂ : k 2 = ⦋0⦌) : X.IsAnchored x :=
  (isAnchored_iff x).2 ⟨isConstantAlong_of_vanishing x fun j hj ↦ by fin_cases j <;> simp_all,
    isConstantAlong_of_vanishing x fun j hj ↦ by fin_cases j <;> simp_all⟩

/-- A vertex without last direction is constant along the second direction. -/
theorem isConstantAlong_one_of_vanishing {k : MultiSimplex 3} (x : X.vertexSets.obj (γ, op k))
    (h₂ : k 2 = ⦋0⦌) : IsConstantAlong X.vertexSets 1 x :=
  isConstantAlong_of_vanishing x fun j hj ↦ by fin_cases j <;> simp_all

theorem isConstantAlong_congr {i : Fin 3} {k : MultiSimplex 3}
    {x y : X.vertexSets.obj (γ, op k)} (e : x = y) (h : IsConstantAlong X.vertexSets i y) :
    IsConstantAlong X.vertexSets i x :=
  e ▸ h

theorem cover_edge (p : Fin 2) :
    (∃ r, (SimplexCategory.δ (1 : Fin 2)).toOrderHom r = p) ∨
      ∃ r, (SimplexCategory.δ (0 : Fin 2)).toOrderHom r = p := by
  fin_cases p
  exacts [Or.inl ⟨0, rfl⟩, Or.inr ⟨0, rfl⟩]

theorem cover_triangle (p : Fin 3) :
    (∃ r, (SimplexCategory.δ (2 : Fin 3)).toOrderHom r = p) ∨
      ∃ r, (SimplexCategory.δ (0 : Fin 3)).toOrderHom r = p := by
  fin_cases p
  exacts [Or.inl ⟨0, rfl⟩, Or.inl ⟨1, rfl⟩, Or.inr ⟨1, rfl⟩]

/-- A vertex of a space of morphisms is constant along the first direction. -/
theorem isConstantAlong_zero_hom {x y : (X.level m).Object} {k : MultiSimplex 2}
    (z : ((Hom x y).obj (op k)) _⦋0⦌) :
    IsConstantAlong X.vertexSets 0 (γ := SegalGamma.mk m)
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, k)) z.1 := by
  have key : ∀ (w : (X.level m).Object),
      IsConstantAlong X.vertexSets 0 (γ := SegalGamma.mk m)
        (k := (MultiSimplex.cons 2).obj (⦋0⦌, k)) (objectSimplex w k) := fun w ↦
    (isConstantAlong_of_vanishing (T := X.vertexSets) (γ := SegalGamma.mk m)
      (k := MultiSimplex.zero 3) w fun _ _ ↦ rfl).map _
  obtain ⟨hs, ht⟩ := (mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2
  refine .of_two_cons (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.δ (0 : Fin 2))
    cover_edge ?_ ?_
  · exact hs ▸ key x
  · exact ht ▸ key y

/-- A morphism between morphisms is constant along the second direction. -/
theorem isConstantAlong_one_hom {a : ℕ} {f g : ((X.level m).slice.obj (op ⦋a⦌)).Object}
    {k : MultiSimplex 1} (z : ((Hom f g).obj (op k)) _⦋0⦌) :
    IsConstantAlong X.vertexSets 1 (γ := SegalGamma.mk m)
      (k := (MultiSimplex.cons 2).obj (⦋a⦌, (MultiSimplex.cons 1).obj (⦋1⦌, k))) z.1 := by
  have key : ∀ (w : ((X.level m).slice.obj (op ⦋a⦌)).Object),
      IsConstantAlong X.vertexSets 1 (γ := SegalGamma.mk m)
        (k := (MultiSimplex.cons 2).obj (⦋a⦌, (MultiSimplex.cons 1).obj (⦋0⦌, k)))
        (objectSimplex w k) := fun w ↦
    (isConstantAlong_one_of_vanishing (X := X) (γ := SegalGamma.mk m)
      (k := (MultiSimplex.cons 2).obj (⦋a⦌, MultiSimplex.zero 2)) w rfl).map _
  obtain ⟨hs, ht⟩ := (mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2
  refine .of_two_cons_cons (SimplexCategory.δ (1 : Fin 2)) (SimplexCategory.δ (0 : Fin 2))
    cover_edge ?_ ?_
  · exact hs ▸ key f
  · exact ht ▸ key g

/-- A morphism between morphisms in a space of morphisms is constant along the second direction. -/
theorem isConstantAlong_one_hom_hom {x y : (X.level m).Object} {f g : (Hom x y).Object}
    {k : MultiSimplex 1} (z : ((Hom f g).obj (op k)) _⦋0⦌) :
    IsConstantAlong X.vertexSets 1 (γ := SegalGamma.mk m)
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋1⦌, k))) z.1.1 :=
  isConstantAlong_one_hom (f := f.1) (g := g.1) ⟨z.1.1, (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨(congrArg Subtype.val ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).1 :),
      (congrArg Subtype.val ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).2 :)⟩⟩

/-- A simplex in the first direction is an anchored one. -/
def anchorSimplex {a : ℕ} (z : (X.level m).Simplices a) : (X.anchored.level m).Simplices a :=
  ⟨z, isAnchored_of_vanishing _ rfl rfl⟩

/-- An object is an anchored one. -/
def anchorObj (x : (X.level m).Object) : (X.anchored.level m).Object :=
  ⟨x, isAnchored_of_vanishing _ rfl rfl⟩

/-- A morphism between objects, given by an anchored vertex. -/
def liftHom {x y : (X.level m).Object} {k : MultiSimplex 2} (z : ((Hom x y).obj (op k)) _⦋0⦌)
    (h : X.IsAnchored (γ := SegalGamma.mk m) (k := (MultiSimplex.cons 2).obj (⦋1⦌, k)) z.1) :
    ((Hom (anchorObj x) (anchorObj y)).obj (op k)) _⦋0⦌ :=
  ⟨⟨z.1, h⟩, (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨Subtype.ext ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).1,
      Subtype.ext ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).2⟩⟩

/-- A simplex of morphisms between two objects is an anchored one. -/
def anchorHom {x y : (X.level m).Object} {a : ℕ} (z : (Hom x y).Simplices a) :
    (Hom (anchorObj x) (anchorObj y)).Simplices a :=
  liftHom z ((isAnchored_iff _).2
    ⟨isConstantAlong_zero_hom z, isConstantAlong_one_of_vanishing _ rfl⟩)

/-- A morphism between objects is an anchored one. -/
def anchorMorphism {x y : (X.level m).Object} (z : (Hom x y).Object) :
    (Hom (anchorObj x) (anchorObj y)).Object :=
  liftHom z (isAnchored_of_vanishing _ rfl rfl)

/-- A vertex between two morphisms is an anchored one. -/
def anchorHom₂ {x y : (X.level m).Object} {f g : (Hom x y).Object} {k : MultiSimplex 1}
    (z : ((Hom f g).obj (op k)) _⦋0⦌) :
    ((Hom (anchorMorphism f) (anchorMorphism g)).obj (op k)) _⦋0⦌ :=
  ⟨liftHom z.1 ((isAnchored_iff _).2 ⟨isConstantAlong_zero_hom z.1, isConstantAlong_one_hom_hom z⟩),
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext (Subtype.ext (congrArg Subtype.val
          ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).1 :)),
        Subtype.ext (Subtype.ext (congrArg Subtype.val
          ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).2 :))⟩⟩

/-- A morphism of the highest dimension is an anchored one. -/
def anchorHom₃ {x y : (X.level m).Object} {f g : (Hom x y).Object} {u v : (Hom f g).Object}
    (z : (Hom u v).Object) :
    (Hom (anchorHom₂ u : (Hom (anchorMorphism f) (anchorMorphism g)).Object)
      (anchorHom₂ v)).Object :=
  ⟨anchorHom₂ z.1, (mem_homSubcomplex_vertex_iff _ _ _ _).2
    ⟨Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun q ↦ q.1.1)
        ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).1 :))),
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun q ↦ q.1.1)
        ((mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2).2 :)))⟩⟩

theorem anchorHom₃_identity {x y : (X.level m).Object} {f g : (Hom x y).Object}
    (u : (Hom f g).Object) :
    anchorHom₃ (identity u) =
      identity (anchorHom₂ u : (Hom (anchorMorphism f) (anchorMorphism g)).Object) :=
  Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext rfl)))

/-- Anchoring keeps composites of morphisms between objects. -/
theorem isComposite_anchorSimplex {x y z : (X.level m).Object} {f : (Hom x y).Object}
    {g : (Hom y z).Object} {h : (Hom x z).Object} {σ : (X.level m).Simplices 2}
    (e : IsComposite f g h σ) :
    IsComposite (anchorMorphism f) (anchorMorphism g) (anchorMorphism h) (anchorSimplex σ) :=
  ⟨Subtype.ext e.1, Subtype.ext e.2.1, Subtype.ext e.2.2⟩

/-- Anchoring keeps composites of morphisms between morphisms. -/
theorem isComposite_anchorHom {x y : (X.level m).Object} {f g h : (Hom x y).Object}
    {u : (Hom f g).Object} {v : (Hom g h).Object} {w : (Hom f h).Object}
    {σ : (Hom x y).Simplices 2} (e : IsComposite u v w σ) :
    IsComposite (anchorHom₂ u : (Hom (anchorMorphism f) (anchorMorphism g)).Object) (anchorHom₂ v)
      (anchorHom₂ w) (anchorHom σ) :=
  ⟨Subtype.ext (Subtype.ext (congrArg Subtype.val e.1 :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val e.2.1 :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val e.2.2 :))⟩

/-- Anchoring keeps faces of simplices of morphisms between objects. -/
theorem face_anchorHom {x y : (X.level m).Object} {a : ℕ} (i : Fin (a + 2))
    (σ : (Hom x y).Simplices (a + 1)) : face i (anchorHom σ) = anchorHom (face i σ) :=
  Subtype.ext (Subtype.ext rfl)

/-- Anchoring keeps composites of morphisms of the highest dimension. -/
theorem exists_isComposite_anchorHom₃ {x y : (X.level m).Object} {f g : (Hom x y).Object}
    {u v w : (Hom f g).Object} {p : (Hom u v).Object} {q : (Hom v w).Object}
    {r : (Hom u w).Object} {σ : (Hom f g).Simplices 2} (e : IsComposite p q r σ) :
    ∃ τ, IsComposite (anchorHom₃ p) (anchorHom₃ q) (anchorHom₃ r) τ :=
  ⟨anchorHom₂ σ, Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun q ↦ q.1.1) e.1 :))),
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun q ↦ q.1.1) e.2.1 :))),
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun q ↦ q.1.1) e.2.2 :)))⟩

/-- A morphism between triangles of morphisms whose outer faces are morphisms of the highest
dimension is an anchored one, with the same faces. -/
theorem exists_anchor_whisker {x y : (X.level m).Object} {f g h : (Hom x y).Object}
    {u u' : (Hom f g).Object} {v v' : (Hom g h).Object} {w w' : (Hom f h).Object}
    {p : (Hom u u').Object} {q : (Hom v v').Object} {r : (Hom w w').Object}
    {s t : (Hom x y).Simplices 2} {ω : (Hom s t).Object}
    (e₂ : mapCell₁ (faceMap _ 2) ω.1 = cell p) (e₀ : mapCell₁ (faceMap _ 0) ω.1 = cell q)
    (e₁ : mapCell₁ (faceMap _ 1) ω.1 = cell r) :
    ∃ ω' : (Hom (anchorHom s) (anchorHom t)).Object,
      mapCell₁ (faceMap _ 2) ω'.1 = cell (anchorHom₃ p) ∧
        mapCell₁ (faceMap _ 0) ω'.1 = cell (anchorHom₃ q) ∧
        mapCell₁ (faceMap _ 1) ω'.1 = cell (anchorHom₃ r) := by
  have h₁ : IsConstantAlong X.vertexSets 1 (γ := SegalGamma.mk m)
      (k := (MultiSimplex.cons 2).obj (⦋1⦌, (MultiSimplex.cons 1).obj (⦋2⦌,
        (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))) ω.1.1 :=
    .of_two_cons_cons (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)) cover_triangle
      (isConstantAlong_congr (congrArg Subtype.val e₂ :) (isConstantAlong_one_hom_hom p.1))
      (isConstantAlong_congr (congrArg Subtype.val e₀ :) (isConstantAlong_one_hom_hom q.1))
  exact ⟨⟨liftHom ω.1 ((isAnchored_iff _).2 ⟨isConstantAlong_zero_hom ω.1, h₁⟩),
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext (Subtype.ext (congrArg Subtype.val
            ((mem_homSubcomplex_vertex_iff _ _ _ _).1 ω.2).1 :)),
          Subtype.ext (Subtype.ext (congrArg Subtype.val
            ((mem_homSubcomplex_vertex_iff _ _ _ _).1 ω.2).2 :))⟩⟩,
    Subtype.ext (Subtype.ext (congrArg Subtype.val e₂ :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val e₀ :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val e₁ :))⟩

section Square

variable {x y z : (X.level m).Object} {f f' : (Hom x y).Object} {g g' : (Hom y z).Object}
  {h h' : (Hom x z).Object} {s t : (X.level m).Simplices 2}

/-- A square between triangles whose outer faces are morphisms between morphisms is an anchored
one. -/
def anchorSquare (ω : (Hom s t).Object) {u : (Hom f f').Object} {v : (Hom g g').Object}
    (e₂ : mapCell₁ (faceMap _ 2) ω.1 = cell u) (e₀ : mapCell₁ (faceMap _ 0) ω.1 = cell v) :
    (Hom (anchorSimplex s) (anchorSimplex t)).Object :=
  ⟨⟨ω.1, (isAnchored_iff _).2 ⟨.of_two_cons (SimplexCategory.δ (2 : Fin 3))
        (SimplexCategory.δ (0 : Fin 3)) cover_triangle
        (isConstantAlong_congr e₂ (isConstantAlong_zero_hom u.1))
        (isConstantAlong_congr e₀ (isConstantAlong_zero_hom v.1)),
      isConstantAlong_one_of_vanishing _ rfl⟩⟩,
    (mem_homSubcomplex_vertex_iff _ _ _ _).2
      ⟨Subtype.ext ((mem_homSubcomplex_vertex_iff _ _ _ _).1 ω.2).1,
        Subtype.ext ((mem_homSubcomplex_vertex_iff _ _ _ _).1 ω.2).2⟩⟩

theorem faces_anchorSquare (ω : (Hom s t).Object) {u : (Hom f f').Object} {v : (Hom g g').Object}
    {w : (Hom h h').Object} (e₂ : mapCell₁ (faceMap _ 2) ω.1 = cell u)
    (e₀ : mapCell₁ (faceMap _ 0) ω.1 = cell v) (e₁ : mapCell₁ (faceMap _ 1) ω.1 = cell w) :
    mapCell₁ (faceMap _ 2) (anchorSquare ω e₂ e₀).1 =
        cell (anchorHom₂ u : (Hom (anchorMorphism f) (anchorMorphism f')).Object) ∧
      mapCell₁ (faceMap _ 0) (anchorSquare ω e₂ e₀).1 =
        cell (anchorHom₂ v : (Hom (anchorMorphism g) (anchorMorphism g')).Object) ∧
      mapCell₁ (faceMap _ 1) (anchorSquare ω e₂ e₀).1 =
        cell (anchorHom₂ w : (Hom (anchorMorphism h) (anchorMorphism h')).Object) :=
  ⟨Subtype.ext e₂, Subtype.ext e₀, Subtype.ext e₁⟩

/-- A morphism between squares whose outer faces are morphisms of the highest dimension is an
anchored one, with the same faces. -/
theorem exists_anchor_cube {u u₁ : (Hom f f').Object} {v v₁ : (Hom g g').Object}
    {w w₁ : (Hom h h').Object} {p : (Hom u u₁).Object} {q : (Hom v v₁).Object}
    {r : (Hom w w₁).Object} {ω ω₁ : (Hom s t).Object}
    {e₂ : mapCell₁ (faceMap _ 2) ω.1 = cell u} {e₀ : mapCell₁ (faceMap _ 0) ω.1 = cell v}
    {e₂' : mapCell₁ (faceMap _ 2) ω₁.1 = cell u₁} {e₀' : mapCell₁ (faceMap _ 0) ω₁.1 = cell v₁}
    {τ : (Hom ω ω₁).Object} (h₂ : mapCell₂ (faceMap _ 2) (cell τ) = cell₃ p)
    (h₀ : mapCell₂ (faceMap _ 0) (cell τ) = cell₃ q)
    (h₁ : mapCell₂ (faceMap _ 1) (cell τ) = cell₃ r) :
    ∃ τ' : (Hom (anchorSquare ω e₂ e₀) (anchorSquare ω₁ e₂' e₀')).Object,
      mapCell₂ (faceMap _ 2) (cell τ') = cell₃ (anchorHom₃ p) ∧
        mapCell₂ (faceMap _ 0) (cell τ') = cell₃ (anchorHom₃ q) ∧
        mapCell₂ (faceMap _ 1) (cell τ') = cell₃ (anchorHom₃ r) := by
  have hc : IsConstantAlong X.vertexSets 0 (γ := SegalGamma.mk m)
      (k := (MultiSimplex.cons 2).obj (⦋2⦌, (MultiSimplex.cons 1).obj (⦋1⦌,
        (MultiSimplex.cons 0).obj (⦋1⦌, MultiSimplex.zero 0)))) τ.1.1 :=
    .of_two_cons (SimplexCategory.δ (2 : Fin 3)) (SimplexCategory.δ (0 : Fin 3)) cover_triangle
      (isConstantAlong_congr h₂ (isConstantAlong_zero_hom p.1.1))
      (isConstantAlong_congr h₀ (isConstantAlong_zero_hom q.1.1))
  exact ⟨⟨⟨⟨τ.1.1, (isAnchored_iff _).2 ⟨hc, isConstantAlong_one_hom τ.1⟩⟩,
        (mem_homSubcomplex_vertex_iff _ _ _ _).2
          ⟨Subtype.ext ((mem_homSubcomplex_vertex_iff _ _ _ _).1 τ.1.2).1,
            Subtype.ext ((mem_homSubcomplex_vertex_iff _ _ _ _).1 τ.1.2).2⟩⟩,
      (mem_homSubcomplex_vertex_iff _ _ _ _).2
        ⟨Subtype.ext (Subtype.ext (congrArg Subtype.val
            ((mem_homSubcomplex_vertex_iff _ _ _ _).1 τ.2).1 :)),
          Subtype.ext (Subtype.ext (congrArg Subtype.val
            ((mem_homSubcomplex_vertex_iff _ _ _ _).1 τ.2).2 :))⟩⟩,
    Subtype.ext h₂, Subtype.ext h₀, Subtype.ext h₁⟩

end Square

section Pairs

/-- Anchoring commutes with the action of maps of finite pointed sets on objects. -/
theorem map_anchorObj {m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m') (x : (X.level m).Object) :
    Object.map (X.anchored.levelMap g) (anchorObj x) = anchorObj (Object.map (X.levelMap g) x) :=
  Subtype.ext rfl

/-- Anchoring commutes with the action of maps of finite pointed sets on morphisms. -/
theorem mapCell₁_anchorMorphism {m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m')
    {x y : (X.level m).Object} (f : (Hom x y).Object) {x' y' : (X.level m').Object}
    (f' : (Hom x' y').Object) (e : mapCell₁ (X.levelMap g) f.1 = f'.1) :
    mapCell₁ (X.anchored.levelMap g) (anchorMorphism f).1 = (anchorMorphism f').1 :=
  Subtype.ext e

/-- Anchoring commutes with the action of maps of finite pointed sets on 2-morphisms. -/
theorem mapCell₂_anchorHom₂ {m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m')
    {x y : (X.level m).Object} {f f₁ : (Hom x y).Object} (u : (Hom f f₁).Object)
    {x' y' : (X.level m').Object} {f' f₁' : (Hom x' y').Object} (u' : (Hom f' f₁').Object)
    (e : mapCell₂ (X.levelMap g) (cell u) = cell u') :
    mapCell₂ (X.anchored.levelMap g)
        (cell (anchorHom₂ u : (Hom (anchorMorphism f) (anchorMorphism f₁)).Object)) =
      cell (anchorHom₂ u' : (Hom (anchorMorphism f') (anchorMorphism f₁')).Object) :=
  Subtype.ext e

/-- Anchoring commutes with the action of maps of finite pointed sets on 3-morphisms. -/
theorem mapCell₃_anchorHom₃ {m' : ℕ} (g : SegalGamma.mk m ⟶ SegalGamma.mk m')
    {x y : (X.level m).Object} {f f₁ : (Hom x y).Object} {u u₁ : (Hom f f₁).Object}
    (p : (Hom u u₁).Object) {x' y' : (X.level m').Object} {f' f₁' : (Hom x' y').Object}
    {u' u₁' : (Hom f' f₁').Object} (p' : (Hom u' u₁').Object)
    (e : mapCell₃ (X.levelMap g) (cell₃ p) = cell₃ p') :
    mapCell₃ (X.anchored.levelMap g) (cell₃ (anchorHom₃ p)) = cell₃ (anchorHom₃ p') :=
  Subtype.ext e

end Pairs

end GammaSpace

open GammaSpace

namespace TensorMoritaCells

variable {k : Type w} [Field k] {X : GammaSpace.{w} 3} (A : TensorMoritaCells k X)

/-- The cells of an assignment, as anchored ones. -/
def anchor : TensorMoritaCells k X.anchored :=
  ⟨fun C ↦ anchorObj (A.obj C), fun M ↦ anchorMorphism (A.bimodule M),
    fun F ↦ anchorHom₂ (A.functor F), fun t ↦ anchorHom₃ (A.transformation t)⟩

end TensorMoritaCells

end Canon
