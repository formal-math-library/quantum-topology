import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.CatEnriched
import Mathlib.CategoryTheory.Category.Cat.Limit
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.PathCategory.Basic
import Mathlib.Data.List.FinRange

universe w v u u₁ u₂

open CategoryTheory Bicategory Limits

namespace CategoryTheory

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

section Pasting

variable [Bicategory.Strict B]

structure PastingStep {a z : B} (f g : a ⟶ z) where
  b : B
  c : B
  pre : a ⟶ b
  s : b ⟶ c
  t : b ⟶ c
  cell : s ⟶ t
  post : c ⟶ z
  src_eq : pre ≫ s ≫ post = f
  tgt_eq : pre ≫ t ≫ post = g

def PastingStep.toHom {a z : B} {f g : a ⟶ z} (σ : PastingStep f g) : f ⟶ g :=
  eqToHom σ.src_eq.symm ≫ σ.pre ◁ (σ.cell ▷ σ.post) ≫ eqToHom σ.tgt_eq

variable (B) in
structure PastingDiagram where
  V : Type
  [quiver : Quiver.{0} V]
  [finite_V : Finite V]
  [finite_hom : ∀ x y : V, Finite (x ⟶ y)]
  label : V ⥤q B
  n : ℕ
  cellSrc : Fin n → V
  cellTgt : Fin n → V
  dom (i : Fin n) : Quiver.Path (cellSrc i) (cellTgt i)
  cod (i : Fin n) : Quiver.Path (cellSrc i) (cellTgt i)
  cell (i : Fin n) : composePath (label.mapPath (dom i)) ⟶ composePath (label.mapPath (cod i))

namespace PastingDiagram

attribute [instance] quiver finite_V finite_hom

variable (D : PastingDiagram B)

abbrev pathComp {x y : D.V} (p : Quiver.Path x y) : D.label.obj x ⟶ D.label.obj y :=
  composePath (D.label.mapPath p)

def step (i : Fin D.n) {x y : D.V} (pre : Quiver.Path x (D.cellSrc i))
    (post : Quiver.Path (D.cellTgt i) y) :
    PastingStep (D.pathComp ((pre.comp (D.dom i)).comp post))
      (D.pathComp ((pre.comp (D.cod i)).comp post)) where
  b := D.label.obj (D.cellSrc i)
  c := D.label.obj (D.cellTgt i)
  pre := D.pathComp pre
  s := D.pathComp (D.dom i)
  t := D.pathComp (D.cod i)
  cell := D.cell i
  post := D.pathComp post
  src_eq := by
    simp only [pathComp, Prefunctor.mapPath_comp, composePath_comp, Category.assoc]
  tgt_eq := by
    simp only [pathComp, Prefunctor.mapPath_comp, composePath_comp, Category.assoc]

inductive Sweep {x y : D.V} : Quiver.Path x y → Quiver.Path x y → List (Fin D.n) → Type
  | nil (p : Quiver.Path x y) : Sweep p p []
  | cons (i : Fin D.n) (pre : Quiver.Path x (D.cellSrc i)) (post : Quiver.Path (D.cellTgt i) y)
      {q : Quiver.Path x y} {l : List (Fin D.n)} (s : Sweep ((pre.comp (D.cod i)).comp post) q l) :
      Sweep ((pre.comp (D.dom i)).comp post) q (i :: l)

def edges {x : D.V} : {y : D.V} → Quiver.Path x y → List (Σ u v : D.V, u ⟶ v)
  | _, .nil => []
  | _, .cons p e => edges p ++ [⟨_, _, e⟩]

/-- A pasting diagram is **well-formed** if it can be drawn in the plane so that its 2-cells paste
to one 2-cell:

* it has no cycle, a single object `a` where no 1-cell ends, and a single object `z` where none
  starts;
* every 2-cell lies between two paths of at least one 1-cell, so none is drawn on a point, and a
  1-cell is in the target of one 2-cell at most;
* a single path `src` from `a` to `z`, the source 1-cell, uses no 1-cell of the target of a 2-cell,
  and a single path `tgt`, the target 1-cell, uses none of the source of a 2-cell;
* every path from `a` to `z` is passed by a sequence of steps from `src` to `tgt` that applies each
  2-cell once.

The page tells these properties of a well-formed diagram and gives no formal definition. In the
literature the diagram is a plane graph whose bounded faces are the 2-cells; that no face is left
without a 2-cell, and that the composite does not depend on the steps, is not asked for here: it
follows.

See more: standard textbooks
Convention: the properties above are taken as the definition; an identity 1-cell at the boundary of a 2-cell is drawn as an edge, not as a point. -/
structure WellFormed : Prop where
  existsUnique_source : ∃! a : D.V, ∀ x : D.V, IsEmpty (x ⟶ a)
  existsUnique_target : ∃! z : D.V, ∀ y : D.V, IsEmpty (z ⟶ y)
  exists_sweep : ∃ (a z : D.V) (src tgt : Quiver.Path a z),
    (∀ x : D.V, IsEmpty (x ⟶ a)) ∧ (∀ y : D.V, IsEmpty (z ⟶ y)) ∧
      (∀ p : Quiver.Path a z, (∀ i, ∀ e ∈ D.edges p, e ∉ D.edges (D.cod i)) ↔ p = src) ∧
      (∀ p : Quiver.Path a z, (∀ i, ∀ e ∈ D.edges p, e ∉ D.edges (D.dom i)) ↔ p = tgt) ∧
      ∀ p : Quiver.Path a z, ∃ l l' : List (Fin D.n), (l ++ l').Perm (List.finRange D.n) ∧
        Nonempty (D.Sweep src p l) ∧ Nonempty (D.Sweep p tgt l')
  acyclic : ∀ (x : D.V) (p : Quiver.Path x x), p.length = 0
  dom_pos : ∀ i, 0 < (D.dom i).length
  cod_unique : ∀ i j, ∀ e ∈ D.edges (D.cod i), e ∈ D.edges (D.cod j) → i = j

variable {D}

def Sweep.composite {x y : D.V} :
    {p q : Quiver.Path x y} → {l : List (Fin D.n)} → D.Sweep p q l → (D.pathComp p ⟶ D.pathComp q)
  | _, _, _, .nil _ => 𝟙 _
  | _, _, _, .cons i pre post s => (D.step i pre post).toHom ≫ s.composite

end PastingDiagram

end Pasting

variable {a b : B} {f : b ⟶ a} {u : a ⟶ b}

def Adjunction.IsRightAdjointRightInverse (adj : f ⊣ u) : Prop :=
  IsIso adj.counit

def Adjunction.IsLeftAdjointRightInverse (adj : f ⊣ u) : Prop :=
  IsIso adj.unit

def HasRightAdjointRightInverse (f : b ⟶ a) : Prop :=
  ∃ (u : a ⟶ b) (adj : f ⊣ u), adj.IsRightAdjointRightInverse

def Adjunction.IsStrictRightAdjointRightInverse [Bicategory.Strict B] (adj : f ⊣ u) : Prop :=
  ∃ h : u ≫ f = 𝟙 a, adj.counit = eqToHom h

def IsIsofibration [Bicategory.Strict B] (f : b ⟶ a) : Prop :=
  ∀ ⦃z : B⦄ (y : z ⟶ b) (x : z ⟶ a) (α : y ≫ f ≅ x),
    ∃ (y' : z ⟶ b) (β : y ≅ y') (h : y' ≫ f = x), β.hom ▷ f ≫ eqToHom h = α.hom

end Bicategory

structure DoubleCategory where
  obj : Cat.{v, v}
  mor : Cat.{v, v}
  src : mor ⟶ obj
  tgt : mor ⟶ obj
  ident : obj ⟶ mor
  comp : pullback tgt src ⟶ mor
  ident_src : ident ≫ src = 𝟙 obj
  ident_tgt : ident ≫ tgt = 𝟙 obj
  comp_src : comp ≫ src = pullback.fst tgt src ≫ src
  comp_tgt : comp ≫ tgt = pullback.snd tgt src ≫ tgt
  id_comp : pullback.lift (src ≫ ident) (𝟙 mor)
      (by simp only [Category.assoc, ident_tgt, Category.comp_id, Category.id_comp]) ≫ comp = 𝟙 mor
  comp_id : pullback.lift (𝟙 mor) (tgt ≫ ident)
      (by simp only [Category.assoc, ident_src, Category.comp_id, Category.id_comp]) ≫ comp = 𝟙 mor
  assoc : pullback.lift (pullback.fst (pullback.snd tgt src ≫ tgt) src ≫ comp)
      (pullback.snd (pullback.snd tgt src ≫ tgt) src)
      (by simp only [Category.assoc, comp_tgt]; exact pullback.condition) ≫ comp =
    pullback.lift (pullback.fst (pullback.snd tgt src ≫ tgt) src ≫ pullback.fst tgt src)
      (pullback.lift (pullback.fst (pullback.snd tgt src ≫ tgt) src ≫ pullback.snd tgt src)
        (pullback.snd (pullback.snd tgt src ≫ tgt) src)
        (by simp only [Category.assoc]; exact pullback.condition) ≫ comp)
      (by simp only [Category.assoc, comp_src, pullback.lift_fst_assoc]
          rw [pullback.condition]) ≫ comp

variable {C : Type u₁} [EnrichedCategory Cat.{v, w} C] {D : Type u₂} [EnrichedCategory Cat.{v, w} D]

structure TwoNatTrans (F G : EnrichedFunctor Cat.{v, w} (CatEnriched C) (CatEnriched D)) where
  app (c : CatEnriched C) : F.obj c ⟶ G.obj c
  naturality (x y : CatEnriched C) :
    (F.map x y).toFunctor ⋙ postcomp (F.obj x) (app y) =
      (G.map x y).toFunctor ⋙ precomp (G.obj y) (app x)

structure TwoNatTrans.Modification
    {F G : EnrichedFunctor Cat.{v, w} (CatEnriched C) (CatEnriched D)} (φ ψ : TwoNatTrans F G) where
  app (c : CatEnriched C) : φ.app c ⟶ ψ.app c
  naturality (x y : CatEnriched C) :
    Functor.whiskerLeft (F.map x y).toFunctor ((postcomposing _ _ _).map (app y)) =
      eqToHom (φ.naturality x y) ≫
        Functor.whiskerLeft (G.map x y).toFunctor ((precomposing _ _ _).map (app x)) ≫
          eqToHom (ψ.naturality x y).symm

end CategoryTheory
