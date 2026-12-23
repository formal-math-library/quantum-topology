import Canon.AlgebraicTopology.Quasicategory.Cosmos.HomotopyTwoCategory
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The 2-cells of the homotopy 2-category of a simplicial category

A 2-cell of the homotopy 2-category is a morphism of the homotopy category of a functor space.  An
edge of the functor space names one.  If the functor spaces are quasi-categories, every 2-cell has
such a name, and it is invertible exactly if the edge is.

## Main results

* `ComplementaryLemmas.CosmosLink.cell`: the 2-cell that an edge names.
* `ComplementaryLemmas.CosmosLink.exists_cell_eq`: every 2-cell has a name.
* `ComplementaryLemmas.CosmosLink.isIso_cell_iff`: it is invertible exactly if the edge is.
-/

universe v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory SSet Opposite Bicategory
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace ComplementaryLemmas.CosmosLink

/-- The homotopy 2-category of a simplicial category, with its structure of bicategory alone. -/
def Two (C : Type u) [Category.{v} C] [SimplicialCategory C] : Type u := HomotopyTwoCategory C

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

instance : Bicategory (Two C) := HomotopyTwoCategory.bicategory C

instance : Bicategory.Strict (Two C) := HomotopyTwoCategory.strict C

variable {X Y Z : Two C}

/-- The object of the simplicial category that an object of the homotopy 2-category is. -/
abbrev base (X : Two C) : C := X

/-- The morphism of the simplicial category that a 1-cell is. -/
abbrev arrow (f : X ⟶ Y) : base X ⟶ base Y := f

/-- The vertex of the functor space that a 1-cell is. -/
abbrev vertex (f : X ⟶ Y) : (sHom (base X) (base Y)) _⦋0⦌ := homEquiv' _ _ (arrow f)

/-- The 2-cell that an edge of the functor space names. -/
def cell {f g : X ⟶ Y} (e : Edge (vertex f) (vertex g)) : f ⟶ g :=
  CatEnrichedOrdinary.Hom.mk (C := HomotopyTwoCategory C) (HomotopyCategory.homMk e.toTruncated)

/-- The degenerate edge names the identity. -/
theorem cell_id (f : X ⟶ Y) : cell (Edge.id (vertex f)) = 𝟙 f :=
  CatEnrichedOrdinary.Hom.ext _ _ (HomotopyCategory.homMk_id _)

/-- A 2-cell carried along equalities of 1-cells is named by the same simplex. -/
theorem eqToHom_cell_eqToHom {f g f' g' : X ⟶ Y} (e : Edge (vertex f) (vertex g))
    (e' : Edge (vertex f') (vertex g')) (h : e.edge = e'.edge) (hf : f' = f) (hg : g = g') :
    eqToHom hf ≫ cell e ≫ eqToHom hg = cell e' := by
  subst hf hg
  obtain rfl : e = e' := Edge.ext h
  simp

/-- The vertex of a composite is the image of that of the first 1-cell. -/
theorem postcomp_vertex (f : X ⟶ Y) (k : Y ⟶ Z) :
    (eHomWhiskerLeft SSet (base X) (arrow k)).app _ (vertex f) = vertex (f ≫ k) :=
  (congrArg (sHom (base X) (base Z)).unitHomEquiv
    (eHomEquiv_comp SSet (arrow f) (arrow k))).symm

/-- The vertex of a composite is the restriction of that of the second 1-cell. -/
theorem precomp_vertex (k : X ⟶ Y) (f : Y ⟶ Z) :
    (eHomWhiskerRight SSet (arrow k) (base Z)).app _ (vertex f) = vertex (k ≫ f) :=
  (congrArg (sHom (base X) (base Z)).unitHomEquiv
    (eHomEquiv_comp SSet (arrow k) (arrow f))).symm

/-- The image of an edge of the functor space under a 1-cell after it. -/
def postEdge {f g : X ⟶ Y} (e : Edge (vertex f) (vertex g)) (k : Y ⟶ Z) :
    Edge (vertex (f ≫ k)) (vertex (g ≫ k)) :=
  Edge.mk ((eHomWhiskerLeft SSet (base X) (arrow k)).app _ e.edge)
    ((e.map _).src_eq.trans (postcomp_vertex f k)) ((e.map _).tgt_eq.trans (postcomp_vertex g k))

/-- The restriction of an edge of the functor space along a 1-cell before it. -/
def preEdge (k : X ⟶ Y) {f g : Y ⟶ Z} (e : Edge (vertex f) (vertex g)) :
    Edge (vertex (k ≫ f)) (vertex (k ≫ g)) :=
  Edge.mk ((eHomWhiskerRight SSet (arrow k) (base Z)).app _ e.edge)
    ((e.map _).src_eq.trans (precomp_vertex k f)) ((e.map _).tgt_eq.trans (precomp_vertex k g))

/-- A map out of the unit takes its value at each edge at the degenerate one. -/
theorem unit_app_one (S : SSet.{v}) (x : 𝟙_ SSet.{v} ⟶ S) (t : (𝟙_ SSet.{v}).obj (op ⦋1⦌)) :
    x.app (op ⦋1⦌) t = S.σ 0 (S.unitHomEquiv x) :=
  NatTrans.naturality_apply x (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit

/-- A 2-cell followed by a 1-cell is named by the image of the edge. -/
theorem cell_whiskerRight {f g : X ⟶ Y} (e : Edge (vertex f) (vertex g)) (k : Y ⟶ Z) :
    cell e ▷ k = cell (postEdge e k) := by
  apply CatEnrichedOrdinary.Hom.ext
  refine InfinityCat.TwoCells.eqToHom_homMk_eqToHom _ _ ?_ _ _
  exact congrArg (fun t => (eComp SSet (base X) (base Y) (base Z)).app _ (e.edge, t))
    (unit_app_one _ _ _).symm

/-- A 2-cell after a 1-cell is named by the restriction of the edge. -/
theorem whiskerLeft_cell (k : X ⟶ Y) {f g : Y ⟶ Z} (e : Edge (vertex f) (vertex g)) :
    k ◁ cell e = cell (preEdge k e) := by
  apply CatEnrichedOrdinary.Hom.ext
  refine InfinityCat.TwoCells.eqToHom_homMk_eqToHom _ _ ?_ _ _
  exact congrArg (fun t => (eComp SSet (base X) (base Y) (base Z)).app _ (t, e.edge))
    (unit_app_one _ _ _).symm

section Quasicategory

variable [IsQuasicategoricallyEnriched C]

/-- Every 2-cell is named by an edge. -/
theorem exists_cell_eq {f g : X ⟶ Y} (m : f ⟶ g) :
    ∃ e : Edge (vertex f) (vertex g), cell e = m := by
  obtain ⟨e, he⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := sHom (base X) (base Y))
    (x := vertex f) (y := vertex g) (CatEnrichedOrdinary.Hom.base (C := HomotopyTwoCategory C) m)
  exact ⟨e, CatEnrichedOrdinary.Hom.ext _ _ he⟩

/-- A 2-cell is invertible exactly if the edge that names it is. -/
theorem isIso_cell_iff {f g : X ⟶ Y} (e : Edge (vertex f) (vertex g)) :
    IsIso (cell e) ↔ (sHom (base X) (base Y)).IsInvertibleEdge e.edge := by
  rw [SSet.isInvertibleEdge_iff_isIso_homMk]
  constructor
  · rintro ⟨m, h₁, h₂⟩
    exact ⟨CatEnrichedOrdinary.Hom.base (C := HomotopyTwoCategory C) m,
      congrArg CatEnrichedOrdinary.Hom.base h₁, congrArg CatEnrichedOrdinary.Hom.base h₂⟩
  · rintro ⟨m, h₁, h₂⟩
    exact ⟨CatEnrichedOrdinary.Hom.mk (C := HomotopyTwoCategory C) m,
      CatEnrichedOrdinary.Hom.ext _ _ h₁, CatEnrichedOrdinary.Hom.ext _ _ h₂⟩

end Quasicategory

end ComplementaryLemmas.CosmosLink

end
