import Canon.Lemmas.CategoryTheory.HammockValue
import Mathlib.CategoryTheory.Category.RelCat

/-!
# The relation of a zigzag

A functor `G` from a category `C` to sets sends a zigzag of maps of `C` to a relation: a forward
map acts by the graph of its image and a formal backward map by the converse of that graph.
The relation respects the reduction of zigzags, and it tells a map of `W` followed by its
formal inverse from the identity unless the image of the map is injective, and the formal
inverse followed by the map from the identity unless the image is surjective. So the two ends
of the edge `hammockInvHomEdge` of a hammock mapping space are different vertices when the image
of the map is not surjective.
-/

universe w v u

open CategoryTheory Localization.Construction Opposite SimplexCategory Simplicial

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C}

/-- The relation of a path of forward maps and formal backward maps under a functor `G` to
sets: graphs of the images of the forward maps, converses of the graphs for the backward
maps. -/
def zigzagsRelPaths (G : C ⥤ Type w) : Paths (LocQuiver W) ⥤ RelCat.{w} :=
  Paths.lift
    { obj := fun X => G.obj X.obj
      map := fun f => Sum.elim (fun f => RelCat.graphFunctor.map (G.map f))
        (fun w => RelCat.Hom.ofRel (RelCat.graphFunctor.map (G.map w.1)).rel.inv) f }

/-- The relation of a reduced zigzag under a functor `G` to sets. -/
def zigzagsRel (G : C ⥤ Type w) : W.Zigzags ⥤ RelCat.{w} :=
  CategoryTheory.Quotient.lift (ZigzagRel W) (zigzagsRelPaths G) (by
    intro x y f₁ f₂ r
    induction r with
    | id X =>
      refine (Paths.lift_toPath _ _).trans (Eq.trans ?_ (Functor.map_id _ _).symm)
      exact (congrArg RelCat.graphFunctor.map (G.map_id X)).trans (Functor.map_id _ _)
    | comp f g =>
      refine (Paths.lift_toPath _ _).trans (Eq.trans ?_ ((Functor.map_comp _ _ _).trans
        (congrArg₂ (· ≫ ·) (Paths.lift_toPath _ _) (Paths.lift_toPath _ _))).symm)
      exact (congrArg RelCat.graphFunctor.map (G.map_comp f g)).trans (Functor.map_comp _ _ _)
    | invId X hX =>
      refine (Paths.lift_toPath _ _).trans (Eq.trans ?_ (Functor.map_id _ _).symm)
      refine RelCat.Hom.ext _ _ ?_
      have h : (RelCat.graphFunctor.map (G.map (𝟙 X))).rel = SetRel.id :=
        congrArg RelCat.Hom.rel ((congrArg RelCat.graphFunctor.map (G.map_id X)).trans
          (Functor.map_id _ _))
      exact (congrArg SetRel.inv h).trans SetRel.inv_id
    | invComp w w' hw hw' h =>
      refine (Paths.lift_toPath _ _).trans (Eq.trans ?_ ((Functor.map_comp _ _ _).trans
        (congrArg₂ (· ≫ ·) (Paths.lift_toPath _ _) (Paths.lift_toPath _ _))).symm)
      refine RelCat.Hom.ext _ _ ?_
      have h : (RelCat.graphFunctor.map (G.map (w ≫ w'))).rel =
          (RelCat.graphFunctor.map (G.map w)).rel.comp (RelCat.graphFunctor.map (G.map w')).rel :=
        congrArg RelCat.Hom.rel ((congrArg RelCat.graphFunctor.map (G.map_comp w w')).trans
          (Functor.map_comp _ _ _))
      exact (congrArg SetRel.inv h).trans (SetRel.inv_comp _ _))

/-- The relation of a forward map is the graph of its image. -/
theorem zigzagsRel_map_ψ₁ (G : C ⥤ Type w) {X Y : C} (f : X ⟶ Y) :
    (zigzagsRel G).map ((CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W f)) =
      RelCat.graphFunctor.map (G.map f) :=
  Paths.lift_toPath _ _

/-- The relation of a formal backward map is the converse of the graph of its image. -/
theorem zigzagsRel_map_ψ₂ (G : C ⥤ Type w) {X Y : C} (g : X ⟶ Y) (hg : W g) :
    (zigzagsRel G).map ((CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g hg)) =
      RelCat.Hom.ofRel (RelCat.graphFunctor.map (G.map g)).rel.inv :=
  Paths.lift_toPath _ _

/-- The formal inverse of a map `g` followed by `g` is not the identity zigzag when some
element is not in the image of `G g`. -/
theorem zigzag_inv_hom_ne_id (G : C ⥤ Type w) {X Y : C} (g : X ⟶ Y) (hg : W g) (y : G.obj Y)
    (hy : ∀ x, G.map g x ≠ y) :
    (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g hg) ≫
        (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g) ≠ 𝟙 _ := fun h => by
  have e := congrArg (fun t => ((zigzagsRel G).map t).rel) h
  have e₁ : ((zigzagsRel G).map ((CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₂ W g hg) ≫
      (CategoryTheory.Quotient.functor (ZigzagRel W)).map (ψ₁ W g))).rel =
        (RelCat.graphFunctor.map (G.map g)).rel.inv.comp (RelCat.graphFunctor.map (G.map g)).rel :=
    congrArg RelCat.Hom.rel ((Functor.map_comp _ _ _).trans
      (congrArg₂ (· ≫ ·) (zigzagsRel_map_ψ₂ G g hg) (zigzagsRel_map_ψ₁ G g)))
  have e₂ : ((zigzagsRel G (W := W)).map (𝟙 ((CategoryTheory.Quotient.functor (ZigzagRel W)).obj
      (ιPaths W Y)))).rel = SetRel.id :=
    congrArg RelCat.Hom.rel (Functor.map_id (zigzagsRel G (W := W)) _)
  have key : ((RelCat.graphFunctor.map (G.map g)).rel.inv.comp
      (RelCat.graphFunctor.map (G.map g)).rel : Set (G.obj Y × G.obj Y)) =
        (SetRel.id : Set (G.obj Y × G.obj Y)) := e₁.symm.trans (e.trans e₂)
  have e₃ : (y, y) ∈ ((RelCat.graphFunctor.map (G.map g)).rel.inv.comp
      (RelCat.graphFunctor.map (G.map g)).rel : Set (G.obj Y × G.obj Y)) :=
    (Set.ext_iff.1 key (y, y)).2 rfl
  obtain ⟨x, -, hx⟩ := e₃
  exact hy x hx

/-- The two ends of the edge `hammockInvHomEdge` of the hammock mapping space, the formal inverse
of `g` followed by `g` and the identity, are different vertices when some element is not in the
image of `G g`. -/
theorem hammockInvHomEdge_δ_one_ne [W.ContainsIdentities] (G : C ⥤ Type w) {X Y : C} (g : X ⟶ Y)
    (hg : W g) (y : G.obj Y) (hy : ∀ x, G.map g x ≠ y) :
    (W.hammockLocalization Y Y).δ 1 (hammockInvHomEdge g hg) ≠
      (W.hammockId Y).app (Opposite.op ⦋0⦌) PUnit.unit := fun h =>
  zigzag_inv_hom_ne_id (W := W.hammockWeq (toCat.obj ⦋0⦌))
    (hammockEval W G (toCat.obj ⦋0⦌) (show ↑(toCat.obj ⦋0⦌) from (0 : Fin 1)))
    (ObjectProperty.homMk ((Functor.const (toCat.obj ⦋0⦌)).map g) :
      W.hammockConstDiagram (toCat.obj ⦋0⦌) X ⟶ W.hammockConstDiagram (toCat.obj ⦋0⦌) Y)
    (fun _ => hg) y hy ((hammockInvHomEdge_δ_one g hg).symm.trans h)

end CategoryTheory.MorphismProperty
