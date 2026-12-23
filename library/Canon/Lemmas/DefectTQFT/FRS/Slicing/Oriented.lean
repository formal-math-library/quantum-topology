/-
Running all ribbons of a diagram in their directions.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel

/-!
# Diagrams with all directions positive

Every diagram has the figure of a diagram all whose ribbons are run in their directions.

## Main results

* `RibbonGraphB.Diagram.directedRelabelling`: the relabelling to such a diagram.
* `RibbonGraphB.Diagram.exists_dir_eq_true`: such a diagram.
-/

universe v u

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The graph of a diagram with all ribbons run in their directions. -/
abbrev directedGraph (D : Diagram A B) : RibbonGraphB where
  ribbons := D.graph.ribbons
  coupons := D.graph.coupons
  dir _ := true
  annular := D.graph.annular
  legs c top := (D.graph.legs c top).map fun b => (b.1, xor b.2 !(D.graph.dir b.1))
  legs_nodup c top := (D.graph.legs_nodup c top).map fun b b' h => by
    obtain ⟨r, e⟩ := b
    obtain ⟨r', e'⟩ := b'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    cases e <;> cases e' <;> cases D.graph.dir r <;> simp_all
  legs_disjoint c top c' top' hne b h h' := by
    obtain ⟨⟨r, e⟩, hb, rfl⟩ := List.mem_map.1 h
    obtain ⟨⟨r', e'⟩, hb', he⟩ := List.mem_map.1 h'
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    obtain rfl : e' = e := by cases e <;> cases e' <;> cases D.graph.dir r' <;> simp_all
    exact D.graph.legs_disjoint c top c' top' hne hb hb'
  annular_not_leg r e c top hr h := by
    obtain ⟨⟨r', e'⟩, hb, he⟩ := List.mem_map.1 h
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    exact D.graph.annular_not_leg r' e' c top hr hb

/-- The objects at the bases of coupons do not change. -/
theorem baseColour_directedGraph (D : Diagram A B) (c : Fin D.graph.coupons) (top below : Bool) :
    tensorList ((D.directedGraph.legs c top).map
      (D.directedGraph.legColour D.colouring.ribbon below)) =
      tensorList ((D.graph.legs c top).map (D.graph.legColour D.colouring.ribbon below)) := by
  rw [List.map_map]
  refine congrArg _ (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, legColour, upward]
  have key : ∀ e d : Bool, ((((e ^^ !d) == true) == below) = ((e == d) == below)) := by decide +revert
  simp only [key]
  rfl

/-- The colouring of a diagram on its graph with all ribbons run in their directions. -/
abbrev directedColouring (D : Diagram A B) : D.directedGraph.Colouring C where
  ribbon := D.colouring.ribbon
  coupon c := eqToHom (D.baseColour_directedGraph c false true) ≫
    D.colouring.coupon c ≫ eqToHom (D.baseColour_directedGraph c true false).symm

/-- **The relabelling that runs all ribbons in their directions.** -/
def directedRelabelling (D : Diagram A B) :
    D.Relabelling D.directedGraph D.directedColouring where
  ribbon := Equiv.refl _
  coupon := Equiv.refl _
  flip r := !D.graph.dir r
  annular _ := rfl
  dir r := by simp
  legs _ _ := rfl
  colour_ribbon _ := rfl
  colour_coupon c := by
    have key : ∀ {P P' Q Q' : C} (hP : P' = P) (hQ : Q = Q') (f : P ⟶ Q),
        Arrow.mk (eqToHom hP ≫ f ≫ eqToHom hQ) = Arrow.mk f := by
      intro P P' Q Q' hP hQ f
      subst hP hQ
      simp
    exact key _ _ _

/-- **All ribbons run in their directions.** -/
theorem exists_dir_eq_true (D : Diagram A B) :
    ∃ D' : Diagram A B, D'.figure = D.figure ∧ ∀ r, D'.graph.dir r = true :=
  ⟨D.relabel D.directedRelabelling, D.figure_relabel _, fun _ => rfl⟩

end RibbonGraphB.Diagram

end
