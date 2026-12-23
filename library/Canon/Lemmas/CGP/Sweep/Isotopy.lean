/-
Sweeps in the category of ribbon graphs.
-/
import Canon.Lemmas.CGP.Sweep.Basic
import Canon.Lemmas.RibbonDiagram.GraphCategory

/-!
# Sweeps up to isotopy

The diagram of a sweep followed by another one is isotopic to the composite of the two diagrams,
and the reference sweep of a colour `V` followed by the cap is the closure of one strand
coloured `V`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The row of a list of signed colours, as an object of the category of ribbon graphs. -/
abbrev Row.flat (r : List (C × Bool)) : Row C := flatRow r

/-- A signed colour, as an object of the category of ribbon graphs. -/
abbrev Row.of (x : C × Bool) : Row C := FreeMonoidalCategory.of x

/-- The diagram of a sweep followed by another one is isotopic to the composite of their
diagrams. -/
theorem Sweep.isotopic_diagram_append : ∀ {r r' r'' : List (C × Bool)} (S : Sweep C r r')
    (S' : Sweep C r' r''), IsotopicB (S.append S').diagram (S.diagram.comp S'.diagram)
  | _, _, _, Sweep.nil _, _ => (IsotopicB.id_comp _).symm
  | _, _, _, Sweep.cons s S, S' =>
    (IsotopicB.comp (IsotopicB.refl s.diagram) (Sweep.isotopic_diagram_append S S')).trans
      (IsotopicB.assoc _ _ _).symm

/-- The closure of one strand coloured `V` is isotopic to the reference sweep of `V` followed
by the cap. -/
theorem isotopic_closure_id_refSweep (V : C) :
    IsotopicB (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))))
      ((refSweep V).diagram.comp (Sweep.single (SweepStep.cap V [])).diagram) := by
  refine Row.isotopic ?_
  show η_ (Row.pos V) (Row.neg V) ≫
      ((𝟙 (Row.pos V) ≫ Row.twist.hom.app (Row.pos V)) ⊗ₘ 𝟙 (Row.neg V)) ≫
        (β_ (Row.pos V) (Row.neg V)).hom ≫ ε_ (Row.pos V) (Row.neg V) =
    (((λ_ (𝟙_ (Row C))).inv ≫ (η_ (Row.pos V) (Row.neg V) ⊗ₘ 𝟙 (𝟙_ (Row C))) ≫
          (α_ (Row.pos V) (Row.neg V) (𝟙_ (Row C))).hom) ≫
        ((Row.twist.hom.app (Row.pos V) ⊗ₘ 𝟙 (Row.neg V ⊗ 𝟙_ (Row C))) ≫
          (((α_ (Row.pos V) (Row.neg V) (𝟙_ (Row C))).inv ≫
              ((β_ (Row.pos V) (Row.neg V)).hom ⊗ₘ 𝟙 (𝟙_ (Row C))) ≫
                (α_ (Row.neg V) (Row.pos V) (𝟙_ (Row C))).hom) ≫
            𝟙 _))) ≫
      (((α_ (Row.neg V) (Row.pos V) (𝟙_ (Row C))).inv ≫
          (ε_ (Row.pos V) (Row.neg V) ⊗ₘ 𝟙 (𝟙_ (Row C))) ≫ (λ_ (𝟙_ (Row C))).hom) ≫
        𝟙 _)
  simp only [tensorHom_id, Category.id_comp, Category.comp_id]
  monoidal

end RibbonDiagramB
