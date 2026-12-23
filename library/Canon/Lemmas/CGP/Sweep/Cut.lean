/-
A closed sweep is the closure of a graph with two ends coloured by the colour of any of its cups.
-/
import Canon.Lemmas.CGP.Sweep.Isotopy
import Canon.Lemmas.Pivotal.Twist

/-!
# Cutting a closed sweep at a cup

The diagram of a closed sweep with a cup coloured `V` is isotopic to the closure of a diagram
with one incoming and one outgoing end `(V, +)`.

In the category of ribbon graphs the cup is moved to the right of the row in which it is drawn,
so that the closed sweep is the cup followed by a graph `W` from `(V, +), (V, -)` to the empty
row; and every such `W` is a graph on the strand `(V, +)` followed by the cap of the other
side, by the zigzag identity of the other duality.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

section Monoidal

variable {D : Type*} [Category D] [MonoidalCategory D]

/-- For an exact pairing `(Y, X)`, every morphism `X ⊗ Y ⟶ 𝟙` is the evaluation preceded by
an endomorphism of `X` on the first factor. -/
theorem exists_whiskerRight_comp_evaluation (Y X : D) [ExactPairing Y X] (W : X ⊗ Y ⟶ 𝟙_ D) :
    ∃ f : X ⟶ X, f ▷ Y ≫ ε_ Y X = W := by
  refine ⟨(ρ_ X).inv ≫ X ◁ η_ Y X ≫ (α_ X Y X).inv ≫ W ▷ X ≫ (λ_ X).hom, ?_⟩
  calc
    _ = 𝟙 _ ⊗≫ X ◁ η_ Y X ▷ Y ⊗≫ (W ▷ (X ⊗ Y) ≫ 𝟙_ D ◁ ε_ Y X) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η_ Y X ▷ Y ≫ (α_ Y X Y).hom ≫ Y ◁ ε_ Y X) ⊗≫ W := by
      rw [← whisker_exchange]; monoidal
    _ = W := by
      rw [ExactPairing.evaluation_coevaluation]; monoidal

/-- A morphism out of the unit drawn on the right of a row, after a morphism between rows. -/
theorem comp_rightUnitor_inv_whiskerLeft {R R' X Z : D} (f : R ⟶ R') (η : 𝟙_ D ⟶ X)
    (W : R' ⊗ X ⟶ Z) :
    f ≫ (ρ_ R').inv ≫ R' ◁ η ≫ W = (ρ_ R).inv ≫ R ◁ η ≫ f ▷ X ≫ W := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]

/-- A morphism out of the unit drawn on the right of a row, with one more object on the left
of the row. -/
theorem id_tensorHom_rightUnitor_inv_whiskerLeft (x : D) {R X Z : D} (η : 𝟙_ D ⟶ X)
    (W : R ⊗ X ⟶ Z) :
    (𝟙 x ⊗ₘ ((ρ_ R).inv ≫ R ◁ η ≫ W)) =
      (ρ_ (x ⊗ R)).inv ≫ (x ⊗ R) ◁ η ≫ (α_ x R X).hom ≫ x ◁ W := by
  rw [id_tensorHom]
  monoidal

variable [BraidedCategory D]

/-- A morphism out of the unit drawn on the left of a row is the same morphism drawn on the
right, followed by the braiding. -/
theorem leftUnitor_inv_tensorHom_id (R : D) {X Z : D} (η : 𝟙_ D ⟶ X) (a : X ⊗ R ⟶ Z) :
    (λ_ R).inv ≫ (η ⊗ₘ 𝟙 R) ≫ a = (ρ_ R).inv ≫ R ◁ η ≫ (β_ R X).hom ≫ a := by
  rw [tensorHom_id, BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp

/-- In a braided category with a pairing `(X, X')` and a pairing `(X', X)` whose evaluation is
that of `(X, X')` preceded by an endomorphism `t` of `X` and the braiding, the coevaluation
followed by any morphism to the unit is the closure of an endomorphism of `X`. -/
theorem exists_closure_eq (X X' : D) [ExactPairing X X'] (P' : ExactPairing X' X) (t : X ⟶ X)
    (hε : @ExactPairing.evaluation D _ _ X' X P' = t ▷ X' ≫ (β_ X X').hom ≫ ε_ X X')
    (W : 𝟙_ D ⊗ (X ⊗ X') ⟶ 𝟙_ D) :
    ∃ f : X ⟶ X, η_ X X' ≫ ((f ≫ t) ⊗ₘ 𝟙 X') ≫ (β_ X X').hom ≫ ε_ X X' =
      (ρ_ (𝟙_ D)).inv ≫ 𝟙_ D ◁ η_ X X' ≫ W := by
  obtain ⟨f, hf⟩ := @exists_whiskerRight_comp_evaluation D _ _ X' X P'
    ((λ_ (X ⊗ X')).inv ≫ W)
  rw [hε] at hf
  refine ⟨f, ?_⟩
  rw [tensorHom_id, comp_whiskerRight, Category.assoc, hf]
  monoidal

end Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The class of an event with a cup coloured `V`: the cup is drawn on the right of the source
row and followed by a graph. -/
theorem SweepStep.exists_mk_diagram_eq : ∀ {r r' : List (C × Bool)} (s : SweepStep C r r')
    {V : C}, V ∈ s.cups →
    ∃ W : (Row.flat r) ⊗ (Row.pos V ⊗ Row.neg V) ⟶ (Row.flat r'),
      Row.mk s.diagram =
        (ρ_ (Row.flat r)).inv ≫ (Row.flat r) ◁ η_ (Row.pos V) (Row.neg V) ≫ W
  | _, _, SweepStep.cup V' r, V, hV => by
    obtain rfl : V = V' := List.mem_singleton.1 hV
    exact ⟨(β_ (Row.flat r) (Row.pos V ⊗ Row.neg V)).hom ≫
      (α_ (Row.pos V) (Row.neg V) (Row.flat r)).hom,
      leftUnitor_inv_tensorHom_id (Row.flat r) (η_ (Row.pos V) (Row.neg V))
        (α_ (Row.pos V) (Row.neg V) (Row.flat r)).hom⟩
  | _, _, SweepStep.shift x s, V, hV => by
    obtain ⟨W, hW⟩ := SweepStep.exists_mk_diagram_eq s (V := V) hV
    exact ⟨(α_ (Row.of x) _ _).hom ≫ (Row.of x) ◁ W,
      (congrArg (fun m => 𝟙 (Row.of x) ⊗ₘ m) hW).trans
        (id_tensorHom_rightUnitor_inv_whiskerLeft (Row.of x) (η_ (Row.pos V) (Row.neg V)) W)⟩
  | _, _, SweepStep.cap _ _, _, hV => (List.not_mem_nil hV).elim
  | _, _, SweepStep.cross _ _ _ _, _, hV => (List.not_mem_nil hV).elim
  | _, _, SweepStep.curl _ _ _, _, hV => (List.not_mem_nil hV).elim

/-- The class of a sweep with a cup coloured `V`: the cup is drawn on the right of the source
row and followed by a graph. -/
theorem Sweep.exists_mk_diagram_eq : ∀ {r r' : List (C × Bool)} (S : Sweep C r r') {V : C},
    V ∈ S.cups →
    ∃ W : (Row.flat r) ⊗ (Row.pos V ⊗ Row.neg V) ⟶ (Row.flat r'),
      Row.mk S.diagram =
        (ρ_ (Row.flat r)).inv ≫ (Row.flat r) ◁ η_ (Row.pos V) (Row.neg V) ≫ W
  | _, _, Sweep.nil _, _, hV => (List.not_mem_nil hV).elim
  | _, _, Sweep.cons s S, V, hV => by
    rcases List.mem_append.1 hV with h | h
    · obtain ⟨W, hW⟩ := s.exists_mk_diagram_eq h
      exact ⟨W ≫ Row.mk S.diagram, (congrArg (· ≫ Row.mk S.diagram) hW).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))⟩
    · obtain ⟨W, hW⟩ := Sweep.exists_mk_diagram_eq S (V := V) h
      exact ⟨Row.mk s.diagram ▷ _ ≫ W, (congrArg (Row.mk s.diagram ≫ ·) hW).trans
        (comp_rightUnitor_inv_whiskerLeft (Row.mk s.diagram) (η_ (Row.pos V) (Row.neg V)) W)⟩

/-- The diagram of a closed sweep with a cup coloured `V` is isotopic to the closure of a
diagram with both ends `(V, +)`. -/
theorem Sweep.exists_closure_isotopic (S : Sweep C [] []) {V : C} (hV : V ∈ S.cups) :
    ∃ T : RibbonDiagramB C (FreeMonoidalCategory.of (V, true))
        (FreeMonoidalCategory.of (V, true)),
      IsotopicB (closure T) S.diagram := by
  obtain ⟨W, hW⟩ := S.exists_mk_diagram_eq hV
  obtain ⟨f, hf⟩ := exists_closure_eq (Row.pos V) (Row.neg V)
    (Pivotal.twistedSwap (Row.pos V) (Row.neg V) (Row.twist.app (Row.pos V)))
    (Row.twist.hom.app (Row.pos V)) rfl W
  obtain ⟨T, rfl⟩ := Row.mk_surjective f
  exact ⟨T, Row.isotopic (hf.trans hW.symm)⟩

end RibbonDiagramB
