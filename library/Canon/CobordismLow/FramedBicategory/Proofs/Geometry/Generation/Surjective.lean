import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ListValue

/-!
# Evaluation reaches every closed cell

Let a pseudofunctor into framed bordisms carry closed 1-morphisms to the standard circles. If
the rotations, a birth, a death, the exchanges and the cells over the pairs of pants are values
between lists of circles, then it reaches every cell from the identity of the unit into the value
of a product of these 1-morphisms.

## Main results

* `CobordismLow.FramedModel.circleTurn_injective`: standard circles have one number of turns.
* `CobordismLow.FramedModel.surjective_map₂_of_values`: evaluation is surjective on such cells.
-/

open CategoryTheory Bicategory MonoidalCategory
open Canon Canon.Bord2 SymmetricMonoidalBicategoryData
open scoped MonObj ComonObj

noncomputable section

namespace CobordismLow.FramedModel

attribute [local instance] orientedCircleMonObj orientedCircleComonObj

/-- Equal standard circles make equal numbers of turns. -/
theorem circleTurn_injective : Function.Injective circleTurn := fun m n h ↦ by
  have hs : stateTurn m = stateTurn n :=
    (FramedBordism.eq_and_eq_of_comp_eq h
      ((length_stateTurn m).trans (length_stateTurn n).symm)).1
  exact eq_of_hom_stateTurn (eqToHom hs) (FramedTwoCell.oriented_eqToHom hs)

/-- Read between equal objects, lists of standard circles are still determined by their
composites. -/
theorem listHom_endsFunctor_injective {X : FramedPoints} (hX : FramedPoints.empty = X) :
    Function.Injective
      (Generation.listHom fun n ↦ (endsFunctor hX).obj (circleTurn n)) := by
  subst hX
  exact Generation.listHom_injective circleTurn_injective two_pos length_circleTurn

/-- Reading between equal objects carries juxtaposition of cells to juxtaposition. -/
theorem endsFunctor_map_hcomp {X : FramedPoints} (hX : FramedPoints.empty = X)
    {P P' Q Q' : FramedPoints.empty ⟶ FramedPoints.empty} (x : P ⟶ P') (y : Q ⟶ Q')
    (G : ∀ {A A' : X ⟶ X}, (A ⟶ A') → Prop)
    (h : G (Bicategory.whiskerRight ((endsFunctor hX).map x) ((endsFunctor hX).obj Q) ≫
      Bicategory.whiskerLeft ((endsFunctor hX).obj P') ((endsFunctor hX).map y))) :
    G ((endsFunctor hX).map (Bicategory.whiskerRight x Q ≫ Bicategory.whiskerLeft P' y)) := by
  subst hX
  exact h

/-- Every cell out of the identity into a list of standard circles, read at an equal object, has
a property that is reached from the empty one. -/
theorem forall_listHom_of_forall_composeList {X : FramedPoints} (hX : FramedPoints.empty = X)
    (G : ∀ {A A' : X ⟶ X}, (A ⟶ A') → Prop)
    (h : ∀ (l : List ℤ) (θ : FramedBordism.id FramedPoints.empty ⟶ composeList circleTurn l),
      G ((endsFunctor hX).map θ))
    (l : List ℤ)
    (θ : 𝟙 X ⟶ Generation.listHom (fun n ↦ (endsFunctor hX).obj (circleTurn n)) l) : G θ := by
  subst hX
  have key : ∀ (A : FramedPoints.empty ⟶ FramedPoints.empty) (_ : A = composeList circleTurn l)
      (θ : 𝟙 FramedPoints.empty ⟶ A), G θ := by
    rintro A rfl θ
    exact h l θ
  exact key _ (Generation.listHom_eq_composeList circleTurn l) θ

/-- The identity of an empty list is a value. -/
theorem isListValue_id_of_eq {B : Type*} [Bicategory B] (F : Pseudofunctor B FramedPoints) {u : B}
    {σ : ℤ → (u ⟶ u)} {c : ℤ → (F.obj u ⟶ F.obj u)} (e : ∀ n, F.map (σ n) ≅ c n)
    {P : F.obj u ⟶ F.obj u} (hP : P = Generation.listHom c []) :
    Generation.IsListValue F σ e (𝟙 P) := by
  subst hP
  refine Generation.isListValue_of_isValue (l := []) (l' := []) ?_
  simpa using Generation.isValue_id (F := F) (Generation.listHom σ [])

/-- Reading between equal objects carries the identity to the identity. -/
theorem endsFunctor_obj_id {X : FramedPoints} (hX : FramedPoints.empty = X) :
    (endsFunctor hX).obj (FramedBordism.id FramedPoints.empty) = 𝟙 X := by
  subst hX
  rfl

variable {B : Type*} [Bicategory B] (F : Pseudofunctor B FramedPoints) {u : B}
  (hu : FramedPoints.empty = F.obj u) {σ : ℤ → (u ⟶ u)}
  (e : ∀ n, F.map (σ n) ≅ (endsFunctor hu).obj (circleTurn n))

/-- If the rotations, a birth, a death, the exchanges and the cells over the pairs of pants are
values between lists, then every cell from the identity into the value of a 1-morphism isomorphic
to a product of the circles is a value. -/
theorem surjective_map₂_of_values
    (hrot : ∀ n k, Generation.IsListValue F σ e
      ((endsFunctor hu).map (FramedBordism.rotationHom rfl rfl (circleTurn n) k)))
    (hbirth : ∃ (a : ℤ) (θ : FramedBordism.id FramedPoints.empty ⟶ circleTurn a),
      HEq (FramedTwoCell.oriented θ) (circleBirth (1 : ℤˣ)) ∧
        Generation.IsListValue F σ e ((endsFunctor hu).map θ))
    (hdeath : ∃ (a : ℤ) (θ : circleTurn a ⟶ FramedBordism.id FramedPoints.empty),
      HEq (FramedTwoCell.oriented θ) (circleDeath (1 : ℤˣ)) ∧
        Generation.IsListValue F σ e ((endsFunctor hu).map θ))
    (hbraid : ∀ x y, ∃ v : (circleTurn x).comp (circleTurn y) ≅
        (circleTurn y).comp (circleTurn x),
      Generation.IsListValue F σ e ((endsFunctor hu).map v.hom) ∧
      closedOriented.map v.hom =
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq]) ≫ (β_ orientedCircle orientedCircle).hom ≫
          eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
            closedOriented_obj_circleTurn_eq]))
    (hproduct : ∀ x y z (θ : (circleTurn x).comp (circleTurn y) ⟶ circleTurn z),
      closedOriented.map θ =
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq]) ≫ μ[orientedCircle] ≫
          eqToHom (closedOriented_obj_circleTurn_eq z).symm →
        Generation.IsListValue F σ e ((endsFunctor hu).map θ))
    (hcoproduct : ∀ x y z (θ : circleTurn x ⟶ (circleTurn y).comp (circleTurn z)),
      closedOriented.map θ = eqToHom (closedOriented_obj_circleTurn_eq x) ≫ Δ[orientedCircle] ≫
        eqToHom (by rw [closedOriented_obj_comp, closedOriented_obj_circleTurn_eq,
          closedOriented_obj_circleTurn_eq]) →
        Generation.IsListValue F σ e ((endsFunctor hu).map θ))
    {x : u ⟶ u} {l : List ℤ} (i : x ≅ Generation.listHom σ l) :
    Function.Surjective (F.map₂ : (𝟙 u ⟶ x) → _) := by
  have hid : Generation.IsListValue F σ e
      ((endsFunctor hu).map (𝟙 (FramedBordism.id FramedPoints.empty))) := by
    rw [CategoryTheory.Functor.map_id]
    exact isListValue_id_of_eq F e (endsFunctor_obj_id hu)
  refine Generation.surjective_map₂_of_isListValue (e := e) (listHom_endsFunctor_injective hu)
    (forall_listHom_of_forall_composeList hu (fun θ ↦ Generation.IsListValue F σ e θ)
      fun m θ ↦ ?_) i
  refine generates_of_values (fun θ ↦ Generation.IsListValue F σ e ((endsFunctor hu).map θ))
    (fun a b ha hb ↦ ?_) (fun a b ha hb ↦ ?_)
    hid hrot hbirth
    hdeath hbraid hproduct hcoproduct θ
  · rw [CategoryTheory.Functor.map_comp]
    exact Generation.IsListValue.comp (listHom_endsFunctor_injective hu) ha hb
  · exact endsFunctor_map_hcomp hu a b (fun θ ↦ Generation.IsListValue F σ e θ)
      (Generation.IsListValue.hcomp ha hb)

end CobordismLow.FramedModel
