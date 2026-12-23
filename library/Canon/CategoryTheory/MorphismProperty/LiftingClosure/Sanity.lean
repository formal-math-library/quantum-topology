import Canon.CategoryTheory.MorphismProperty.LiftingClosure

namespace CategoryTheory

open MorphismProperty

universe v u

section General

variable {C : Type u} [Category.{v} C]

/-- For the empty class of maps, the `⊥`-fibrations are exactly the isomorphisms: every map is
`⊥`-projective, and a map lifting against itself is invertible. -/
theorem MorphismProperty.fib_bot : (⊥ : MorphismProperty C).fib = isomorphisms C := by
  unfold MorphismProperty.fib
  ext X Y p
  rw [isomorphisms.iff]
  constructor
  · intro hp
    have : HasLiftingProperty p p := hp p (fun _ _ _ h ↦ (show False from h).elim)
    have sq : CommSq (𝟙 X) p p (𝟙 Y) := ⟨by simp only [Category.id_comp, Category.comp_id]⟩
    exact ⟨⟨sq.lift, sq.fac_left, sq.fac_right⟩⟩
  · intro _
    exact rlp_of_isIso _ p

/-- Every map of `I` is an `I`-fibration. -/
theorem MorphismProperty.le_fib (I : MorphismProperty C) : I ≤ I.fib := by
  unfold MorphismProperty.fib
  exact fun _ _ f hf _ _ _ hi ↦ hi f hf

/-- The `I`-fibrations are closed under base change along any pullback square. -/
theorem MorphismProperty.isStableUnderBaseChange_fib (I : MorphismProperty C) :
    I.fib.IsStableUnderBaseChange := by
  unfold MorphismProperty.fib
  infer_instance

end General

section TypeExample

/-- The map `∅ → *` in `Type`. -/
def emptyToUnit : (Empty : Type) ⟶ Unit :=
  TypeCat.ofHom Empty.elim

/-- The inclusion `* → Bool` of the point `true`. -/
def unitToBool : (Unit : Type) ⟶ Bool :=
  TypeCat.ofHom fun _ ↦ true

/-- For `I = {∅ → *}` in `Type`, the inclusion `* → Bool` of a point is not an `I`-fibration
(although it is injective, hence an `I`-cofibration). -/
theorem not_fib_single_emptyToUnit_unitToBool :
    ¬ (single emptyToUnit).fib unitToBool := by
  unfold MorphismProperty.fib
  intro h
  have hproj : (single emptyToUnit).llp unitToBool := by
    rintro _ _ _ ⟨⟩
    exact ⟨fun {f} _ ↦ (f ()).elim⟩
  have : HasLiftingProperty unitToBool unitToBool := h unitToBool hproj
  have sq : CommSq (𝟙 Unit) unitToBool unitToBool (𝟙 Bool) :=
    ⟨by simp only [Category.id_comp, Category.comp_id]⟩
  have h1 : (sq.lift ≫ unitToBool) false = true := rfl
  rw [sq.fac_right] at h1
  exact Bool.false_ne_true h1

end TypeExample

end CategoryTheory
