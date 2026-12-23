import Canon.Lemmas.Bicategory.GradedAdjunctionFinite
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Scalars of a bicategory moved along 1-morphisms

The endomorphisms of an identity 1-morphism `𝟙 a` act on the 2-morphisms between 1-morphisms out
of `a` (`CategoryTheory.Bicategory.idEndAct`) and, on the other side, on those between
1-morphisms into `a` (`idEndActRight`). A scalar slides along a 1-morphism `f : a ⟶ b` to a
scalar of `b` when the two have the same action on `f`.

## Main definitions

* `CategoryTheory.Bicategory.idEndActRight`: the action from the right.
* `CategoryTheory.Bicategory.Slides`: sliding of scalars along a 1-morphism.

## Main results

* `idEndActRight_whiskerRight`: a scalar in the middle of a composite may act on either factor.
* `Slides.comp`, `Slides.of_iso`: sliding composes and passes along invertible 2-morphisms.
* `Slides.idEndAct_eq`: a 2-morphism out of a 1-morphism along which a scalar slides does not see
  on which side the scalar is inserted.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B}

/-- The action of an endomorphism `π` of the identity 1-morphism of `b` on a 2-morphism
`η : f ⟶ g` between 1-morphisms into `b`. -/
def idEndActRight {f g : a ⟶ b} (π : 𝟙 b ⟶ 𝟙 b) (η : f ⟶ g) : f ⟶ g :=
  (ρ_ f).inv ≫ f ◁ π ≫ (ρ_ f).hom ≫ η

/-- The right action is compatible with composition on the right. -/
theorem idEndActRight_comp {f g h : a ⟶ b} (π : 𝟙 b ⟶ 𝟙 b) (η : f ⟶ g) (θ : g ⟶ h) :
    idEndActRight π η ≫ θ = idEndActRight π (η ≫ θ) := by
  simp only [idEndActRight, Category.assoc]

/-- The right action is compatible with composition on the left. -/
theorem comp_idEndActRight {f g h : a ⟶ b} (η : f ⟶ g) (π : 𝟙 b ⟶ 𝟙 b) (θ : g ⟶ h) :
    η ≫ idEndActRight π θ = idEndActRight π (η ≫ θ) := by
  unfold idEndActRight
  rw [← Category.assoc η, rightUnitor_inv_naturality, Category.assoc,
    ← Category.assoc (η ▷ 𝟙 b), ← whisker_exchange, Category.assoc,
    ← Category.assoc (η ▷ 𝟙 b), rightUnitor_naturality, Category.assoc]

/-- The identity acts trivially from the right. -/
theorem idEndActRight_id {f g : a ⟶ b} (η : f ⟶ g) : idEndActRight (𝟙 (𝟙 b)) η = η := by
  simp only [idEndActRight, whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]

/-- On the identity 1-morphism the left action of a scalar is the scalar. -/
theorem idEndAct_id_id (π : 𝟙 a ⟶ 𝟙 a) : idEndAct π (𝟙 (𝟙 a)) = π := by
  simp [idEndAct, unitors_equal, unitors_inv_equal]

/-- On the identity 1-morphism the right action of a scalar is the scalar. -/
theorem idEndActRight_id_id (π : 𝟙 a ⟶ 𝟙 a) : idEndActRight π (𝟙 (𝟙 a)) = π := by
  simp [idEndActRight, ← unitors_equal, ← unitors_inv_equal]

/-- The right action passes into the last factor of a composite. -/
theorem whiskerLeft_idEndActRight {f g : b ⟶ c} (h : a ⟶ b) (π : 𝟙 c ⟶ 𝟙 c) (η : f ⟶ g) :
    h ◁ idEndActRight π η = idEndActRight π (h ◁ η) := by
  unfold idEndActRight
  bicategory

/-- A scalar in the middle of a composite may act on either factor. -/
theorem idEndActRight_whiskerRight (f : a ⟶ b) (π : 𝟙 b ⟶ 𝟙 b) (g : b ⟶ c) :
    idEndActRight π (𝟙 f) ▷ g = f ◁ idEndAct π (𝟙 g) := by
  unfold idEndAct idEndActRight
  bicategory

/-- A scalar `π` of `a` slides along `f : a ⟶ b` to the scalar `π'` of `b` when they have the same
action on `f`. -/
def Slides (f : a ⟶ b) (π : 𝟙 a ⟶ 𝟙 a) (π' : 𝟙 b ⟶ 𝟙 b) : Prop :=
  idEndAct π (𝟙 f) = idEndActRight π' (𝟙 f)

namespace Slides

/-- Sliding composes. -/
theorem comp {f : a ⟶ b} {g : b ⟶ c} {π : 𝟙 a ⟶ 𝟙 a} {π' : 𝟙 b ⟶ 𝟙 b} {π'' : 𝟙 c ⟶ 𝟙 c}
    (hf : Slides f π π') (hg : Slides g π' π'') : Slides (f ≫ g) π π'' := by
  have h₁ := idEndAct_whiskerRight π (𝟙 f) g
  have h₂ := whiskerLeft_idEndActRight f π'' (𝟙 g)
  rw [id_whiskerRight, hf, idEndActRight_whiskerRight] at h₁
  rw [← hg, whiskerLeft_id] at h₂
  exact h₁.symm.trans h₂

/-- A 2-morphism out of a 1-morphism along which a scalar slides does not see on which side the
scalar is inserted. -/
theorem idEndAct_eq {f g : a ⟶ b} {π : 𝟙 a ⟶ 𝟙 a} {π' : 𝟙 b ⟶ 𝟙 b} (h : Slides f π π')
    (η : f ⟶ g) : idEndAct π η = idEndActRight π' η := by
  have h' := congrArg (· ≫ η) h
  simpa [idEndAct_comp, idEndActRight_comp] using h'

/-- Sliding passes along invertible 2-morphisms. -/
theorem of_iso {f g : a ⟶ b} (e : f ≅ g) {π : 𝟙 a ⟶ 𝟙 a} {π' : 𝟙 b ⟶ 𝟙 b}
    (h : Slides f π π') : Slides g π π' := by
  have h' := congrArg (e.inv ≫ ·) (h.idEndAct_eq e.hom)
  simpa [Slides, comp_idEndAct, comp_idEndActRight] using h'

end Slides

end CategoryTheory.Bicategory
