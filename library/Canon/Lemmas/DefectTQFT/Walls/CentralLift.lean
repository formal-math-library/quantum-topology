/-
Objects of the centre of a category of bimodules from half-braidings of underlying objects.
-/
import Canon.Lemmas.DefectTQFT.Walls.Model
import Canon.TensorCat.DrinfeldCenter
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Half-braidings that descend to the bimodules over two algebras

* `DefectTQFT.Walls.revLift`: an object of a braided category in its centre by the inverse
  braiding.
* `DefectTQFT.Walls.IsCentralLift P b`: a half-braiding `b` of the underlying object of `P`
  commutes with both actions and is local for both algebras.
* `DefectTQFT.Walls.IsCentralLift.halfBraiding`: it descends to a half-braiding of `P` among the
  bimodules.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj
open TensorCat

noncomputable section

namespace DefectTQFT.Walls

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]

/-- An object with the inverse braiding as half-braiding. -/
@[simps]
def revLift (B : E) : Center E :=
  ⟨B,
    { β := fun U => (β_ U B).symm
      monoidal := fun U U' => by
        simp only [Iso.symm_hom, BraidedCategory.braiding_tensor_left_inv]
      naturality := fun f => by
        simp only [Iso.symm_hom]
        rw [BraidedCategory.braiding_inv_naturality_right] }⟩

/-- An object with a half-braiding, as an object of the centre. -/
def centreObj {X : E} (b : HalfBraiding X) : Center E := ⟨X, b⟩

variable {A B : E}

/-- A half-braiding `b` commutes with a left action of `A`, carried by the braiding, and with a
right action of `B`, carried by the inverse braiding, and the two monodromies with `A` and `B` do
not change the actions. -/
structure IsCentralAction {X : E} (l : A ⊗ X ⟶ X) (r : X ⊗ B ⟶ X) (b : HalfBraiding X) :
    Prop where
  actL_comm : ∀ U : E, l ▷ U ≫ (b.β U).hom =
    (α_ A _ U).hom ≫ A ◁ (b.β U).hom ≫ (α_ A U _).inv ≫
      (β_ A U).hom ▷ X ≫ (α_ U A _).hom ≫ U ◁ l
  actR_comm : ∀ U : E, r ▷ U ≫ (b.β U).hom =
    (α_ _ B U).hom ≫ X ◁ (β_ U B).inv ≫ (α_ _ U B).inv ≫
      (b.β U).hom ▷ B ≫ (α_ U _ B).hom ≫ U ◁ r
  actL_local : (β_ A X).hom ≫ (b.β A).hom ≫ l = l
  actR_local : (b.β B).hom ≫ (β_ X B).inv ≫ r = r

variable [IsIdempotentComplete E] [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] {hA : Δ[A] ≫ μ[A] = 𝟙 A} {hB : Δ[B] ≫ μ[B] = 𝟙 B}

/-- The conditions for a half-braiding of the underlying object of a bimodule. -/
abbrev IsCentralLift (P : BimodulesOverPair hA hB) (b : HalfBraiding ((under hA hB).obj P)) :
    Prop :=
  IsCentralAction (actL P) (actR P) b

namespace IsCentralAction

variable {P : BimodulesOverPair hA hB} {b : HalfBraiding ((under hA hB).obj P)} (h :
    IsCentralLift P b)

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The monodromy of `A` with a central object commutes with its half-braiding. -/
theorem monodromyA_comm (P : BimodulesOverPair hA hB) (b : HalfBraiding ((under hA hB).obj P)) (U :
    E) :
    ((β_ A ((under hA hB).obj P)).hom ≫ (b.β A).hom) ▷ U ≫
        (α_ A _ U).hom ≫ A ◁ (b.β U).hom ≫ (α_ A U _).inv ≫
          (β_ A U).hom ▷ (under hA hB).obj P ≫ (α_ U A _).hom =
      ((α_ A _ U).hom ≫ A ◁ (b.β U).hom ≫ (α_ A U _).inv ≫
          (β_ A U).hom ▷ (under hA hB).obj P ≫ (α_ U A _).hom) ≫
        U ◁ ((β_ A ((under hA hB).obj P)).hom ≫ (b.β A).hom) := by
  have e := ((β_ (Center.ofBraidedObj A) (centreObj b)).hom ≫
    (β_ (centreObj b) (Center.ofBraidedObj A)).hom).comm U
  exact e

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
/-- The monodromy of `A` commutes with the half-braiding, before a further morphism. -/
theorem monodromyA_comm' (P : BimodulesOverPair hA hB) (b : HalfBraiding ((under hA hB).obj P)) (U :
    E) {Z : E}
    (k : U ⊗ A ⊗ (under hA hB).obj P ⟶ Z) :
    ((β_ A ((under hA hB).obj P)).hom ≫ (b.β A).hom) ▷ U ≫
        (α_ A _ U).hom ≫ A ◁ (b.β U).hom ≫ (α_ A U _).inv ≫
          (β_ A U).hom ▷ (under hA hB).obj P ≫ (α_ U A _).hom ≫ k =
      (α_ A _ U).hom ≫ A ◁ (b.β U).hom ≫ (α_ A U _).inv ≫
          (β_ A U).hom ▷ (under hA hB).obj P ≫ (α_ U A _).hom ≫
        U ◁ ((β_ A ((under hA hB).obj P)).hom ≫ (b.β A).hom) ≫ k := by
  simpa only [Category.assoc] using congrArg (· ≫ k) (monodromyA_comm P b U)

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
include h in
/-- The left action commutes with the half-braiding, before a further morphism. -/
theorem actL_comm' (U : E) {Z : E} (k : U ⊗ (under hA hB).obj P ⟶ Z) :
    actL P ▷ U ≫ (b.β U).hom ≫ k =
      (α_ A _ U).hom ≫ A ◁ (b.β U).hom ≫ (α_ A U _).inv ≫
        (β_ A U).hom ▷ (under hA hB).obj P ≫ (α_ U A _).hom ≫ U ◁ actL P ≫ k := by
  simpa only [Category.assoc] using congrArg (· ≫ k) (h.actL_comm U)

omit [IsIdempotentComplete E] [IsCommMonObj A] [IsCommMonObj B] in
include h in
/-- The right action commutes with the half-braiding, before a further morphism. -/
theorem actR_comm' (U : E) {Z : E} (k : U ⊗ (under hA hB).obj P ⟶ Z) :
    actR P ▷ U ≫ (b.β U).hom ≫ k =
      (α_ _ B U).hom ≫ (under hA hB).obj P ◁ (β_ U B).inv ≫ (α_ _ U B).inv ≫
        (b.β U).hom ▷ B ≫ (α_ U _ B).hom ≫ U ◁ actR P ≫ k := by
  simpa only [Category.assoc] using congrArg (· ≫ k) (h.actR_comm U)

include h in
/-- The half-braiding followed by the projection is balanced. -/
theorem balanced_hom (Q : BimodulesOverPair hA hB) :
    IsBalancedOverPair ((BimodulesOverPair.bimod hA hB).obj P)
        ((BimodulesOverPair.bimod hA hB).obj Q)
      ((b.β ((under hA hB).obj Q)).hom ≫ proj hA hB Q P :
        (under hA hB).obj P ⊗ (under hA hB).obj Q ⟶ (under hA hB).obj (Q ⊗ P)) := by
  refine balanced_intro _ ?_ ?_
  ·
    rw [← Category.assoc ((under hA hB).obj P ◁ actL Q), b.naturality, Category.assoc,
      proj_balancedA, b.monoidal]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← comp_whiskerRight_assoc, h.actL_comm',
      monodromyA_comm' P b ((under hA hB).obj Q),
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, h.actL_local]
  ·
    rw [MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
    rw [← Category.assoc ((under hA hB).obj P ◁ actR Q), b.naturality, Category.assoc,
      proj_balancedB, b.monoidal, h.actR_comm']
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc ((under hA hB).obj Q),
        ← Category.assoc (b.β B).hom,
      Category.assoc, h.actR_local]

omit [BraidedCategory E] [IsIdempotentComplete E] in
/-- The inverse of a half-braiding is natural. -/
theorem inv_naturality {X : E} (b : HalfBraiding X) {U U' : E} (f : U ⟶ U') :
    f ▷ X ≫ (b.β U').inv = (b.β U).inv ≫ X ◁ f := by
  rw [Iso.comp_inv_eq, Category.assoc, b.naturality, Iso.inv_hom_id_assoc]

include h in
/-- The inverse half-braiding followed by the projection is balanced. -/
theorem balanced_inv (Q : BimodulesOverPair hA hB) :
    IsBalancedOverPair ((BimodulesOverPair.bimod hA hB).obj Q)
        ((BimodulesOverPair.bimod hA hB).obj P)
      ((b.β ((under hA hB).obj Q)).inv ≫ proj hA hB P Q :
        (under hA hB).obj Q ⊗ (under hA hB).obj P ⟶ (under hA hB).obj (P ⊗ Q)) := by
  refine balanced_intro _ ?_ ?_
  · rw [← cancel_epi (b.β (A ⊗ (under hA hB).obj Q)).hom]
    rw [← Category.assoc (actL Q ▷ (under hA hB).obj P), inv_naturality, Category.assoc,
      Iso.hom_inv_id_assoc, b.monoidal]
    simp only [Category.assoc]
    have e := h.actL_comm' ((under hA hB).obj Q)
      ((b.β ((under hA hB).obj Q)).inv ≫ proj hA hB P Q)
    have e' : (b.β A).hom ≫ actL P = (β_ A ((under hA hB).obj P)).inv ≫ actL P := by
      rw [Iso.eq_inv_comp, h.actL_local]
    rw [Iso.hom_inv_id_assoc] at e
    rw [← e, ← comp_whiskerRight_assoc, e', comp_whiskerRight, Category.assoc, proj_balancedA,
      inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
  · rw [← cancel_epi (b.β ((under hA hB).obj Q ⊗ B)).hom]
    rw [← Category.assoc (actR Q ▷ (under hA hB).obj P), inv_naturality, Category.assoc,
      Iso.hom_inv_id_assoc, b.monoidal]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have e := h.actR_comm' ((under hA hB).obj Q)
      ((b.β ((under hA hB).obj Q)).inv ≫ proj hA hB P Q)
    rw [Iso.hom_inv_id_assoc, proj_balancedB] at e
    rw [← MonoidalCategory.whiskerLeft_comp_assoc ((under hA hB).obj Q) (b.β B).hom,
      h.actR_local]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at e ⊢
    rw [Iso.cancel_iso_hom_left] at e
    exact (cancel_epi _).1 e

section Descend

include h in
/-- The half-braiding descends to a morphism of bimodules. -/
theorem exists_braid (Q : BimodulesOverPair hA hB) :
    ∃ f : P ⊗ Q ⟶ Q ⊗ P,
      proj hA hB P Q ≫ (under hA hB).map f = (b.β ((under hA hB).obj Q)).hom ≫ proj hA hB Q P := by
  refine exists_descend _ (h.balanced_hom Q) ?_ ?_
  · rw [h.actL_comm', MonoidalCategory.whiskerLeft_comp, Category.assoc, proj_actL,
      Iso.inv_hom_id_assoc, proj_balancedA]
  · rw [comp_whiskerRight, Category.assoc, proj_actR,
      ← Category.assoc ((under hA hB).obj P ◁ actR Q), b.naturality, Category.assoc,
      proj_balancedB, b.monoidal]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc ((under hA hB).obj Q) (b.β B).hom, h.actR_local]

/-- The morphism of bimodules induced by the half-braiding. -/
def braidHom (Q : BimodulesOverPair hA hB) : P ⊗ Q ⟶ Q ⊗ P :=
  (h.exists_braid Q).choose

/-- The induced morphism is the half-braiding between the universal projections. -/
theorem proj_braidHom (Q : BimodulesOverPair hA hB) :
    proj hA hB P Q ≫ (under hA hB).map (h.braidHom Q) =
      (b.β ((under hA hB).obj Q)).hom ≫ proj hA hB Q P :=
  (h.exists_braid Q).choose_spec

/-- The induced morphism between the projections, followed by a further morphism. -/
theorem proj_braidHom_assoc (Q : BimodulesOverPair hA hB) {Z : E} (g :
    (under hA hB).obj (Q ⊗ P) ⟶ Z) :
    proj hA hB P Q ≫ (under hA hB).map (h.braidHom Q) ≫ g =
      (b.β ((under hA hB).obj Q)).hom ≫ proj hA hB Q P ≫ g := by
  simpa only [Category.assoc] using congrArg (· ≫ g) (h.proj_braidHom Q)

instance isIso_braidHom (Q : BimodulesOverPair hA hB) : IsIso (h.braidHom Q) := by
  obtain ⟨g, hg⟩ : ∃ g : (under hA hB).obj (Q ⊗ P) ⟶ (under hA hB).obj (P ⊗ Q),
      proj hA hB Q P ≫ g = (b.β ((under hA hB).obj Q)).inv ≫ proj hA hB P Q :=
    (BimodulesOverPair.existsUnique_of_isBalancedOverPair hA hB _ _ _ (h.balanced_inv Q)).exists
  have : IsIso ((under hA hB).map (h.braidHom Q)) := by
    refine ⟨g, ?_, ?_⟩
    · rw [← cancel_epi (proj hA hB P Q), proj_braidHom_assoc, hg, Iso.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    · rw [← cancel_epi (proj hA hB Q P), ← Category.assoc, hg, Category.assoc, h.proj_braidHom,
        Iso.inv_hom_id_assoc]
      exact (Category.comp_id _).symm
  exact isIso_of_reflects_iso _ (under hA hB)

/-- The induced morphisms are natural. -/
theorem braidHom_naturality {Q Q' : BimodulesOverPair hA hB} (f : Q ⟶ Q') :
    P ◁ f ≫ h.braidHom Q' = h.braidHom Q ≫ f ▷ P := by
  refine hom_ext_tensor ?_
  rw [(under hA hB).map_comp, (under hA hB).map_comp,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, h.proj_braidHom, ← Category.assoc, b.naturality,
    h.proj_braidHom_assoc, Category.assoc, Functor.LaxMonoidal.μ_natural_left]


/-- The induced morphisms are compatible with products. -/
theorem braidHom_monoidal (Q Q' : BimodulesOverPair hA hB) :
    h.braidHom (Q ⊗ Q') = (α_ P Q Q').inv ≫ h.braidHom Q ▷ Q' ≫ (α_ Q P Q').hom ≫
      Q ◁ h.braidHom Q' ≫ (α_ Q Q' P).inv := by
  refine hom_ext_tensor₃' ?_
  rw [h.proj_braidHom, ← Category.assoc, b.naturality, Category.assoc, b.monoidal,
    proj_assoc]
  simp only [Category.assoc, ← (under hA hB).map_comp, Iso.hom_inv_id_assoc]
  simp only [(under hA hB).map_comp]
  rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← comp_whiskerRight_assoc, h.proj_braidHom,
    comp_whiskerRight, Category.assoc, reassoc_of% Functor.LaxMonoidal.associativity,
    ← Functor.LaxMonoidal.μ_natural_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    h.proj_braidHom, MonoidalCategory.whiskerLeft_comp, Category.assoc, proj_assoc]
  simp only [← (under hA hB).map_comp, Iso.hom_inv_id, (under hA hB).map_id, Category.comp_id]

/-- The half-braiding of `P` among the bimodules induced by one of its underlying object. -/
def halfBraiding : HalfBraiding P where
  β Q := asIso (h.braidHom Q)
  monoidal Q Q' := h.braidHom_monoidal Q Q'
  naturality f := h.braidHom_naturality f

/-- The object of the centre of the bimodules induced by a half-braiding. -/
def centre : DrinfeldCenter (BimodulesOverPair hA hB) :=
  (⟨P, h.halfBraiding⟩ : Center (BimodulesOverPair hA hB))

end Descend

end IsCentralAction

end DefectTQFT.Walls
