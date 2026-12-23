/-
The twist at the head scans to planar steps.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.HeadCells
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Moves.Spread
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Steps

/-!
# The twist at the head is tracked

In a state the twist of the first letter of a list is the twist cell of the state, a planar loop.
So it scans to steps without letters in front, and it is tracked with the structural moves.

## Main results

* `Push.scansToSteps_twistHead`, `Push.tracked_twistHead` and their analogues for the inverse.
-/

universe w v u₁ u

open CategoryTheory Bicategory CategoryTheory.Prod
open Canon (SymmetricMonoidalBicategoryData)
open Canon.SymmetricMonoidalBicategoryData (tensorHom tensorHom₂ tensorId tensorComp tensorIso)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

/-- A loop of an identity, whiskered by three 1-cells, from its value on the first. -/
theorem whiskerLoop {B : Type u₁} [Bicategory.{w, v} B] {a b c d : B} {m : 𝟙 a ⟶ 𝟙 a}
    {T : a ⟶ b} {x : T ⟶ T} (A : b ⟶ c) (X : c ⟶ d)
    (e : m ▷ T ≫ (λ_ T).hom = (λ_ T).hom ≫ x) :
    (λ_ ((T ≫ A) ≫ X)).inv ≫ m ▷ ((T ≫ A) ≫ X) ≫ (λ_ ((T ≫ A) ≫ X)).hom = x ▷ A ▷ X := by
  calc _ = 𝟙 _ ⊗≫ ((λ_ T).inv ≫ m ▷ T ≫ (λ_ T).hom) ▷ A ▷ X ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [e]; simp [bicategoricalComp]

/-- A cell on an identity of the first factor, whiskered by a 1-cell on the second. -/
theorem tensorHom₂_whiskerRight {M : Type u₁} [Bicategory.{w, v} M]
    [Canon.SymmetricMonoidalBicategory M] {a b c : M} (θ : 𝟙 a ⟶ 𝟙 a) (P : b ⟶ c) :
    ((tensorId a b).inv ≫ tensorHom₂ θ (𝟙 (𝟙 b)) ≫ (tensorId a b).hom) ▷ tensorHom (𝟙 a) P ≫
        (λ_ (tensorHom (𝟙 a) P)).hom =
      (λ_ (tensorHom (𝟙 a) P)).hom ≫ tensorHom₂ θ (𝟙 P) := by
  have hl : (tensorId a b).hom ▷ tensorHom (𝟙 a) P ≫ (λ_ (tensorHom (𝟙 a) P)).hom =
      (tensorComp (𝟙 a) (𝟙 b) (𝟙 a) P).hom ≫ tensorHom₂ (λ_ (𝟙 a)).hom (λ_ P).hom := by
    rw [show tensorHom₂ (λ_ (𝟙 a)).hom (λ_ P).hom = SymmetricMonoidalBicategoryData.tensor.map₂
      (λ_ (𝟙 a ×ₘ P : (a, b) ⟶ (a, c))).hom from rfl,
      SymmetricMonoidalBicategoryData.tensor.map₂_left_unitor]
    simp [tensorId, tensorComp]
  have hn := Canon.HomFunctor.tensorComp_natural θ (𝟙 (𝟙 b)) (𝟙 (𝟙 a)) (𝟙 P)
  rw [← cancel_epi ((tensorId a b).hom ▷ tensorHom (𝟙 a) P)]
  simp only [Canon.HomFunctor.tensorHom₂_id, Bicategory.whiskerLeft_id, Category.id_comp,
    id_whiskerRight, Category.comp_id] at hn
  simp only [comp_whiskerRight, Category.assoc]
  rw [hl, reassoc_of% hl, reassoc_of% hn, ← Canon.HomFunctor.tensorHom₂_comp,
    ← Canon.HomFunctor.tensorHom₂_comp, Category.comp_id]
  simp

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- In a state the twist at the head is the twist of the first letter. -/
theorem conjugateCell_twistHead {q : ℕ} {L : List PUnit.{u + 1}} (c : Fin q)
    (cs : NestColouring q L) (ps : List (Fin q × Fin q)) :
    conjugateCell (twistHead D L).hom (⟨q, (c, cs), ps⟩ : State (PUnit.unit :: L)) =
      (twistCell D c cs ps).hom := by
  exact whiskerLoop (m := (twistHead D L).hom) (Forest.act D.mul q c)
    (pairsRun D ps ≫ Forest.dropAll D.counit q)
    (tensorHom₂_whiskerRight D.twist.hom (Forest.openForest D.mul D.unit q cs))

/-- The twist at the head scans to steps. -/
theorem scansToSteps_twistHead (L : List PUnit.{u + 1}) :
    ScansToSteps (Step.{w, v, u₁, u} D) (twistHead D L).hom := by
  rintro ⟨q, ⟨c, cs⟩, ps⟩
  rw [conjugateCell_twistHead]
  exact .planar (.twist c cs ps)

/-- The inverse twist at the head scans to steps. -/
theorem scansToSteps_twistHeadInv (L : List PUnit.{u + 1}) :
    ScansToSteps (Step.{w, v, u₁, u} D) (twistHead D L).inv := by
  rintro ⟨q, ⟨c, cs⟩, ps⟩
  have e : conjugateCell (twistHead D L).inv (⟨q, (c, cs), ps⟩ : State (PUnit.unit :: L)) =
      (twistCell D c cs ps).inv := by
    refine (Iso.hom_comp_eq_id _).1 ?_
    rw [← conjugateCell_twistHead, ← conjugateCell_comp, Iso.hom_inv_id, conjugateCell_id]
  rw [e]
  exact .planar (.twistInv c cs ps)

variable (hS : IsScanStable (Step.{w, v, u₁, u} D)) {h : D.RigidityLaw}
  (hQ : HasStructuralMoves (Tracked.{w, v, u₁, u} (Step.{w, v, u₁, u} D)) h)
include hS hQ

/-- The twist at the head is tracked. -/
theorem tracked_twistHead (L : List PUnit.{u + 1}) :
    Tracked (Step.{w, v, u₁, u} D) (twistHead D L).hom :=
  tracked_of_scansToSteps hS hQ (f := .id circle) (g := .id circle) (matches_twistHead h)
    (scansToSteps_twistHead D) L

/-- The inverse twist at the head is tracked. -/
theorem tracked_twistHeadInv (L : List PUnit.{u + 1}) :
    Tracked (Step.{w, v, u₁, u} D) (twistHead D L).inv :=
  tracked_of_scansToSteps hS hQ (f := .id circle) (g := .id circle)
    (fun l => (matches_twistHead h l).inv) (scansToSteps_twistHeadInv D) L

end BordismPresentation.Push
