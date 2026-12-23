/-
Bending strands in a strict model of a word category.
-/
import Canon.Lemmas.Autonomous.StrictEval

/-!
# Bending strands in a strict model

In a strict model of the generating data of a word category the lower strands of a morphism can be
bent up.  So the evaluation of words in the model is injective, or surjective, as soon as it is so
on words without lower strands.

## Main results

* `Autonomous.WordCat.StrictModel.injective_eval_of_nil`: **injectivity.**
* `Autonomous.WordCat.StrictModel.surjective_eval_of_nil`: **surjectivity.**
-/

universe u w

open CategoryTheory MonoidalCategory Function

namespace Autonomous.WordCat.StrictModel

variable {S : Sig.{u}} {Hom : List S.Label → List S.Label → Type w} (P : StrictModel S Hom)

/-- The first lower strand bent up. -/
def bend (z : S.Label) {X Y : List S.Label} (F : Hom (S.dual z :: X) Y) : Hom X (z :: Y) :=
  P.comp (v := z :: S.dual z :: X)
    (P.tensor (u := []) (v := [z, S.dual z]) (P.gen (.cup z)) (P.id X))
    (P.tensor (u := [z]) (v := [z]) (P.id [z]) F)

/-- The first upper strand bent down. -/
def unbend (z : S.Label) {X Y : List S.Label} (F : Hom X (z :: Y)) : Hom (S.dual z :: X) Y :=
  P.comp (v := S.dual z :: z :: Y)
    (P.tensor (u := [S.dual z]) (v := [S.dual z]) (P.id [S.dual z]) F)
    (P.tensor (u := [S.dual z, z]) (v := []) (P.gen (.cap z)) (P.id Y))

/-- Bending a strand up and down again. -/
theorem unbend_bend (z : S.Label) {X Y : List S.Label} (F : Hom (S.dual z :: X) Y) :
    P.unbend z (P.bend z F) = F := by
  -- the strand passes the morphism
  have h1 : P.comp (u := S.dual z :: z :: S.dual z :: X) (v := S.dual z :: z :: Y)
      (P.tensor (u := [S.dual z]) (v := [S.dual z]) (P.id [S.dual z])
        (P.tensor (u := [z]) (v := [z]) (P.id [z]) F))
      (P.tensor (u := [S.dual z, z]) (v := []) (P.gen (.cap z)) (P.id Y)) =
      P.comp (v := S.dual z :: X)
        (P.tensor (u := [S.dual z, z]) (v := []) (P.gen (.cap z)) (P.id (S.dual z :: X))) F := by
    have h2 := eq_of_heq (P.tensor_assoc (P.id [S.dual z]) (P.id [z]) F)
    rw [P.tensor_id] at h2
    refine (congrArg (fun G => P.comp G _) h2.symm).trans
      ((P.tensor_comp (P.id [S.dual z, z]) (P.gen (.cap z)) F (P.id Y)).symm.trans ?_)
    refine (congrArg₂ P.tensor ((P.id_comp _).trans (P.comp_id _).symm)
      ((P.comp_id F).trans (P.id_comp F).symm)).trans
        ((P.tensor_comp (P.gen (.cap z)) (P.id []) (P.id (S.dual z :: X)) F).trans ?_)
    exact congrArg (P.comp _) (P.id_nil_tensor F)
  -- the strand is straightened
  have h5 : P.comp (u := S.dual z :: X) (v := S.dual z :: z :: S.dual z :: X)
      (P.tensor (u := [S.dual z]) (v := [S.dual z]) (P.id [S.dual z])
        (P.tensor (u := []) (v := [z, S.dual z]) (P.gen (.cup z)) (P.id X)))
      (P.tensor (u := [S.dual z, z]) (v := []) (P.gen (.cap z)) (P.id (S.dual z :: X))) =
      P.id (S.dual z :: X) := by
    have h6 := eq_of_heq (P.tensor_assoc (P.id [S.dual z]) (P.gen (.cup z)) (P.id X))
    have h7 := eq_of_heq (P.tensor_id_append_right (P.gen (.cap z)) [S.dual z] X)
    refine (congrArg₂ P.comp h6.symm h7).trans ((P.tensor_comp
      (P.tensor (w := []) (z := [z, S.dual z]) (P.id [S.dual z]) (P.gen (.cup z)))
      (P.tensor (u := [S.dual z, z]) (v := []) (P.gen (.cap z)) (P.id [S.dual z]))
      (P.id X) (P.id X)).symm.trans ?_)
    exact (congrArg₂ P.tensor (P.zag z) (P.id_comp _)).trans (P.tensor_id _ _)
  have h9 := P.tensor_comp (P.id [S.dual z]) (P.id [S.dual z])
    (P.tensor (u := []) (v := [z, S.dual z]) (P.gen (.cup z)) (P.id X))
    (P.tensor (u := [z]) (v := [z]) (P.id [z]) F)
  rw [P.id_comp] at h9
  refine (congrArg (fun G => P.comp G _) h9).trans ((P.assoc _ _ _).trans ?_)
  refine (congrArg (P.comp _) h1).trans ((P.assoc _ _ _).symm.trans ?_)
  exact (congrArg (fun G => P.comp G F) h5).trans (P.id_comp F)

variable {P}

/-- **The evaluation is injective** if it is so on words without lower strands. -/
theorem injective_eval_of_nil
    (h : ∀ Y : Obj S, Injective (P.eval : ((Obj.mk [] : Obj S) ⟶ Y) → Hom [] Y.as)) :
    ∀ X Y : Obj S, Injective (P.eval : (X ⟶ Y) → Hom X.as Y.as) := by
  intro X
  induction X using List.rec with
  | nil => exact h
  | cons x X ih =>
    obtain ⟨z, rfl⟩ := S.dual.surjective x
    intro Y f f' hf
    let E := exactPairingOfEq (S := S) z (S.dual z) rfl
    let e := tensorLeftHomEquiv (Obj.mk X) (Obj.mk [z]) (Obj.mk [S.dual z]) Y
    have key (g : Obj.mk [S.dual z] ⊗ Obj.mk X ⟶ Y) : e g = ((λ_ (Obj.mk X)).inv ≫
        η_ (Obj.mk [z]) (Obj.mk [S.dual z]) ▷ Obj.mk X ≫ (α_ _ _ _).hom) ≫ Obj.mk [z] ◁ g := by
      simp only [Category.assoc]
      rfl
    refine e.injective (ih _ ((congrArg P.eval (key f)).trans
      (Eq.trans ?_ (congrArg P.eval (key f')).symm)))
    exact (P.eval_comp _ _).trans ((congrArg (P.comp _) ((P.eval_whiskerLeft _ f).trans
      ((congrArg (P.tensor _) hf).trans (P.eval_whiskerLeft _ f').symm))).trans
        (P.eval_comp _ _).symm)

/-- **The evaluation is surjective** if it is so on words without lower strands. -/
theorem surjective_eval_of_nil
    (h : ∀ Y : Obj S, Surjective (P.eval : ((Obj.mk [] : Obj S) ⟶ Y) → Hom [] Y.as)) :
    ∀ X Y : Obj S, Surjective (P.eval : (X ⟶ Y) → Hom X.as Y.as) := by
  intro X
  induction X using List.rec with
  | nil => exact h
  | cons x X ih =>
    obtain ⟨z, rfl⟩ := S.dual.surjective x
    intro Y F
    obtain ⟨f, hf⟩ := ih (Obj.mk (z :: Y.as)) (P.bend z F)
    exact ⟨(Obj.mk [S.dual z] ◁ f) ≫ (genHom (.cap z) ▷ Y), (P.eval_comp _ _).trans
      ((congrArg₂ P.comp ((P.eval_whiskerLeft _ f).trans (congrArg _ hf))
        ((P.eval_whiskerRight _ Y).trans (congrArg (P.tensor · _) (P.eval_genHom _)))).trans
          (P.unbend_bend z F))⟩

end Autonomous.WordCat.StrictModel
