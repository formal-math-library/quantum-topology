import Canon.BordismPresentation.StringNet.Evaluation
import Canon.Lemmas.BordismPresentation.StringNet.Words.LineCalculus
import Canon.Lemmas.BordismPresentation.StringNet.Words.Slide

/-!
# Parallel edges as one edge

Two values composed along parallel edges are composed along one edge, coloured by the product.

## Main results

* `BordismPresentation.StringNets.glueLines_join`: the two composites agree.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous
open _root_.BordismPresentation.StringNet

universe w v u

/-- A morphism applied after the first letter of a word. -/
theorem inWord_singleton {ι : Type w} {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {o : ι → C} (a : ι) {X Y : List ι} (h : a :: X = [a] ++ (X ++ []))
    (h' : a :: Y = [a] ++ (Y ++ [])) (f : listObj o X ⟶ listObj o Y) :
    inWord [a] [] h h' f = (o a ◁ f : o a ⊗ listObj o X ⟶ o a ⊗ listObj o Y) := by
  rw [inWord, onLeft_nil, onRight_comp, onRight_comp, onRight_castIso, onRight_castIso]
  simp only [castIso_hom_trans_assoc, castIso_hom_trans, castIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id, Category.assoc, onRight, appIso_cons_hom, appIso_nil_hom,
    appIso_cons_inv, appIso_nil_inv]
  monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The last legs joined to one are applied inside the line. -/
theorem joinLast_eq (A X : List (C × Bool)) (φ : 𝟙_ C ⟶ lineObj (A ++ X)) :
    joinLast A X φ = φ ≫ inWord (o := lineLetter) (X := X) (Y := [(lineObj X, true)]) A []
      (by simp) rfl (bundle X).inv := by
  rw [inWord, onLeft_nil, onRight_comp, onRight_comp, onRight_castIso, onRight_castIso]
  simp only [castIso_hom_trans_assoc, castIso_refl, Iso.refl_hom, Category.id_comp,
    Category.comp_id]
  rfl

variable [PivotalCategoryB C]

/-- A value composed along no edges with the empty value. -/
theorem glueLines_unit_right (A : List (C × Bool)) (φ : 𝟙_ C ⟶ lineObj (A ++ [])) :
    glueLines A [] [] φ (𝟙 (𝟙_ C)) = φ :=
  lineCalculus.glue_idv A [] φ

/-- The empty value composed along no edges with a value. -/
theorem glueLines_unit_left (B : List (C × Bool)) (ψ : 𝟙_ C ⟶ lineObj B) :
    glueLines [] [] B (𝟙 (𝟙_ C)) ψ = ψ := by
  refine (glueLines_eq [] [] B _ ψ rfl rfl (by simp)).trans ((Category.id_comp _).trans
    ((inWord_whole (o := lineLetter) _ _ _).trans ((Category.id_comp _).trans
      ((Category.comp_id _).trans ((linePairing.bend_nil _ ψ).trans (Category.comp_id _))))))

/-- The coevaluation from which the first legs are joined is parallel strands. -/
theorem turnOn_comp_rightUnitor (X : List (C × Bool)) :
    (turnOn (lineObj X, false) ≫ ((lineObj X)ᘁ : C) ◁ (ρ_ (lineObj X)).hom :
        𝟙_ C ⟶ ((lineObj X)ᘁ : C) ⊗ lineObj X) =
      linePairing.unbend (X := [(lineObj X, true)]) (V := X) (bundle X).hom := by
  have h1 : turnOn (lineObj X, false) = linePairing.cup [(lineObj X, true)] := by
    rw [cup_singleton]
    exact (Category.comp_id _).symm.trans (turnOn_opposite (lineObj X, true) rfl)
  rw [h1]
  exact congrArg (fun f => linePairing.cup [(lineObj X, true)] ≫ f)
    (inWord_singleton (o := lineLetter) (lineObj X, false) _ _ (bundle X).hom).symm

/-- The value with the first legs joined to one, bent along that leg. -/
theorem bend_joinFirst (X B : List (C × Bool)) (ψ : 𝟙_ C ⟶ lineObj (oppositeLine X ++ B)) :
    linePairing.bend [(lineObj X, true)] (V := B) rfl (joinFirst X B ψ) =
      (bundle X).hom ≫ linePairing.bend X rfl ψ := by
  have e : joinFirst X B ψ = _ :=
    glueLines_eq [(lineObj X, false)] X B _ ψ rfl (by simp) (by simp)
  refine (congrArg (linePairing.bend [(lineObj X, true)] rfl)
    (e.trans (congrArg (fun f => f ≫ _) (turnOn_comp_rightUnitor X)))).trans ?_
  refine (linePairing.bend_comp (U := []) (W := []) rfl rfl rfl _ _ (by simp) (by simp) _ _).trans
    ((congrArg (fun f => f ≫ _) (linePairing.bend_unbend rfl _)).trans ?_)
  rw [inWord_whole, castIso_refl, Iso.refl_hom]
  exact congrArg (fun f => _ ≫ f) ((Category.id_comp _).trans (Category.comp_id _))

/-- **Parallel edges are one edge.** -/
theorem glueLines_join (A X B : List (C × Bool)) (φ : 𝟙_ C ⟶ lineObj (A ++ X))
    (ψ : 𝟙_ C ⟶ lineObj (oppositeLine X ++ B)) :
    glueLines A [(lineObj X, true)] B (joinLast A X φ) (joinFirst X B ψ) =
      glueLines A X B φ ψ := by
  refine (glueLines_eq A [(lineObj X, true)] B _ _ rfl (by simp) (by simp)).trans ?_
  refine (congrArg (fun f => _ ≫ inWord A [] _ _ f) (bend_joinFirst X B ψ)).trans ?_
  rw [glueLines_eq A X B φ ψ rfl (by simp) (by simp), joinLast_eq, Category.assoc, inWord_comp,
    Iso.inv_hom_id_assoc]
  rfl

end BordismPresentation.StringNets
