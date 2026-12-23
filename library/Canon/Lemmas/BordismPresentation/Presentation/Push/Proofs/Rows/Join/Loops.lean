/-
A join at the pairs of two components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Rows.Newest
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.MoveSquares.Carried

/-!
# Joins at pairs of the newest colour

Pairs of the newest colour in front of older ones are carried by a join pair by pair, so its cells
at such a list are those at the older pairs behind the passage of the newest ones.

## Main definitions

* `Push.appendTail`: the tail of a concatenation.

## Main results

* `Push.join_homAt_loops`, `Push.join_invAt_loops`.
-/

universe w v u₁

open CategoryTheory Bicategory
open Canon (BicatSquare)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

section Cells

variable {B : Type*} [Bicategory B] {Q R Z : B} {G : Q ⟶ R} {P L LA A : Q ⟶ Q}
  {P' L' LA' A' : R ⟶ R} {d : Q ⟶ Z} {d' : R ⟶ Z} (e : LA ≅ L ≫ A) (e' : LA' ≅ L' ≫ A')
  (n : BicatSquare P P' G G) (σ : BicatSquare L L' G G)

/-- One more pair in front of pairs carried forward. -/
theorem forwardAppend_cons (τ : A ≫ d ⟶ G ≫ A' ≫ d') :
    (α_ P LA d).hom ≫ passForward n
        (((α_ L A d).symm ≪≫ whiskerRightIso e.symm d).inv ≫ passForward σ τ ≫
          G ◁ ((α_ L' A' d').symm ≪≫ whiskerRightIso e'.symm d').hom) ≫
        G ◁ (α_ P' LA' d').inv =
      ((α_ (P ≫ L) A d).symm ≪≫
          whiskerRightIso (whiskerLeftIso P e ≪≫ (α_ P L A).symm).symm d).inv ≫
        passForward (BicatSquare.paste n σ) τ ≫
          G ◁ ((α_ (P' ≫ L') A' d').symm ≪≫
            whiskerRightIso (whiskerLeftIso P' e' ≪≫ (α_ P' L' A').symm).symm d').hom := by
  simp only [passForward, BicatSquare.paste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ P ◁ e.hom ▷ d ⊗≫ P ◁ L ◁ τ ⊗≫ P ◁ σ.inv ▷ (A' ≫ d') ⊗≫
        ((P ≫ G) ◁ e'.inv ▷ d' ≫ n.inv ▷ (LA' ≫ d')) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

/-- One more pair in front of pairs carried backward. -/
theorem backwardAppend_cons (τ : G ≫ A' ≫ d' ⟶ A ≫ d) :
    G ◁ (α_ P' LA' d').hom ≫ passBackward n
        (G ◁ ((α_ L' A' d').symm ≪≫ whiskerRightIso e'.symm d').inv ≫ passBackward σ τ ≫
          ((α_ L A d).symm ≪≫ whiskerRightIso e.symm d).hom) ≫
        (α_ P LA d).inv =
      G ◁ ((α_ (P' ≫ L') A' d').symm ≪≫
          whiskerRightIso (whiskerLeftIso P' e' ≪≫ (α_ P' L' A').symm).symm d').inv ≫
        passBackward (BicatSquare.paste n σ) τ ≫
          ((α_ (P ≫ L) A d).symm ≪≫
            whiskerRightIso (whiskerLeftIso P e ≪≫ (α_ P L A).symm).symm d).hom := by
  simp only [passBackward, BicatSquare.paste, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  calc _ = 𝟙 _ ⊗≫ (n.hom ▷ (LA' ≫ d') ≫ (P ≫ G) ◁ e'.hom ▷ d') ⊗≫ P ◁ σ.hom ▷ (A' ≫ d') ⊗≫
        P ◁ L ◁ τ ⊗≫ P ◁ e.inv ▷ d ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

end Cells

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N) {q : ℕ}

/-- The tail of a concatenation is its first pairs and the tail of the others. -/
def appendTail (ps ps' : List (Fin q × Fin q)) :
    pairsRun D ps ≫ tail D ps' ≅ tail D (ps ++ ps') :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (pairsRunAppend D ps ps').symm _

/-- The pairs of two components joined. -/
theorem join_target_loops (g : ℕ) (ps : List (Fin (q + 1) × Fin (q + 1))) :
    (TailMove.join D q (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ))).target =
      loops q g ++ ps := by
  simp [TailMove.join, TailMove.ofDrop, ColourMap.mapPairs, Forest.ColourMap.join,
    Forest.joinFun, loops, List.map_replicate, Function.comp_def]

/-- **A join at pairs of the newest colour in front of older ones, forward.** -/
theorem join_homAt_loops (ps : List (Fin (q + 1) × Fin (q + 1))) : ∀ (g : ℕ)
    (h₀ : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps)
    (hg : (TailMove.join D q (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ))).target =
      loops q g ++ ps),
    (TailMove.join D q (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ))).homAt rfl hg =
      (appendTail D (loops (q + 1) g) _).inv ≫
        passForward (keptLoops id (Forest.pantsHead D.mul (Forest.slots D.obj q))
            (Forest.ColourMap.join D.assoc D.braid q).carries g)
          ((TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).homAt rfl h₀) ≫
        _ ◁ (appendTail D (loops q g) ps).hom
  | 0, h₀, hg => by
    simp only [List.replicate_zero, List.nil_append, appendTail, keptLoops, pairsRunAppend,
      pairsRun, passForward, BicatSquare.id]
    dsimp [whiskerRightIso, whiskerLeftIso]
    bicategory
  | g + 1, h₀, hg => by
    have ht := join_target_loops D g ps
    have ih := join_homAt_loops ps g h₀ ht
    have hc := TailMove.homAt_cons (a := (0 : Fin (q + 2))) (b := 0)
      (TailMove.join D q (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ)))
      (x := (0 : Fin (q + 1))) (y := 0) rfl ht rfl rfl
    have e : (TailMove.join D q
          (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ))).cons 0 0 =
        TailMove.join D q (loops (q + 1) (g + 1) ++ ps.map fun x => (x.1.succ, x.2.succ)) :=
      TailMove.ofDrop_cons D _ _ _ _ _ _ _
    have tr : ∀ {M M' : TailMove D (q + 2) (q + 1)} (_ : M = M')
        {s : List (Fin (q + 2) × Fin (q + 2))} {t : List (Fin (q + 1) × Fin (q + 1))}
        (s₁ : M.source = s) (t₁ : M.target = t) (s₂ : M'.source = s) (t₂ : M'.target = t),
        M.homAt s₁ t₁ ≍ M'.homAt s₂ t₂ := by
      rintro _ _ rfl _ _ _ _ _ _; rfl
    refine (eq_of_heq (tr e rfl
      (congrArg (List.cons ((0 : Fin (q + 1)), (0 : Fin (q + 1)))) ht) rfl hg)).symm.trans
        (hc.trans ?_)
    rw [ih]
    exact forwardAppend_cons (pairsRunAppend D (loops (q + 1) g) _)
      (pairsRunAppend D (loops q g) ps) _ _ _

/-- **A join at pairs of the newest colour in front of older ones, backward.** -/
theorem join_invAt_loops (ps : List (Fin (q + 1) × Fin (q + 1))) : ∀ (g : ℕ)
    (h₀ : (TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).target = ps)
    (hg : (TailMove.join D q (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ))).target =
      loops q g ++ ps),
    (TailMove.join D q (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ))).invAt rfl hg =
      _ ◁ (appendTail D (loops q g) ps).inv ≫
        passBackward (keptLoops id (Forest.pantsHead D.mul (Forest.slots D.obj q))
            (Forest.ColourMap.join D.assoc D.braid q).carries g)
          ((TailMove.join D q (ps.map fun x => (x.1.succ, x.2.succ))).invAt rfl h₀) ≫
        (appendTail D (loops (q + 1) g) _).hom
  | 0, h₀, hg => by
    simp only [List.replicate_zero, List.nil_append, appendTail, keptLoops, pairsRunAppend,
      pairsRun, passBackward, BicatSquare.id]
    dsimp [whiskerRightIso, whiskerLeftIso]
    bicategory
  | g + 1, h₀, hg => by
    have ht := join_target_loops D g ps
    have ih := join_invAt_loops ps g h₀ ht
    have hc := TailMove.invAt_cons (a := (0 : Fin (q + 2))) (b := 0)
      (TailMove.join D q (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ)))
      (x := (0 : Fin (q + 1))) (y := 0) rfl ht rfl rfl
    have e : (TailMove.join D q
          (loops (q + 1) g ++ ps.map fun x => (x.1.succ, x.2.succ))).cons 0 0 =
        TailMove.join D q (loops (q + 1) (g + 1) ++ ps.map fun x => (x.1.succ, x.2.succ)) :=
      TailMove.ofDrop_cons D _ _ _ _ _ _ _
    have tr : ∀ {M M' : TailMove D (q + 2) (q + 1)} (_ : M = M')
        {s : List (Fin (q + 2) × Fin (q + 2))} {t : List (Fin (q + 1) × Fin (q + 1))}
        (s₁ : M.source = s) (t₁ : M.target = t) (s₂ : M'.source = s) (t₂ : M'.target = t),
        M.invAt s₁ t₁ ≍ M'.invAt s₂ t₂ := by
      rintro _ _ rfl _ _ _ _ _ _; rfl
    refine (eq_of_heq (tr e rfl
      (congrArg (List.cons ((0 : Fin (q + 1)), (0 : Fin (q + 1)))) ht) rfl hg)).symm.trans
        (hc.trans ?_)
    rw [ih]
    exact backwardAppend_cons (pairsRunAppend D (loops (q + 1) g) _)
      (pairsRunAppend D (loops q g) ps) _ _ _

end BordismPresentation.Push
