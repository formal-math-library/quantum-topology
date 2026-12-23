/-
The passage of two colours goes along the action of every colour to their passage.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.ActMap
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.JoinNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Behind
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.PassNatural

/-!
# Passages go along actions

The action of the newest colour is the join of two colours, that of an older one a transposition
followed by the action behind the newest slot.  So, transpositions and joins being natural, the
passage of two colours goes along the action of every colour to their passage, by induction on the
colour.

## Main results

* `Push.Forest.isCompatible_pass_act`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData BicatSquare

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  (m : tensorObj a a ⟶ a) {i : unit ⟶ a}
  (α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m)
  (β : m ≅ braiding a a ≫ m)

/-- Two cubes of passages compose along carrying 1-morphisms. -/
theorem isCompatible_pass_carriesComp {X Y Z : M} {p r : tensorObj a X ⟶ X}
    {p' r' : tensorObj a Y ⟶ Y} {p'' r'' : tensorObj a Z ⟶ Z} {F : X ⟶ Y} {G : Y ⟶ Z}
    {ec : Carries p p' F} {ed : Carries r r' F} {ec' : Carries p' p'' G}
    {ed' : Carries r' r'' G} {P : Carries (shift p) p r} {P' : Carries (shift p') p' r'}
    {P'' : Carries (shift p'') p'' r''}
    (h₁ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ed) ec)
      (BicatSquare.paste ec.shift ed) P P')
    (h₂ : BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) ed') ec')
      (BicatSquare.paste ec'.shift ed') P' P'') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (ed.comp ed')) (ec.comp ec'))
      (BicatSquare.paste (ec.comp ec').shift (ed.comp ed')) P P'' := by
  have h := h₁.comp h₂
  rw [← BicatSquare.comp_paste, ← BicatSquare.comp_paste] at h
  rw [tensor_carriesComp, Carries.comp_shift, Carries.comp, Carries.comp,
    BicatSquare.paste_changeSides, BicatSquare.paste_changeSides]
  exact h.changeSides _ _

/-- The join carries an older colour as it passes the newest. -/
theorem join_carries_succ (n : ℕ) (c : Fin (n + 1)) :
    (ColourMap.join α β n).carries c.succ = pass m α β (n + 1) c 0 := by
  induction c using Fin.cases with
  | zero => simp [pass]; rfl
  | succ c =>
    simp only [pass, Fin.succ_ne_zero, ↓reduceDIte]
    rw [passDistinct_succ_zero]
    rfl

/-- The passage of two colours goes along the action of every colour to their passage, if
transpositions and joins are natural. -/
theorem isCompatible_pass_act {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom}
    (ht : ∀ n, (ColourMap.transpose (m := m) n).IsNatural α l)
    (hj : ∀ n, (ColourMap.join α β n).IsNatural α l) : ∀ (q : ℕ) (e c d : Fin q),
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) (pass m α β q d e))
        (pass m α β q c e))
      (BicatSquare.paste (pass m α β q c e).shift (pass m α β q d e))
      (pass m α β (q + 1) c.succ d.succ) (pass m α β q c d)
  | 0, e, _, _ => e.elim0
  | n + 1, e, c, d => by
    induction e using Fin.cases with
    | zero =>
      have h := (hj n).isCompatible_pass β c.succ d.succ (fun h => congrArg Fin.succ h)
      rw [join_carries_succ, join_carries_succ] at h
      exact h
    | succ e =>
      have hT := (ht n).isCompatible_pass β c.succ d.succ
        (fun h => Function.LeftInverse.injective (transposeFun_transposeFun n) h)
      induction c using Fin.cases with
      | zero =>
        induction d using Fin.cases with
        | zero =>
          let z : Carries (act m (n + 2) 0) (act m (n + 1) 0) (tensorHom (𝟙 a) (act m n e)) :=
            pantsHeadNat m (act m n e)
          have hB : BicatSquare.IsCompatible
              (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) z) z)
              (BicatSquare.paste z.shift z)
              (pass m α β (n + 2) 0 0) (pass m α β (n + 1) 0 0) := by
            simp only [pass, ↓reduceDIte]
            exact isCompatible_passSelf (q := n + 2) (q' := n + 1) (c := 0) (c' := 0) β α
              z (pantsAssoc_natural m α (act m n e))
          rw [pass_zero_succ]
          exact isCompatible_pass_carriesComp hT hB
        | succ d =>
          let z : Carries (act m (n + 2) 0) (act m (n + 1) 0) (tensorHom (𝟙 a) (act m n e)) :=
            pantsHeadNat m (act m n e)
          have hB : BicatSquare.IsCompatible
              (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
                (pass m α β n d e).shift) z)
              (BicatSquare.paste z.shift (pass m α β n d e).shift)
              (pass m α β (n + 2) 0 d.succ.succ) (pass m α β (n + 1) 0 d.succ) := by
            rw [pass_zero_succ, pass_zero_succ, ← pantsCarries_flip, ← pantsCarries_flip]
            exact isCompatible_flip (isCompatible_pantsCarries (pass m α β n d e) m)
          rw [pass_zero_succ, pass_succ_succ]
          exact isCompatible_pass_carriesComp hT hB
      | succ c =>
        induction d using Fin.cases with
        | zero =>
          let z : Carries (act m (n + 2) 0) (act m (n + 1) 0) (tensorHom (𝟙 a) (act m n e)) :=
            pantsHeadNat m (act m n e)
          have hB : BicatSquare.IsCompatible
              (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a)) z)
                (pass m α β n c e).shift)
              (BicatSquare.paste (pass m α β n c e).shift.shift z)
              (pass m α β (n + 2) c.succ.succ 0) (pass m α β (n + 1) c.succ 0) := by
            rw [pass_succ_zero, pass_succ_zero]
            exact isCompatible_pantsCarries (pass m α β n c e) m
          rw [pass_zero_succ, pass_succ_succ]
          exact isCompatible_pass_carriesComp hT hB
        | succ d =>
          have hB : BicatSquare.IsCompatible
              (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id (𝟙 a))
                (pass m α β n d e).shift) (pass m α β n c e).shift)
              (BicatSquare.paste (pass m α β n c e).shift.shift (pass m α β n d e).shift)
              (pass m α β (n + 2) c.succ.succ d.succ.succ)
              (pass m α β (n + 1) c.succ d.succ) := by
            rw [pass_succ_succ, pass_succ_succ]
            have ih := isCompatible_pass_act ht hj n e c d
            rw [pass_succ_succ] at ih
            exact isCompatible_carriesComp (isCompatible_swapCarries (pass m α β n c e))
              (isCompatible_shift ih)
          rw [pass_succ_succ, pass_succ_succ]
          exact isCompatible_pass_carriesComp hT hB

end BordismPresentation.Push.Forest
