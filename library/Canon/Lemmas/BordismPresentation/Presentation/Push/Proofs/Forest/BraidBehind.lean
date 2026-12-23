/-
Maps which carry exchanges, behind a further slot.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.BraidSlide
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Collide

/-!
# Maps carrying exchanges, behind a slot

An exchange of a colour with itself is shifted to one behind a further slot, so a map of colours
which carries exchanges does so behind a further slot, which it keeps.

## Main results

* `Push.Forest.IsSelfPass.succ`, `Push.Forest.ColourMap.IsBraidNatural.behind`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon Canon.SymmetricMonoidalBicategoryData

noncomputable section

namespace BordismPresentation.Push.Forest

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M] {a : M}
  {m : tensorObj a a ⟶ a} {i : unit ⟶ a} {β : m ≅ braiding a a ≫ m}
  {α : tensorHom m (𝟙 a) ≫ m ≅ (associator a a a).hom ≫ tensorHom (𝟙 a) m ≫ m}
  {l : tensorHom i (𝟙 a) ≫ m ≅ (leftUnitor a).hom} {q q' : ℕ} {F : ColourMap m q q'}

/-- Behind a slot an exchange of a colour with itself shifts to one. -/
theorem IsSelfPass.succ {c d : Fin q} {p : Carries (shift (act m q c)) (act m q c) (act m q d)}
    (hp : IsSelfPass m β α p) :
    IsSelfPass m β α (q := q + 1) (c := c.succ) (d := d.succ)
      ((swapCarries (act m q c)).comp p.shift) := by
  cases hp with
  | self => exact passSelf_succ m β α q c ▸ IsSelfPass.self (m := m) (β := β) (α := α) c.succ
  | flip =>
    have e : (passSelf m α β (q + 1) c.succ).flip =
        (swapCarries (act m q c)).comp (passSelf m α β q c).flip.shift :=
      (congrArg Carries.flip (passSelf_succ m β α q c)).trans
        (Carries.flip_shiftComp (passSelf m α β q c))
    exact e ▸ IsSelfPass.flip (m := m) (β := β) (α := α) c.succ

/-- A map which carries exchanges does so behind a further slot. -/
theorem ColourMap.IsBraidNatural.behind (hF : F.IsBraidNatural i β α l) :
    F.behind.IsBraidNatural i β α l where
  toIsNatural := hF.toIsNatural.behind
  collide c d h e := by
    induction c using Fin.cases with
    | zero =>
      induction d using Fin.cases with
      | zero => exact absurd rfl h
      | succ d => exact absurd e (Fin.succ_ne_zero (F.toFun d)).symm
    | succ c =>
      induction d using Fin.cases with
      | zero => exact absurd e (Fin.succ_ne_zero (F.toFun c))
      | succ d =>
        have hcd : c ≠ d := fun e => h (congrArg Fin.succ e)
        obtain ⟨p, hp, k⟩ := hF.collide c d hcd (Fin.succ_inj.1 e)
        refine ⟨_, hp.succ, ?_⟩
        rw [passDistinct_succ_succ m c d hcd]
        exact isCompatible_carriesComp (isCompatible_swapCarries (F.carries c))
          (isCompatible_shift k)

end BordismPresentation.Push.Forest
