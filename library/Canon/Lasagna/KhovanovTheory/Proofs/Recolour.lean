/-
Khovanov homology of drawn links is blind to the orientation of closed components.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Recolour.Steps
import Canon.Lasagna.KhovanovTheory.Proofs.Split.Induction

/-!
# Blindness to the orientation of closed components

Every cobordism between drawn links is flip blind: products and shown steps are, and stacks and
isotopies keep it.  Two cobordisms with the same points have, with no component reversed at the
ends, one cobordism with their points to compare with, so their maps agree up to a sign.

## Main results

* `Lasagna.DrawnRecord.isFlipBlind`: every cobordism is flip blind.
* `Lasagna.DrawnRecord.exists_khMap_eq_smul`: cobordisms with the same points have one map.
-/

noncomputable section

open CategoryTheory BarNatan
open scoped Manifold

namespace Lasagna.DrawnRecord

variable {so : StateOrders} {X Y : DrawnRecord}

/-- **Every cobordism between drawn links is flip blind.** -/
theorem isFlipBlind (S : Knot.LinkCobordism X.link Y.link) : IsFlipBlind so S :=
  cobordism_induction (P := fun _ _ S => IsFlipBlind so S) (fun _ => isFlipBlind_cylinder)
    (fun σ E h => isFlipBlind_of_isShownBy σ E h) (fun _ _ h h' => h.stack h')
    (fun e h => h.of_isotopicB e) X Y S

/-- Cobordisms with the same points have one map up to a sign. -/
theorem exists_khMap_eq_smul (S T : Knot.LinkCobordism X.link Y.link)
    (h : S.carrier = T.carrier) :
    ∃ ε : ℤˣ, ∀ r, khMap so X Y S r = (ε : ℤ) • khMap so X Y T r := by
  let C : Knot.LinkCobordism (X.flipRecord fun _ => false).link
      (Y.flipRecord fun _ => false).link :=
    Knot.LinkCobordism.recoloured T (fun _ => false) continuousOn_const (fun _ _ => rfl)
      fun _ _ => rfl
  obtain ⟨hk, ε, hε⟩ := isFlipBlind (so := so) S _ _ C h.symm
  obtain ⟨-, δ, hδ⟩ := isFlipBlind (so := so) T _ _ C rfl
  refine ⟨ε * δ, fun r => ?_⟩
  set k := X.flipShift fun _ => false
  have hX : k + (r - k) = r := add_sub_cancel _ _
  have hY : (Y.flipShift fun _ => false) + (r - k) = r := hk ▸ hX
  have e := (hε (r - k) r hX hY).symm.trans (hδ (r - k) r hX hY)
  have e' : (ε : ℤ) • khMap so X Y S r = (δ : ℤ) • khMap so X Y T r := by
    rw [← cancel_epi (X.flipIso _ so (r - k) r hX).hom, Preadditive.comp_zsmul,
      Preadditive.comp_zsmul]
    exact e
  have e'' := congrArg ((ε : ℤ) • ·) e'
  simp only [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul] at e''
  exact e''

end Lasagna.DrawnRecord

end
