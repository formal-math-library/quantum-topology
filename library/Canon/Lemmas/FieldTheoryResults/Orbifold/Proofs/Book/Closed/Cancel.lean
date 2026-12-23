/-
Excursions drop out of braids on slots.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Cover
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Closed.SlotLanes

/-!
# Excursions in braids on slots

A letter followed by its inverse crosses two neighbours and back: the lanes of both are layered
by one rank, so the composite is the identity.  Hence the letters that an open book puts before
its word drop out of the braid on the slots.

## Main results

* `FieldTheoryResults.Orbifold.slotCross_comp_slotCross`: a crossing and back.
* `FieldTheoryResults.Orbifold.slotBraid_excursion_append`: excursions drop out.
-/

open CategoryTheory MonoidalCategory
open LatticeConjectures.Skein.LabelledLanes
open Braid (strandPerm)
open Braid.BraidGroup (adjSwap)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (excursion excursion_cons)

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {n : ℕ}

include hθ

/-- **A crossing of slots and back is the identity.** -/
theorem slotCross_comp_slotCross (i : Fin (n - 1)) (e : Bool) {a b c : Fin n → C}
    (h : ∀ s, b s = a (adjSwap n i s)) (h' : ∀ s, c s = b (adjSwap n i s)) :
    slotCross i (!e) h' ≫ slotCross i e h =
      eqToHom (congrArg slotsObj (funext fun s =>
        ((h' s).trans (h _)).trans (congrArg a (Equiv.swap_apply_self _ _ s)))) := by
  obtain rfl : b = fun s => a (adjSwap n i s) := funext h
  obtain rfl : c = a := funext fun s => (h' s).trans (congrArg a (Equiv.swap_apply_self _ _ s))
  let pt : Fin n → C × Bool := fun s => (c s, true)
  let rank : Fin n → ℝ := fun k => bif e then ((k : ℕ) : ℝ) else -((k : ℕ) : ℝ)
  have h₁ : ∀ p q : Fin n, p.val = i.val → q.val = i.val + 1 →
      adjSwap n i p = q ∧ adjSwap n i q = p := fun p q hp hq =>
    ⟨Fin.ext ((Braid.adjSwap_val_left i hp).trans hq.symm),
      Fin.ext ((Braid.adjSwap_val_right i hq).trans hp.symm)⟩
  have hcr := (isLaneValue_slotCross pt hθ rank i (!e) (f := fun s => adjSwap n i s)
    (g := fun s => s) (fun s => (Equiv.swap_apply_self _ _ s).symm) fun p q hp hq => by
      simp only [(h₁ p q hp hq).1, (h₁ p q hp hq).2, rank]
      cases e <;> simp [hp, hq]).comp
    (isLaneValue_slotCross pt hθ rank i e (f := fun s => s) (g := fun s => adjSwap n i s)
      (fun _ => rfl) fun p q hp hq => by
        simp only [rank]
        cases e <;> simp [hp, hq])
  have hnd : ((labels (slotRow fun s : Fin n => s)).map rank).Nodup := by
    rw [labels_slotRow, List.map_ofFn, List.nodup_ofFn]
    intro p q e'
    cases e <;> exact Fin.ext (by simpa [rank] using e')
  have key : ∀ {A A' B B' : C} (p : A = A') (q : B = B') (f : A' ⟶ B') (g : B' ⟶ A'),
      (eqToHom p ≫ f ≫ eqToHom q.symm) ≫ eqToHom q ≫ g ≫ eqToHom p.symm = 𝟙 A →
        f ≫ g = eqToHom rfl := by
    intro A A' B B' p q f g hfg
    subst p q
    simpa using hfg
  exact key (labelObj_slotRow pt fun s => s) (labelObj_slotRow pt fun s => adjSwap n i s) _ _
    (hcr.eq (isLaneValue_id hθ _) hnd)

/-- **Excursions drop out of the braid on the slots.** -/
theorem slotBraid_excursion_append : ∀ (l w : List (Fin (n - 1) × Bool)) (a : Fin n → C)
    (h : slotsObj (fun s => a ((strandPerm (excursion l ++ w)).symm s)) =
      slotsObj fun s => a ((strandPerm w).symm s)),
    slotBraid (excursion l ++ w) a = eqToHom h ≫ slotBraid w a
  | [], w, a, h => (Category.id_comp _).symm
  | (i, e) :: l, w, a, h => by
    have hb : (fun s => a (adjSwap n i (adjSwap n i s))) = a :=
      funext fun s => congrArg a (Equiv.swap_apply_self _ _ s)
    have key : ∀ (b : Fin n → C) (r : b = a) (p₁ : slotsObj (fun s => b
        ((strandPerm (excursion l ++ w)).symm s)) = slotsObj fun s => a ((strandPerm w).symm s)),
        slotBraid (excursion l ++ w) b ≫ eqToHom (congrArg slotsObj r) =
          eqToHom p₁ ≫ slotBraid w a := by
      intro b r p₁
      subst r
      rw [eqToHom_refl, Category.comp_id]
      exact slotBraid_excursion_append l w b p₁
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (slotCross_comp_slotCross hθ i e (a := a) (fun _ => rfl) fun _ => rfl))).trans ?_
    exact key _ hb _

end FieldTheoryResults.Orbifold

end
