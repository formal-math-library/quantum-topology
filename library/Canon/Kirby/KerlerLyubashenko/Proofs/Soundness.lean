/-
Diagrams related by 2-deformations have similar words.
-/
import Canon.Kirby.KerlerLyubashenko.Proofs.CancelPair
import Canon.Kirby.KerlerLyubashenko.Proofs.Crossings
import Canon.Kirby.KerlerLyubashenko.Proofs.RingMoves
import Canon.Kirby.KerlerLyubashenko.Proofs.SlideWords

/-!
# Soundness of the semantics of words of pieces

The words of two diagrams related by a 2-deformation act alike on good states: the plane isotopies
only reorder remote pieces, and every other move has been shown to keep the action.

## Main results

* `Kirby.KL.sim_of_twoDeformation`: 2-deformations give similar words.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat
open Lyubashenko.Contraction

noncomputable section

attribute [local instance 1100] RightRigidCategory.rightDual

namespace Kirby.KL

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {h : 𝟭 C ⟶ 𝟭 C}
  (hj : IsRightDualCoend F j) (hrev : IsReversalFixed j α)

include hj

/-- Stacked diagrams with similar words. -/
theorem sim_comp_congr {a b c : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram b c} {o r : ℕ}
    (ef : Sim j α h (o + b + r) (ops f o) (ops f' o))
    (eg : Sim j α h (o + c + r) (ops g o) (ops g' o)) :
    Sim j α h (o + c + r) (ops (f.comp g) o) (ops (f'.comp g') o) :=
  Sim.append hj eg ((ops_ok g o r).2.symm ▸ ef)

/-- Juxtaposed diagrams with similar words. -/
theorem sim_tensor_congr {a b c d : ℕ} {f f' : KirbyDiagram a b} {g g' : KirbyDiagram c d}
    {o r : ℕ} (ef : Sim j α h (o + b + (c + r)) (ops f o) (ops f' o))
    (eg : Sim j α h (o + b + d + r) (ops g (o + b)) (ops g' (o + b))) :
    Sim j α h (o + (b + d) + r) (ops (f.tensor g) o) (ops (f'.tensor g') o) := by
  rw [← Nat.add_assoc o b d]
  refine Sim.append hj eg ?_
  rw [(ops_ok g (o + b) r).2, Nat.add_assoc (o + b) c r]
  exact ef

include hrev

/-- Juxtaposition commutes with stacking. -/
theorem sim_tensor_comp {a b c a' b' c' : ℕ} (f : KirbyDiagram a b) (g : KirbyDiagram b c)
    (f' : KirbyDiagram a' b') (g' : KirbyDiagram b' c') (o r : ℕ) :
    Sim j α h (o + (c + c') + r) (ops ((f.comp g).tensor (f'.comp g')) o)
      (ops ((f.tensor f').comp (g.tensor g')) o) := by
  set n := o + (c + c') + r with hn
  have e := sim_beside (h := h) hj hrev g f' o r (n := o + c + b' + r) (p := o + c) (p' := o + b)
    rfl rfl rfl
  have hg' := ops_ok_of_eq g' (o := o + c) (r := r) (n := n) (by omega)
  have hf'g := ops_ok_of_eq g (o := o) (r := b' + r) (n := o + c + b' + r) (by omega)
  have hf' := ops_ok_of_eq f' (o := o + c) (r := r) (n := o + c + b' + r) rfl
  have hf := ops_ok_of_eq f (o := o) (r := a' + r) (n := o + b + (a' + r)) rfl
  have k := (Sim.right hj hg'.1 hg'.2 e).left hj (w := ops f o) (m := o + b + (a' + r))
    (by
      rw [widthW_append, widthW_append, hg'.2, hf'.2,
        (ops_ok_of_eq g (o := o) (r := a' + r) (n := o + c + a' + r) (by omega)).2])
    hf.1
  simp only [ops, List.append_assoc] at k ⊢
  exact k

/-- **2-deformations give similar words.** -/
theorem sim_of_twoDeformation (habs : IsAbsorbing j α)
    (hturn : ∀ (U V : C) (p : U ⊗ V ⟶ 𝟙_ C), h.app U ▷ V ≫ p = U ◁ h.app V ≫ p)
    {φ : F ⟶ 𝟙_ C} (hφ : α ≫ φ = 𝟙 (𝟙_ C))
    (hloop : ∀ X : C, (Xᘁ : C) ◁ h.app X ≫ j X =
      j X ≫ φ ≫ η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) ≫ (β_ (𝟙_ C) ((𝟙_ C)ᘁ : C)).hom ≫ j (𝟙_ C))
    {a b : ℕ} {f g : KirbyDiagram a b} (e : KirbyDiagram.TwoDeformation f g) :
    ∀ o r, Sim j α h (o + b + r) (ops f o) (ops g o) := by
  induction e with
  | refl f => exact fun o r => Sim.refl (ops_ok f o r).1
  | symm _ ih => exact fun o r => (ih o r).symm
  | trans _ _ ih₁ ih₂ => exact fun o r => (ih₁ o r).trans (ih₂ o r)
  | comp_congr _ _ ih₁ ih₂ => exact fun o r => sim_comp_congr hj (ih₁ o r) (ih₂ o r)
  | tensor_congr _ _ ih₁ ih₂ => exact fun o r => sim_tensor_congr hj (ih₁ o _) (ih₂ _ r)
  | id_comp f => exact fun o r => Sim.refl (ops_ok f o r).1
  | comp_id f =>
    exact fun o r => by simpa [ops] using Sim.refl (j := j) (α := α) (h := h) (ops_ok f o r).1
  | assoc f g k =>
    exact fun o r => by
      simpa [ops, List.append_assoc] using
        Sim.refl (j := j) (α := α) (h := h) (ops_ok ((f.comp g).comp k) o r).1
  | tensor_id a b => exact fun o r => Sim.refl trivial
  | tensor_comp f g f' g' => exact sim_tensor_comp hj hrev f g f' g'
  | tensor_assoc f g k =>
    intro o r
    have e := (ops_ok (((f.tensor g).tensor k).comp
      (KirbyDiagram.strands (Nat.add_assoc _ _ _))) o r).1
    simp only [ops, ops_strands, List.append_nil, List.nil_append, List.append_assoc,
      ← Nat.add_assoc] at e ⊢
    exact Sim.refl e
  | zero_tensor f =>
    intro o r
    simp only [ops, ops_strands, List.append_nil, List.nil_append, Nat.add_zero]
    exact Sim.refl (ops_ok f o r).1
  | tensor_zero f =>
    intro o r
    simp only [ops, List.append_nil]
    exact Sim.refl (ops_ok f o r).1
  | crossing_inv a b => exact sim_crossing_inv hj hrev a b
  | inv_crossing a b => exact sim_inv_crossing hj hrev a b
  | crossing_natural f g => exact sim_crossing_natural hj hrev f g
  | crossing_add_right a b c => exact sim_crossing_add_right hj hrev a b c
  | crossing_add_left a b c => exact sim_crossing_add_left a b c
  | zigzag_left => exact sim_zigzagLeft
  | zigzag_right => exact sim_zigzagRight
  | kink_side => exact sim_kinkSide
  | ring_crossing a b => exact sim_ringCrossing a b
  | ring_turn n => exact sim_ringTurn hturn n
  | ring_push_cap a b => exact sim_ringPushCap a b
  | ring_push_cup a b => exact sim_ringPushCup hj a b
  | cancel_pair T => exact sim_cancelPair hj hrev hturn hφ hloop T
  | slide T => exact sim_slide hj hrev habs T

end Kirby.KL
