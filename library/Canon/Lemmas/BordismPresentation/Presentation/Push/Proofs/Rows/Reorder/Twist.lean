/-
The loop of a handle as a handle inserted beside it, a twisted tube and a handle removed.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.InsertedHandle
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Standard.Front
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.StandardSteps

/-!
# Handles at places of a component as composites of standard cells

A handle inserted or removed at a place is one at the start and twists of the component, so it
is a composite of standard cells.  The loop of a handle is a handle inserted on either side of
it, the twisted tube between the two and the other of the two removed.

## Main results

* `Push.isComposite_insertHandle`, `Push.isComposite_removeHandle`.
* `Push.surface_dehnTwistA`, `Push.surface_dehnTwistA_back`: the loop of a handle, either way.
-/

universe w v u₁

open CategoryTheory Bicategory
open BordismPresentation.MappingClass
open BordismPresentation.StandardSquare (insertHandle removeHandle placeShift insertHandle_succ
  removeHandle_succ)

noncomputable section

namespace BordismPresentation.Push

attribute [local instance] Canon.Bridge.symMon

variable {N : SymMonBicat.{w, v, u₁}} {D : ModularObjectData N}

/-- **`A` opened on the other side**, through the tube between two tori. -/
theorem dehnTwistA_eq_back (hR : D.IsRibbon) :
    D.dehnTwistA = (ρ_ (torus D)).inv ≫ torus D ◁ D.epsilonDagger ≫ (joinTube D hR).inv ≫
      D.epsilon ▷ torus D ≫ (λ_ (torus D)).hom := by
  rw [Position.dehnTwistA_eq_torusBubbleBack hR, ← aut_inv_hom (joinTube D hR), joinTube,
    ← map_inv, joinHom, betweenHom_hom, aut_inv_hom, segmentTwist_inv, Position.torusBubbleBack]
  dsimp only [torus]
  bicategory

/-- **The loop of a torus of a row, opened on the other side.** -/
theorem torusAt_dehnTwistA_back (hR : D.IsRibbon) {a : Aut (torus D)}
    (ha : a.hom = D.dehnTwistA) : ∀ {g i : ℕ}, i ≤ g →
      (torusAt D (g + 1) (i + 1) a).hom =
        insertAt D (g + 1) (i + 1) ≫ (joinAt D (g + 2) (i + 1) (joinTube D hR)).inv ≫
          removeAt D (g + 1) i
  | g, 0, _ => by
    rw [← aut_inv_hom, ← map_inv]
    show a.hom ▷ tower D g =
      torus D ◁ ((λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g) ≫
        ((α_ (torus D) (torus D) (tower D g)).inv ≫ (joinTube D hR)⁻¹.hom ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        (D.epsilon ▷ tower D (g + 1) ≫ (λ_ (tower D (g + 1))).hom)
    rw [ha, dehnTwistA_eq_back hR, aut_inv_hom]
    generalize (joinTube D hR).inv = J
    show _ = _ ≫ _ ≫ (D.epsilon ▷ (torus D ≫ tower D g) ≫ (λ_ (torus D ≫ tower D g)).hom)
    bicategory
  | g + 1, i + 1, h => by
    show torus D ◁ (torusAt D (g + 1) (i + 1) a).hom = torus D ◁ insertAt D (g + 1) (i + 1) ≫
      torus D ◁ (joinAt D (g + 2) (i + 1) (joinTube D hR)).inv ≫
        torus D ◁ removeAt D (g + 1) i
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      torusAt_dehnTwistA_back hR ha (Nat.succ_le_succ_iff.1 h)]

variable {hR : D.IsRibbon}

/-- A cell of rows inside the closed surface composes. -/
theorem surface_comp₃ {a b c d : ℕ} (x : tower D a ⟶ tower D b) (y : tower D b ⟶ tower D c)
    (z : tower D c ⟶ tower D d) :
    D.unit ◁ (x ≫ y ≫ z) ▷ D.counit =
      D.unit ◁ x ▷ D.counit ≫ D.unit ◁ y ▷ D.counit ≫ D.unit ◁ z ▷ D.counit := by
  simp

/-- **The loop of a handle**: a handle inserted before it and the one after it removed. -/
theorem surface_dehnTwistA {a : Aut (torus D)} (ha : a.hom = D.dehnTwistA) {g i : ℕ}
    (hi : i ≤ g) :
    (surfaceHom D (g + 1) (torusAt D (g + 1) (i + 1) a)).hom =
      insertHandle D (g + 1) i ≫
        (surfaceHom D (g + 2) (joinAt D (g + 2) (i + 1) (joinTube D hR))).inv ≫
          removeHandle D (g + 1) (i + 1) :=
  (congrArg (fun z => D.unit ◁ z ▷ D.counit) (torusAt_dehnTwistA D hR ha hi)).trans
    (surface_comp₃ _ _ _)

/-- **The loop of a handle**: a handle inserted after it and the one before it removed. -/
theorem surface_dehnTwistA_back {a : Aut (torus D)} (ha : a.hom = D.dehnTwistA) {g i : ℕ}
    (hi : i ≤ g) :
    (surfaceHom D (g + 1) (torusAt D (g + 1) (i + 1) a)).hom =
      insertHandle D (g + 1) (i + 1) ≫
        (surfaceHom D (g + 2) (joinAt D (g + 2) (i + 1) (joinTube D hR))).inv ≫
          removeHandle D (g + 1) i :=
  (congrArg (fun z => D.unit ◁ z ▷ D.counit) (torusAt_dehnTwistA_back hR ha hi)).trans
    (surface_comp₃ _ _ _)

variable (hD : D.IsModular) (hs : List ℕ)

/-- The word of twists between neighbouring places is a twist of the component. -/
theorem placeShift_mem_componentTwists (g i : ℕ) :
    placeShift hD g i ∈ componentTwists D hR (g + 2) := by
  have hj : surfaceHom D (g + 2) (joinAt D (g + 2) (i + 1) (joinTube D hD.1)) ∈
      componentTwists D hR (g + 2) :=
    Subgroup.subset_closure ⟨i + 1, .inr (.inr (.inl rfl))⟩
  have hb : ∀ k, surfaceHom D (g + 2) (torusAt D (g + 2) k (Position.loopTwist hD)) ∈
      componentTwists D hR (g + 2) :=
    fun k => Subgroup.subset_closure
      ⟨k, .inr (.inr (.inr ⟨_, Position.loopTwist_hom hD, rfl⟩))⟩
  rw [placeShift, map_mul, map_mul, map_mul, map_inv, map_inv]
  exact mul_mem (mul_mem (mul_mem (inv_mem hj) (inv_mem (hb _))) (hb _)) hj

include hD

/-- **A handle inserted at a place is a composite of standard cells.** -/
theorem isComposite_insertHandle : ∀ {g k : ℕ}, k ≤ g →
    IsComposite D (IsStandardCell D hR) (hs := g :: hs) (hs' := (g + 1) :: hs)
      (insertHandle D g k ▷ StandardHandle.closed D hs)
  | g, 0, _ => IsComposite.single (IsStandardCell.genus g hs)
  | g + 1, k + 1, hk => by
    rw [insertHandle_succ hD (by omega : k ≤ g), comp_whiskerRight]
    exact (isComposite_insertHandle (by omega)).append
      (IsStandardCell.twist _ _ (placeShift_mem_componentTwists hD g k))

/-- **A handle removed at a place is a composite of standard cells.** -/
theorem isComposite_removeHandle : ∀ {g k : ℕ}, k ≤ g →
    IsComposite D (IsStandardCell D hR) (hs := (g + 1) :: hs) (hs' := g :: hs)
      (removeHandle D g k ▷ StandardHandle.closed D hs)
  | g, 0, _ => IsComposite.single (IsStandardCell.lower g hs)
  | g + 1, k + 1, hk => by
    rw [removeHandle_succ hD (by omega : k ≤ g), comp_whiskerRight]
    exact (IsComposite.single (IsStandardCell.twist (x := (placeShift hD g k)⁻¹) _ _
      (inv_mem (placeShift_mem_componentTwists hD g k)))).comp
        (isComposite_removeHandle (by omega))

end BordismPresentation.Push
