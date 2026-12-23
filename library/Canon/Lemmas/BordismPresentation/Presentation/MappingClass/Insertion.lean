/-
Tori inserted into a row and removed from it.
-/
import Canon.Lemmas.BordismPresentation.Presentation.MappingClass.Elements

/-!
# Inserted tori

`ε†` inserts a torus at a place of a row and `ε` removes one.  The loop of a torus is an
insertion next to it, the inverse twist of the tube which then joins the two tori, and a removal
on the other side.  Between two tori `η†` followed by `η`, which is the segment cut open and
joined again, is between an insertion and a removal on either side the identity.

## Main definitions

* `BordismPresentation.MappingClass.insertAt`, `removeAt`: the insertion and the removal.
* `BordismPresentation.MappingClass.joinCell`: a 2-cell between two tori.

## Main results

* `torusAt_dehnTwistA`: the loop of a torus of a row.
* `insertAt_torusAt_removeAt`, `insertAt_torusAt_after`, `insertAt_torusAt_before`: insertions
  and twists of tori.
* `insertAt_reopened_removeAt`, `insertAt_reopened_removeAt'`: the cut segment.
-/

universe w v u₁

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation.MappingClass

variable {N : SymMonBicat.{w, v, u₁}} (D : ModularObjectData N)

/-- A torus inserted after the first `i` of a row, at its end if there are fewer. -/
def insertAt : (g i : ℕ) → (tower D g ⟶ tower D (g + 1))
  | g, 0 => (λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g
  | 0, _ + 1 => (λ_ (tower D 0)).inv ≫ D.epsilonDagger ▷ tower D 0
  | g + 1, i + 1 => torus D ◁ insertAt g i
termination_by structural _ i => i

/-- The torus after the first `i` of a row removed, the last if there are fewer. -/
def removeAt : (g i : ℕ) → (tower D (g + 1) ⟶ tower D g)
  | g, 0 => D.epsilon ▷ tower D g ≫ (λ_ (tower D g)).hom
  | 0, _ + 1 => D.epsilon ▷ tower D 0 ≫ (λ_ (tower D 0)).hom
  | g + 1, i + 1 => torus D ◁ removeAt g i
termination_by structural _ i => i

/-- An insertion, a twist of the new torus which `ε†` and `ε` absorb, and a removal. -/
theorem insertAt_torusAt_removeAt {t : Aut (torus D)}
    (ht : D.epsilonDagger ≫ t.hom ≫ D.epsilon = 𝟙 _) :
    ∀ {g i : ℕ}, i ≤ g →
      insertAt D g i ≫ (torusAt D (g + 1) (i + 1) t).hom ≫ removeAt D g i = 𝟙 _
  | g, 0, _ => by
    show ((λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g) ≫ t.hom ▷ tower D g ≫
      D.epsilon ▷ tower D g ≫ (λ_ (tower D g)).hom = _
    rw [Category.assoc, ← comp_whiskerRight_assoc t.hom, ← comp_whiskerRight_assoc, ht,
      id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
  | g + 1, i + 1, h => by
    show torus D ◁ insertAt D g i ≫ torus D ◁ (torusAt D (g + 1) (i + 1) t).hom ≫
      torus D ◁ removeAt D g i = _
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      insertAt_torusAt_removeAt ht (Nat.succ_le_succ_iff.1 h), whiskerLeft_id]
    rfl

/-- An insertion passes the twists of the tori after it. -/
theorem insertAt_torusAt_after (y : Aut (torus D)) :
    ∀ {g i k : ℕ}, i ≤ k → k < g → insertAt D g i ≫ (torusAt D (g + 1) (k + 2) y).hom =
      (torusAt D g (k + 1) y).hom ≫ insertAt D g i
  | g, 0, k, _, _ => by
    show ((λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g) ≫
      torus D ◁ (torusAt D g (k + 1) y).hom =
        (torusAt D g (k + 1) y).hom ≫ (λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g
    rw [Category.assoc, ← whisker_exchange, leftUnitor_inv_naturality_assoc]
  | g + 1, i + 1, k + 1, h, h' => by
    show torus D ◁ insertAt D g i ≫ torus D ◁ (torusAt D (g + 1) (k + 2) y).hom =
      torus D ◁ (torusAt D g (k + 1) y).hom ≫ torus D ◁ insertAt D g i
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      insertAt_torusAt_after y (Nat.succ_le_succ_iff.1 h) (Nat.succ_lt_succ_iff.1 h')]

/-- An insertion passes the twists of the tori before it. -/
theorem insertAt_torusAt_before (y : Aut (torus D)) :
    ∀ {g i k : ℕ}, k < i → i ≤ g → insertAt D g i ≫ (torusAt D (g + 1) (k + 1) y).hom =
      (torusAt D g (k + 1) y).hom ≫ insertAt D g i
  | 0, _, _, h, h' => absurd h' (by omega)
  | _ + 1, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | g + 1, i + 1, 0, _, _ => whisker_exchange y.hom (insertAt D g i)
  | g + 1, i + 1, k + 1, h, h' => by
    show torus D ◁ insertAt D g i ≫ torus D ◁ (torusAt D (g + 1) (k + 1) y).hom =
      torus D ◁ (torusAt D g (k + 1) y).hom ≫ torus D ◁ insertAt D g i
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      insertAt_torusAt_before y (Nat.succ_lt_succ_iff.1 h) (Nat.succ_le_succ_iff.1 h')]

/-- **The loop of a torus of a row.** -/
theorem torusAt_dehnTwistA (hD : D.IsRibbon) {a : Aut (torus D)} (ha : a.hom = D.dehnTwistA) :
    ∀ {g i : ℕ}, i ≤ g → (torusAt D (g + 1) (i + 1) a).hom =
      insertAt D (g + 1) i ≫ (joinAt D (g + 2) (i + 1) (joinTube D hD)).inv ≫
        removeAt D (g + 1) (i + 1)
  | g, 0, _ => by
    rw [← aut_inv_hom, ← map_inv]
    show a.hom ▷ tower D g =
      ((λ_ (tower D (g + 1))).inv ≫ D.epsilonDagger ▷ tower D (g + 1)) ≫
        ((α_ (torus D) (torus D) (tower D g)).inv ≫ (joinTube D hD)⁻¹.hom ▷ tower D g ≫
          (α_ (torus D) (torus D) (tower D g)).hom) ≫
        torus D ◁ (D.epsilon ▷ tower D g ≫ (λ_ (tower D g)).hom)
    rw [ha, dehnTwistA_eq D hD, aut_inv_hom]
    generalize (joinTube D hD).inv = J
    show _ = ((λ_ (torus D ≫ tower D g)).inv ≫ D.epsilonDagger ▷ (torus D ≫ tower D g)) ≫ _
    bicategory
  | g + 1, i + 1, h => by
    show torus D ◁ (torusAt D (g + 1) (i + 1) a).hom = torus D ◁ insertAt D (g + 1) i ≫
      torus D ◁ (joinAt D (g + 2) (i + 1) (joinTube D hD)).inv ≫
        torus D ◁ removeAt D (g + 1) (i + 1)
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      torusAt_dehnTwistA hD ha (Nat.succ_le_succ_iff.1 h)]

/-- A 2-cell of `m ≫ Δ` between the tori `i + 1` and `i + 2` of a row, between the last two
if there are fewer. -/
def joinCell (y : D.mul ≫ D.comul ⟶ D.mul ≫ D.comul) :
    (g i : ℕ) → (tower D (g + 2) ⟶ tower D (g + 2))
  | g, 0 => 𝟙 (torus D ≫ torus D ≫ tower D g) ⊗≫ D.comul ◁ y ▷ (D.mul ≫ tower D g) ⊗≫
      𝟙 (torus D ≫ torus D ≫ tower D g)
  | 0, _ + 1 => 𝟙 (torus D ≫ torus D ≫ tower D 0) ⊗≫ D.comul ◁ y ▷ (D.mul ≫ tower D 0) ⊗≫
      𝟙 (torus D ≫ torus D ≫ tower D 0)
  | g + 1, i + 1 => torus D ◁ joinCell y g i
termination_by structural _ i => i

/-- The cell of an automorphism of the segment is its place in the row. -/
theorem joinCell_hom (s : Aut (D.mul ≫ D.comul)) :
    ∀ {g i : ℕ}, i ≤ g →
      joinCell D s.hom g i = (joinAt D (g + 2) (i + 1) (joinHom D s)).hom
  | g, 0, _ => by
    show 𝟙 (torus D ≫ torus D ≫ tower D g) ⊗≫ D.comul ◁ s.hom ▷ (D.mul ≫ tower D g) ⊗≫ 𝟙 _ =
      (α_ (torus D) (torus D) (tower D g)).inv ≫ (joinHom D s).hom ▷ tower D g ≫
        (α_ (torus D) (torus D) (tower D g)).hom
    rw [joinHom, betweenHom_hom]
    generalize s.hom = y
    bicategory
  | g + 1, i + 1, h => by
    show torus D ◁ joinCell D s.hom g i =
      torus D ◁ (joinAt D (g + 2) (i + 1) (joinHom D s)).hom
    rw [joinCell_hom s (Nat.succ_le_succ_iff.1 h)]

/-- **The cut segment**, between an insertion before it and a removal after it. -/
theorem insertAt_reopened_removeAt (hB : D.BiadjointLaw) :
    ∀ {g i : ℕ}, i ≤ g → insertAt D (g + 1) i ≫ joinCell D (D.etaDagger ≫ D.eta) g i ≫
      removeAt D (g + 1) (i + 1) = 𝟙 _
  | g, 0, _ => by
    show ((λ_ (torus D ≫ tower D g)).inv ≫ D.epsilonDagger ▷ (torus D ≫ tower D g)) ≫
      (𝟙 (torus D ≫ torus D ≫ tower D g) ⊗≫
        D.comul ◁ (D.etaDagger ≫ D.eta) ▷ (D.mul ≫ tower D g) ⊗≫
        𝟙 (torus D ≫ torus D ≫ tower D g)) ≫
        torus D ◁ (D.epsilon ▷ tower D g ≫ (λ_ (tower D g)).hom) = _
    calc _ = (𝟙 _ ⊗≫ leftZigzag D.epsilonDagger D.etaDagger ▷ D.mul ⊗≫
          D.comul ◁ leftZigzag D.eta D.epsilon ⊗≫ 𝟙 (D.comul ≫ D.mul)) ▷ tower D g := by
          simp only [leftZigzag]; bicategory
      _ = (𝟙 (D.comul ≫ D.mul)) ▷ tower D g := by rw [hB.1.1, hB.2.2.1.1]; bicategory
      _ = _ := id_whiskerRight _ _
  | g + 1, i + 1, h => by
    show torus D ◁ insertAt D (g + 1) i ≫ torus D ◁ joinCell D (D.etaDagger ≫ D.eta) g i ≫
      torus D ◁ removeAt D (g + 1) (i + 1) = _
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      insertAt_reopened_removeAt hB (Nat.succ_le_succ_iff.1 h), whiskerLeft_id]
    rfl

/-- **The cut segment**, between an insertion after it and a removal before it. -/
theorem insertAt_reopened_removeAt' (hB : D.BiadjointLaw) :
    ∀ {g i : ℕ}, i ≤ g → insertAt D (g + 1) (i + 1) ≫
      joinCell D (D.etaDagger ≫ D.eta) g i ≫ removeAt D (g + 1) i = 𝟙 _
  | g, 0, _ => by
    show torus D ◁ ((λ_ (tower D g)).inv ≫ D.epsilonDagger ▷ tower D g) ≫
      (𝟙 (torus D ≫ torus D ≫ tower D g) ⊗≫
        D.comul ◁ (D.etaDagger ≫ D.eta) ▷ (D.mul ≫ tower D g) ⊗≫
        𝟙 (torus D ≫ torus D ≫ tower D g)) ≫
        (D.epsilon ▷ (torus D ≫ tower D g) ≫ (λ_ (torus D ≫ tower D g)).hom) = _
    calc _ = (𝟙 _ ⊗≫ D.comul ◁ rightZigzag D.epsilonDagger D.etaDagger ⊗≫
          rightZigzag D.eta D.epsilon ▷ D.mul ⊗≫ 𝟙 (D.comul ≫ D.mul)) ▷ tower D g := by
          simp only [rightZigzag]; bicategory
      _ = (𝟙 (D.comul ≫ D.mul)) ▷ tower D g := by rw [hB.1.2, hB.2.2.1.2]; bicategory
      _ = _ := id_whiskerRight _ _
  | g + 1, i + 1, h => by
    show torus D ◁ insertAt D (g + 1) (i + 1) ≫
      torus D ◁ joinCell D (D.etaDagger ≫ D.eta) g i ≫ torus D ◁ removeAt D (g + 1) i = _
    rw [← whiskerLeft_comp, ← whiskerLeft_comp,
      insertAt_reopened_removeAt' hB (Nat.succ_le_succ_iff.1 h), whiskerLeft_id]
    rfl

end BordismPresentation.MappingClass
