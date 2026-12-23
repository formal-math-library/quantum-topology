/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bicategory.QuasiInverse

/-!
# 1-morphisms along which 2-morphisms restrict bijectively

Let `m ↦ P ◁ m` be bijective on the 2-morphisms between two 1-morphisms.  This stays true if `P` is
replaced by an isomorphic 1-morphism, and if an equivalence is added before or after it.

## Main results

* `CategoryTheory.Bicategory.bijective_whiskerLeft_congr`
* `CategoryTheory.Bicategory.bijective_whiskerLeft_comp`,
  `CategoryTheory.Bicategory.bijective_whiskerLeft_precomp`
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b b' c : B}

/-- Restriction along isomorphic 1-morphisms is bijective for both or neither. -/
theorem bijective_whiskerLeft_congr {P Q : a ⟶ b} (i : P ≅ Q) {f g : b ⟶ c}
    (h : Function.Bijective fun m : f ⟶ g => P ◁ m) :
    Function.Bijective fun m : f ⟶ g => Q ◁ m := by
  have e (m : f ⟶ g) : Q ◁ m = i.inv ▷ f ≫ P ◁ m ≫ i.hom ▷ g := by
    rw [whisker_exchange, ← Category.assoc, ← comp_whiskerRight, i.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  refine ⟨fun m m' h' => h.1 ?_, fun n => ?_⟩
  · exact (cancel_mono (whiskerRightIso i g).hom).1 ((cancel_epi (whiskerRightIso i f).inv).1
      ((e m).symm.trans (h'.trans (e m'))))
  · obtain ⟨m, hm⟩ := h.2 (i.hom ▷ f ≫ n ≫ i.inv ▷ g)
    refine ⟨m, (e m).trans ?_⟩
    dsimp only at hm
    rw [hm, Category.assoc, Category.assoc, ← comp_whiskerRight, i.inv_hom_id, id_whiskerRight,
      Category.comp_id, ← comp_whiskerRight_assoc, i.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- Restriction along a composite with an equivalence. -/
theorem bijective_whiskerLeft_comp {P : a ⟶ b} {l : b ⟶ b'} {k : b' ⟶ b} (i : 𝟙 b ≅ l ≫ k)
    (j : k ≫ l ≅ 𝟙 b') {f g : b' ⟶ c}
    (h : Function.Bijective fun m : l ≫ f ⟶ l ≫ g => P ◁ m) :
    Function.Bijective fun m : f ⟶ g => (P ≫ l) ◁ m := by
  let E := (Equivalence.mkOfAdjointifyCounit i j).precompEquivalence c
  have hl : Function.Bijective fun m : f ⟶ g => l ◁ m :=
    ⟨fun _ _ h => E.functor.map_injective h, fun n => E.functor.map_surjective n⟩
  have hc := h.comp hl
  refine ⟨fun m m' h' => hc.1 ?_, fun n => ?_⟩
  · have h' : (P ≫ l) ◁ m = (P ≫ l) ◁ m' := h'
    rw [comp_whiskerLeft, comp_whiskerLeft] at h'
    exact (cancel_mono _).1 ((cancel_epi _).1 h')
  · obtain ⟨m, hm⟩ := hc.2 ((α_ P l f).inv ≫ n ≫ (α_ P l g).hom)
    refine ⟨m, (comp_whiskerLeft P l m).trans ?_⟩
    change P ◁ l ◁ m = _ at hm
    rw [hm]
    simp

/-- Restriction along a 1-morphism that begins with an equivalence. -/
theorem bijective_whiskerLeft_precomp {l : b' ⟶ b} {k : b ⟶ b'} (i : 𝟙 b' ≅ l ≫ k)
    (j : k ≫ l ≅ 𝟙 b) {P : b ⟶ a} {f g : a ⟶ c} (h : Function.Bijective fun m : f ⟶ g => P ◁ m) :
    Function.Bijective fun m : f ⟶ g => (l ≫ P) ◁ m := by
  let E := (Equivalence.mkOfAdjointifyCounit i j).precompEquivalence c
  have hl : Function.Bijective fun m : P ≫ f ⟶ P ≫ g => l ◁ m :=
    ⟨fun _ _ h => E.functor.map_injective h, fun n => E.functor.map_surjective n⟩
  have hc := hl.comp h
  refine ⟨fun m m' h' => hc.1 ?_, fun n => ?_⟩
  · have h' : (l ≫ P) ◁ m = (l ≫ P) ◁ m' := h'
    rw [comp_whiskerLeft, comp_whiskerLeft] at h'
    exact (cancel_mono _).1 ((cancel_epi _).1 h')
  · obtain ⟨m, hm⟩ := hc.2 ((α_ l P f).inv ≫ n ≫ (α_ l P g).hom)
    refine ⟨m, (comp_whiskerLeft l P m).trans ?_⟩
    change l ◁ P ◁ m = _ at hm
    rw [hm]
    simp

end CategoryTheory.Bicategory
