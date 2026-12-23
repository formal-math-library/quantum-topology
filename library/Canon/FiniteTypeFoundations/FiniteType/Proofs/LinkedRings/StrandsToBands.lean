/-
A pure braid removable from parallel strands is removable from all bands.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.DeepBands
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.InsertionMany
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.Removable

/-!
# From strands to bands

Insertion on clasped arcs carries a replacement on strands of one kind to all lists of bands: a
pure braid removable from the strands is removable.

## Main results

* `FiniteTypeFoundations.LinkedRings.mem_removable_of_replicate`.
-/

open CategoryTheory MonoidalCategory
open Canon (BraidGroup)
open Canon.BraidGroup (toPerm ofWord)

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable {v w : C} {α : Type*} {Ψ : (v ⟶ w) → α} {s s' : C}

/-- Replacement on the gathered first legs is one on the arcs. -/
theorem SlotEq.legsMap : ∀ {m : ℕ} {X Y : C}
    {f g : X ⊗ prodList (List.replicate m s) ⟶ Y ⊗ prodList (List.replicate m s)},
    SlotEq Ψ f g → SlotEq Ψ (LinkedRings.legsMap s s' m f) (LinkedRings.legsMap s s' m g)
  | 0, _, _, _, _, h => h
  | m + 1, X, Y, f, g, h => by
    have h' := SlotEq.legsMap (m := m) (X := X ⊗ s) (Y := Y ⊗ s)
      ((h.comp_right (α_ Y s (prodList (List.replicate m s))).inv).comp_left
        (α_ X s (prodList (List.replicate m s))).hom)
    simp only [LinkedRings.legsMap, monoidalComp]
    exact ((((h'.whiskerRight s').comp_right _).comp_left _).comp_left _)

variable {η : 𝟙_ C ⟶ s ⊗ s'} {ev : s ⊗ s' ⟶ 𝟙_ C}
  (hpair : ∀ σ B E, SlotEq Ψ (linkedPair η ev σ B E) (clasp σ B E))

/-- A pure word on bands is its braid. -/
theorem wordMap_positions_eq_pureMap {n : ℕ} {v : List (Fin (n - 1) × Bool)}
    (hv : toPerm (ofWord v) = 1) {L : List C} (hL : L.length = n) :
    wordMap (positions v) L = pureMap (ofWord v) L :=
  wordMap_eq (crosses_ofWord_iff.1 (crosses_pureMap hv hL)).2

include hpair in
/-- **A pure braid which may be removed from strands may be removed from bands.** -/
theorem mem_removable_of_replicate {n : ℕ} {x : BraidGroup n} (hx : toPerm x = 1)
    (h : SlotEq Ψ (pureMap x (List.replicate n s)) (𝟙 _)) : x ∈ removable Ψ n := by
  obtain ⟨v, rfl⟩ := Canon.BraidGroup.ofWord_surjective x
  refine ⟨hx, fun P hP => ?_⟩
  subst hP
  have hw : permuteBy (positions v) (List.range P.length) = List.range P.length := by
    have e := permuteBy_positions v fun i : Fin P.length => (i : ℕ)
    rw [hx] at e
    simpa [← Equiv.Perm.inv_def, List.ofFn_eq_map, List.map_ofFn, Function.comp_def] using e
  have h₁ := wordArcs_claspHookMany η ev hpair P hw
  have h₂ := wordArcs_claspHookMany η ev hpair (ws := []) P rfl
  have hnil : ∀ L : List C, wordMap [] L = 𝟙 (prodList L) := fun L => by
    simp [wordMap, permuteBy, crossWord]
  simp only [hnil] at h₂
  rw [wordMap_positions_eq_pureMap hx rfl] at h₁
  refine h₁.symm.trans (SlotEq.trans ?_ h₂)
  have key : SlotEq Ψ (wordMap (positions v) (List.replicate P.length s))
      (𝟙 _) := by
    rw [wordMap_positions_eq_pureMap hx (List.length_replicate ..)]
    exact h
  exact ((((((key.whiskerLeft (𝟙_ C)).legsMap.comp_right _).comp_left _).comp_left _).whiskerRight
    (prodList P)).comp_right _).comp_left _

end FiniteTypeFoundations.LinkedRings

end
