/-
Strands doubled repeatedly.
-/
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.BraidNaturality
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ChordCabling
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.LeafBraids

/-!
# Repeated doubling

A composite of doublings of strands cables along the composite of the maps of the new strands
onto the old ones, in degree zero.

## Main definitions

* `FiniteTypeFoundations.PureBraid.IsDoublings`.

## Main results

* `FiniteTypeFoundations.PureBraid.IsDoublings.infinitesimalClass_pureA`.
-/

open Braid ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra
open FiniteTypeFoundations.ChordRoot FiniteTypeFoundations.DeepBraid

noncomputable section

namespace FiniteTypeFoundations.PureBraid

/-- A composite of doublings of strands, with the map of the new strands onto the old ones. -/
inductive IsDoublings : ∀ {m n : ℕ}, (↥(PureBraidGroup m) →* ↥(PureBraidGroup n)) →
    (Fin n → Fin m) → Prop
  | refl (m : ℕ) : IsDoublings (MonoidHom.id ↥(PureBraidGroup m)) id
  | step {m n : ℕ} {ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)} {π : Fin n → Fin m}
      (h : IsDoublings ψ π) (i : Fin n) : IsDoublings ((doubleAt i).comp ψ) (π ∘ i.predAbove)

variable {F : Type*} [Field F] [CharZero F]

/-- **In degree zero a composite of doublings cables.** -/
theorem IsDoublings.infinitesimalClass_pureA {m n : ℕ}
    {ψ : ↥(PureBraidGroup m) →* ↥(PureBraidGroup n)} {π : Fin n → Fin m} (h : IsDoublings ψ π)
    {s t : Fin m} (hst : s ≠ t) :
    infinitesimalClass F 0 (ψ (pureA s t)) =
      ∑ a ∈ strandsOver π s, ∑ b ∈ strandsOver π t, genFamily F a b := by
  induction h with
  | refl =>
    simp [strandsOver, genFamily_of_ne F hst, Braid.infinitesimalClass_pureA hst,
      Finset.filter_eq']
  | @step n ψ π h i ih =>
    obtain ⟨φ, hφ⟩ := exists_cable (R := F) i.predAbove
    have hclass := infinitesimalClass_map (F := F) (doubleAt i) φ fun a b hab => by
      rw [infinitesimalClass_doubleAt i hab.ne, Braid.infinitesimalClass_pureA hab.ne,
        ← genFamily_of_ne F hab.ne, hφ a b hab.ne]
    rw [MonoidHom.comp_apply, hclass 0 _ (Subgroup.mem_top _), ih, map_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (s := strandsOver (π ∘ i.predAbove) s)
      (t := strandsOver π s) (g := i.predAbove) fun x hx => by simpa [strandsOver] using hx]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_sum, Finset.sum_comm]
    rw [← Finset.sum_fiberwise_of_maps_to (s := strandsOver (π ∘ i.predAbove) t)
      (t := strandsOver π t) (g := i.predAbove) fun x hx => by simpa [strandsOver] using hx]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [hφ a b (fun e => hst (ha.symm.trans ((congrArg π e).trans hb))), Finset.sum_comm]
    refine Finset.sum_congr ?_ fun y _ => Finset.sum_congr ?_ fun x _ => rfl
    · ext y
      simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun h' => ⟨by rw [h', hb], h'⟩, fun h' => h'.2⟩
    · ext x
      simp only [strandsOver, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun h' => ⟨by rw [h', ha], h'⟩, fun h' => h'.2⟩

end FiniteTypeFoundations.PureBraid

end
