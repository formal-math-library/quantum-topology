import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Holed
import Canon.Lemmas.Checks.PlanarAlgebra.BoxTangle.Insertion

/-!
# The lists of slices of annular tangles

A labelled annular tangle belongs to a list of slices with one hole. The list of slices of a
surrounded tangle arises when the slices of this tangle are put into the place of the hole.

## Main results

* `Checks.BoxTangle.exists_annularWord`: every annular tangle belongs to a list of slices.
-/

open Set PlanarAlgebra
open ShadedPlanar (Slice discs)
open Checks.LabelledTangle

noncomputable section

namespace Checks.BoxTangle

universe u

variable {ι : Type} {L : ℕ → Type u} {j k : ℕ}

/-- The holes of a list of slices are among its boxes. -/
theorem holes_label (f : ι → Sigma (PlanarAlgebraB.Holed L)) (x : List (Slice ι)) :
    PlanarAlgebraB.holes (label f x) =
      (discs x).flatMap fun i => PlanarAlgebraB.Slice.hole (0, Sum.inr (f i)) := by
  induction x with
  | nil => rfl
  | cons g x ih =>
    rw [ShadedPlanar.discs_cons, List.flatMap_append, ← ih]
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p i =>
      change PlanarAlgebraB.Slice.hole (p, Sum.inr (f i)) ++ _ =
        [i].flatMap (fun i => PlanarAlgebraB.Slice.hole (0, Sum.inr (f i))) ++ _
      rw [List.flatMap_singleton]
      rcases f i with ⟨n, _ | y⟩ <;> rfl

/-- **Every annular tangle belongs to a list of slices with one hole.** If a tangle belongs to the
list `t`, the surrounded tangle belongs to the list in which `t` stands in the place of the hole. -/
theorem exists_annularWord [IsEmpty (L 0)] (A : LabelledAnnulusTangle L j k) :
    ∃ w : List (PlanarAlgebraB.Slice (PlanarAlgebraB.Holed L)), PlanarAlgebraB.Valid false k w k ∧
      PlanarAlgebraB.holes w = [j] ∧ ∀ {t : List (PlanarAlgebraB.Slice L)}
        {T : LabelledBoxTangle L j} {T' : LabelledBoxTangle L k},
        PlanarAlgebraB.Valid false j t j → HasWord T t → A.IsSurrounded T T' →
          HasWord T' (PlanarAlgebraB.fill t w) := by
  obtain ⟨G, h, hG, P, hP, hP0, hPh⟩ := exists_isHoled A
  obtain ⟨σ, hσ⟩ := hG.boxes
  have hsome : ∀ i ≠ h, ∃ a : A.Boxes, G.boxLabel i = LabelledBoxTangle.someLabel (A.boxLabel a) :=
    fun i hi => ⟨σ.symm ⟨i, hi⟩, by rw [← (hσ _).1, σ.apply_symm_apply]⟩
  have hpos : HasPositiveBoxes G := ⟨P, hP, hP0, fun i hi => by
    by_cases hih : i = h
    · rwa [hih]
    · obtain ⟨a, ha⟩ := hsome i hih
      have h1 : (A.boxLabel a).1 = 0 := (congrArg Sigma.fst ha).symm.trans hi
      exact isEmptyElim (h1 ▸ (A.boxLabel a).2 : L 0)⟩
  obtain ⟨w, G₁, hw, hG₁, hGw⟩ := hpos.exists_isDrawnAs_isotopic
  have hj : PlanarAlgebraB.holes w = [j] := by
    obtain ⟨x, -, -, -, -, rfl, hxd, hxm, -⟩ := hGw.exists_image hG₁
    refine (holes_label G.boxLabel x).trans ?_
    obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem (hxm h)
    have h1 : ∀ i ≠ h, PlanarAlgebraB.Slice.hole (0, Sum.inr (G.boxLabel i)) = [] := fun i hi => by
      obtain ⟨a, ha⟩ := hsome i hi
      rw [ha]
      rfl
    rw [hl, List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hxd
    rw [hl, List.flatMap_append, List.flatMap_cons, List.flatMap_eq_nil_iff.2 fun i hi => h1 i
      fun h2 => hxd.1.1 (h2 ▸ hi), List.flatMap_eq_nil_iff.2 fun i hi => h1 i fun h2 =>
      hxd.1.2 (h2 ▸ hi), hG.boxLabel]
    rfl
  refine ⟨w, hw, hj, fun ht hT hA => ?_⟩
  obtain ⟨c, -, hc⟩ := isInsertion_of_isSurrounded hG hA
  exact HasWord.insertion ⟨G₁, hG₁, hGw⟩ hT hw ht hj hc

end Checks.BoxTangle

end
