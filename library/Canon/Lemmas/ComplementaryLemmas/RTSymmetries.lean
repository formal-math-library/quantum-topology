import Canon.DefectTQFT.RTDefect.Data.Invariance

/-!
# Symmetries of spheres without walls

Around a point at which only lines without walls meet, a symmetry is a braid of the punctures that
carries lines to like ones.

## Main results

* `ComplementaryLemmas.RTSymmetries.place_bijective`: every place on the equator has one puncture.
* `ComplementaryLemmas.RTSymmetries.exists_isSymmetry_iff`: the braids that are symmetries.
-/

universe u

open Braid DefectTQFT DefectTQFT.RTDefect

noncomputable section

namespace ComplementaryLemmas.RTSymmetries

variable {marks : Bool → List ℕ}

/-- Every place on the equator has exactly one puncture. -/
theorem place_bijective : Function.Bijective (place (marks := marks)) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, ?_⟩
  · rintro ⟨_ | _, i⟩ ⟨_ | _, j⟩ h
    · have h : Fin.castAdd _ i.rev = Fin.castAdd _ j.rev := h
      rw [Fin.rev_injective (Fin.castAdd_injective _ _ h)]
    · have h := congrArg Fin.val (show Fin.castAdd _ i.rev = Fin.natAdd _ j from h)
      have := i.rev.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · have h := congrArg Fin.val (show Fin.natAdd _ i = Fin.castAdd _ j.rev from h)
      have := j.rev.isLt
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    · have h : Fin.natAdd _ i = Fin.natAdd _ j := h
      rw [Fin.natAdd_injective _ _ h]
  · simp [Fintype.card_sigma, add_comm]

/-- If only lines without walls meet at a point, a braid of the punctures is a symmetry if and only
if it carries each of them to the place of a like one in the same row. -/
theorem exists_isSymmetry_iff {L : Fin 4 → Type u} (S : StratifiedComplex L 1) {X Y : Type u}
    (strand : ∀ b, Fin (marks b).length → X ⊕ Y) (back : ∀ b, Fin (marks b).length → ℕ)
    {β : BraidGroup (size marks)} :
    (∃ π r, IsSymmetry (fun _ _ => []) back S strand β π r) ↔
      ∀ q q' : Puncture marks, place q' = BraidGroup.toPerm _ β (place q) →
        q'.1 = q.1 ∧ strand q'.1 q'.2 = strand q.1 q.2 := by
  constructor
  · rintro ⟨π, r, h, -⟩ q q' hq
    obtain rfl : q' = π q := place_bijective.1 (hq.trans (h q).2.2.symm)
    exact ⟨(h q).1, (h q).2.1⟩
  · intro h
    let e := Equiv.ofBijective _ (place_bijective (marks := marks))
    have he (q : Puncture marks) :
        place (e.symm (BraidGroup.toPerm _ β (place q))) = BraidGroup.toPerm _ β (place q) :=
      e.apply_symm_apply _
    refine ⟨(e.trans (BraidGroup.toPerm _ β)).trans e.symm, 0, fun q => ?_, ?_⟩
    · exact ⟨(h q _ (he q)).1, (h q _ (he q)).2, he q⟩
    · rintro q q' m m' ⟨l, u, u', hu, -⟩
      simp at hu

end ComplementaryLemmas.RTSymmetries
