import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Reversal.Petal

/-!
# Leaves under the petal move

Between two pieces off the loop of the petal a leaf keeps its path under the petal move. So
leaves correspond, closed ones to closed ones, and leaves with a diagonal piece to such leaves.
-/

namespace ConjectureProofs.FGDuality.Reversal

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint Function
open IXFlip (SameLeaf Quiet HasSwitch sameLeaf_iterate isSwitch_rev rev_rev)

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {d : E × Bool}
  (hd : Γ.left d = d) {l l' : XTropicalPoint Γ} (h : l'.coord = petalMove Γ d l.coord)
include hd

/-- The inverse of a petal move is a petal move, with the opposite shift. -/
theorem petalMove_symm (h : l'.coord = petalMove Γ d l.coord) :
    l.coord = petalMove Γ d l'.coord ∧ l'.coord d.1 = -l.coord d.1 := by
  refine ⟨?_, by rw [h, petalMove_loop]⟩
  rw [h, petalMove_petalMove hd]

omit [DecidableEq E] in
/-- A winding piece is off the loop. -/
theorem fst_ne_of_unstable {v : (E × Bool) × ℤ} {L : ℤ}
    (hv : Unstable Γ d L v) : v.1.1 ≠ d.1 := by
  intro e
  rw [hv.1] at e
  exact (petal_turns hd).1 e

/-- No piece before a piece off the loop winds around the petal. -/
theorem not_unstable_of_off {v : (E × Bool) × ℤ} {N : ℕ} (hN : (l.next^[N] v).1.1 ≠ d.1)
    {i : ℕ} (hi : i < N) : ¬ Unstable Γ d (l.coord d.1) (l.next^[i] v) := fun hu => by
  have h1 := (unstable_spec (l := l) hd hu).2.2 (N - i - 1)
  rw [← iterate_add_apply, show N - i - 1 + 1 + i = N by omega] at h1
  exact hN h1

include h

/-- Between pieces off the loop the leaves correspond piece by piece. -/
theorem iterate_slide_of_off {v : (E × Bool) × ℤ} (hv : v.1.1 ≠ d.1) {N : ℕ}
    (hN : (l.next^[N] v).1.1 ≠ d.1) {i : ℕ} (hi : i ≤ N) :
    l'.next^[i] (slide Γ d (l.coord d.1) v) = slide Γ d (l.coord d.1) (l.next^[i] v) :=
  iterate_slide hd h i hv fun j hj => not_unstable_of_off hd hN (by omega)

/-- Pieces off the loop on one leaf correspond to such pieces. -/
theorem sameLeaf_slide_of {u v : (E × Bool) × ℤ} (hu : u.1.1 ≠ d.1) (hv : v.1.1 ≠ d.1)
    (he : SameLeaf l u v) :
    SameLeaf l' (slide Γ d (l.coord d.1) u) (slide Γ d (l.coord d.1) v) := by
  rcases he.exists_iterate with ⟨n, e⟩ | ⟨n, e⟩
  · exact ⟨n, 0, (iterate_slide_of_off hd h hu (N := n) (e ▸ hv) le_rfl).trans (by rw [e]; rfl)⟩
  · exact ⟨0, n, ((iterate_slide_of_off hd h hv (N := n) (e ▸ hu) le_rfl).trans
      (by rw [e]; rfl)).symm⟩

/-- Pieces off the loop correspond to pieces on one leaf exactly when they are on one leaf. -/
theorem sameLeaf_slide {u v : (E × Bool) × ℤ} (hu : u.1.1 ≠ d.1) (hv : v.1.1 ≠ d.1) :
    SameLeaf l' (slide Γ d (l.coord d.1) u) (slide Γ d (l.coord d.1) v) ↔ SameLeaf l u v := by
  refine ⟨fun he => ?_, sameLeaf_slide_of hd h hu hv⟩
  obtain ⟨h', hL⟩ := petalMove_symm hd h
  have h1 := sameLeaf_slide_of hd h' (u := slide Γ d (l.coord d.1) u)
    (v := slide Γ d (l.coord d.1) v) hu hv he
  rwa [hL, slide_neg_slide, slide_neg_slide] at h1

omit h

/-- A leaf with a diagonal piece runs off the loop. -/
theorem exists_off {s : (E × Bool) × ℤ} (hs : l.IsSwitch s) :
    ∃ v : (E × Bool) × ℤ, v.1.1 ≠ d.1 ∧ SameLeaf l s v := by
  by_cases h0 : s.1.1 = d.1
  swap
  · exact ⟨s, h0, 0, 0, rfl⟩
  obtain ⟨hne, h1, h2, -, h4, h5⟩ := petal_turns hd
  have ho : ∀ c : E × Bool, (otherEnd c).1 = c.1 := fun _ => rfl
  obtain ⟨b, j⟩ := s
  simp only at h0
  simp only [XTropicalPoint.IsSwitch, h0] at hs
  have before : ∀ (hb : l.next (otherEnd (stem Γ d), j - l.coord d.1) = (b, j)),
      ∃ v : (E × Bool) × ℤ, v.1.1 ≠ d.1 ∧ SameLeaf l (b, j) v :=
    fun hb => ⟨_, show (otherEnd (stem Γ d)).1 ≠ d.1 from hne, 0, 1, hb.symm⟩
  have after : ∀ (hb : (l.next (b, j)).1 = stem Γ d),
      ∃ v : (E × Bool) × ℤ, v.1.1 ≠ d.1 ∧ SameLeaf l (b, j) v :=
    fun hb => ⟨l.next (b, j), by rw [hb]; exact hne, sameLeaf_iterate 1 _⟩
  by_cases hj : j < 0
  · rcases eq_or_eq_otherEnd h0 with rfl | rfl
    · refine before ?_
      simp only [XTropicalPoint.next, if_neg (show ¬ j - l.coord b.1 < 0 by omega), h5,
        sub_add_cancel]
    · refine after ?_
      simp only [XTropicalPoint.next, if_pos hj, h1]
  · rcases eq_or_eq_otherEnd h0 with rfl | rfl
    · refine after ?_
      simp only [XTropicalPoint.next, if_neg hj, h2]
    · refine before ?_
      simp only [XTropicalPoint.next, if_pos (show j - l.coord d.1 < 0 by omega), h4, ho,
        sub_add_cancel]

include h

/-- The pieces of a closed leaf correspond piece by piece. -/
theorem iterate_slide_of_periodic {v : (E × Bool) × ℤ} (hv : v.1.1 ≠ d.1)
    (hp : v ∈ periodicPts l.next) (n : ℕ) :
    l'.next^[n] (slide Γ d (l.coord d.1) v) = slide Γ d (l.coord d.1) (l.next^[n] v) := by
  obtain ⟨P, hP, hp⟩ := hp
  exact iterate_slide_of_off hd h hv (N := P * n)
    (by rw [(hp.mul_const n).eq]; exact hv) (Nat.le_mul_of_pos_left n hP)

/-- Closed leaves correspond to closed leaves. -/
theorem mem_periodicPts_slide_of {v : (E × Bool) × ℤ} (hv : v.1.1 ≠ d.1)
    (hp : v ∈ periodicPts l.next) : slide Γ d (l.coord d.1) v ∈ periodicPts l'.next := by
  obtain ⟨P, hP, hp'⟩ := hp
  refine mk_mem_periodicPts hP ?_
  show l'.next^[P] _ = _
  rw [iterate_slide_of_periodic hd h hv ⟨P, hP, hp'⟩, hp'.eq]

/-- A piece off the loop is on a closed leaf exactly when the corresponding piece is. -/
theorem mem_periodicPts_slide {v : (E × Bool) × ℤ} (hv : v.1.1 ≠ d.1) :
    slide Γ d (l.coord d.1) v ∈ periodicPts l'.next ↔ v ∈ periodicPts l.next := by
  refine ⟨fun hp => ?_, mem_periodicPts_slide_of hd h hv⟩
  obtain ⟨h', hL⟩ := petalMove_symm hd h
  have h1 := mem_periodicPts_slide_of hd h' (v := slide Γ d (l.coord d.1) v) hv hp
  rwa [hL, slide_neg_slide] at h1

omit hd h

/-- A piece is diagonal exactly when the one that corresponds to it is, if the two before and
after it correspond as well. -/
theorem isSwitch_next_congr {w w' : (E × Bool) × ℤ} (h0 : w'.1 = w.1)
    (h1 : (l'.next w').1 = (l.next w).1)
    (h2 : (l'.next (l'.next w')).1 = (l.next (l.next w)).1) :
    l'.IsSwitch (l'.next w') ↔ l.IsSwitch (l.next w) := by
  rw [IXFlip.isSwitch_next_iff, IXFlip.isSwitch_next_iff, IXFlip.lt_zero_iff_left l',
    IXFlip.lt_zero_iff_left l', IXFlip.lt_zero_iff_left l, IXFlip.lt_zero_iff_left l, h0, h1, h2]

include hd h

/-- A piece off the loop that does not wind in either direction is diagonal exactly when the
corresponding piece is. -/
theorem isSwitch_slide {v : (E × Bool) × ℤ} (hv : v.1.1 ≠ d.1)
    (hu : ¬ Unstable Γ d (l.coord d.1) v) (hu' : ¬ Unstable Γ d (l.coord d.1) (l.rev v)) :
    l'.IsSwitch (slide Γ d (l.coord d.1) v) ↔ l.IsSwitch v := by
  obtain ⟨hne, -⟩ := petal_turns hd
  have ho : ∀ c : E × Bool, (otherEnd c).1 = c.1 := fun _ => rfl
  simp only [XTropicalPoint.IsSwitch, fst_slide, snd_slide, h]
  by_cases h2 : v.1.1 = (stem Γ d).1
  · rw [h2, petalMove_stem hd]
    rcases eq_or_eq_otherEnd h2 with e | e
    · have hs : l.coord (stem Γ d).1 - 1 - v.2 < 0 ↔
          l.coord (stem Γ d).1 - 1 - v.2 + l.coord d.1 < 0 := by
        by_contra hc
        exact hu' ⟨by simp only [XTropicalPoint.rev, e],
          by simp only [XTropicalPoint.rev, e]; exact hc⟩
      rw [e, slideAmount, if_neg (otherEnd_ne _).symm, if_neg hne]
      omega
    · have hs : v.2 < 0 ↔ v.2 + l.coord d.1 < 0 := by
        by_contra hc
        exact hu ⟨e, hc⟩
      rw [e, slideAmount_stem]
      omega
  · rw [slideAmount, if_neg (fun e => h2 (by rw [e, ho])), if_neg hv, add_zero,
      petalMove_of_ne _ hv h2]

end ConjectureProofs.FGDuality.Reversal
