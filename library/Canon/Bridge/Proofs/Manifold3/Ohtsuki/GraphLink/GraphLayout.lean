/-
The layout of a trivalent graph among stacked circles, and the braids of its boxes.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.MatchedBoxes
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RowTrack
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.SlotLoop

/-!
# The layout of a trivalent graph in slots

A perfect matching without loops of the slots of `m` boxes is laid out among circles, one for each
pair: in each slot the three strands are ordered by their positions, and the line of each position
is an end of the band of its strand.  Boxes of one sign on the strands in increasing order are,
modulo weight two, braids whose product closes to a row of slots with the motion of the finger.

## Main definitions

* `Manifold3.GraphLink.SlotLayout`: positions in slots and the places of the ends of bands.
* `Manifold3.GraphLink.SlotLayout.ends`: the ends at the places.

## Main results

* `Manifold3.GraphLink.SlotLayout.pos_eq_iff`: the places of one position.
* `Manifold3.GraphLink.exists_layout`: the layout of a matching.
* `Manifold3.GraphLink.exists_boxes_slotMotion`: the braids and the row.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Manifold3.GraphLink

variable {m N : ℕ}

/-- A layout of `N` bands in `d` slots: in each slot three positions in their order, and a place,
a slot and a line, for each end of each band, the line over the position of the band there. -/
structure SlotLayout (d N : ℕ) where
  /-- The positions in each slot, in their order. -/
  pos : Fin d → Fin 3 → Fin N
  /-- The positions in a slot increase. -/
  mono : ∀ v, StrictMono (pos v)
  /-- The place of each end. -/
  place : Fin N × Bool ≃ Fin d × Fin 3
  /-- The line of an end stands over the position of the band. -/
  pos_place : ∀ x, pos (place x).1 (lineOfRank (place x).2) = x.1

namespace SlotLayout

variable {d : ℕ} (Λ : SlotLayout d N)

/-- The ends of the bands at the places, for a graph of `d` nodes without leaves. -/
def ends : Fin 0 ⊕ Fin 0 ⊕ Fin d × Fin 3 ≃ Fin N × Bool :=
  ((Equiv.emptySum (Fin 0) _).trans (Equiv.emptySum (Fin 0) _)).trans Λ.place.symm

/-- The end at a place is the slot position placed there. -/
theorem ends_apply (a : Fin d × Fin 3) : Λ.ends (.inr (.inr a)) = Λ.place.symm a := rfl

/-- The band at a place is the position over which its line stands. -/
theorem fst_place_symm (a : Fin d × Fin 3) :
    (Λ.place.symm a).1 = Λ.pos a.1 (lineOfRank a.2) := by
  have h := Λ.pos_place (Λ.place.symm a)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- The two places of a band are in different slots. -/
theorem fst_place_not_ne (e : Fin N) (b : Bool) :
    (Λ.place (e, !b)).1 ≠ (Λ.place (e, b)).1 := fun h => by
  have h₁ := Λ.pos_place (e, !b)
  rw [h] at h₁
  have h₂ := lineOfRank_involutive.injective
    ((Λ.mono _).injective (h₁.trans (Λ.pos_place (e, b)).symm))
  have h₃ := Λ.place.injective (Prod.ext h h₂)
  simp at h₃

/-- Two places have one position exactly when they are equal or are the two ends of a band. -/
theorem pos_eq_iff (a a' : Fin d × Fin 3) :
    Λ.pos a.1 (lineOfRank a.2) = Λ.pos a'.1 (lineOfRank a'.2) ↔
      a = a' ∨ a' = Λ.place ((Λ.place.symm a).1, !(Λ.place.symm a).2) := by
  rw [← fst_place_symm, ← fst_place_symm]
  obtain ⟨⟨e, b⟩, rfl⟩ := Λ.place.surjective a
  obtain ⟨⟨e', b'⟩, rfl⟩ := Λ.place.surjective a'
  simp only [Equiv.symm_apply_apply, Λ.place.injective.eq_iff, Prod.mk.injEq]
  constructor
  · rintro rfl
    cases b <;> cases b' <;> simp
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> simp [h]

end SlotLayout

/-- The three strands of one box of a matching without loops are different. -/
theorem injective_of_matching {τ : Equiv.Perm (Fin m × Fin 3)} (hloop : ∀ a, (τ a).1 ≠ a.1)
    {t : Fin m → Fin 3 → Fin N}
    (ht : ∀ a b : Fin m × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b) (v : Fin m) :
    Injective (t v) := fun j i h => by
  rcases (ht (v, j) (v, i)).1 h with e | e
  · exact (Prod.ext_iff.1 e).2
  · exact absurd (congrArg Prod.fst e) (hloop _)

/-- **The layout.** The strands of each box of a matching without loops, in increasing order, make
a layout. -/
theorem exists_layout {τ : Equiv.Perm (Fin m × Fin 3)} (hτ : Involutive τ) (hne : ∀ a, τ a ≠ a)
    {t : Fin m → Fin 3 → Fin N}
    (ht : ∀ a b : Fin m × Fin 3, t a.1 a.2 = t b.1 b.2 ↔ a = b ∨ τ a = b)
    (hsurj : ∀ p, ∃ v k, t v k = p) {π : Fin m → Equiv.Perm (Fin 3)}
    (hmono : ∀ v, StrictMono (t v ∘ π v)) :
    ∃ Λ : SlotLayout m N, ∀ v, Λ.pos v = t v ∘ π v := by
  classical
  let e := Fintype.equivFin (Fin m × Fin 3)
  let f : Fin m × Fin 3 → Fin m × Fin 3 := fun a => (a.1, π a.1 (lineOfRank a.2))
  let E : Fin m × Fin 3 → Fin N × Bool := fun a =>
    (t (f a).1 (f a).2, decide (e (f a) < e (τ (f a))))
  have hf : Injective f := by
    rintro ⟨v, j⟩ ⟨w, i⟩ h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 h
    exact Prod.ext rfl (lineOfRank_involutive.injective ((π v).injective h))
  have hflip : ∀ a, decide (e (τ a) < e (τ (τ a))) = !decide (e a < e (τ a)) := fun a => by
    have := e.injective.ne (hne a)
    rw [hτ a, ← decide_not]
    exact decide_eq_decide.2 ⟨fun h => h.not_gt, fun h => (not_lt.1 h).lt_of_ne this⟩
  have hEi : Injective E := fun a b h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    rcases (ht _ _).1 h₁ with h' | h'
    · exact hf h'
    · simp only [E] at h₂
      rw [← h', hflip] at h₂
      simp at h₂
  have hEs : Surjective E := fun p => by
    obtain ⟨v, k, hp⟩ := hsurj p.1
    have hg : ∀ a : Fin m × Fin 3, f (a.1, lineOfRank ((π a.1).symm a.2)) = a := fun a => by
      simp [f, lineOfRank_involutive _]
    let a₀ : Fin m × Fin 3 :=
      if decide (e (v, k) < e (τ (v, k))) = p.2 then (v, k) else τ (v, k)
    refine ⟨(a₀.1, lineOfRank ((π a₀.1).symm a₀.2)), ?_⟩
    simp only [E, hg, a₀]
    split_ifs with hc
    · exact Prod.ext hp hc
    · refine Prod.ext (((ht (v, k) (τ (v, k))).2 (.inr rfl)).symm.trans hp) ?_
      simp only [hflip]
      revert hc
      cases decide (e (v, k) < e (τ (v, k))) <;> cases p.2 <;> simp
  refine ⟨⟨fun v => t v ∘ π v, hmono, (Equiv.ofBijective E ⟨hEi, hEs⟩).symm, fun x => ?_⟩,
    fun _ => rfl⟩
  obtain ⟨a, rfl⟩ := (Equiv.ofBijective E ⟨hEi, hEs⟩).surjective x
  rw [Equiv.symm_apply_apply]
  rfl

open Canon Canon.BraidGroup Canon.StrandSystem Canon.BraidWord

/-- **The braids of the boxes.** There is a sign such that for every layout there are braids
congruent to the boxes of that sign at the positions of the slots whose product closes to a row of
slots with the motion of the finger. -/
theorem exists_boxes_slotMotion : ∃ σ : Bool, ∀ {d N : ℕ}, 0 < d → ∀ Λ : SlotLayout d N,
    ∃ (x : Fin d → pureBraidGroup N) (w : BraidWord N),
      ofWord w = ((List.ofFn x).prod : pureBraidGroup N) ∧
      (∀ v, modTerm (pureBraidGroup N) 2 (x v) =
        modTerm (pureBraidGroup N) 2 (signedBox (Λ.pos v) σ)) ∧
      ∀ (L : ℝ) (hdL : (d : ℝ) ≤ L) (hL : 0 < L),
        w.closedLink.IsIsotopicMatching
          ((Track.row (fun v => tripleTrack (Λ.mono v) isTripleMotion_slotMotion)
            (fun _ => rfl) fun _ => le_rfl).close L hdL hL).toLink w.componentAt
          ((Track.row (fun v => tripleTrack (Λ.mono v) isTripleMotion_slotMotion)
            (fun _ => rfl) fun _ => le_rfl).close L hdL hL).componentOf := by
  obtain ⟨W, hW, hWp, H, hH, hrest, hinj, h₀, h₁⟩ := exists_word_slotMotion_forth
  obtain ⟨-, σ, hσ⟩ := exists_sign_conj_borromeanBraid_mem hW
  refine ⟨σ, fun {d N} hd Λ => ?_⟩
  have hN : 3 ≤ N := three_le_of_injective (Λ.mono ⟨0, hd⟩).injective
  have h3 : 0 + 3 ≤ N := by omega
  obtain ⟨u, hu, huW⟩ := exists_word_tripleTracks hN Λ.pos Λ.mono
  obtain ⟨w, hw, hm⟩ := huW (fun _ => W) (fun _ => hWp) (fun _ => isTripleMotion_slotMotion)
    (fun _ => H) (fun _ => hH) (fun _ => hrest) (fun _ => hinj) (fun _ => h₀) fun _ => h₁
  refine ⟨fun v => ⟨u v * shift 0 h3 (ofWord W) * (u v)⁻¹,
    MonoidHom.mem_ker.2 (by simp [toPerm_shift_eq_one 0 h3 hWp])⟩, w, hw.trans ?_,
    fun v => modTerm_two_eq_iff.2 ?_, hm⟩
  · rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
    rfl
  · rw [coe_signedBox]
    cases σ with
    | true =>
      have h := conj_shift_mul_inv_mem h3 (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide)
        (by decide) hσ (u v)
      rw [hu, hu, hu] at h
      exact h
    | false =>
      have h := conj_shift_mul_inv_mem h3 (x := (ofWord W)⁻¹) (a := (0 : Fin 3)) (b := 1) (c := 2)
        (by decide) (by decide)
        (by simpa using inv_mul_mem_pureSeries hσ) (u v)
      rw [hu, hu, hu] at h
      simpa [mul_assoc] using inv_mul_mem_pureSeries h

end Manifold3.GraphLink

end
