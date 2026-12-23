/-
The braid of a frame with its two families of leaves exchanged.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.CrossedBlocks
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.ForgetFrames
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.PlaceStrands

/-!
# Exchanged families of leaves

The frame braid of two families of leaves in the opposite order, conjugated by the crossing of
the two blocks, differs from the frame braid of the families in their order by conjugates of
twists of a strand of one family with a strand of the other.

## Main definitions

* `FiniteTypeFoundations.CylinderLie.swappedSites`: the places in the opposite order, numbered
  in one set.

## Main results

* `FiniteTypeFoundations.CylinderLie.mem_normalClosure_swappedSites`.
-/

open Braid Braid.BraidGroup Braid.PureBraidGroup
open FiniteTypeFoundations FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations.CylinderLie

variable {g m n : ℕ}

/-- The places of the two families in the opposite order, among `m + n` leaves. -/
def swappedSites (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n) :
    Fin (m + n) → LeafSite g (m + n) :=
  fun a => (besideSites col' col (Fin.cast (Nat.add_comm m n) a)).move
    (Fin.cast (Nat.add_comm n m))

theorem LeafSite.move_move {a b c : ℕ} (e : Fin a → Fin b) (e' : Fin b → Fin c) (x : LeafSite g a) :
    (x.move e).move e' = x.move (e' ∘ e) := by cases x <;> rfl

/-- A frame forgets to a part placed on the remaining strands; so does its conjugate by crossings
of forgotten strands, on the strands where the crossings carry them. -/
theorem forget_conj_frameBraid {M K : ℕ} {colx : Fin M → LeafSite g M}
    {colK : Fin K → LeafSite g K} {W W' : Finset (Fin (2 * (g + M + g)))}
    {v : List (Fin (2 * (g + M + g) - 1) × Bool)}
    {π : Fin (2 * (g + M + g)) → Fin (2 * (g + M + g))}
    (hπ : ∀ j, toPerm _ (BraidGroup.mk _ (FreeGroup.mk v)) j = π j)
    (hW : ∀ j, π j ∈ W ↔ j ∈ W') (hmeet : CrossingsMeet (positions v)
      (List.ofFn fun j => decide (j ∈ W')))
    {e e' : Fin (2 * (g + K + g)) → Fin (2 * (g + M + g))} (he' : StrictMono e')
    (hπe : ∀ s, π (e' s) = e s) (hout : ∀ s, e s ∉ W)
    {r r' : ↥(PureBraidGroup (2 * (g + M + g))) →* ↥(PureBraidGroup (2 * (g + M + g)))}
    (hr : ∀ a b (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
      r x = if a ∈ W ∨ b ∈ W then 1 else x)
    (hr' : ∀ a b (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A a b →
      r' x = if a ∈ W' ∨ b ∈ W' then 1 else x)
    (hframe : ∀ φ : ↥(PureBraidGroup (2 * (g + K + g))) →* ↥(PureBraidGroup (2 * (g + M + g))),
      (∀ s t (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A s t →
        (φ x : BraidGroup _) = A (e' s) (e' t)) → r' (frameBraid colx) = φ (frameBraid colK))
    (φ : ↥(PureBraidGroup (2 * (g + K + g))) →* ↥(PureBraidGroup (2 * (g + M + g))))
    (hφ : ∀ s t (x : ↥(PureBraidGroup _)), (x : BraidGroup _) = A s t →
      (φ x : BraidGroup _) = A (e s) (e t)) :
    r (MulAut.conjNormal (BraidGroup.mk _ (FreeGroup.mk v)) (frameBraid colx)) =
      φ (frameBraid colK) := by
  let H := r.comp (MulAut.conjNormal (H := PureBraidGroup (2 * (g + M + g)))
    (BraidGroup.mk _ (FreeGroup.mk v))).toMonoidHom
  have hH : ∀ s t, H ⟨A s t, A_mem s t⟩ = r ⟨A (π s) (π t), A_mem _ _⟩ := fun s t => by
    have h := PureBraid.forget_conj hr v (by simp only [hπ, hW]; exact hmeet) s t
    simp only [hπ] at h
    exact h
  have hHr' : H = H.comp r' := PureBraid.hom_ext fun s t => by
    show H _ = H (r' _)
    rw [hr' s t _ rfl]
    split_ifs with h
    · rw [hH, map_one, hr _ _ _ rfl, if_pos (by rwa [hW, hW])]
    · rfl
  obtain ⟨φ', -, hφ'⟩ := exists_place e' he'
  have hcomp : H.comp φ' = φ := PureBraid.hom_ext fun s t => by
    rw [MonoidHom.comp_apply,
      show φ' ⟨A s t, A_mem s t⟩ = ⟨A (e' s) (e' t), A_mem _ _⟩ from Subtype.ext (hφ' s t _ rfl),
      hH, hr _ _ _ rfl, if_neg (by simp only [hπe]; exact fun h => h.elim (hout s) (hout t))]
    exact Subtype.ext (by simp only [hπe]; exact (hφ s t _ rfl).symm)
  show H (frameBraid colx) = _
  rw [hHr', MonoidHom.comp_apply, hframe φ' hφ', ← MonoidHom.comp_apply, hcomp]

/-- **Exchanged families differ by crossed clasps.**  If `v` is a word of the crossing of the
blocks of legs, the braid of the frame in the opposite order conjugated by it differs from the
braid of the frame by conjugates of twists joining the two families. -/
theorem mem_normalClosure_swappedSites (col : Fin m → LeafSite g m) (col' : Fin n → LeafSite g n)
    {p : Bool} {v : List (Fin (2 * (g + (m + n) + g) - 1) × Bool)}
    (hv : positions v = shiftBy (2 * g) (blockWord p (2 * n) (2 * m))) :
    (frameBraid (besideSites col col'))⁻¹ *
        MulAut.conjNormal (BraidGroup.mk _ (FreeGroup.mk v))
          (frameBraid (swappedSites col col')) ∈
      Subgroup.normalClosure
        {z : ↥(PureBraidGroup (2 * (g + (m + n) + g))) | ∃ a ∈ leafStrands g (m + n) 0 m,
          ∃ b ∈ leafStrands g (m + n) m (m + n), (z : BraidGroup _) = A a b} := by
  let π : Fin (2 * (g + (m + n) + g)) → Fin (2 * (g + (m + n) + g)) := fun j =>
    toPerm _ (BraidGroup.mk _ (FreeGroup.mk v)) j
  have hπ : ∀ j, (π j).val = if j.val < 2 * g then j.val
      else if j.val < 2 * g + 2 * n then j.val + 2 * m
      else if j.val < 2 * g + 2 * n + 2 * m then j.val - 2 * n else j.val :=
    toPerm_blockWord hv (by omega)
  have hmeet : ∀ W : Finset (Fin (2 * (g + (m + n) + g))),
      ((∀ j, 2 * g ≤ j.val → j.val < 2 * g + 2 * n → j ∈ W) ∨
        ∀ j, 2 * g + 2 * n ≤ j.val → j.val < 2 * g + 2 * n + 2 * m → j ∈ W) →
      CrossingsMeet (positions v) (List.ofFn fun j => decide (j ∈ W)) := fun W hW => by
    rw [hv]
    refine crossingsMeet_shiftBy_blockWord p (by simp; omega) ?_
    refine hW.imp ?_ ?_ <;> intro h k hk hk' <;>
      simp [List.getD_eq_getElem?_getD, show k < 2 * (g + (m + n) + g) by omega,
        h ⟨k, by omega⟩ hk hk']
  have swapped_right : ∀ a : Fin n,
      swappedSites col col' ((Fin.castAdd m a).cast (Nat.add_comm n m)) =
        (col' a).move (Fin.cast (Nat.add_comm n m) ∘ Fin.castAdd m) := fun a => by
    simp [swappedSites, besideSites, LeafSite.move_move]
  have swapped_left : ∀ a : Fin m,
      swappedSites col col' ((Fin.natAdd n a).cast (Nat.add_comm n m)) =
        (col a).move (Fin.cast (Nat.add_comm n m) ∘ Fin.natAdd n) := fun a => by
    simp [swappedSites, besideSites, LeafSite.move_move]
  have split : ∀ F : Fin (m + n) → List (ℕ × ℕ), (List.finRange (m + n)).flatMap F =
      ((List.finRange n).flatMap fun a => F ((Fin.castAdd m a).cast (Nat.add_comm n m))) ++
        (List.finRange m).flatMap fun b => F ((Fin.natAdd n b).cast (Nat.add_comm n m)) := by
    intro F
    rw [← flatMap_finRange_add (fun a => F (a.cast (Nat.add_comm n m)))]
    have key : ∀ (M : ℕ) (h : n + m = M) (G : Fin M → List (ℕ × ℕ)),
        (List.finRange M).flatMap G = (List.finRange (n + m)).flatMap fun a => G (a.cast h) := by
      rintro M rfl G
      rfl
    exact key _ (Nat.add_comm n m) F
  refine mem_normalClosure_of_blocks _ _ (fun r hr => ?_) fun r hr => ?_
  · let e : Fin (2 * (g + n + g)) → Fin (2 * (g + (m + n) + g)) := fun s =>
      ⟨if s.val < 2 * g then s.val else s.val + 2 * m, by split_ifs <;> omega⟩
    let e' : Fin (2 * (g + n + g)) → Fin (2 * (g + (m + n) + g)) := fun s =>
      ⟨if s.val < 2 * (g + n) then s.val else s.val + 2 * m, by split_ifs <;> omega⟩
    obtain ⟨φ, -, hφ⟩ := exists_place e fun s t h => by
      simp only [e, Fin.lt_def] at h ⊢
      split_ifs <;> omega
    obtain ⟨r', hr'⟩ := PureBraid.exists_forget (leafStrands g (m + n) n (m + n))
    rw [forget_frameBraid_left col col' e (fun s => rfl) r hr φ hφ]
    refine (forget_conj_frameBraid (W := leafStrands g (m + n) 0 m) (e := e) (e' := e') (π := π)
      (fun _ => rfl) (fun j => ?_) (hmeet _ (Or.inr fun j h h' => ?_)) (fun s t h => ?_)
      (fun s => Fin.ext ?_) (fun s h => ?_) hr hr' (fun ψ hψ => ?_) φ hφ).symm
    · simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and, hπ]
      split_ifs <;> omega
    · simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp only [e', Fin.lt_def] at h ⊢
      split_ifs <;> omega
    · rw [hπ]
      simp only [e, e']
      split_ifs <;> omega
    · simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and, e] at h
      split_ifs at h <;> omega
    · refine forget_frameBraid_of_filter _ col'
        (fun q => if q < 2 * (g + n) then q else q + 2 * m)
        (filter_framePairs _ col' (Fin.cast (Nat.add_comm n m) ∘ Fin.castAdd m) _ swapped_right
          (fun a b => Iff.rfl) (fun a => Or.inl (by simp)) le_rfl
          (fun q hq => if_pos (by omega)) (fun a d hd => ?_) (fun i => ?_) fun F hF => ?_)
        r' hr' e' (fun _ => rfl) ψ hψ
      · simp only [Function.comp_apply, Fin.val_cast, Fin.val_castAdd]
        split_ifs <;> omega
      · split_ifs <;> omega
      · rw [split, List.flatMap_eq_nil_iff (l := List.finRange m).2 fun b _ => hF _ (by simp)
          (by simp), List.append_nil]
        rfl
  · let e : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + n) + g)) := fun s =>
      ⟨if s.val < 2 * (g + m) then s.val else s.val + 2 * n, by split_ifs <;> omega⟩
    let e' : Fin (2 * (g + m + g)) → Fin (2 * (g + (m + n) + g)) := fun s =>
      ⟨if s.val < 2 * g then s.val else s.val + 2 * n, by split_ifs <;> omega⟩
    obtain ⟨φ, -, hφ⟩ := exists_place e fun s t h => by
      simp only [e, Fin.lt_def] at h ⊢
      split_ifs <;> omega
    obtain ⟨r', hr'⟩ := PureBraid.exists_forget (leafStrands g (m + n) 0 n)
    rw [forget_frameBraid_right col col' r hr e (fun s => rfl) φ hφ]
    refine (forget_conj_frameBraid (W := leafStrands g (m + n) m (m + n)) (e := e) (e' := e')
      (π := π) (fun _ => rfl) (fun j => ?_) (hmeet _ (Or.inl fun j h h' => ?_)) (fun s t h => ?_)
      (fun s => Fin.ext ?_) (fun s h => ?_) hr hr' (fun ψ hψ => ?_) φ hφ).symm
    · simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and, hπ]
      split_ifs <;> omega
    · simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · simp only [e', Fin.lt_def] at h ⊢
      split_ifs <;> omega
    · rw [hπ]
      simp only [e, e']
      split_ifs <;> omega
    · simp only [leafStrands, Finset.mem_filter, Finset.mem_univ, true_and, e] at h
      split_ifs at h <;> omega
    · refine forget_frameBraid_of_filter _ col (fun q => if q < 2 * g then q else q + 2 * n)
        (filter_framePairs _ col (Fin.cast (Nat.add_comm n m) ∘ Fin.natAdd n) _ swapped_left
          (fun a b => Fin.natAdd_lt_natAdd_iff n) (fun a => Or.inr (by simp)) (by omega)
          (fun q hq => if_pos hq) (fun a d hd => ?_) (fun i => ?_) fun F hF => ?_)
        r' hr' e' (fun _ => rfl) ψ hψ
      · simp only [Function.comp_apply, Fin.val_cast, Fin.val_natAdd]
        split_ifs <;> omega
      · split_ifs <;> omega
      · rw [split, List.flatMap_eq_nil_iff (l := List.finRange n).2 fun a _ =>
            hF _ (Nat.zero_le _) (by simp), List.nil_append]
        rfl

end FiniteTypeFoundations.CylinderLie

end
