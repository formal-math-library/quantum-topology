/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.Pachner.Away.Tags
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sets

/-!
# Starring at a prescribed vertex

Starring a face of positive dimension away from `o` is a chain of moves avoiding `o` that keeps
the names of all old vertices and gives the new one the prescribed name. The chain of moves and
renamings from the library is run on the complex with tags, which no renaming can permute.

* `DefectTQFT.Away.exists_tagging`: tags exist.
* `DefectTQFT.Away.moves_exchange_singleton`: the chain.
* `DefectTQFT.Away.carries_exchange_singleton`: it carries cycles as the starring does.
-/

open Finset

namespace DefectTQFT.Away

variable {V : Type*} [DecidableEq V] [Infinite V] {o : V} {D : ℕ} {K : Set (Finset V)}

/-- Tags exist at the vertices and at the faces through `o`, avoiding a given vertex and not
containing a given face of positive dimension away from `o`. -/
theorem exists_tagging (hK : Pachner.IsFiniteComplex K) (ho : {o} ∈ K) {B : Finset V}
    (hB : 2 ≤ B.card) (hoB : insert o B ∉ K) {a : V} (ha : ∀ t ∈ K, a ∉ t) :
    ∃ (S : Finset V) (ι : Type) (_ : Finite ι) (T : Tagging o D K S ι),
      (∀ x ∈ S, {x} ∈ K) ∧ (∀ j, ¬B ⊆ T.core j) ∧ (∀ j, a ∉ T.extra j) ∧
        ∀ t ∈ K, ¬B ⊆ t → ∃ j, t ⊆ T.core j := by
  classical
  obtain ⟨U, hU⟩ := hK.bounded
  set S := U.filter fun x => {x} ∈ K with hSdef
  have hS : ∀ t ∈ K, t ⊆ S := fun t ht x hx => mem_filter.2
    ⟨hU t ht hx, hK.mem_of_subset ht (singleton_subset_iff.2 hx)⟩
  have haS : a ∉ S := fun h => ha _ (mem_filter.1 h).2 (mem_singleton_self a)
  set P := S.powerset.filter (fun X => X ∈ K ∧ ¬B ⊆ X)
  have hPK : ∀ p ∈ P, p ∈ K ∧ ¬B ⊆ p := fun p hp => (mem_filter.1 hp).2
  have hmemP : ∀ t ∈ K, ¬B ⊆ t → t ∈ P := fun t ht hBt =>
    mem_filter.2 ⟨mem_powerset.2 (hS t ht), ht, hBt⟩
  have hoP : ∀ t ∈ K, o ∈ t → t ∈ P := fun t ht hot =>
    hmemP t ht fun hs => hoB (hK.mem_of_subset ht (insert_subset hot hs))
  set e := Fintype.equivFin ({p // p ∈ P} × Bool)
  set N := S.card + D + 2 with hN
  obtain ⟨F, hFS, hFd, hFc⟩ := exists_disjoint_family (insert a S)
    fun j : Fin (Fintype.card ({p // p ∈ P} × Bool)) => N * ((j : ℕ) + 1)
  have hbig : ∀ j, N ≤ (F j).card := fun j => by
    rw [hFc]
    exact Nat.le_mul_of_pos_right N (Nat.succ_pos _)
  have hFSd : ∀ j, Disjoint (F j) S := fun j => (hFS j).mono_right (subset_insert a S)
  have hcoreS : ∀ j, ((e.symm j).1 : Finset V) ⊆ S := fun j => hS _ (hPK _ (e.symm j).1.2).1
  let T : Tagging o D K S (Fin (Fintype.card ({p // p ∈ P} × Bool))) :=
    { core := fun j => (e.symm j).1
      extra := F
      isFiniteComplex := hK
      subset := hS
      apex_mem := ho
      core_mem := fun j => (hPK _ (e.symm j).1.2).1
      disjoint_extra := hFSd
      pairwiseDisjoint := hFd
      card_lt := fun j => by
        have := hbig j
        omega
      card_base_lt := fun j => by
        have := hbig j
        omega
      card_injective := ?_
      separated := ?_
      exists_core := ?_ }
  · exact ⟨S, _, inferInstance, T, fun x hx => (mem_filter.1 hx).2,
      fun j => (hPK _ (e.symm j).1.2).2,
      fun j h => disjoint_left.1 (hFS j) h (mem_insert_self a S),
      fun t ht hBt => ⟨e (⟨t, hmemP t ht hBt⟩, true), by simp [T]⟩⟩
  · intro i j hij
    simp only [card_union_of_disjoint ((hFSd i).mono_right (hcoreS i)).symm,
      card_union_of_disjoint ((hFSd j).mono_right (hcoreS j)).symm, hFc] at hij
    have key : ∀ {a b m n : ℕ}, a < N → b < N → a + N * m = b + N * n → m = n := by
      intro a b m n ha hb he
      have := congrArg (· / N) he
      simpa [Nat.add_mul_div_left _ _ (by omega : 0 < N), Nat.div_eq_of_lt ha,
        Nat.div_eq_of_lt hb] using this
    have hi := card_le_card (hcoreS i)
    have hj := card_le_card (hcoreS j)
    have := key (m := (i : ℕ) + 1) (n := (j : ℕ) + 1) (by omega) (by omega) hij
    exact Fin.ext (by omega)
  · intro x hx
    have hp : ({x} : Finset V) ∈ P := hmemP _ (mem_filter.1 hx).2 fun hs => by
      have := card_le_card hs
      rw [card_singleton] at this
      omega
    refine ⟨e (⟨_, hp⟩, true), e (⟨_, hp⟩, false), ?_⟩
    simp only [Equiv.symm_apply_apply]
    rw [← union_inter_distrib_left,
      disjoint_iff_inter_eq_empty.1 (hFd (fun h => by simpa using e.injective h)), union_empty]
  · intro t ht hot
    exact ⟨e (⟨t, hoP t ht hot⟩, true), by simp⟩

/-- Starring a face of positive dimension away from `o`, with a sphere as its link, is a chain of
moves avoiding `o`; the old vertices keep their names, the new one has the given name, and the
faces off the star of the face are kept throughout. -/
theorem moves_exchange_singleton (hK : Pachner.IsFiniteComplex K) (ho : {o} ∈ K)
    {B : Finset V} (hB : 2 ≤ B.card) (hBK : B ∈ K) (hoB : insert o B ∉ K) (hcard : B.card ≤ D)
    (hsph : Pachner.IsSphere (D - B.card) (Pachner.link K B)) {a : V} (ha : ∀ t ∈ K, a ∉ t) :
    KeepingMoves o D {t | t ∈ K ∧ ¬B ⊆ t} K (Pachner.exchange K B {a}) := by
  classical
  obtain ⟨S, ι, _, T, hSK, hBcore, haF, hcov⟩ := exists_tagging (D := D) hK ho hB hoB ha
  have hBne : B.Nonempty := card_pos.1 (by omega)
  have hBS := T.subset B hBK
  have hBtag : ∀ j, ¬B ⊆ T.tag j := fun j hs => hBcore j fun x hx =>
    (mem_union.1 (hs hx)).resolve_right fun h => disjoint_left.1 (T.disjoint_extra j) h (hBS hx)
  have haS : a ∉ S := fun h => ha _ (hSK a h) (mem_singleton_self a)
  have haglued : ∀ t ∈ T.glued, a ∉ t := by
    rintro t (ht | ⟨j, hj⟩) hat
    · exact ha t ht hat
    · exact (mem_union.1 (hj hat)).elim (ha _ (T.core_mem j)) (haF j)
  have hlink : Pachner.link T.glued B = Pachner.link K B := by
    ext t
    exact and_congr_right fun _ =>
      ⟨fun h => h.resolve_right fun ⟨j, hj⟩ => hBtag j (subset_union_left.trans hj), Or.inl⟩
  have hchain : Pachner.Chain (some D) T.glued (Pachner.exchange T.glued B {a}) := by
    refine (Pachner.IsJoinLink.of_isSphere_link T.isFiniteComplex_glued hBne hcard).chain
      (hlink ▸ hsph) haglued ?_
    simpa using fun h => ha B hBK h
  obtain ⟨K', π, hmoves, hπ⟩ := hchain.exists_moves_rename
  obtain ⟨hkeeps, hm⟩ := T.keeps_glued.moves hmoves
  rw [T.trimmed_glued] at hm
  replace hm := hm.mono (C' := {t | t ∈ K ∧ ¬B ⊆ t}) fun t ht => hcov t ht.1 ht.2
  -- the faces outside the tags after starring
  have hstar : ∀ t ∈ Pachner.exchange T.glued B {a},
      t ⊆ insert a S ∨ ∃ j, t ⊆ T.tag j := by
    rintro t ⟨-, (ht | hj) | hm | ⟨j, hj⟩⟩
    · exact Or.inl ((T.subset t ht).trans (subset_insert a S))
    · exact Or.inr hj
    · refine Or.inl fun x hx => ?_
      rcases eq_or_ne x a with rfl | hxa
      · exact mem_insert_self _ S
      · exact mem_insert_of_mem (T.subset _ hm
          (mem_union_right _ (mem_sdiff.2 ⟨hx, by simpa using hxa⟩)))
    · exact absurd (subset_union_left.trans hj) (hBtag j)
  have hfix : ∀ j, (T.tag j).image π = T.tag j := by
    refine hkeeps.image_eq (fun j => ?_) fun t ht => ?_
    · rw [← hπ]
      exact ⟨hBtag j, Or.inl (Or.inr ⟨j, subset_rfl⟩)⟩
    · rw [← hπ] at ht
      exact (hstar t ht).imp (fun h => (card_le_card h).trans (card_insert_le a S)) id
  have hπS : ∀ x ∈ S, π x = x := by
    intro x hx
    obtain ⟨i, j, hij⟩ := T.separated x hx
    have := congrArg (fun s => Finset.image π s) hij
    simp only [image_inter _ _ π.injective, image_singleton] at this
    rw [← Tagging.tag, ← Tagging.tag] at this
    rw [hfix i, hfix j] at this
    exact (singleton_injective (hij.symm.trans this)).symm
  have hπF : ∀ j, (T.extra j).image π = T.extra j := by
    intro j
    have hSfix : S.image π = S := by
      rw [image_congr (g := id) hπS, image_id]
    rw [← T.tag_sdiff j, image_sdiff _ _ π.injective, hfix j, hSfix]
  have htrim : T.trimmed (Pachner.exchange T.glued B {a}) = Pachner.exchange K B {a} := by
    ext t
    constructor
    · rintro ⟨⟨hBt, (ht | ⟨j, hj⟩) | hm | ⟨j, hj⟩⟩, hd⟩
      · exact ⟨hBt, Or.inl ht⟩
      · exact ⟨hBt, Or.inl (hK.mem_of_subset (T.core_mem j) (T.subset_core hj (hd j)))⟩
      · exact ⟨hBt, Or.inr hm⟩
      · exact absurd (subset_union_left.trans hj) (hBtag j)
    · rintro ⟨hBt, hm⟩
      refine ⟨⟨hBt, hm.imp Or.inl Or.inl⟩, fun j => ?_⟩
      rw [disjoint_left]
      intro x hx hxj
      rcases eq_or_ne x a with rfl | hxa
      · exact haF j hxj
      · exact hm.elim (fun h => disjoint_left.1 (T.disjoint_of_mem h j) hx hxj) fun h =>
          disjoint_left.1 (T.disjoint_of_mem h j)
            (mem_union_right _ (mem_sdiff.2 ⟨hx, by simpa using hxa⟩)) hxj
  have hπR : Pachner.rename π (T.trimmed K') = Pachner.exchange K B {a} := by
    rw [← htrim, hπ]
    ext t
    constructor
    · rintro ⟨s, ⟨hs, hd⟩, rfl⟩
      refine ⟨⟨s, hs, rfl⟩, fun j => ?_⟩
      rw [← hπF j, disjoint_image π.injective]
      exact hd j
    · rintro ⟨⟨s, hs, rfl⟩, hd⟩
      refine ⟨s, ⟨hs, fun j => ?_⟩, rfl⟩
      rw [← disjoint_image π.injective, hπF j]
      exact hd j
  -- only the new vertex can be misnamed
  obtain ⟨s, hs, hsa⟩ : ∃ s ∈ T.trimmed K', s.image π = {a} := by
    have : {a} ∈ Pachner.exchange K B {a} := by
      refine ⟨fun h => ?_, Or.inr (by rwa [sdiff_self, bot_eq_empty, union_empty])⟩
      have := card_le_card h
      rw [card_singleton] at this
      omega
    rw [← hπR] at this
    exact this
  obtain ⟨u, rfl⟩ : ∃ u, s = {u} :=
    card_eq_one.1 (by rw [← card_image_of_injective s π.injective, hsa, card_singleton])
  have hu : π u = a := by simpa using hsa
  have huS : u ∉ S := fun h => haS (by rwa [← hu, hπS u h])
  have hoS : o ∈ S := T.subset _ ho (mem_singleton_self o)
  have hKfix : Pachner.rename (Equiv.swap u a) K = K := by
    rw [Pachner.rename_congr hK (g := id) fun x hx => ?_, Pachner.rename_id]
    have hxS : x ∈ S := T.subset _ hx (mem_singleton_self x)
    exact Equiv.swap_apply_of_ne_of_ne (fun e => huS (e ▸ hxS)) fun e => haS (e ▸ hxS)
  have h' := hm.rename (Equiv.swap u a)
  have hCfix : Pachner.rename (Equiv.swap u a) {t | t ∈ K ∧ ¬B ⊆ t} = {t | t ∈ K ∧ ¬B ⊆ t} := by
    refine Set.image_congr (g := id) (fun t ht => ?_) |>.trans (Set.image_id _)
    refine (image_congr fun x hx => ?_).trans image_id
    exact Equiv.swap_apply_of_ne_of_ne (fun e => huS (e ▸ T.subset t ht.1 hx))
      fun e => haS (e ▸ T.subset t ht.1 hx)
  have hou : o ≠ u := fun e => huS (e ▸ hoS)
  have hoa : o ≠ a := fun e => haS (e ▸ hoS)
  rw [hCfix, hKfix, Equiv.swap_apply_of_ne_of_ne hou hoa,
    Pachner.rename_congr (hm.moves.isFiniteComplex hK) (g := π) fun x hx => ?_, hπR] at h'
  · exact h'
  · have hx' : {π x} ∈ Pachner.exchange K B {a} := by
      rw [← hπR]
      exact ⟨{x}, hx, image_singleton π x⟩
    rcases eq_or_ne (π x) a with hxa | hxa
    · obtain rfl : x = u := π.injective (hxa.trans hu.symm)
      rw [Equiv.swap_apply_left, hu]
    · have hxK : {π x} ∈ K := hx'.2.elim id fun h => hK.mem_of_subset h
        (singleton_subset_iff.2 (mem_union_right _ (mem_sdiff.2
          ⟨mem_singleton_self _, by simpa using hxa⟩)))
      have hπxS : π x ∈ S := T.subset _ hxK (mem_singleton_self _)
      have hxx : π x = x := π.injective (hπS _ hπxS)
      rw [hxx] at hπxS hxa
      have hxu : x ≠ u := fun e => huS (e ▸ hπxS)
      rw [hxx, Equiv.swap_apply_of_ne_of_ne hxu hxa]

/-- Starring a face of positive dimension away from `o` is carried by moves, cycles included. -/
theorem carries_exchange_singleton {d : ℕ} (hK : Pachner.IsFiniteComplex K) (ho : {o} ∈ K)
    {B : Finset V} (hB : 2 ≤ B.card) (hBK : B ∈ K) (hoB : insert o B ∉ K)
    (hcard : B.card ≤ d + 1) (hsph : Pachner.IsSphere (d + 1 - B.card) (Pachner.link K B))
    {a : V} (ha : ∀ t ∈ K, a ∉ t) : Carries o d K (Pachner.exchange K B {a}) B {a} := by
  have h := moves_exchange_singleton hK ho hB hBK hoB hcard hsph ha
  have key : ∀ {ω ω' : (Fin (d + 1) → V) → ℤ}, IsTopCycle d K ω →
      IsTopCycle d (Pachner.exchange K B {a}) ω' →
      (∀ g, univ.image g ∈ {t | t ∈ K ∧ ¬B ⊆ t} → ω' g = ω g) → Agree B {a} ω ω' := by
    intro ω ω' hω hω' heq g hBg hag
    by_cases hg : univ.image g ∈ K
    · exact heq g ⟨hg, hBg⟩
    rw [show ω g = 0 from by_contra fun e => hg (hω.mem_of_ne_zero g e).2]
    by_contra hne
    refine hg ((hω'.mem_of_ne_zero g hne).2.2.elim id fun hm => hK.mem_of_subset hm fun x hx => ?_)
    exact mem_union_right _ (mem_sdiff.2 ⟨hx, fun hxa =>
      hag (singleton_subset_iff.2 (mem_singleton.1 hxa ▸ hx))⟩)
  constructor
  · intro ω hω
    obtain ⟨ω', hmoves, hω', heq⟩ := h.exists_signedMoves hω
    exact ⟨ω', hω', key hω hω' heq, hmoves⟩
  · intro ω' hω'
    obtain ⟨ω, hmoves, hω, heq⟩ := h.symm.exists_signedMoves hω'
    exact ⟨ω, hω, key hω hω' fun g hg => (heq g hg).symm, hmoves.symm⟩

end DefectTQFT.Away
