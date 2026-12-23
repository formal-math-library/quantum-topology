import Canon.Bridge.Proofs.ShadowStateSum.RowData
import Mathlib.Data.List.TakeWhile

/-!
# The word of a block of a row

The staples of a pattern are put in from the deepest to the shallowest: each is a minimum left of
the ends that are there between its own, whose right strand is then carried over them, on top
where its layer is the higher one. Restricted to the used arcs of the blocks of the data of a row
this gives the blocks, and so the word, of the used row.

## Main definitions

* `Canon.ShadowRow.stapleWord`: the word of some arcs of a pattern, shallowest first in the list.
* `Canon.ShadowRow.RowData.block`: the blocks of a row.
* `Canon.ShadowRow.RowData.usedWord`: the word of the used part of a row.

## Main results

* `Canon.ShadowRow.RowData.map_stapleEnds`: the ends of a block are its used strands in order.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open Canon.CraneYetter (slotRank)
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A strand carried to the right over a list of ends, on top of those marked. -/
def carryWord (x : TangleEnd κ) : ∀ mid : List (TangleEnd κ × Bool),
    SlicedTangle κ Coupon (x :: mid.map Prod.fst) (mid.map Prod.fst ++ [x])
  | [] => SlicedTangle.id [x]
  | (a, o) :: mid =>
    (((ofGenerator (.crossing x a o)).whiskerRight (mid.map Prod.fst)).copy
        (t' := a :: x :: mid.map Prod.fst) (by simp [Generator.src]) (by simp [Generator.tgt])).comp
      (((carryWord x mid).whiskerLeft [a]).copy (by simp) (by simp))

variable (P : BlockPattern) (colour : Fin 10 → κ)

/-- The number of the slot of an end of an arc, from the left. -/
def endRank (q : Fin 10 × Bool) : ℕ := slotRank (P.endAt q.1 q.2)

/-- An end of an arc as the end of a strand: it points up where the arc leaves. -/
def arcEndOf (q : Fin 10 × Bool) : TangleEnd κ := (colour q.1, q.2)

/-- The left end of an arc. -/
def leftEnd (j : Fin 10) : Fin 10 × Bool :=
  (j, decide (endRank P (j, true) < endRank P (j, false)))

/-- The right end of an arc. -/
def rightEnd (j : Fin 10) : Fin 10 × Bool := (j, !(leftEnd P j).2)

/-- The ends left of an arc. -/
def endsBefore (j : Fin 10) (S : List (Fin 10 × Bool)) : List (Fin 10 × Bool) :=
  S.takeWhile fun q => endRank P q < endRank P (leftEnd P j)

/-- The ends between those of an arc. -/
def endsBetween (j : Fin 10) (S : List (Fin 10 × Bool)) : List (Fin 10 × Bool) :=
  (S.dropWhile fun q => endRank P q < endRank P (leftEnd P j)).takeWhile fun q =>
    endRank P q < endRank P (rightEnd P j)

/-- The ends right of an arc. -/
def endsAfter (j : Fin 10) (S : List (Fin 10 × Bool)) : List (Fin 10 × Bool) :=
  (S.dropWhile fun q => endRank P q < endRank P (leftEnd P j)).dropWhile fun q =>
    endRank P q < endRank P (rightEnd P j)

theorem ends_split (j : Fin 10) (S : List (Fin 10 × Bool)) :
    endsBefore P j S ++ (endsBetween P j S ++ endsAfter P j S) = S := by
  simp [endsBefore, endsBetween, endsAfter, List.takeWhile_append_dropWhile]

/-- The ends with those of one more arc. -/
def insertArc (j : Fin 10) (S : List (Fin 10 × Bool)) : List (Fin 10 × Bool) :=
  endsBefore P j S ++ leftEnd P j :: (endsBetween P j S ++ rightEnd P j :: endsAfter P j S)

/-- The ends of some arcs in order, the arcs put in from the last of the list. -/
def stapleEnds : List (Fin 10) → List (Fin 10 × Bool)
  | [] => []
  | j :: js => insertArc P j (stapleEnds js)

/-- The word that puts in one more arc. -/
def insertWord (j : Fin 10) (S : List (Fin 10 × Bool)) :
    SlicedTangle κ Coupon (S.map (arcEndOf colour)) ((insertArc P j S).map (arcEndOf colour)) :=
  let l := (endsBefore P j S).map (arcEndOf colour)
  let mid := (endsBetween P j S).map fun q =>
    (arcEndOf colour q, decide (P.layer q.1 < P.layer j))
  let r := (endsAfter P j S).map (arcEndOf colour)
  let a := arcEndOf colour (leftEnd P j)
  ((((((ofGenerator (.cup a)).whiskerRight (mid.map Prod.fst)).copy
      (t' := a :: a.flip :: mid.map Prod.fst) (by simp [Generator.src]; rfl)
      (by simp [Generator.tgt])).comp
    (((carryWord a.flip mid).whiskerLeft [a]).copy (by simp) (t' := a :: (mid.map Prod.fst ++
      [a.flip])) (by simp))).whiskerLeft l).whiskerRight r).copy
    (by
      conv_rhs => rw [← ends_split P j S]
      simp [l, r, Function.comp_def])
    (by simp [l, mid, r, a, insertArc, Function.comp_def, arcEndOf, leftEnd, rightEnd, TangleEnd.flip])

/-- The word of some arcs, the shallowest first in the list. -/
def stapleWord : ∀ js : List (Fin 10),
    SlicedTangle κ Coupon [] ((stapleEnds P js).map (arcEndOf colour))
  | [] => SlicedTangle.id []
  | j :: js => (stapleWord js).comp (insertWord P colour j (stapleEnds P js))

section Order

theorem endRank_injective : Function.Injective (endRank P) := fun p q h => by
  have hs : Function.Injective slotRank := by decide
  exact P.bijective_endAt.1 (hs h)

theorem endRank_leftEnd_lt (j : Fin 10) :
    endRank P (leftEnd P j) < endRank P (rightEnd P j) := by
  have hne : endRank P (j, true) ≠ endRank P (j, false) := fun h => by
    simpa using endRank_injective P h
  by_cases h : endRank P (j, true) < endRank P (j, false)
  · simp [leftEnd, rightEnd, h]
  · simp [leftEnd, rightEnd, h]
    omega

theorem mem_insertArc {j : Fin 10} {S : List (Fin 10 × Bool)} {q : Fin 10 × Bool} :
    q ∈ insertArc P j S ↔ q ∈ S ∨ q.1 = j := by
  conv_rhs => rw [← ends_split P j S]
  obtain ⟨i, e⟩ := q
  simp only [insertArc, List.mem_append, List.mem_cons, leftEnd, rightEnd, Prod.mk.injEq]
  cases e <;> cases decide (endRank P (j, true) < endRank P (j, false)) <;> simp <;> tauto

theorem mem_stapleEnds {q : Fin 10 × Bool} :
    ∀ {js : List (Fin 10)}, q ∈ stapleEnds P js ↔ q.1 ∈ js
  | [] => by simp [stapleEnds]
  | j :: js => by
    rw [stapleEnds, mem_insertArc, mem_stapleEnds, List.mem_cons]
    tauto

private theorem pairwise_of_split {α : Type*} (f : α → ℕ) {a b : α} (hab : f a < f b) :
    ∀ {S : List α}, S.Pairwise (fun x y => f x < f y) → (∀ x ∈ S, f x ≠ f a ∧ f x ≠ f b) →
      (S.takeWhile (fun q => f q < f a) ++ a ::
        ((S.dropWhile fun q => f q < f a).takeWhile (fun q => f q < f b) ++
          b :: (S.dropWhile fun q => f q < f a).dropWhile fun q => f q < f b)).Pairwise
        (fun x y => f x < f y) := by
  intro S hS hne
  have key : ∀ (c : α) (L : List α), L.Pairwise (fun x y => f x < f y) →
      ∀ x ∈ L.dropWhile (fun q => f q < f c), f c ≤ f x := by
    intro c L
    induction L with
    | nil => simp
    | cons y L ih =>
      intro hL x hx
      obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 hL
      by_cases hy : f y < f c
      · rw [List.dropWhile_cons_of_pos (by simpa using hy)] at hx
        exact ih h₂ x hx
      · rw [List.dropWhile_cons_of_neg (by simpa using hy)] at hx
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · have := h₁ x hx; omega
  set L₁ := S.takeWhile fun q => f q < f a
  set D := S.dropWhile fun q => f q < f a
  have hD : D.Pairwise fun x y => f x < f y := hS.sublist (List.dropWhile_sublist _)
  have h1 : ∀ x ∈ L₁, f x < f a := fun x hx => by simpa using List.mem_takeWhile_imp hx
  have h2 : ∀ x ∈ D, f a < f x := fun x hx =>
    (key a S hS x hx).lt_of_ne (hne x ((List.dropWhile_sublist _).subset hx)).1.symm
  set L₂ := D.takeWhile fun q => f q < f b
  set L₃ := D.dropWhile fun q => f q < f b
  have h3 : ∀ x ∈ L₂, f x < f b := fun x hx => by simpa using List.mem_takeWhile_imp hx
  have h4 : ∀ x ∈ L₃, f b < f x := fun x hx => (key b D hD x hx).lt_of_ne
    (hne x ((List.dropWhile_sublist _).subset ((List.dropWhile_sublist _).subset hx))).2.symm
  have h5 : ∀ x ∈ L₂, f a < f x := fun x hx => h2 x ((List.takeWhile_sublist _).subset hx)
  simp only [List.pairwise_append, List.pairwise_cons, List.mem_cons, List.mem_append]
  refine ⟨hS.sublist (List.takeWhile_sublist _), ⟨?_, hD.sublist (List.takeWhile_sublist _),
    ⟨h4, hD.sublist (List.dropWhile_sublist _)⟩, ?_⟩, ?_⟩
  · rintro x (hx | rfl | hx)
    · exact h5 x hx
    · exact hab
    · exact hab.trans (h4 x hx)
  · rintro x hx y (rfl | hy)
    · exact h3 x hx
    · exact (h3 x hx).trans (h4 y hy)
  · rintro x hx y (rfl | hy | rfl | hy)
    · exact h1 x hx
    · exact (h1 x hx).trans (h5 y hy)
    · exact (h1 x hx).trans hab
    · exact (h1 x hx).trans (hab.trans (h4 y hy))

theorem pairwise_stapleEnds : ∀ {js : List (Fin 10)}, js.Nodup →
    (stapleEnds P js).Pairwise fun x y => endRank P x < endRank P y
  | [], _ => List.Pairwise.nil
  | j :: js, h => by
    obtain ⟨hj, h⟩ := List.nodup_cons.1 h
    refine pairwise_of_split (endRank P) (endRank_leftEnd_lt P j) (pairwise_stapleEnds h)
      fun x hx => ⟨fun e => hj ?_, fun e => hj ?_⟩ <;>
      simpa [endRank_injective P e, leftEnd, rightEnd] using (mem_stapleEnds P).1 hx

end Order

namespace RowData

variable {ν σ τ : Type} (R : RowData ν σ τ) (ξ : ν)

/-- The used arcs of a block, the shallowest first. -/
def arcOrder : List (Fin 10) :=
  ((List.finRange 10).filter (· ∈ R.usedArcs ξ)).mergeSort fun i j =>
    decide ((R.pattern ξ).rank i ≤ (R.pattern ξ).rank j)

/-- The used strands of a block, from the left. -/
def usedSlots : List (Fin 5 × Fin 4) :=
  ((List.finRange 5).filter (· ∈ R.fingers ξ)).flatMap fun k =>
    (R.sideSlots (R.side ξ k)).map fun m => (k, m)

theorem mem_arcOrder {j : Fin 10} : j ∈ R.arcOrder ξ ↔ j ∈ R.usedArcs ξ := by
  simp [arcOrder]

theorem nodup_arcOrder : (R.arcOrder ξ).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 ((List.nodup_finRange 10).filter _)

/-- **The ends of a block are its used strands in order.** -/
theorem map_stapleEnds :
    (stapleEnds (R.pattern ξ) (R.arcOrder ξ)).map (fun q => (R.pattern ξ).endAt q.1 q.2) =
      R.usedSlots ξ := by
  refine List.Perm.eq_of_pairwise (le := fun p q => slotRank p < slotRank q)
    (fun p q _ _ h h' => absurd h' (by omega))
    (List.pairwise_map.2 (pairwise_stapleEnds _ (R.nodup_arcOrder ξ))) ?_ ?_
  · simp only [usedSlots, List.flatMap_def, List.pairwise_flatten, List.pairwise_map]
    refine ⟨?_, ?_⟩
    · intro _ hL
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hL
      refine List.pairwise_map.2 ((List.pairwise_lt_finRange 4).sublist List.filter_sublist |>.imp
        fun {a b} h => ?_)
      simp only [slotRank]
      omega
    · refine ((List.pairwise_lt_finRange 5).sublist List.filter_sublist).imp fun {a b} h => ?_
      intro p hp q hq
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨n, -, rfl⟩ := List.mem_map.1 hq
      simp only [slotRank]
      omega
  · refine (List.perm_ext_iff_of_nodup ?_ ?_).2 fun p => ?_
    · exact List.Nodup.map (R.pattern ξ).bijective_endAt.1
        ((pairwise_stapleEnds _ (R.nodup_arcOrder ξ)).imp fun {a b} h (e : a = b) =>
          absurd (e ▸ h) (lt_irrefl _))
    · refine List.nodup_flatMap.2 ⟨fun k _ => ((List.nodup_finRange 4).filter _).map
        fun a b h => (Prod.mk.inj h).2, ?_⟩
      refine (List.nodup_finRange 5).filter _ |>.imp fun {a b} hab => ?_
      intro p hp hq
      obtain ⟨m, -, rfl⟩ := List.mem_map.1 hp
      obtain ⟨n, -, e⟩ := List.mem_map.1 hq
      exact hab (Prod.mk.inj e).1.symm
    · have hu : p ∈ R.usedSlots ξ ↔ R.IsUsedAt ξ p := by
        obtain ⟨k, m⟩ := p
        simp [usedSlots, sideSlots, IsUsedAt]
      rw [hu]
      simp only [List.mem_map, mem_stapleEnds, mem_arcOrder]
      constructor
      · rintro ⟨⟨j, e⟩, h, rfl⟩
        exact (R.mem_usedArcs_iff ξ j e).1 h
      · intro h
        obtain ⟨⟨j, e⟩, rfl⟩ := (R.pattern ξ).bijective_endAt.2 p
        exact ⟨(j, e), (R.mem_usedArcs_iff ξ j e).2 h, rfl⟩

/-- The ends of a block are the bundles at its sides. -/
theorem map_arcEndOf_stapleEnds :
    (stapleEnds (R.pattern ξ) (R.arcOrder ξ)).map (arcEndOf (R.arcLabel ξ)) =
      (R.blockSides ξ).flatMap (sideEnds R.ends) := by
  have h : (R.blockSides ξ).flatMap (sideEnds R.ends) = (R.usedSlots ξ).map fun p =>
      (R.label (pairSlot (R.side ξ p.1) p.2), pairDir R.dir (R.side ξ p.1) p.2) := by
    simp only [blockSides, usedSlots, List.flatMap_map, List.map_flatMap, List.map_map,
      sideEnds_eq]
    rfl
  rw [h, ← R.map_stapleEnds ξ, List.map_map]
  refine List.map_congr_left fun q hq => ?_
  have hj : q.1 ∈ R.usedArcs ξ := (R.mem_arcOrder ξ).1 ((mem_stapleEnds _).1 hq)
  have hd := (R.mem_usedArcs_iff ξ q.1 q.2).1 hj
  exact Prod.ext (R.label_endAt hj q.2).symm (R.pairDir_endAt ξ q.1 q.2 hd.1 hd.2).symm

/-- The word of a block: its used arcs. -/
def block (ξ : ν) :
    SlicedTangle τ (NoCoupon τ) [] ((R.blockSides ξ).flatMap (sideEnds R.ends)) :=
  (stapleWord (R.pattern ξ) (R.arcLabel ξ) (R.arcOrder ξ)).copy rfl (R.map_arcEndOf_stapleEnds ξ)

variable [Fintype ν] [Fintype σ] [DecidableEq σ] {Coupon : List (TangleEnd κ) →
  List (TangleEnd κ) → Type v}

/-- The word of the used part of a row: the colour of a component by `ec`, of a meridian by
`dc`. -/
def usedWord (ec : τ → κ) (dc : σ → κ) : SlicedTangle κ Coupon [] [] :=
  word (newEnds R.ends ec) R.blockSides (newBlock R.ends R.blockSides ec R.block) dc
    R.blockRow_perm_capRow

end RowData

end Canon.ShadowRow
