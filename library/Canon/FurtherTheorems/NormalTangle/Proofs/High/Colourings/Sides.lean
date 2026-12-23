/-
Colourings of framed tangles side by side.
-/
import Canon.FurtherTheorems.NormalTangle.Proofs.High.Colourings.Pieces
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Sides

/-!
# Colourings of framed tangles side by side

A colouring of two framed tangles side by side is a pair of colourings.

## Main results

* `FieldTheoryResults.FramedCurves.numColourings_of_isBeside`
-/

open Matrix hiding row
open Set Topology Function InnerProductSpace FurtherNotions.SpinReduction
open FurtherTheorems FurtherTheorems.FramedCurves

noncomputable section

namespace FieldTheoryResults.FramedCurves

variable {k : ℕ} {a b c d : List Bool} {L : FramedCurves k (a ++ c) (b ++ d)}
  {M : FramedCurves k a b} {N : FramedCurves k c d} {S : Type*} [MulAction ℤˣ S]

theorem keepsBases_left (h : L.IsBeside M N) : KeepsBases id M L where
  continuous := continuous_id
  mem x hx _ := ((h.mem_iff.2 x).1).2 (.inl hx)
  height_mem _ _ hx := hx
  frameAt_eq x hx _ := (h.mem_iff.2 x).2.1 hx

theorem keepsBases_right (h : L.IsBeside M N) : KeepsBases id N L where
  continuous := continuous_id
  mem x hx _ := ((h.mem_iff.2 x).1).2 (.inr hx)
  height_mem _ _ hx := hx
  frameAt_eq x hx _ := (h.mem_iff.2 x).2.2 hx

/-- The rows are appended. -/
theorem isRow_append (h : L.IsBeside M N) {t : ℝ} {w w' : List Bool} {l : List (lifts M)}
    {l' : List (lifts N)} (hl : IsRow M t w l) (hl' : IsRow N t w' l') :
    IsRow L t (w ++ w') (l.map (keepsBases_left h).map ++ l'.map (keepsBases_right h).map) where
  map_eq := by
    rw [List.map_append, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ (· ++ ·) hl.map_eq hl'.map_eq
  pairwise := by
    refine List.pairwise_append.2 ⟨List.pairwise_map.2 hl.pairwise,
      List.pairwise_map.2 hl'.pairwise, fun y hy z hz => ?_⟩
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hz
    exact h.mem_iff.1 _ y.2.1 _ z.2.1
  mem_iff x hx := by
    constructor
    · intro ht
      rcases (h.mem_iff.2 x).1.1 hx with hx | hx
      · obtain ⟨y, hy, e⟩ := (hl.mem_iff x hx).1 ht
        exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem hy), e⟩
      · obtain ⟨y, hy, e⟩ := (hl'.mem_iff x hx).1 ht
        exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hy), e⟩
    · rintro ⟨y, hy, rfl⟩
      rcases List.mem_append.1 hy with hy | hy <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      · exact (hl.mem_iff _ z.2.1).2 ⟨z, hz, rfl⟩
      · exact (hl'.mem_iff _ z.2.1).2 ⟨z, hz, rfl⟩

/-- A pair of colourings. -/
theorem existsUnique_colouring_of_isBeside (h : L.IsBeside M N) (C : Colouring M S)
    (D : Colouring N S) :
    ∃! E : Colouring L S, (keepsBases_left h).pull E = C ∧ (keepsBases_right h).pull E = D := by
  refine existsUnique_colouring_of_pieces _ _ (fun z => ?_)
    (fun y y' e => congrArg C.colour (Subtype.ext (Subtype.ext_iff.1 e :)))
    (fun y y' e => congrArg D.colour (Subtype.ext (Subtype.ext_iff.1 e :))) fun y y' e => ?_
  · have h1 := (h.mem_iff.2 z.1.1)
    rcases h1.1.1 z.2.1 with hz | hz
    · exact .inl ⟨⟨z.1, hz, z.2.2.1, by rw [← h1.2.1 hz]; exact z.2.2.2⟩, rfl⟩
    · exact .inr ⟨⟨z.1, hz, z.2.2.1, by rw [← h1.2.2 hz]; exact z.2.2.2⟩, rfl⟩
  · have h1 : y.1.1 = y'.1.1 := congrArg (fun z : lifts L => z.1.1) e
    have h2 := h.mem_iff.1 _ y.2.1 _ y'.2.1
    rw [h1] at h2
    exact absurd h2 (lt_irrefl _)

/-- **Tangles side by side.** -/
theorem numColourings_of_isBeside (h : L.IsBeside M N) {x x' y y' : List S}
    (hx : x.length = a.length) (hy : y.length = b.length) :
    numColourings L (x ++ x') (y ++ y') = numColourings M x y * numColourings N x' y' := by
  have hb : bottom L = _ := (isRow_bottom L).eq (isRow_append h (isRow_bottom M) (isRow_bottom N))
  have ht : top L = _ := (isRow_top L).eq (isRow_append h (isRow_top M) (isRow_top N))
  have h1 : ∀ E : Colouring L S,
      ((bottom L).map E.colour = x ++ x' ∧ (top L).map E.colour = y ++ y') ↔
      ((bottom M).map ((keepsBases_left h).pull E).colour = x ∧
        (top M).map ((keepsBases_left h).pull E).colour = y) ∧
      (bottom N).map ((keepsBases_right h).pull E).colour = x' ∧
        (top N).map ((keepsBases_right h).pull E).colour = y' := fun E => by
    rw [hb, ht, List.map_append, List.map_append, List.map_map, List.map_map, List.map_map,
      List.map_map, and_and_and_comm]
    refine and_congr ⟨fun e => List.append_inj e ?_, fun e => congrArg₂ (· ++ ·) e.1 e.2⟩
      ⟨fun e => List.append_inj e ?_, fun e => congrArg₂ (· ++ ·) e.1 e.2⟩
    · rw [List.length_map, (isRow_bottom M).length_eq, hx]
    · rw [List.length_map, (isRow_top M).length_eq, hy]
  rw [numColourings, numColourings, numColourings, ← Nat.card_prod]
  refine Nat.card_congr (Equiv.ofBijective
    (fun E => (⟨(keepsBases_left h).pull E.1, ((h1 E.1).1 E.2).1⟩,
      ⟨(keepsBases_right h).pull E.1, ((h1 E.1).1 E.2).2⟩))
    ⟨fun E E' e => ?_, fun ⟨C, D⟩ => ?_⟩)
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact Subtype.ext ((existsUnique_colouring_of_isBeside h _ _).unique
      ⟨congrArg Subtype.val e1, congrArg Subtype.val e2⟩ ⟨rfl, rfl⟩)
  · obtain ⟨E, ⟨hC, hD⟩, -⟩ := existsUnique_colouring_of_isBeside h C.1 D.1
    exact ⟨⟨E, (h1 E).2 (by rw [hC, hD]; exact ⟨C.2, D.2⟩)⟩,
      Prod.ext (Subtype.ext hC) (Subtype.ext hD)⟩

end FieldTheoryResults.FramedCurves
