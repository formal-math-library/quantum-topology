import Canon.Bridge.Proofs.ShadowStateSum.Traced.BlockSlices

/-!
# The slices of a staple word

The word of some arcs of a pattern sees only the ends and layers of these arcs, new colours give
the word of the composed colours, and it has no maxima.

## Main results

* `Canon.ShadowRow.slices_stapleWord_congr`, `Canon.ShadowRow.colourStrands_stapleWord`;
* `Canon.ShadowRow.gen_ne_cap_of_mem_stapleWord`, `Canon.ShadowRow.gen_ne_cap_of_mem_blocks`.
-/

noncomputable section

namespace Canon.ShadowRow

open SlicedTangle
open Geometry.SimplicialComplex.ShadowPicture (BlockPattern)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The first crossing of a carried strand and the rest. -/
theorem slices_carryWord_cons (x a : TangleEnd κ) (o : Bool) (mid : List (TangleEnd κ × Bool)) :
    (carryWord (Coupon := Coupon) x ((a, o) :: mid)).slices =
      ⟨[], .crossing x a o, mid.map Prod.fst⟩ ::
        (carryWord (Coupon := Coupon) x mid).slices.map (Slice.whisker · [a] []) := by
  simp [carryWord, ofGenerator, SlicedTangle.copy, SlicedTangle.comp, SlicedTangle.whiskerRight,
    SlicedTangle.whiskerLeft, Slice.whisker]

/-- The same strand over the same ends. -/
theorem slices_carryWord_congr {x x' : TangleEnd κ} {mid mid' : List (TangleEnd κ × Bool)}
    (hx : x = x') (hm : mid = mid') :
    (carryWord (Coupon := Coupon) x mid).slices = (carryWord (Coupon := Coupon) x' mid').slices := by
  subst hx hm
  rfl

section Congr

variable {P P' : BlockPattern} {js : List (Fin 10)}
  (h : ∀ j ∈ js, ∀ e, P'.endAt j e = P.endAt j e)
include h

theorem endRank_congr {q : Fin 10 × Bool} (hq : q.1 ∈ js) : endRank P' q = endRank P q := by
  simp [endRank, h q.1 hq]

theorem leftEnd_congr {j : Fin 10} (hj : j ∈ js) : leftEnd P' j = leftEnd P j := by
  rw [leftEnd, leftEnd, endRank_congr h (q := (j, true)) hj,
    endRank_congr h (q := (j, false)) hj]

theorem rightEnd_congr {j : Fin 10} (hj : j ∈ js) : rightEnd P' j = rightEnd P j := by
  simp [rightEnd, leftEnd_congr h hj]

/-- The three parts of some ends see only the ends of their arcs. -/
theorem endsSplit_congr {j : Fin 10} (hj : j ∈ js) {S : List (Fin 10 × Bool)}
    (hS : ∀ q ∈ S, q.1 ∈ js) :
    endsBefore P' j S = endsBefore P j S ∧ endsBetween P' j S = endsBetween P j S ∧
      endsAfter P' j S = endsAfter P j S := by
  have tw : ∀ (f g : Fin 10 × Bool → Bool) (T : List (Fin 10 × Bool)),
      (∀ q ∈ T, f q = g q) → T.takeWhile f = T.takeWhile g ∧ T.dropWhile f = T.dropWhile g := by
    intro f g T
    induction T with
    | nil => simp
    | cons a T ih =>
      intro hfg
      have ha := hfg a List.mem_cons_self
      obtain ⟨e₁, e₂⟩ := ih fun q hq => hfg q (List.mem_cons_of_mem _ hq)
      cases hg : g a <;> simp [ha, hg, e₁, e₂]
  simp only [endsBefore, endsBetween, endsAfter, leftEnd_congr h hj, rightEnd_congr h hj]
  have hl : endRank P' (leftEnd P j) = endRank P (leftEnd P j) := endRank_congr h hj
  have hr : endRank P' (rightEnd P j) = endRank P (rightEnd P j) := endRank_congr h hj
  obtain ⟨e₁, e₂⟩ := tw (fun q => decide (endRank P' q < endRank P' (leftEnd P j)))
    (fun q => decide (endRank P q < endRank P (leftEnd P j))) S fun q hq => by
      rw [endRank_congr h (hS q hq), hl]
  rw [e₁, e₂]
  obtain ⟨e₃, e₄⟩ := tw (fun q => decide (endRank P' q < endRank P' (rightEnd P j)))
    (fun q => decide (endRank P q < endRank P (rightEnd P j)))
    (S.dropWhile fun q => decide (endRank P q < endRank P (leftEnd P j))) fun q hq => by
      rw [endRank_congr h (hS q ((List.dropWhile_sublist _).subset hq)), hr]
  exact ⟨rfl, e₃, e₄⟩

theorem stapleEnds_congr : ∀ {l : List (Fin 10)}, (∀ j ∈ l, j ∈ js) →
    stapleEnds P' l = stapleEnds P l
  | [], _ => rfl
  | j :: l, hl => by
    have hj := hl j List.mem_cons_self
    have ih := stapleEnds_congr (l := l) fun i hi => hl i (List.mem_cons_of_mem _ hi)
    obtain ⟨e₁, e₂, e₃⟩ := endsSplit_congr h hj (S := stapleEnds P l) fun q hq =>
      hl q.1 (List.mem_cons_of_mem _ ((mem_stapleEnds P).1 hq))
    simp [stapleEnds, insertArc, ih, e₁, e₂, e₃, leftEnd_congr h hj, rightEnd_congr h hj]

/-- **The word of some arcs sees only their ends and layers.** -/
theorem slices_stapleWord_congr (hl : ∀ j ∈ js, P'.layer j = P.layer j) (colour : Fin 10 → κ) :
    ∀ {l : List (Fin 10)}, (∀ j ∈ l, j ∈ js) →
      (stapleWord (Coupon := Coupon) P' colour l).slices =
        (stapleWord (Coupon := Coupon) P colour l).slices
  | [], _ => rfl
  | j :: l, hm => by
    have hj := hm j List.mem_cons_self
    have hm' : ∀ i ∈ l, i ∈ js := fun i hi => hm i (List.mem_cons_of_mem _ hi)
    have hS : ∀ q ∈ stapleEnds P l, q.1 ∈ js := fun q hq => hm' q.1 ((mem_stapleEnds P).1 hq)
    obtain ⟨e₁, e₂, e₃⟩ := endsSplit_congr h hj hS
    have hmid : (endsBetween P j (stapleEnds P l)).map (fun q =>
        (arcEndOf colour q, decide (P'.layer q.1 < P'.layer j))) =
      (endsBetween P j (stapleEnds P l)).map fun q =>
        (arcEndOf colour q, decide (P.layer q.1 < P.layer j)) :=
      List.map_congr_left fun q hq => by
        rw [hl j hj, hl q.1 (hS q ((List.dropWhile_sublist _).subset
          ((List.takeWhile_sublist _).subset hq)))]
    change (stapleWord (Coupon := Coupon) P' colour l).slices ++ _ =
      (stapleWord (Coupon := Coupon) P colour l).slices ++ _
    rw [slices_stapleWord_congr hl colour hm', slices_insertWord, slices_insertWord,
      stapleEnds_congr h hm', e₁, e₂, e₃, leftEnd_congr h hj, rightEnd_congr h hj, hmid]

end Congr

variable (P : BlockPattern) (colour : Fin 10 → κ)

section Colours

variable {κ' : Type u} {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v} (φ : κ → κ')

/-- New colours commute with carrying a strand. -/
theorem colourStrands_carryWord (x : TangleEnd κ) : ∀ mid : List (TangleEnd κ × Bool),
    (carryWord (Coupon := NoCoupon κ) x mid).slices.map (Slice.colourStrands (Coupon := Coupon') φ) =
      (carryWord (Prod.map φ _root_.id x)
        (mid.map (Prod.map (Prod.map φ _root_.id) _root_.id))).slices
  | [] => rfl
  | (a, o) :: mid => by
    change _ = (carryWord _ ((_, o) :: mid.map _)).slices
    rw [slices_carryWord_cons, slices_carryWord_cons, List.map_cons,
      ChainMail.colourStrands_map_whisker, colourStrands_carryWord x mid]
    simp [Slice.colourStrands, Generator.colourStrands, Function.comp_def, Prod.map]

/-- **New colours give the word of the composed colours.** -/
theorem colourStrands_stapleWord : ∀ js : List (Fin 10),
    (stapleWord (Coupon := NoCoupon κ) P colour js).slices.map
        (Slice.colourStrands (Coupon := Coupon') φ) =
      (stapleWord P (φ ∘ colour) js).slices
  | [] => rfl
  | j :: js => by
    change ((stapleWord (Coupon := NoCoupon κ) P colour js).slices ++ _).map _ =
      (stapleWord (Coupon := Coupon') P (φ ∘ colour) js).slices ++ _
    rw [List.map_append, colourStrands_stapleWord js, slices_insertWord, slices_insertWord,
      List.map_cons, ChainMail.colourStrands_map_whisker, colourStrands_carryWord]
    simp [Slice.colourStrands, Generator.colourStrands, Function.comp_def, arcEndOf, Prod.map]
    exact ⟨rfl, congrArg _ (slices_carryWord_congr rfl (by simp [Function.comp_def, Prod.map]))⟩

end Colours

/-- Carrying a strand makes no maximum. -/
theorem gen_ne_cap_of_mem_carryWord (x : TangleEnd κ) : ∀ (mid : List (TangleEnd κ × Bool)),
    ∀ y ∈ (carryWord (Coupon := Coupon) x mid).slices, ∀ a, y.gen ≠ .cap a
  | [], y, hy, _ => by simp [carryWord] at hy
  | (a, o) :: mid, y, hy, b => by
    rw [slices_carryWord_cons, List.mem_cons, List.mem_map] at hy
    rcases hy with rfl | ⟨z, hz, rfl⟩
    · simp
    · exact gen_ne_cap_of_mem_carryWord x mid z hz b

/-- A staple word has no maximum. -/
theorem gen_ne_cap_of_mem_stapleWord : ∀ (js : List (Fin 10)),
    ∀ y ∈ (stapleWord (Coupon := Coupon) P colour js).slices, ∀ a, y.gen ≠ .cap a
  | [], y, hy, _ => by simp [stapleWord] at hy
  | j :: js, y, hy, a => by
    change y ∈ (stapleWord (Coupon := Coupon) P colour js).slices ++ _ at hy
    rw [List.mem_append, slices_insertWord, List.mem_cons, List.mem_map] at hy
    rcases hy with hy | rfl | ⟨z, hz, rfl⟩
    · exact gen_ne_cap_of_mem_stapleWord js y hy a
    · simp
    · exact gen_ne_cap_of_mem_carryWord _ _ z hz a

/-- Blocks without maxima side by side have none. -/
theorem gen_ne_cap_of_mem_blocks {σ : Type*} {ι : Type*} {ends : σ → List (TangleEnd κ)}
    {blockSides : ι → List (σ × Bool)}
    {block : ∀ w, SlicedTangle κ Coupon [] ((blockSides w).flatMap (sideEnds ends))} :
    ∀ (ws : List ι), (∀ w ∈ ws, ∀ y ∈ (block w).slices, ∀ a, y.gen ≠ .cap a) →
      ∀ y ∈ (blocks ends blockSides block ws).slices, ∀ a, y.gen ≠ .cap a
  | [], _, y, hy, _ => by simp [blocks] at hy
  | w :: ws, h, y, hy, a => by
    simp only [blocks, SlicedTangle.tensor, slices_comp, slices_copy, slices_whiskerLeft,
      slices_whiskerRight, List.mem_append, List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact h w List.mem_cons_self z hz a
    · exact gen_ne_cap_of_mem_blocks ws (fun v hv => h v (List.mem_cons_of_mem _ hv)) z hz a

end Canon.ShadowRow

end
