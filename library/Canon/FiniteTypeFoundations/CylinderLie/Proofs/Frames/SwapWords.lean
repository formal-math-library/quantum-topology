/-
The word of a plat whose two rows of leaves change places.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.BlockPass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.PlatParts
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Decomp.PlatMoves
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WithCapWord

/-!
# Two rows of leaves change places

The crossing of two rows of leaves is carried from the bottom of a plat, where it takes the caps
under one row to the place of the other, through the curls and cups to the crossings of the plat,
and from the caps it comes back to undo itself.

## Main results

* `FiniteTypeFoundations.wordEq_closed_swap`: two words without bottom change places.
* `FiniteTypeFoundations.wordEq_platSlabs_swap`: a plat with its rows of leaves exchanged.
-/

open TangleB TangleB.RibbonCat
open Autonomous.WordCat (Slab IsPath)
open Kontsevich.Plat (WordEq)
open FiniteTypeFoundations.LinkedRings

noncomputable section

namespace FiniteTypeFoundations

variable {g m n : ℕ}

/-- The crossings which carry the last `n` pairs back over the first `m`. -/
abbrev pairsBlock (m n : ℕ) : List (ℕ × Bool) := blockWord true (2 * n) (2 * m)

/-- The crossings of the rows of pairs, undone. -/
abbrev swapSlabs (m n : ℕ) : List (Slab RibbonCat.sig) :=
  crossingSlabs (undoCrossings (pairsBlock m n)) (pairSigns (m + n))

private theorem map_addRight_nil (W : List (Slab RibbonCat.sig)) :
    W.map (Slab.addRight ([] : List Bool)) = W :=
  List.map_id'' (fun s => by simp [Slab.addRight]) W

private theorem map_addLeft_nil (W : List (Slab RibbonCat.sig)) :
    W.map (Slab.addLeft ([] : List Bool)) = W :=
  List.map_id'' (fun _ => rfl) W

private theorem permuteBy_pairsBlock (m n : ℕ) :
    permuteBy (pairsBlock m n) (pairSigns (n + m)) = pairSigns (m + n) := by
  simpa [pairsBlock, pairSigns_add, length_pairSigns] using
    permuteBy_blockWord true (pairSigns n) (pairSigns m) []

private theorem permuteBy_undo_pairsBlock (m n : ℕ) :
    permuteBy (undoCrossings (pairsBlock m n)) (pairSigns (m + n)) = pairSigns (n + m) := by
  rw [← permuteBy_pairsBlock, permuteBy_undoCrossings]

private theorem isPath_pairsBlock (m n : ℕ) :
    IsPath (pairSigns (n + m)) (crossingSlabs (pairsBlock m n) (pairSigns (n + m)))
      (pairSigns (m + n)) := by
  simpa [pairsBlock, pairSigns_add, length_pairSigns] using
    isPath_blockWord true (pairSigns n) (pairSigns m)

/-- The exchange of the rows is a path. -/
theorem isPath_swapSlabs (m n : ℕ) :
    IsPath (pairSigns (m + n)) (swapSlabs m n) (pairSigns (n + m)) := by
  have h := isPath_crossingSlabs (undoCrossings (pairsBlock m n)) (M := pairSigns (m + n))
    fun c hc => by
      simp only [undoCrossings, List.mem_map, List.mem_reverse] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      have := lt_of_mem_blockWord hd
      simp only [length_pairSigns]
      omega
  have hp := permuteBy_pairsBlock m n
  have hu := permuteBy_undo_pairsBlock m n
  rwa [hu] at h

/-- The rows crossed and the crossing undone, either way. -/
private theorem wordEq_swap_cancel (m n : ℕ) :
    WordEq (pairSigns (n + m)) (pairSigns (n + m))
        (crossingSlabs (pairsBlock m n) (pairSigns (n + m)) ++ swapSlabs m n) [] ∧
      WordEq (pairSigns (m + n)) (pairSigns (m + n))
        (swapSlabs m n ++ crossingSlabs (pairsBlock m n) (pairSigns (n + m))) [] := by
  have hb : ∀ c ∈ pairsBlock m n, c.1 + 1 < (pairSigns (n + m)).length := fun c hc => by
    have := lt_of_mem_blockWord hc
    simp only [length_pairSigns]
    omega
  have hp := permuteBy_pairsBlock m n
  have hu := permuteBy_undo_pairsBlock m n
  have h₁ := sameHom_crossingSlabs_undo hb
  rw [hp] at h₁
  have h₂ := sameHom_crossingSlabs_undo (M := pairSigns (m + n))
    (w := undoCrossings (pairsBlock m n)) fun c hc => by
      simp only [undoCrossings, List.mem_map, List.mem_reverse] at hc
      obtain ⟨d, hd, rfl⟩ := hc
      have := hb d hd
      simpa [length_pairSigns, Nat.add_comm] using this
  rw [hu, show undoCrossings (undoCrossings (pairsBlock m n)) = pairsBlock m n by
    simp [undoCrossings, List.map_reverse, List.map_map, Function.comp_def]] at h₂
  exact ⟨h₁, h₂⟩

/-- **Two words without bottom change places** through the crossing of their rows. -/
theorem wordEq_closed_swap {A B : List (Slab RibbonCat.sig)} (hA : IsPath [] A (pairSigns m))
    (hB : IsPath [] B (pairSigns n)) :
    WordEq [] (pairSigns (n + m))
      (B ++ A.map (Slab.addRight (pairSigns n)) ++ swapSlabs m n)
      (A ++ B.map (Slab.addRight (pairSigns m))) := by
  have e₁ : WordEq (pairSigns n) (pairSigns (m + n))
      (A.map (Slab.addLeft (pairSigns n)) ++
        crossingSlabs (pairsBlock m n) (pairSigns (n + m)))
      (A.map (Slab.addRight (pairSigns n))) := by
    simpa [pairsBlock, crossingSlabs, blockWord_zero_right, pairSigns_add, length_pairSigns] using
      wordEq_blockWord_right (p := true) (pairSigns n) hA
  have pA : IsPath (pairSigns n) (A.map (Slab.addLeft (pairSigns n))) (pairSigns (n + m)) := by
    simpa [pairSigns_add] using hA.addLeft (S := RibbonCat.sig) (pairSigns n)
  have s₁ := WordEq.append_left hB (e₁.symm.append_right (isPath_swapSlabs m n))
  have s₂ := WordEq.append_left hB (WordEq.append_left pA (wordEq_swap_cancel m n).1)
  have s₃ := WordEq.exchange hB hA
  simp only [List.append_assoc, List.append_nil] at s₁ s₂ ⊢
  simp only [List.nil_append, map_addRight_nil, map_addLeft_nil, ← pairSigns_add] at s₃
  exact s₁.trans (s₂.trans (by simpa [pairSigns_add] using s₃))

/-- The curls of two rows change places with the crossing of the rows. -/
private theorem wordEq_twistsWord_swap (s : Fin m → ℤ) (t : Fin n → ℤ) :
    WordEq (pairSigns (m + n)) (pairSigns (n + m))
      (swapSlabs m n ++ ((twistsWord n t).map (Slab.addRight (pairSigns m)) ++
        (twistsWord m s).map (Slab.addLeft (pairSigns n))))
      ((twistsWord m s).map (Slab.addRight (pairSigns n)) ++
        (twistsWord n t).map (Slab.addLeft (pairSigns m)) ++ swapSlabs m n) := by
  let X := crossingSlabs (pairsBlock m n) (pairSigns (n + m))
  let Tn := (twistsWord n t).map (Slab.addRight (pairSigns m))
  let Tm := (twistsWord m s).map (Slab.addLeft (pairSigns n))
  let Tn' := (twistsWord n t).map (Slab.addLeft (pairSigns m))
  let Tm' := (twistsWord m s).map (Slab.addRight (pairSigns n))
  have pTn : IsPath (pairSigns (n + m)) Tn (pairSigns (n + m)) := by
    simpa [Tn, pairSigns_add] using
      (isPath_twistsWord t).addRight (S := RibbonCat.sig) (pairSigns m)
  have pTm : IsPath (pairSigns (n + m)) Tm (pairSigns (n + m)) := by
    simpa [Tm, pairSigns_add] using
      (isPath_twistsWord s).addLeft (S := RibbonCat.sig) (pairSigns n)
  have pTm' : IsPath (pairSigns (m + n)) Tm' (pairSigns (m + n)) := by
    simpa [Tm', pairSigns_add] using
      (isPath_twistsWord s).addRight (S := RibbonCat.sig) (pairSigns n)
  have en : WordEq (pairSigns (n + m)) (pairSigns (m + n)) (Tn ++ X) (X ++ Tn') := by
    simpa [Tn, Tn', X, pairsBlock, pairSigns_add, length_pairSigns] using
      wordEq_blockWord_left (p := true) (pairSigns m) (isPath_twistsWord t)
  have em : WordEq (pairSigns (n + m)) (pairSigns (m + n)) (Tm ++ X) (X ++ Tm') := by
    simpa [Tm, Tm', X, pairsBlock, pairSigns_add, length_pairSigns] using
      wordEq_blockWord_right (p := true) (pairSigns n) (isPath_twistsWord s)
  have pTn' : IsPath (pairSigns (m + n)) Tn' (pairSigns (m + n)) := by
    simpa [Tn', pairSigns_add] using
      (isPath_twistsWord t).addLeft (S := RibbonCat.sig) (pairSigns m)
  have ec : WordEq (pairSigns (m + n)) (pairSigns (m + n)) (Tm' ++ Tn') (Tn' ++ Tm') := by
    simpa [Tm', Tn', pairSigns_add] using
      WordEq.exchange (isPath_twistsWord s) (isPath_twistsWord t)
  have pX := isPath_pairsBlock m n
  have pU := isPath_swapSlabs m n
  -- the curls against the crossing
  have h : WordEq (pairSigns (n + m)) (pairSigns (m + n)) ((Tn ++ Tm) ++ X)
      (X ++ (Tm' ++ Tn')) := by
    have a := WordEq.append_left pTn em
    have b := en.append_right pTm'
    have c := WordEq.append_left pX ec.symm
    simp only [List.append_assoc] at a b c ⊢
    exact a.trans (b.trans c)
  -- the same, conjugated by the crossing undone
  have a := WordEq.append_left (pU.append (pTn.append pTm)) (wordEq_swap_cancel m n).1
  have b := WordEq.append_left pU (h.append_right pU)
  have c := (wordEq_swap_cancel m n).2.append_right ((pTm'.append pTn').append pU)
  simp only [List.append_assoc, List.append_nil, List.nil_append] at a b c ⊢
  exact a.symm.trans (b.trans c)

/-- The caps of the exchanged rows are the crossing of the rows and the caps of the rows. -/
private theorem wordEq_leftCapSlabs_swap (m n : ℕ) :
    WordEq (pairSigns (n + m)) [] (leftCapSlabs (n + m))
      (crossingSlabs (pairsBlock m n) (pairSigns (n + m)) ++ leftCapSlabs (m + n)) := by
  have h : WordEq (pairSigns (n + m)) (pairSigns n)
      ((leftCapSlabs m).map (Slab.addLeft (pairSigns n)))
      (crossingSlabs (pairsBlock m n) (pairSigns (n + m)) ++
        (leftCapSlabs m).map (Slab.addRight (pairSigns n))) := by
    simpa [pairsBlock, crossingSlabs, blockWord_zero_right, pairSigns_add, length_pairSigns] using
      wordEq_blockWord_right (p := true) (pairSigns n) (isPath_leftCapSlabs m)
  have e := WordEq.exchange (isPath_leftCapSlabs n) (isPath_leftCapSlabs m)
  simp only [List.nil_append, map_addRight_nil, map_addLeft_nil, ← pairSigns_add] at e
  rw [leftCapSlabs_add, leftCapSlabs_add]
  have h' := h.append_right (isPath_leftCapSlabs n)
  simp only [List.append_assoc] at h' ⊢
  exact e.trans h'

/-- **A plat with its rows of leaves exchanged.**  The crossing of the rows, undone, below a plat
whose leaves stand in the one order is the plat with the leaves in the other order whose
crossings stand between that crossing and its undoing. -/
theorem wordEq_platSlabs_swap {ts : Fin (g + (m + n)) → ℤ} {ts' : Fin (g + (n + m)) → ℤ}
    (h₀ : ∀ i, ts (Fin.castAdd (m + n) i) = 0) (h₀' : ∀ i, ts' (Fin.castAdd (n + m) i) = 0)
    (hl : ∀ a, ts (Fin.natAdd g (Fin.castAdd n a)) = ts' (Fin.natAdd g (Fin.natAdd n a)))
    (hr : ∀ b, ts (Fin.natAdd g (Fin.natAdd m b)) = ts' (Fin.natAdd g (Fin.castAdd m b)))
    {l : List (ℕ × Bool)}
    (hl' : permuteBy l (pairSigns (g + (n + m) + g)) = pairSigns (g + (n + m) + g))
    (hlt : ∀ c ∈ l, c.1 + 1 < 2 * (g + (n + m) + g)) :
    WordEq (pairSigns (g + (m + n))) (pairSigns g)
      ((swapSlabs m n).map (Slab.addLeft (pairSigns g)) ++ platSlabs g (g + (n + m)) ts' l)
      (platSlabs g (g + (m + n)) ts (undoCrossings (shiftBy (2 * g) (pairsBlock m n)) ++ l ++
        shiftBy (2 * g) (pairsBlock m n))) := by
  have eU : undoCrossings (shiftBy (2 * g) (pairsBlock m n)) =
      shiftBy (2 * g) (undoCrossings (pairsBlock m n)) := by
    simp [undoCrossings, shiftBy, List.map_reverse, List.map_map, Function.comp_def]
  let G := pairSigns g
  let X := crossingSlabs (pairsBlock m n) (pairSigns (n + m))
  let U := swapSlabs m n
  let T := ((twistsWord m fun a => ts (Fin.natAdd g (Fin.castAdd n a))).map
      (Slab.addRight (pairSigns n)) ++
    (twistsWord n fun b => ts (Fin.natAdd g (Fin.natAdd m b))).map (Slab.addLeft (pairSigns m)))
  let T' := ((twistsWord n fun b => ts (Fin.natAdd g (Fin.natAdd m b))).map
      (Slab.addRight (pairSigns m)) ++
    (twistsWord m fun a => ts (Fin.natAdd g (Fin.castAdd n a))).map (Slab.addLeft (pairSigns n)))
  have pX := isPath_pairsBlock m n
  have pU := isPath_swapSlabs m n
  have hT : twistsWord (g + (m + n)) ts = T.map (Slab.addLeft G) := by
    rw [twistsWord_add g (m + n), funext h₀, twistsWord_zero, twistsWord_add m n]
    rfl
  have hT' : twistsWord (g + (n + m)) ts' = T'.map (Slab.addLeft G) := by
    rw [twistsWord_add g (n + m), funext h₀', twistsWord_zero, twistsWord_add n m]
    simp only [T', funext hl, funext hr]
    rfl
  -- the crossing among all the ends
  have hlift : ∀ (w : List (ℕ × Bool)) (M : List Bool), (∀ c ∈ w, c.1 + 1 < M.length) →
      crossingSlabs (shiftBy (2 * g) w) (G ++ M ++ G) =
          ((crossingSlabs w M).map (Slab.addLeft G)).map (Slab.addRight G) ∧
        permuteBy (shiftBy (2 * g) w) (G ++ M ++ G) = G ++ permuteBy w M ++ G := by
    intro w M hw
    have hG : 2 * g = G.length := by simp [G, length_pairSigns]
    rw [hG, List.append_assoc, crossingSlabs_append_left _ _ _
      (fun c hc => by have := hw c hc; simp; omega), permuteBy_shiftBy,
      (crossingSlabs_append_right G w M hw).1, (crossingSlabs_append_right G w M hw).2]
    simp [List.map_map, Function.comp_def, Slab.addLeft, Slab.addRight]
  have hlen : ∀ c ∈ pairsBlock m n, c.1 + 1 < 2 * (m + n) := fun c hc => by
    have := lt_of_mem_blockWord hc
    omega
  have hsplit : ∀ k, pairSigns (g + k + g) = G ++ pairSigns k ++ G := fun k => by
    simp [G, pairSigns_add]
  obtain ⟨hXs, hXp⟩ := hlift (pairsBlock m n) (pairSigns (n + m))
    fun c hc => by simpa [length_pairSigns, Nat.add_comm] using hlen c hc
  obtain ⟨hUs, hUp⟩ := hlift (undoCrossings (pairsBlock m n)) (pairSigns (m + n)) fun c hc => by
    simp only [undoCrossings, List.mem_map, List.mem_reverse] at hc
    obtain ⟨d, hd, rfl⟩ := hc
    simpa [length_pairSigns] using hlen d hd
  have hp := permuteBy_pairsBlock m n
  have hu := permuteBy_undo_pairsBlock m n
  rw [hu] at hUp
  rw [hsplit] at hl'
  -- the parts
  let C := cupSlabs g
  let U₁ := U.map (Slab.addLeft G)
  let L := crossingSlabs l (pairSigns (g + (n + m) + g))
  let K := ((leftCapSlabs (g + (n + m)))).map (Slab.addRight G)
  let K' := ((leftCapSlabs (g + (m + n)))).map (Slab.addRight G)
  let X₁ := X.map (Slab.addLeft G)
  let P := pairSigns (g + (m + n))
  let P' := pairSigns (g + (n + m))
  have pU₁ : IsPath P U₁ P' := by
    simpa [P, P', U₁, G, pairSigns_add] using pU.addLeft (S := RibbonCat.sig) G
  have pX₁ : IsPath P' X₁ P := by
    simpa [P, P', X₁, X, G, pairSigns_add] using pX.addLeft (S := RibbonCat.sig) G
  have pL : IsPath (P' ++ G) L (P' ++ G) := by
    have h := isPath_crossingSlabs l (M := pairSigns (g + (n + m) + g)) fun c hc => by
      simpa [length_pairSigns] using hlt c hc
    rw [hsplit] at h
    rw [hl'] at h
    simpa [L, P', G, pairSigns_add] using h
  have pC : IsPath P' (C.map (Slab.addLeft P')) (P' ++ G) := by
    simpa [C, G] using (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) P'
  have pT : IsPath P (T.map (Slab.addLeft G)) P := hT ▸ isPath_twistsWord ts
  have pK : IsPath (P' ++ G) K G := by
    simpa [K, P'] using (isPath_leftCapSlabs _).addRight (S := RibbonCat.sig) G
  have pC' : IsPath P (C.map (Slab.addLeft P)) (P ++ G) := by
    simpa [C, G] using (isPath_cupSlabs g).addLeft (S := RibbonCat.sig) P
  -- the three passes
  have e₁ : WordEq P P' (U₁ ++ T'.map (Slab.addLeft G)) (T.map (Slab.addLeft G) ++ U₁) := by
    simpa [U₁, T, T', P, P', G, pairSigns_add, List.map_append] using
      (wordEq_twistsWord_swap (fun a => ts (Fin.natAdd g (Fin.castAdd n a)))
        (fun b => ts (Fin.natAdd g (Fin.natAdd m b)))).addLeft G
  have e₂ : WordEq P (P' ++ G) (U₁ ++ C.map (Slab.addLeft P'))
      (C.map (Slab.addLeft P) ++ U₁.map (Slab.addRight G)) := by
    simpa [C, map_addRight_nil] using WordEq.exchange pU₁ (isPath_cupSlabs g)
  have e₃ : WordEq (P' ++ G) G K (X₁.map (Slab.addRight G) ++ K') := by
    have hx : WordEq P' (pairSigns (m + n))
        ((leftCapSlabs g).map (Slab.addRight (pairSigns (n + m))) ++ X)
        (X₁ ++ (leftCapSlabs g).map (Slab.addRight (pairSigns (m + n)))) := by
      simpa [X₁, X, P', G, map_addLeft_nil, pairSigns_add] using
        WordEq.exchange (isPath_leftCapSlabs g) pX
    have s := WordEq.append_left ((isPath_leftCapSlabs g).addRight (S := RibbonCat.sig)
      (pairSigns (n + m))) (wordEq_leftCapSlabs_swap m n)
    have s' := hx.append_right (isPath_leftCapSlabs (m + n))
    simp only [List.append_assoc] at s s'
    rw [← pairSigns_add] at s
    have := (s.trans s').addRight G
    simpa [K, K', P', G, leftCapSlabs_add g, List.map_append] using this
  have a := e₁.append_right (pC.append (pL.append pK))
  have b := WordEq.append_left pT (e₂.append_right (pL.append pK))
  have c := WordEq.append_left ((pT.append pC').append
    ((pU₁.addRight (S := RibbonCat.sig) G).append pL)) e₃
  simp only [List.append_assoc] at a b c
  have hall := a.trans (b.trans c)
  rw [platSlabs_eq_parts, platSlabs_eq_parts, hT, hT', crossingSlabs_append, permuteBy_append,
    crossingSlabs_append, eU, hsplit, hsplit, hUs, hUp, hl', hXs]
  simpa [U₁, X₁, U, X, swapSlabs, L, C, P, P', G, K, K', pairSigns_add, List.map_append] using
    hall

end FiniteTypeFoundations

end
