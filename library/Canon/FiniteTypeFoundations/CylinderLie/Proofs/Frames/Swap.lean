/-
The forms of two families of leaves in either order.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SameClasses
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.StackCongr
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SwapBraid
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Frames.SwapClass
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.SlotCapTensor
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.WithCapWord
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence

/-!
# Forms with the families exchanged

The form of two families of leaves in one order is the class of a plat with the caps of the other
order under it: the crossing of the two families is carried from under the caps into the plat.  Its
braid differs from that of the frame in the other order by twists of legs of different families, so
the two forms are equivalent modulo the sum of the degrees.

## Main results

* `FiniteTypeFoundations.CylinderLie.withCap_swap_eq`: the caps exchanged.
* `FiniteTypeFoundations.CylinderLie.frameForm_swap`.
-/

open CategoryTheory TangleB TangleB.RibbonCat Braid
open Autonomous.WordCat (Slab IsPath)
open Kontsevich.Plat (WordEq)

noncomputable section

namespace FiniteTypeFoundations

variable {g m n : ℕ}

/-- The words of two caps side by side, with the clasps under them. -/
private theorem wordEq_caps_clasps {Wx Wy : List (Slab RibbonCat.sig)}
    (hx : IsPath [] Wx (pairSigns m)) (hy : IsPath [] Wy (pairSigns n)) :
    WordEq [] (pairSigns (m + n))
      ((Wy ++ Wx.map (Slab.addRight (pairSigns n))) ++ claspSlabs (m + n))
      ((Wy ++ claspSlabs n) ++ (Wx ++ claspSlabs m).map (Slab.addRight (pairSigns n))) := by
  have e := WordEq.exchange hx (isPath_claspSlabs n)
  have p := (isPath_claspSlabs m).addRight (S := RibbonCat.sig) (pairSigns n)
  have h := (WordEq.append_left hy e).append_right p
  simpa [claspSlabs_add, pairSigns_add, Slab.addLeft, List.map_append,
    show ∀ W : List (Slab RibbonCat.sig), W.map (Slab.addLeft ([] : List Bool)) = W from
      fun W => List.map_id'' (fun _ => rfl) W] using h

namespace CylinderLie

/-- **The caps exchanged under a plat**: the caps of the one order under the plat with its rows
exchanged are the caps of the other order under the plat. -/
theorem withCap_swap_eq {X : LagrangianClass m 0} {Y : LagrangianClass n 0}
    {col : Fin (n + m) → LeafSite g (n + m)} {R : LagrangianClass g (g + (n + m))}
    (hR : IsFrame col R) {ts : Fin (g + (m + n)) → ℤ}
    (hts : ∀ a, ts (swapBottom g m n a) = frameTwists col a)
    {S : LagrangianClass g (g + (m + n))} (hS : IsPlatClass ts (swappedCrossings m n col) S.1) :
    withCap S (LagrangianClass.tensor X Y : LagrangianClass (m + n) 0) =
      withCap R (LagrangianClass.tensor Y X : LagrangianClass (n + m) 0) := by
  obtain ⟨Wx, hWx⟩ := exists_presentsWord X
  obtain ⟨Wy, hWy⟩ := exists_presentsWord Y
  have px : IsPath [] Wx (pairSigns m) := hWx.isPath
  have py : IsPath [] Wy (pairSigns n) := hWy.isPath
  have hadd : ∀ W : List (Slab RibbonCat.sig), W.map (Slab.addLeft (pairSigns 0)) = W :=
    fun W => List.map_id'' (fun _ => rfl) W
  have hXY : PresentsWord (pairSigns 0) (pairSigns (m + n))
      (Wy ++ Wx.map (Slab.addRight (pairSigns n)))
      (LagrangianClass.tensor X Y : LagrangianClass (m + n) 0).1 := by
    simpa only [hadd] using hWx.tensor hWy
  have hYX : PresentsWord (pairSigns 0) (pairSigns (n + m))
      (Wx ++ Wy.map (Slab.addRight (pairSigns m)))
      (LagrangianClass.tensor Y X : LagrangianClass (n + m) 0).1 := by
    simpa only [hadd] using hWy.tensor hWx
  -- the plats
  have hlt : ∀ c ∈ frameCrossings col, c.1 + 1 < 2 * (g + (n + m) + g) := fun c hc =>
    lt_of_mem_frameCrossings hc
  have hkeep : permuteBy (frameCrossings col) (pairSigns (g + (n + m) + g)) =
      pairSigns (g + (n + m) + g) := by
    rw [frameCrossings_eq]
    exact (clasps_keep (G := fun _ _ => 0) (fun _ _ => rfl) _ true _ fun pq hpq => by
      have := lt_of_mem_framePairs hpq
      rw [length_pairSigns]
      exact this).1
  have hsw : ∀ a : Fin g, swapBottom g m n (Fin.castAdd (n + m) a) = Fin.castAdd (m + n) a :=
    fun a => by simp [swapBottom]
  have eW := wordEq_platSlabs_swap (g := g) (m := m) (n := n) (ts := ts)
    (ts' := frameTwists col) (l := frameCrossings col)
    (fun a => by rw [← hsw a, hts]; simp [frameTwists]) (fun a => by simp [frameTwists])
    (fun a => by rw [← hts (Fin.natAdd g (Fin.natAdd n a))]; simp [swapBottom])
    (fun b => by rw [← hts (Fin.natAdd g (Fin.castAdd m b))]; simp [swapBottom]) hkeep hlt
  have hS' := (SameClasses.of_wordEq eW).symm.presentsWord hS
  obtain ⟨E, -, hE⟩ := exists_presentsHom_capUnder g
  have hU := isPath_capUnder
    (hXY.isPath : IsPath (S := RibbonCat.sig) [] _ (pairSigns (m + n))) hS'.isPath
  have hU' := isPath_capUnder
    (hYX.isPath : IsPath (S := RibbonCat.sig) [] _ (pairSigns (n + m))) hR.2.isPath
  obtain ⟨W, hW, e, hz⟩ := hE hS' hXY hU
  obtain ⟨W', hW', e', hz'⟩ := hE hR.2 hYX hU'
  refine Subtype.ext (hz.eq_of_ofWord_eq hz' fun _ _ => e.trans (Eq.trans ?_ e'.symm))
  refine congrArg (E ≫ ·) ?_
  -- the caps through the crossing
  have h₁ := (wordEq_caps_clasps px py).append_right (isPath_swapSlabs m n)
  have h₂ := wordEq_closed_swap (px.append (isPath_claspSlabs m))
    (py.append (isPath_claspSlabs n))
  have h := ((h₁.trans h₂).trans (wordEq_caps_clasps py px).symm).addLeft (pairSigns g)
  simp only [List.append_nil, ← pairSigns_add] at h
  obtain ⟨p, p', h⟩ := h.append_right hR.2.isPath
  exact (RibbonCat.ofWord_congr (by simp [capUnder]) hU p).trans
    (h.trans (RibbonCat.ofWord_congr (by simp [capUnder]) p' hU'))

/-- The crossings of a frame are the same for an equal number of leaves. -/
theorem frameCrossings_cast {a b : ℕ} (e : a = b) (col : Fin a → LeafSite g a) :
    frameCrossings (fun x => (col (Fin.cast e.symm x)).move (Fin.cast e)) = frameCrossings col := by
  subst e
  refine congrArg frameCrossings (funext fun x => ?_)
  show (col x).move id = col x
  cases col x <;> rfl

/-- A word of crossings at positions is the word of itself. -/
private theorem braidWordOf_positions {N : ℕ} (v : List (Fin (N - 1) × Bool)) :
    braidWordOf N (positions v) = v := by
  induction v with
  | nil => rfl
  | cons c v ih =>
    rw [positions_cons]
    simpa [braidWordOf, List.filterMap_append, c.1.isLt] using ih

open BraidGroup (σNat) in
/-- **The forms of two families in either order are equivalent** modulo the sum of the degrees. -/
theorem frameForm_swap
    (i j : ℕ+) {col : Fin m → LeafSite g m} {col' : Fin n → LeafSite g n}
    {c : ↥(PureBraidGroup m)} {d : ↥(PureBraidGroup n)} {w w' : Cylinder g}
    (hc : c ∈ pureLCS m i) (hd : d ∈ pureLCS n j)
    (hw : IsFrameForm (besideSites col col') ↑(besideBraid c d) w)
    (hw' : IsFrameForm (besideSites col' col) ↑(besideBraid d c) w') :
    YEquivalent ((i : ℕ) + j) w w' := by
  obtain ⟨R, Z, hR, hZ, hwR⟩ := hw
  obtain ⟨R', Z', hR', hZ', hwR'⟩ := hw'
  obtain ⟨X, hX⟩ := exists_isSlotCap c (Subgroup.lowerCentralSeries_antitone _ i.pos hc)
  obtain ⟨Y, hY⟩ := exists_isSlotCap d (Subgroup.lowerCentralSeries_antitone _ j.pos hd)
  have hZe : Z = (LagrangianClass.tensor X Y : LagrangianClass (m + n) 0) :=
    hZ.unique (hX.tensor hY)
  have hZe' : Z' = (LagrangianClass.tensor Y X : LagrangianClass (n + m) 0) :=
    hZ'.unique (hY.tensor hX)
  set ts := frameTwists (besideSites col col') with hts'
  have hts : ∀ a, ts (swapBottom g m n a) = frameTwists (besideSites col' col) a := by
    intro a
    induction a using Fin.addCases with
    | left a => simp [ts, swapBottom, frameTwists]
    | right a =>
      induction a using Fin.addCases with
      | left a => simp [ts, swapBottom, frameTwists, besideSites]; cases col' a <;> rfl
      | right a => simp [ts, swapBottom, frameTwists, besideSites]; cases col a <;> rfl
  obtain ⟨S, hS⟩ := exists_isPlatClass_swap hR'.1 hts
  -- the words and braids
  obtain ⟨v, hv, hvx⟩ := exists_word_frameBraid (besideSites col col')
  obtain ⟨v', hv', hvy⟩ := exists_word_frameBraid (swappedSites col col')
  have hfr : frameCrossings (swappedSites col col') = frameCrossings (besideSites col' col) :=
    frameCrossings_cast (Nat.add_comm n m) (besideSites col' col)
  rw [hfr] at hv'
  set B := shiftBy (2 * g) (pairsBlock m n)
  set V := BraidGroup.mk (2 * (g + (m + n) + g))
    (FreeGroup.mk (braidWordOf (2 * (g + (m + n) + g)) B)) with hV
  set u := swappedCrossings m n (besideSites col' col)
  have hub : ∀ c ∈ u, c.1 + 1 < 2 * (g + (m + n) + g) := fun c hc => lt_of_mem_swappedCrossings hc
  have hu : BraidGroup.mk (2 * (g + (m + n) + g))
      (FreeGroup.mk (braidWordOf (2 * (g + (m + n) + g)) u)) =
        (MulAut.conjNormal V (frameBraid (swappedSites col col')) : BraidGroup _) := by
    rw [MulAut.conjNormal_apply, hV, ← hvy, mk_braidWordOf, mk_braidWordOf,
      ← braidWordOf_positions v', hv', mk_braidWordOf]
    simp only [u, swappedCrossings, wordProd_append, wordProd_undoCrossings, B, mul_assoc]
  rw [← positions_braidWordOf hub] at hS
  have hRv : IsPlatClass ts (positions v) R.1 := by rw [hv]; exact hR.2
  have key := withCap_plat_congr i j hc hd (hX.tensor hY) (fun a => by simp [ts, frameTwists]) hvx hu hRv hS
    (mem_normalClosure_swappedSites col col' (p := true)
      (positions_braidWordOf fun c hc => lt_of_mem_shiftBy_pairsBlock hc))
  rw [positions_braidWordOf hub] at hS
  rw [withCap_swap_eq hR' hts hS, ← hZe, ← hZe', ← hwR, ← hwR'] at key
  exact key

end CylinderLie

end FiniteTypeFoundations

end
