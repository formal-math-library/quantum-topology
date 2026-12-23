/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneThreeMeets
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneThreeSlabs

/-!
# The crossings over the three cells of `{0, 1}`

Each of the three windows lies in a slab of its own, and there two neighbouring branches change
places, the right one the nearer.  So the drawing is levelled at the nine inner rows and the
three slabs have the values of crossings.

## Main definitions

* `DefectTQFT.MoveBall.zeroOneWindowSlab`: in which slab a window is.

## Main results

* `DefectTQFT.MoveBall.isLevelled_zeroOneThree`: the drawing is cut by its rows.
* `DefectTQFT.MoveBall.hasSlabValue_zeroOneThree3` and its fellows: the slabs of the crossings.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT (crossSlab)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall

/-- The slab of a window. -/
def zeroOneWindowSlab : Fin 3 → Fin 10 :=
  ![2, 4, 7]

/-- A window in its slab. -/
theorem window_mem_zeroOneSlab (n : Fin 3) :
    zeroOneThreeHeight (zeroOneWindowSlab n).castSucc < (zeroOneThreeWindow n).1 ∧
      (zeroOneThreeWindow n).2 < zeroOneThreeHeight (zeroOneWindowSlab n).succ := by
  fin_cases n <;> simp [zeroOneWindowSlab, zeroOneThreeWindow, zeroOneThreeHeight] <;> norm_num

/-- The windows keep out of the slabs without crossing. -/
theorem windows_off_zeroOneSlab (n : Fin 10) (hn : ∀ m, zeroOneWindowSlab m ≠ n) :
    ∀ w ∈ zeroOneThreeWindows, w.2 < columnLevel (zeroOneThreeHeight n.castSucc) ∨
      columnLevel (zeroOneThreeHeight n.succ) < w.1 := by
  intro w hw
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hw
  exact (out_of_zeroOneSlab (hn m) (window_mem_zeroOneSlab m)).imp
    (fun e => PatternPlan.strictMono_columnLevel e) fun e => PatternPlan.strictMono_columnLevel e

/-- The keys over the cell `3` change places. -/
theorem swap_zeroOneLow : ∀ (a : Fin (zeroOneThreeRow 2).length)
    (b : Fin (zeroOneThreeRow 3).length), b.1 = Equiv.swap 2 3 a.1 →
      (zeroOneThreeRow 3).get b = (zeroOneThreeRow 2).get a := by
  decide

/-- The keys in the second gap change places. -/
theorem swap_zeroOneGap : ∀ (a : Fin (zeroOneThreeRow 4).length)
    (b : Fin (zeroOneThreeRow 5).length), b.1 = Equiv.swap 1 2 a.1 →
      (zeroOneThreeRow 5).get b = (zeroOneThreeRow 4).get a := by
  decide

/-- The keys under the cell `4` change places. -/
theorem swap_zeroOneHigh : ∀ (a : Fin (zeroOneThreeRow 7).length)
    (b : Fin (zeroOneThreeRow 8).length), b.1 = Equiv.swap 2 3 a.1 →
      (zeroOneThreeRow 8).get b = (zeroOneThreeRow 7).get a := by
  decide

/-- Branches of the same name are the same. -/
theorem zeroOneThreeBranches_congr {r r' : Fin 11} {a : Fin (zeroOneThreeRow r).length}
    {b : Fin (zeroOneThreeRow r').length}
    (e : (zeroOneThreeRow r').get b = (zeroOneThreeRow r).get a) :
    zeroOneThreeBranches r' b = zeroOneThreeBranches r a :=
  PatternPlan.eq_branchAt _ _ _ ((PatternPlan.tiltKey_branchAt _ _ _).trans e)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).DualData C}
  {A B : Boundary C}
  (h : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).IsDrawnBy
    ((PatternPlan.bands isTurning_zeroOnePlan).shape.turnedRead zeroOneTurns)
    (zeroOnePlan.cuts {0, 1} zeroOneSpots true) d A B)

/-- **The drawing of the side of three cells is levelled.** -/
theorem isLevelled_zeroOneThree :
    h.drawing.IsLevelled zeroOneThreeWindows ↑zeroOneThreeLevels := by
  refine Diagram.isLevelled_of_rows h.isFrontPicture_drawing h.isFramedToViewer_drawing
    (fun r r' s hs s' hs' e hne => exists_window_zeroOneThree h r r' s hs s' hs' e hne)
    zeroOneThreeLevels_subset (fun z hz w hw hzw => ?_) (fun z hz => ?_) fun t q hq hmem => ?_
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hw
    have hoff : (zeroOneThreeWindow m).2 < zeroOneThreeHeight n.succ.castSucc ∨
        zeroOneThreeHeight n.succ.castSucc < (zeroOneThreeWindow m).1 := by
      fin_cases n <;> fin_cases m <;> simp [zeroOneThreeHeight, zeroOneThreeWindow] <;> norm_num
    rcases hoff with h' | h'
    · exact absurd hzw.2 (PatternPlan.strictMono_columnLevel h').not_ge
    · exact absurd hzw.1 (PatternPlan.strictMono_columnLevel h').not_ge
  · obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨_, _, isRowOf_zeroOneThree h n.succ.castSucc⟩
  · obtain ⟨n, -, e⟩ := Finset.mem_image.1 hmem
    refine PatternPlan.plaque_notMem_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
      isSteep_zeroOnePlan h t (z := zeroOneThreeHeight n.succ.castSucc)
      (z' := zeroOneThreeHeight n.succ.castSucc) ?_ hq ⟨e.le, e.ge⟩
    rw [middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
    have key : ∀ k ∈ sideSet ({0, 1} : Finset (Fin 5)) true,
        zeroOneMiddle k + zeroOneRate k < zeroOneThreeHeight n.succ.castSucc ∨
          zeroOneThreeHeight n.succ.castSucc < zeroOneMiddle k - zeroOneRate k := fun k hk => by
      fin_cases k <;> first
        | exact absurd hk (by decide)
        | (fin_cases n <;> simp [zeroOneMiddle, zeroOneRate, zeroOneThreeHeight] <;> norm_num)
    exact key _ (missed_mem {0, 1} true t)

/-! ### The slabs of the crossings -/

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A' F G Q S T Z : C}

/-- **The slab of the crossing over the cell `3`.** -/
theorem hasSlabValue_zeroOneThree3
    (e₂ : (zeroOneThreeRows h 2).word =
      [(G, true), (T, true), (Z, false), (T, false), (S, true)])
    (e₃ : (zeroOneThreeRows h 3).word =
      [(G, true), (T, true), (T, false), (Z, false), (S, true)]) :
    Diagram.HasSlabValue hθ h.drawing zeroOneThreeWindows ↑zeroOneThreeLevels
      (zeroOneThreeRows h 2) (zeroOneThreeRows h 3) ((castIso signedObj e₂).hom ≫
        crossSlab [(G, true), (T, true)] true (Z, false) (T, false) [(S, true)] ≫
          (castIso signedObj e₃).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (2 : Fin 11) < 3 by decide))
    (isRowOf_zeroOneThree h 2) (isRowOf_zeroOneThree h 3)
    (bands_notMem_zeroOneSlab 2 (by decide)) (turn_notMem_zeroOneSlab 2 (by decide))
    (Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
      (by simp [zeroOneThreeHeight]; norm_num))
    true (Lc := [(G, true), (T, true)]) (Rc := [(S, true)]) (y := (Z, false)) (x := (T, false))
    e₂ e₃ (fun a b hab => zeroOneThreeBranches_congr (swap_zeroOneLow a b hab))
    (pair_zeroOneThree h isLeftOn_zeroOneRow_low front_zeroOneRow_low)

/-- **The slab of the crossing in the second gap.** -/
theorem hasSlabValue_zeroOneThree5
    (e₄ : (zeroOneThreeRows h 4).word = [(G, true), (Z, false), (S, true)])
    (e₅ : (zeroOneThreeRows h 5).word = [(G, true), (S, true), (Z, false)]) :
    Diagram.HasSlabValue hθ h.drawing zeroOneThreeWindows ↑zeroOneThreeLevels
      (zeroOneThreeRows h 4) (zeroOneThreeRows h 5) ((castIso signedObj e₄).hom ≫
        crossSlab [(G, true)] true (Z, false) (S, true) [] ≫
          (castIso signedObj e₅).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (4 : Fin 11) < 5 by decide))
    (isRowOf_zeroOneThree h 4) (isRowOf_zeroOneThree h 5)
    (bands_notMem_zeroOneSlab 4 (by decide)) (turn_notMem_zeroOneSlab 4 (by decide))
    (Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
      (by simp [zeroOneThreeHeight]; norm_num))
    true (Lc := [(G, true)]) (Rc := []) (y := (Z, false)) (x := (S, true))
    e₄ e₅ (fun a b hab => zeroOneThreeBranches_congr (swap_zeroOneGap a b hab))
    (pair_zeroOneThree h isLeftOn_zeroOneRow_gap front_zeroOneRow_gap)

/-- **The slab of the crossing under the cell `4`.** -/
theorem hasSlabValue_zeroOneThree8
    (e₇ : (zeroOneThreeRows h 7).word =
      [(A', true), (F, true), (Z, false), (Q, true), (Q, false)])
    (e₈ : (zeroOneThreeRows h 8).word =
      [(A', true), (F, true), (Q, true), (Z, false), (Q, false)]) :
    Diagram.HasSlabValue hθ h.drawing zeroOneThreeWindows ↑zeroOneThreeLevels
      (zeroOneThreeRows h 7) (zeroOneThreeRows h 8) ((castIso signedObj e₇).hom ≫
        crossSlab [(A', true), (F, true)] true (Z, false) (Q, true) [(Q, false)] ≫
          (castIso signedObj e₈).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (7 : Fin 11) < 8 by decide))
    (isRowOf_zeroOneThree h 7) (isRowOf_zeroOneThree h 8)
    (bands_notMem_zeroOneSlab 7 (by decide)) (turn_notMem_zeroOneSlab 7 (by decide))
    (Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
      (by simp [zeroOneThreeHeight]; norm_num))
    true (Lc := [(A', true), (F, true)]) (Rc := [(Q, false)]) (y := (Z, false)) (x := (Q, true))
    e₇ e₈ (fun a b hab => zeroOneThreeBranches_congr (swap_zeroOneHigh a b hab))
    (pair_zeroOneThree h isLeftOn_zeroOneRow_high front_zeroOneRow_high)

end DefectTQFT.MoveBall

end
