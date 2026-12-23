/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.CellTables
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ChainsTurned
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.Coupons
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorTiltSlabs
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanBallMirror
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOnePair
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.ZeroOneThreeCrossings

/-!
# The ball of the pattern `{0, 1}` in the negative sign

The two drawings of `{0, 1}` upside down have the rows of the originals in the opposite order: a
turn down becomes a turn up, a crossing its inverse and a coupon that of the mirrored cell.  So
the identity of the coupons in the negative sign gives the ball.

## Main definitions

* `DefectTQFT.MoveBall.zeroOnePairMirrorRows`, `DefectTQFT.MoveBall.zeroOneThreeMirrorRows`: the
  rows of the two mirror images.

## Main results

* `DefectTQFT.MoveBall.hasSlabValue_zeroOnePair_mirror1`,
  `DefectTQFT.MoveBall.hasSlabValue_zeroOneThree_mirror1` and their fellows: the slabs upside down.
* `DefectTQFT.MoveBall.hasMoveBall_zeroOne_opposite`: the ball.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open TangleB.RibbonCat (signedObj)
open DefectTQFT.SurgeryHQFT (couponSlab cupSlab capSlab crossSlab)

universe w' v u

noncomputable section

namespace DefectTQFT.MoveBall

open PatternPlan (legAt missed_legAt)

/-! ### The two cells upside down -/

section Pair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C} {d : zeroOnePairSystem.DualData C}
  (h : zeroOnePairSystem.IsDrawnBy
    ((PatternPlan.bands isTurning_zeroOnePlan).shape.turnedRead zeroOneTurns)
    (zeroOnePlan.cuts {0, 1} zeroOneSpots false) d X Y)
  (hreg : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).mirror.system (!true)
    false).IsInnerRegular)
  (d' : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).mirror.system (!true)
    false).DualData C)
  (hobj : ∀ a, d'.obj a = d.obj a)

/-- The drawing of the two cells upside down. -/
abbrev zeroOnePairMirror :=
  ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).isDrawnBy_mirror true false
    h hreg d' hobj).drawing

/-- The drawing is upside down that of the two cells. -/
theorem isUpsideDown_zeroOnePair :
    (zeroOnePairMirror h hreg d' hobj).IsUpsideDown h.drawing
      ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).ribbonEquivMirror true
        false) :=
  (squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).isUpsideDown_mirror true false
    h hreg d' hobj

/-- **The rows upside down**, from the top of the original down. -/
abbrev zeroOnePairMirrorRows (j : Fin 5) : (zeroOnePairMirror h hreg d' hobj).Row :=
  ((isUpsideDown_zeroOnePair h hreg d' hobj).isRowOf (isRowOf_zeroOnePair h j.rev)).row

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B E Q S T V : C}

/-- **The upper coupon upside down.** -/
theorem hasSlabValue_zeroOnePair_mirror1 (u : A ⊗ B ⟶ E ⊗ V)
    (hu : Arrow.mk u = Arrow.mk (d'.coupon zeroOnePairUpper))
    (hE : d.obj (zeroOnePairUpper, 2) = E) (hV : d.obj (zeroOnePairUpper, 0) = V)
    (hA : d.obj (zeroOnePairUpper, 1) = A) (hB : d.obj (zeroOnePairUpper, 3) = B)
    (e₀ : (zeroOnePairMirrorRows h hreg d' hobj 0).word = [(A, true), (B, true), (Q, false)])
    (e₁ : (zeroOnePairMirrorRows h hreg d' hobj 1).word = [(E, true), (V, true), (Q, false)]) :
    Diagram.HasSlabValue hθ (zeroOnePairMirror h hreg d' hobj) (mirrorWindows ∅)
      ((fun z => 1 - z) '' ↑zeroOnePairLevels) (zeroOnePairMirrorRows h hreg d' hobj 0)
      (zeroOnePairMirrorRows h hreg d' hobj 1) ((castIso signedObj e₀).hom ≫
        couponSlab [] [(A, true), (B, true)] [(E, true), (V, true)] [(Q, false)] u ≫
        (castIso signedObj e₁).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan false)
    (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 3) (isRowOf_zeroOnePair h 4)
    (fun w hw => absurd hw (Finset.notMem_empty w)) zeroOnePairUpper
    ((bands_zeroOnePair _).2.2.2.2.2 rfl).1 ((bands_zeroOnePair _).2.2.2.2.2 rfl).2
    (fun t ht => (bands_zeroOnePair t).2.2.2.2.1 ht) (fun c hn => (turns_zeroOnePair c hn).2.2.2)
    (Lc := []) (Rc := [(Q, false)]) u hu
    (by rw [port_zeroOnePairUpper]; exact hE) (by rw [port_zeroOnePairUpper]; exact hV)
    (by rw [port_zeroOnePairUpper]; exact hA) (by rw [port_zeroOnePairUpper]; exact hB)
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₁)
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₀) end_zeroOnePair.2.2.2

/-- **The cap of the first turn upside down.** -/
theorem hasSlabValue_zeroOnePair_mirror2
    (e₁ : (zeroOnePairMirrorRows h hreg d' hobj 1).word = [(E, true), (V, true), (Q, false)])
    (e₂ : (zeroOnePairMirrorRows h hreg d' hobj 2).word =
      [(E, true), (T, false), (T, true), (V, true), (Q, false)]) :
    Diagram.HasSlabValue hθ (zeroOnePairMirror h hreg d' hobj) (mirrorWindows ∅)
      ((fun z => 1 - z) '' ↑zeroOnePairLevels) (zeroOnePairMirrorRows h hreg d' hobj 1)
      (zeroOnePairMirrorRows h hreg d' hobj 2) ((castIso signedObj e₁).hom ≫
        cupSlab θ [(E, true)] T false [(V, true), (Q, false)] ≫
        (castIso signedObj e₂).inv) :=
  PatternPlan.hasSlabValue_cap_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan false)
    (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 2) (isRowOf_zeroOnePair h 3)
    (fun w hw => absurd hw (Finset.notMem_empty w)) (fun t => (bands_zeroOnePair t).2.2.2.1)
    (c := (zeroOnePairLower, 2)) (isTurned_zeroOnePairLower 2 (Or.inl rfl)) turn_mem_zeroOnePair.2
    (fun c' hc' hn' => (turns_zeroOnePair c' hn').2.2.1 hc')
    (Lc := [(E, true)]) (Rc := [(V, true), (Q, false)]) T false
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₂)
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₁)
    fun a b ha hb => Or.inr ((join_zeroOnePair (isTurned_zeroOnePairLower 3 (Or.inr rfl)) _).2
      a b ha hb)

/-- **The lower coupon upside down.** -/
theorem hasSlabValue_zeroOnePair_mirror3 (u : T ⊗ V ⟶ S ⊗ Q)
    (hu : Arrow.mk u = Arrow.mk (d'.coupon zeroOnePairLower))
    (hS : d.obj (zeroOnePairLower, 1) = S) (hQ : d.obj (zeroOnePairLower, 3) = Q)
    (hT : d.obj (zeroOnePairLower, 2) = T) (hV : d.obj (zeroOnePairLower, 0) = V)
    (e₂ : (zeroOnePairMirrorRows h hreg d' hobj 2).word =
      [(E, true), (T, false), (T, true), (V, true), (Q, false)])
    (e₃ : (zeroOnePairMirrorRows h hreg d' hobj 3).word =
      [(E, true), (T, false), (S, true), (Q, true), (Q, false)]) :
    Diagram.HasSlabValue hθ (zeroOnePairMirror h hreg d' hobj) (mirrorWindows ∅)
      ((fun z => 1 - z) '' ↑zeroOnePairLevels) (zeroOnePairMirrorRows h hreg d' hobj 2)
      (zeroOnePairMirrorRows h hreg d' hobj 3) ((castIso signedObj e₂).hom ≫
        couponSlab [(E, true), (T, false)] [(T, true), (V, true)] [(S, true), (Q, true)]
          [(Q, false)] u ≫
        (castIso signedObj e₃).inv) :=
  PatternPlan.hasSlabValue_coupon_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan false)
    (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 1) (isRowOf_zeroOnePair h 2)
    (fun w hw => absurd hw (Finset.notMem_empty w)) zeroOnePairLower
    ((bands_zeroOnePair _).2.2.1 rfl).1 ((bands_zeroOnePair _).2.2.1 rfl).2
    (fun t ht => (bands_zeroOnePair t).2.1 ht) (fun c hn => (turns_zeroOnePair c hn).2.1)
    (Lc := [(E, true), (T, false)]) (Rc := [(Q, false)]) u hu
    (by rw [port_zeroOnePairLower]; exact hS) (by rw [port_zeroOnePairLower]; exact hQ)
    (by rw [port_zeroOnePairLower]; exact hT) (by rw [port_zeroOnePairLower]; exact hV)
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₃)
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₂) end_zeroOnePair.2.1

/-- **The cup of the second turn upside down.** -/
theorem hasSlabValue_zeroOnePair_mirror4
    (e₃ : (zeroOnePairMirrorRows h hreg d' hobj 3).word =
      [(E, true), (T, false), (S, true), (Q, true), (Q, false)])
    (e₄ : (zeroOnePairMirrorRows h hreg d' hobj 4).word = [(E, true), (T, false), (S, true)]) :
    Diagram.HasSlabValue hθ (zeroOnePairMirror h hreg d' hobj) (mirrorWindows ∅)
      ((fun z => 1 - z) '' ↑zeroOnePairLevels) (zeroOnePairMirrorRows h hreg d' hobj 3)
      (zeroOnePairMirrorRows h hreg d' hobj 4) ((castIso signedObj e₃).hom ≫
        capSlab θ [(E, true), (T, false), (S, true)] Q false [] ≫
        (castIso signedObj e₄).inv) :=
  PatternPlan.hasSlabValue_cup_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan false)
    (by simp [zeroOnePairHeight]; norm_num)
    (isRowOf_zeroOnePair h 0) (isRowOf_zeroOnePair h 1)
    (fun w hw => absurd hw (Finset.notMem_empty w)) (fun t => (bands_zeroOnePair t).1)
    (c := (zeroOnePairLower, 3)) (isTurned_zeroOnePairLower 3 (Or.inr rfl)) turn_mem_zeroOnePair.1
    (fun c' hc' hn' => (turns_zeroOnePair c' hn').1 hc')
    (Lc := [(E, true), (T, false), (S, true)]) (Rc := []) Q false
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₄)
    (((isUpsideDown_zeroOnePair h hreg d' hobj).row_word _).symm.trans e₃)
    fun a b ha hb => Or.inl ((join_zeroOnePair _ (isTurned_zeroOnePairLower 2 (Or.inl rfl))).1
      a b ha hb)

end Pair

/-! ### The three cells upside down -/

section Three

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : Boundary C}
  {d : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).DualData C}
  (h : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).system true true).IsDrawnBy
    ((PatternPlan.bands isTurning_zeroOnePlan).shape.turnedRead zeroOneTurns)
    (zeroOnePlan.cuts {0, 1} zeroOneSpots true) d X Y)
  (hreg : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).mirror.system (!true)
    true).IsInnerRegular)
  (d' : ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).mirror.system (!true)
    true).DualData C)
  (hobj : ∀ a, d'.obj a = d.obj a)

/-- The drawing of the three cells upside down. -/
abbrev zeroOneThreeMirror :=
  ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).isDrawnBy_mirror true true
    h hreg d' hobj).drawing

/-- The drawing is upside down that of the three cells. -/
theorem isUpsideDown_zeroOneThree :
    (zeroOneThreeMirror h hreg d' hobj).IsUpsideDown h.drawing
      ((squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).ribbonEquivMirror true
        true) :=
  (squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem).isUpsideDown_mirror true true
    h hreg d' hobj

/-- **The rows upside down**, from the top of the original down. -/
abbrev zeroOneThreeMirrorRows (j : Fin 11) : (zeroOneThreeMirror h hreg d' hobj).Row :=
  ((isUpsideDown_zeroOneThree h hreg d' hobj).isRowOf (isRowOf_zeroOneThree h j.rev)).row

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {A B E F G Q S T Z : C}

/-- **The turn up of `Z` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror1
    (e₀ : (zeroOneThreeMirrorRows h hreg d' hobj 0).word = [(A, true), (B, true), (Q, false)])
    (e₁ : (zeroOneThreeMirrorRows h hreg d' hobj 1).word =
      [(A, true), (B, true), (Z, true), (Z, false), (Q, false)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 0) (zeroOneThreeMirrorRows h hreg d' hobj 1)
      ((castIso signedObj e₀).hom ≫ cupSlab θ [(A, true), (B, true)] Z true [(Q, false)] ≫
        (castIso signedObj e₁).inv) := by
  refine PatternPlan.hasSlabValue_cap_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (9 : Fin 11) < 10 by decide))
    (isRowOf_zeroOneThree h 9) (isRowOf_zeroOneThree h 10)
    (windows_off_zeroOneSlab 9 (by decide)) (bands_notMem_zeroOneSlab 9 (by decide))
    (c := legAt zeroOne_places_mem true four_mem_three 3) ?_ ?_
    (turn_notMem_zeroOne_other four_mem_three (j := 3) rfl)
    (Lc := [(A, true), (B, true)]) (Rc := [(Q, false)]) Z true
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₁)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₀) fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 4 3).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab four_mem_three ((isTurned_zeroOnePlan 4 3).2 rfl)
  · obtain rfl : a = ⟨2, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨3, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

/-- **The coupon of the cell `4` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror2 (t : B ⊗ Z ⟶ F ⊗ Q)
    (ht : Arrow.mk t = Arrow.mk (d'.coupon (legAt zeroOne_places_mem true four_mem_three 0).1))
    (h₂ : d.obj (legAt zeroOne_places_mem true four_mem_three 2) = F)
    (h₀ : d.obj (legAt zeroOne_places_mem true four_mem_three 0) = Q)
    (h₁ : d.obj (legAt zeroOne_places_mem true four_mem_three 1) = B)
    (h₃ : d.obj (legAt zeroOne_places_mem true four_mem_three 3) = Z)
    (e₁ : (zeroOneThreeMirrorRows h hreg d' hobj 1).word =
      [(A, true), (B, true), (Z, true), (Z, false), (Q, false)])
    (e₂ : (zeroOneThreeMirrorRows h hreg d' hobj 2).word =
      [(A, true), (F, true), (Q, true), (Z, false), (Q, false)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 1) (zeroOneThreeMirrorRows h hreg d' hobj 2)
      ((castIso signedObj e₁).hom ≫
        couponSlab [(A, true)] [(B, true), (Z, true)] [(F, true), (Q, true)]
          [(Z, false), (Q, false)] t ≫ (castIso signedObj e₂).inv) := by
  refine PatternPlan.hasSlabValue_coupon_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (8 : Fin 11) < 9 by decide))
    (isRowOf_zeroOneThree h 8) (isRowOf_zeroOneThree h 9)
    (windows_off_zeroOneSlab 8 (by decide)) (legAt zeroOne_places_mem true four_mem_three 0).1
    ?_ ?_ (coupon_notMem_zeroOne_other four_mem_three) (turn_notMem_zeroOneSlab 8 (by decide))
    (Lc := [(A, true)]) (Rc := [(Z, false), (Q, false)]) t ht
    (by rw [port_zeroOneThree]; exact h₂) (by rw [port_zeroOneThree]; exact h₀)
    (by rw [port_zeroOneThree]; exact h₁) (by rw [port_zeroOneThree]; exact h₃)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₂)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₁) fun a ha => ?_
  iterate 2
    rw [missed_legAt, middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
    first
      | exact (coupon_mem_zeroOneSlab four_mem_three).1
      | exact (coupon_mem_zeroOneSlab four_mem_three).2
  rcases ha with ha | ha
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    exact ⟨0, by rw [port_zeroOneThree]; rfl⟩
  · obtain rfl : a = ⟨2, by decide⟩ := Fin.ext ha
    exact ⟨1, by rw [port_zeroOneThree]; rfl⟩

/-- **The crossing under the cell `4` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror3
    (e₂ : (zeroOneThreeMirrorRows h hreg d' hobj 2).word =
      [(A, true), (F, true), (Q, true), (Z, false), (Q, false)])
    (e₃ : (zeroOneThreeMirrorRows h hreg d' hobj 3).word =
      [(A, true), (F, true), (Z, false), (Q, true), (Q, false)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 2) (zeroOneThreeMirrorRows h hreg d' hobj 3)
      ((castIso signedObj e₂).hom ≫
        crossSlab [(A, true), (F, true)] false (Q, true) (Z, false) [(Q, false)] ≫
          (castIso signedObj e₃).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (7 : Fin 11) < 8 by decide))
    (isRowOf_zeroOneThree h 7) (isRowOf_zeroOneThree h 8)
    (bands_notMem_zeroOneSlab 7 (by decide)) (turn_notMem_zeroOneSlab 7 (by decide))
    (Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
      (by simp [zeroOneThreeHeight]; norm_num))
    true (Lc := [(A, true), (F, true)]) (Rc := [(Q, false)]) (y := (Z, false)) (x := (Q, true))
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₃)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₂)
    (fun a b hab => zeroOneThreeBranches_congr (swap_zeroOneHigh a b hab))
    (pair_zeroOneThree h isLeftOn_zeroOneRow_high front_zeroOneRow_high)

/-- **The turn down of `Q` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror4
    (e₃ : (zeroOneThreeMirrorRows h hreg d' hobj 3).word =
      [(A, true), (F, true), (Z, false), (Q, true), (Q, false)])
    (e₄ : (zeroOneThreeMirrorRows h hreg d' hobj 4).word = [(A, true), (F, true), (Z, false)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 3) (zeroOneThreeMirrorRows h hreg d' hobj 4)
      ((castIso signedObj e₃).hom ≫
        capSlab θ [(A, true), (F, true), (Z, false)] Q false [] ≫
          (castIso signedObj e₄).inv) := by
  refine PatternPlan.hasSlabValue_cup_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (6 : Fin 11) < 7 by decide))
    (isRowOf_zeroOneThree h 6) (isRowOf_zeroOneThree h 7)
    (windows_off_zeroOneSlab 6 (by decide)) (bands_notMem_zeroOneSlab 6 (by decide))
    (c := legAt zeroOne_places_mem true four_mem_three 0) ?_ ?_
    (turn_notMem_zeroOne_other four_mem_three (j := 0) rfl)
    (Lc := [(A, true), (F, true), (Z, false)]) (Rc := []) Q false
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₄)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₃) fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 4 0).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab four_mem_three ((isTurned_zeroOnePlan 4 0).2 rfl)
  · obtain rfl : a = ⟨3, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨4, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

/-- **The coupon of the cell `2` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror5 (t : A ⊗ F ⟶ G ⊗ S)
    (ht : Arrow.mk t = Arrow.mk (d'.coupon (legAt zeroOne_places_mem true two_mem_three 0).1))
    (h₂ : d.obj (legAt zeroOne_places_mem true two_mem_three 2) = G)
    (h₀ : d.obj (legAt zeroOne_places_mem true two_mem_three 0) = S)
    (h₁ : d.obj (legAt zeroOne_places_mem true two_mem_three 1) = A)
    (h₃ : d.obj (legAt zeroOne_places_mem true two_mem_three 3) = F)
    (e₄ : (zeroOneThreeMirrorRows h hreg d' hobj 4).word = [(A, true), (F, true), (Z, false)])
    (e₅ : (zeroOneThreeMirrorRows h hreg d' hobj 5).word = [(G, true), (S, true), (Z, false)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 4) (zeroOneThreeMirrorRows h hreg d' hobj 5)
      ((castIso signedObj e₄).hom ≫
        couponSlab [] [(A, true), (F, true)] [(G, true), (S, true)] [(Z, false)] t ≫
          (castIso signedObj e₅).inv) := by
  refine PatternPlan.hasSlabValue_coupon_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (5 : Fin 11) < 6 by decide))
    (isRowOf_zeroOneThree h 5) (isRowOf_zeroOneThree h 6)
    (windows_off_zeroOneSlab 5 (by decide)) (legAt zeroOne_places_mem true two_mem_three 0).1
    ?_ ?_ (coupon_notMem_zeroOne_other two_mem_three) (turn_notMem_zeroOneSlab 5 (by decide))
    (Lc := []) (Rc := [(Z, false)]) t ht
    (by rw [port_zeroOneThree]; exact h₂) (by rw [port_zeroOneThree]; exact h₀)
    (by rw [port_zeroOneThree]; exact h₁) (by rw [port_zeroOneThree]; exact h₃)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₅)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₄) fun a ha => ?_
  iterate 2
    rw [missed_legAt, middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
    first
      | exact (coupon_mem_zeroOneSlab two_mem_three).1
      | exact (coupon_mem_zeroOneSlab two_mem_three).2
  rcases ha with ha | ha
  · obtain rfl : a = ⟨0, by decide⟩ := Fin.ext ha
    exact ⟨0, by rw [port_zeroOneThree]; rfl⟩
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    exact ⟨1, by rw [port_zeroOneThree]; rfl⟩

/-- **The crossing in the second gap upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror6
    (e₅ : (zeroOneThreeMirrorRows h hreg d' hobj 5).word = [(G, true), (S, true), (Z, false)])
    (e₆ : (zeroOneThreeMirrorRows h hreg d' hobj 6).word = [(G, true), (Z, false), (S, true)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 5) (zeroOneThreeMirrorRows h hreg d' hobj 6)
      ((castIso signedObj e₅).hom ≫ crossSlab [(G, true)] false (S, true) (Z, false) [] ≫
        (castIso signedObj e₆).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (4 : Fin 11) < 5 by decide))
    (isRowOf_zeroOneThree h 4) (isRowOf_zeroOneThree h 5)
    (bands_notMem_zeroOneSlab 4 (by decide)) (turn_notMem_zeroOneSlab 4 (by decide))
    (Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
      (by simp [zeroOneThreeHeight]; norm_num))
    true (Lc := [(G, true)]) (Rc := []) (y := (Z, false)) (x := (S, true))
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₆)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₅)
    (fun a b hab => zeroOneThreeBranches_congr (swap_zeroOneGap a b hab))
    (pair_zeroOneThree h isLeftOn_zeroOneRow_gap front_zeroOneRow_gap)

/-- **The turn up of `T` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror7
    (e₆ : (zeroOneThreeMirrorRows h hreg d' hobj 6).word = [(G, true), (Z, false), (S, true)])
    (e₇ : (zeroOneThreeMirrorRows h hreg d' hobj 7).word =
      [(G, true), (T, true), (T, false), (Z, false), (S, true)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 6) (zeroOneThreeMirrorRows h hreg d' hobj 7)
      ((castIso signedObj e₆).hom ≫ cupSlab θ [(G, true)] T true [(Z, false), (S, true)] ≫
        (castIso signedObj e₇).inv) := by
  refine PatternPlan.hasSlabValue_cap_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (3 : Fin 11) < 4 by decide))
    (isRowOf_zeroOneThree h 3) (isRowOf_zeroOneThree h 4)
    (windows_off_zeroOneSlab 3 (by decide)) (bands_notMem_zeroOneSlab 3 (by decide))
    (c := legAt zeroOne_places_mem true three_mem_three 0) ?_ ?_
    (turn_notMem_zeroOne_other three_mem_three (j := 0) rfl)
    (Lc := [(G, true)]) (Rc := [(Z, false), (S, true)]) T true
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₇)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₆) fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 3 0).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab three_mem_three ((isTurned_zeroOnePlan 3 0).2 rfl)
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨2, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

/-- **The crossing over the cell `3` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror8
    (e₇ : (zeroOneThreeMirrorRows h hreg d' hobj 7).word =
      [(G, true), (T, true), (T, false), (Z, false), (S, true)])
    (e₈ : (zeroOneThreeMirrorRows h hreg d' hobj 8).word =
      [(G, true), (T, true), (Z, false), (T, false), (S, true)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 7) (zeroOneThreeMirrorRows h hreg d' hobj 8)
      ((castIso signedObj e₇).hom ≫
        crossSlab [(G, true), (T, true)] false (T, false) (Z, false) [(S, true)] ≫
          (castIso signedObj e₈).inv) :=
  PatternPlan.hasSlabValue_crossing_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (2 : Fin 11) < 3 by decide))
    (isRowOf_zeroOneThree h 2) (isRowOf_zeroOneThree h 3)
    (bands_notMem_zeroOneSlab 2 (by decide)) (turn_notMem_zeroOneSlab 2 (by decide))
    (Icc_subset_Icc (by simp [zeroOneThreeHeight]; norm_num)
      (by simp [zeroOneThreeHeight]; norm_num))
    true (Lc := [(G, true), (T, true)]) (Rc := [(S, true)]) (y := (Z, false)) (x := (T, false))
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₈)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₇)
    (fun a b hab => zeroOneThreeBranches_congr (swap_zeroOneLow a b hab))
    (pair_zeroOneThree h isLeftOn_zeroOneRow_low front_zeroOneRow_low)

/-- **The coupon of the cell `3` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror9 (t : G ⊗ T ⟶ E ⊗ Z)
    (ht : Arrow.mk t = Arrow.mk (d'.coupon (legAt zeroOne_places_mem true three_mem_three 0).1))
    (h₁ : d.obj (legAt zeroOne_places_mem true three_mem_three 1) = E)
    (h₃ : d.obj (legAt zeroOne_places_mem true three_mem_three 3) = Z)
    (h₂ : d.obj (legAt zeroOne_places_mem true three_mem_three 2) = G)
    (h₀ : d.obj (legAt zeroOne_places_mem true three_mem_three 0) = T)
    (e₈ : (zeroOneThreeMirrorRows h hreg d' hobj 8).word =
      [(G, true), (T, true), (Z, false), (T, false), (S, true)])
    (e₉ : (zeroOneThreeMirrorRows h hreg d' hobj 9).word =
      [(E, true), (Z, true), (Z, false), (T, false), (S, true)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 8) (zeroOneThreeMirrorRows h hreg d' hobj 9)
      ((castIso signedObj e₈).hom ≫
        couponSlab [] [(G, true), (T, true)] [(E, true), (Z, true)]
          [(Z, false), (T, false), (S, true)] t ≫ (castIso signedObj e₉).inv) := by
  refine PatternPlan.hasSlabValue_coupon_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (1 : Fin 11) < 2 by decide))
    (isRowOf_zeroOneThree h 1) (isRowOf_zeroOneThree h 2)
    (windows_off_zeroOneSlab 1 (by decide)) (legAt zeroOne_places_mem true three_mem_three 0).1
    ?_ ?_ (coupon_notMem_zeroOne_other three_mem_three) (turn_notMem_zeroOneSlab 1 (by decide))
    (Lc := []) (Rc := [(Z, false), (T, false), (S, true)]) t ht
    (by rw [port_zeroOneThree]; exact h₁) (by rw [port_zeroOneThree]; exact h₃)
    (by rw [port_zeroOneThree]; exact h₂) (by rw [port_zeroOneThree]; exact h₀)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₉)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₈) fun a ha => ?_
  iterate 2
    rw [missed_legAt, middleLevel_zeroOnePlan, abs_rate_div_zeroOnePlan]
    first
      | exact (coupon_mem_zeroOneSlab three_mem_three).1
      | exact (coupon_mem_zeroOneSlab three_mem_three).2
  rcases ha with ha | ha
  · obtain rfl : a = ⟨0, by decide⟩ := Fin.ext ha
    exact ⟨0, by rw [port_zeroOneThree]; rfl⟩
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    exact ⟨1, by rw [port_zeroOneThree]; rfl⟩

/-- **The turn down of `Z` upside down.** -/
theorem hasSlabValue_zeroOneThree_mirror10
    (e₉ : (zeroOneThreeMirrorRows h hreg d' hobj 9).word =
      [(E, true), (Z, true), (Z, false), (T, false), (S, true)])
    (e₁₀ : (zeroOneThreeMirrorRows h hreg d' hobj 10).word = [(E, true), (T, false), (S, true)]) :
    Diagram.HasSlabValue hθ (zeroOneThreeMirror h hreg d' hobj)
      (mirrorWindows zeroOneThreeWindows) ((fun z => 1 - z) '' ↑zeroOneThreeLevels)
      (zeroOneThreeMirrorRows h hreg d' hobj 9) (zeroOneThreeMirrorRows h hreg d' hobj 10)
      ((castIso signedObj e₉).hom ≫ capSlab θ [(E, true)] Z false [(T, false), (S, true)] ≫
        (castIso signedObj e₁₀).inv) := by
  refine PatternPlan.hasSlabValue_cup_tilt_mirror zeroOne_places_mem isCoreTilt_zeroOnePlan
    isSteep_zeroOnePlan _ h hreg d' hobj (isApart_zeroOnePlan true)
    (strictMono_zeroOneThreeHeight (show (0 : Fin 11) < 1 by decide))
    (isRowOf_zeroOneThree h 0) (isRowOf_zeroOneThree h 1)
    (windows_off_zeroOneSlab 0 (by decide)) (bands_notMem_zeroOneSlab 0 (by decide))
    (c := legAt zeroOne_places_mem true three_mem_three 3) ?_ ?_
    (turn_notMem_zeroOne_other three_mem_three (j := 3) rfl)
    (Lc := [(E, true)]) (Rc := [(T, false), (S, true)]) Z false
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₁₀)
    (((isUpsideDown_zeroOneThree h hreg d' hobj).row_word _).symm.trans e₉) fun a b ha hb => ?_
  · rw [missed_legAt]
    exact (isTurned_zeroOnePlan 3 3).2 rfl
  · rw [missed_legAt]
    exact turn_mem_zeroOneSlab three_mem_three ((isTurned_zeroOnePlan 3 3).2 rfl)
  · obtain rfl : a = ⟨1, by decide⟩ := Fin.ext ha
    obtain rfl : b = ⟨2, by decide⟩ := Fin.ext hb
    exact Or.inl ⟨rfl, rfl⟩

end Three

/-! ### The ball -/

open SurgeryHQFT (HasMoveBall placeColour posCoupon negCoupon)
open TensorCat

variable {k : Type v} [Field k] {G : Type w'} [Group G] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] (S : BraidedGCrossed k G C)
  (c : ∀ g, (S.grading.component g).FullSubcategory) (g : Fin 5 → Fin 5 → G)
  (hg : ∀ a b d, a < b → b < d → g a d = g a b * g b d)

set_option maxHeartbeats 2000000 in
/-- **The ball of `{0, 1}` in the negative sign.** -/
theorem hasMoveBall_zeroOne_opposite (hS : S.IsGModular) :
    letI := GModular.neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h) (GModular.isModular_neutral hS)
      false {0, 1} g hg := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have hreg := fun i => isInnerRegular_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
    true (fun i _ hl w => det3_reslot_zeroOne i hl w) i
  have hreg' := isInnerRegular_mirror_squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
    (σ := true) fun i _ hl w => det3_reslot_zeroOne i hl w
  refine PatternPlan.hasMoveBall_plan_mirror_of_presentedVal S c g hg hS (σ := true) (by decide)
    isDrawable_zeroOnePlan zeroOne_places_mem isOrdered_zeroOnePlan isClear_zeroOnePlan
    hreg hreg' ?_
  let N := NeutralBraiding.ofCrossed S
  let F := squeezedCells zeroOnePlan.isTilt_tiltMap zeroOne_places_mem
  have h := fun i => PatternPlan.isDrawnBy_labelled c N (fun h => h) g hg isDrawable_zeroOnePlan
    zeroOne_places_mem isOrdered_zeroOnePlan isClear_zeroOnePlan hreg i
  let d' := fun i => (F.mirror.labelling (!true) g hg i).data c N (fun h => h)
  have hU₂ := isUpsideDown_zeroOnePair (h false) (hreg' false) (d' false) fun _ => rfl
  have hU₃ := isUpsideDown_zeroOneThree (h true) (hreg' true) (d' true) fun _ => rfl
  have hcol : ∀ i a, ((F.labelling true g hg i).data c N (fun h => h)).obj a = _ :=
    fun i a => (FiveCells.obj_of_missed g hg c N (fun h => h) _ true i rfl a.2).trans
      (cellColour_eq_table S c g hg (missed {0, 1} i a.1) a.2)
  have hgc : ∀ i l p (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i), cellSign (!true) i l = p →
      Arrow.mk ((d' i).coupon (legAt zeroOne_places_mem true hl 0).1) =
        cellCoupon g hg c N (fun h => h) l p := fun i l p hl e =>
    (FiveCells.coupon_of_missed g hg c N (fun h => h) F.mirror (!true) i
      (missed_legAt zeroOne_places_mem true hl 0)).trans (by rw [e])
  have hobj : ∀ i l (hl : l ∈ sideSet ({0, 1} : Finset (Fin 5)) i) j,
      ((F.labelling true g hg i).data c N (fun h => h)).obj
        ((legAt zeroOne_places_mem true hl 0).1, j) = _ := fun i l hl j =>
    (FiveCells.obj_of_missed g hg c N (fun h => h) F true i
      (missed_legAt zeroOne_places_mem true hl 0) j).trans (cellColour_eq_table S c g hg l j)
  have w := fun r => (hU₂.row_word (isRowOf_zeroOnePair (h false) r)).trans
    (word_zeroOnePair (h false) (hcol false) r)
  have w' := fun r => (hU₃.row_word (isRowOf_zeroOneThree (h true) r)).trans
    (word_zeroOneThree (h true) (hcol true) r)
  refine SurgeryHQFT.zeroOne_presentedVal (GModular.isModular_neutral hS).1.2 _ _
    (A := placeColour S c g hg 0 3 4) (B := placeColour S c g hg 0 2 3)
    (E := placeColour S c g hg 0 2 4) (F := placeColour S c g hg 0 1 3)
    (G := placeColour S c g hg 0 1 4) (Q := placeColour S c g hg 1 2 3)
    (S := placeColour S c g hg 1 3 4) (T := placeColour S c g hg 1 2 4)
    (V := placeColour S c g hg 2 3 4) (Z := placeColour S c g hg 0 1 2)
    (R := zeroOneThreeMirrorRows (h true) (hreg' true) (d' true) fun _ => rfl)
    (R' := zeroOnePairMirrorRows (h false) (hreg' false) (d' false) fun _ => rfl)
    (hU₃.isLevelled (isLevelled_zeroOneThree (h true))
      (TetraSystem.IsDrawnBy.isFrontPicture_drawing _)
      (TetraSystem.IsDrawnBy.isFramedToViewer_drawing _))
    (hU₂.isLevelled (isLevelled_zeroOnePair (h false))
      (TetraSystem.IsDrawnBy.isFrontPicture_drawing _)
      (TetraSystem.IsDrawnBy.isFramedToViewer_drawing _))
    (Diagram.IsUpsideDown.isRowChain (isRowChain_zeroOneThree (h true)) fun _ => rfl)
    (Diagram.IsUpsideDown.isRowChain (isRowChain_zeroOnePair (h false)) fun _ => rfl)
    (t₁ := negCoupon S c g hg 0 1 2 3) (t₂ := negCoupon S c g hg 0 1 3 4)
    (t₃ := posCoupon S c g hg 0 1 2 4) (u₁ := negCoupon S c g hg 0 2 3 4)
    (u₂ := posCoupon S c g hg 1 2 3 4)
    (w' 10) (w' 9) (w' 8) (w' 7) (w' 6) (w' 5) (w' 4) (w' 3) (w' 2) (w' 1) (w' 0)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (w 4) (w 3) (w 2) (w 1) (w 0) ?_ ?_ ?_ ?_
    (SurgeryHQFT.zeroOne_coupons S c g hg hS)
  · exact hasSlabValue_zeroOneThree_mirror1 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror2 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      ((hgc true 4 false _ (by decide)).trans (cellCoupon_false S c g hg 4)).symm
      (hobj true 4 _ 2) (hobj true 4 _ 0) (hobj true 4 _ 1) (hobj true 4 _ 3) _ _
  · exact hasSlabValue_zeroOneThree_mirror3 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror4 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror5 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      ((hgc true 2 false _ (by decide)).trans (cellCoupon_false S c g hg 2)).symm
      (hobj true 2 _ 2) (hobj true 2 _ 0) (hobj true 2 _ 1) (hobj true 2 _ 3) _ _
  · exact hasSlabValue_zeroOneThree_mirror6 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror7 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror8 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOneThree_mirror9 (h true) (hreg' true) (d' true) (fun _ => rfl) _
      ((hgc true 3 true _ (by decide)).trans (cellCoupon_true S c g hg 3)).symm
      (hobj true 3 _ 1) (hobj true 3 _ 3) (hobj true 3 _ 2) (hobj true 3 _ 0) _ _
  · exact hasSlabValue_zeroOneThree_mirror10 (h true) (hreg' true) (d' true) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOnePair_mirror1 (h false) (hreg' false) (d' false) (fun _ => rfl) _
      ((hgc false 1 false _ (by decide)).trans (cellCoupon_false S c g hg 1)).symm
      (hobj false 1 _ 2) (hobj false 1 _ 0) (hobj false 1 _ 1) (hobj false 1 _ 3) _ _
  · exact hasSlabValue_zeroOnePair_mirror2 (h false) (hreg' false) (d' false) (fun _ => rfl) _ _
  · exact hasSlabValue_zeroOnePair_mirror3 (h false) (hreg' false) (d' false) (fun _ => rfl) _
      ((hgc false 0 true _ (by decide)).trans (cellCoupon_true S c g hg 0)).symm
      (hobj false 0 _ 1) (hobj false 0 _ 3) (hobj false 0 _ 2) (hobj false 0 _ 0) _ _
  · exact hasSlabValue_zeroOnePair_mirror4 (h false) (hreg' false) (d' false) (fun _ => rfl) _ _

end DefectTQFT.MoveBall

end
