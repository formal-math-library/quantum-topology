/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltSlabs

/-!
# Slabs of the mirror image of a drawing with turns

The mirror image of a drawing with turns has at the opposite heights the slab of each event of
the original, from the same numbers: a cup gives a cap, a cap a cup, a crossing the inverse
crossing and a coupon the coupon of the mirrored cell.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_cup_tilt_mirror`,
  `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_cap_tilt_mirror`: the slab under a cup, a cap.
* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_coupon_tilt_mirror`: the slab of a coupon.
* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_crossing_tilt_mirror`: the slab of a crossing.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj valuation)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable {plan : PatternPlan} {P : Finset (Fin 5)}
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {σ i : Bool} {ht : plan.IsTurning}
  {E : EndTurns} {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}
  (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hrun : IsRunning ho σ i cut)
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)
  (hreg : ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular)
  (d' : ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).DualData C)
  (hobj : ∀ a, d'.obj a = d.obj a)
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} (hap : plan.IsApart P i)
  {z z' : ℝ} (hlt : z < z') {n m : ℕ} {e : Fin n → TiltIndex ho σ i}
  {e' : Fin m → TiltIndex ho σ i}
  (hP : h.drawing.IsRowOf (columnLevel z) (tiltBranch ho hc hs hrun h ∘ e))
  (hQ : h.drawing.IsRowOf (columnLevel z') (tiltBranch ho hc hs hrun h ∘ e'))
  (hW : ∀ w ∈ W, w.2 < columnLevel z ∨ columnLevel z' < w.1)
  (hbands : ∀ t, middleLevel (plan.places.symm (missed P i t)) +
        |plan.couponRate (plan.places.symm (missed P i t))| / 1000 < z ∨
    z' < middleLevel (plan.places.symm (missed P i t)) -
        |plan.couponRate (plan.places.symm (missed P i t))| / 1000)

omit [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
include hW in
theorem notMem_mirrorWindows :
    ∀ x ∈ Icc (1 - columnLevel z') (1 - columnLevel z), ∀ w ∈ mirrorWindows W,
      x ∉ Icc w.1 w.2 := fun x hx w hw hx' => by
  rcases mirrorWindows_clear hW w hw with h' | h' <;>
    linarith [hx.1, hx.2, hx'.1, hx'.2]

include hap hlt hW hbands in
/-- **Under a cup is a cap.** -/
theorem hasSlabValue_cup_tilt_mirror
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2)
    (hin : plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∈ Ioo z z')
    (hout : ∀ c', c' ≠ c → plan.IsTurned (missed P i c'.1) c'.2 →
      plan.legZ (missed P i c'.1) c'.2 (plan.turnTime (missed P i c'.1) c'.2) ∉ Icc z z')
    {Lc Rc : List (C × Bool)} (V : C) (p : Bool)
    (hwp : hP.row.word = Lc ++ ([] ++ Rc)) (hwq : hQ.row.word = Lc ++ ([(V, !p), (V, p)] ++ Rc))
    (hjoin : ∀ a b : Fin m, a.1 = Lc.length → b.1 = Lc.length + 1 →
      (e' a = Sum.inl c ∧ e' b = Sum.inr ⟨c, hn⟩) ∨
        (e' a = Sum.inr ⟨c, hn⟩ ∧ e' b = Sum.inl c)) :
    Diagram.HasSlabValue hθ ((squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
        h hreg d' hobj).drawing
      (mirrorWindows W) L
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hQ).row
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hQ).trans hwq)).hom ≫
        listWhiskerLeft signedObj Lc ((appIso signedObj [(V, !p), (V, p)] Rc).hom ≫
          ((valuation θ V).gen (.cap p) : listObj signedObj [(V, !p), (V, p)] ⟶
              listObj signedObj []) ▷ listObj signedObj Rc ≫
            (appIso signedObj [] Rc).inv) ≫
        (castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hP).trans hwp)).inv) :=
  ((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
      h hreg d' hobj).hasSlabValue_cap hP hQ
    (strictMono_columnLevel hlt) (fun t _ hq => plaque_notMem_tilt ho hc hs h t (hbands t) hq)
    (notMem_mirrorWindows hW)
    (hasOneHorizontalBetween_tilt ho hc hs hrun h (faceLevel_far ho hap) hn hin hout) V p hwp hwq
    fun a b ha hb => exists_join_tilt ho hc hs hrun h hn (hjoin a b ha hb) hin

include hap hlt hW hbands in
/-- **Under a cap is a cup.** -/
theorem hasSlabValue_cap_tilt_mirror
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2)
    (hin : plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∈ Ioo z z')
    (hout : ∀ c', c' ≠ c → plan.IsTurned (missed P i c'.1) c'.2 →
      plan.legZ (missed P i c'.1) c'.2 (plan.turnTime (missed P i c'.1) c'.2) ∉ Icc z z')
    {Lc Rc : List (C × Bool)} (V : C) (p : Bool)
    (hwp : hP.row.word = Lc ++ ([(V, p), (V, !p)] ++ Rc)) (hwq : hQ.row.word = Lc ++ ([] ++ Rc))
    (hjoin : ∀ a b : Fin n, a.1 = Lc.length → b.1 = Lc.length + 1 →
      (e a = Sum.inl c ∧ e b = Sum.inr ⟨c, hn⟩) ∨
        (e a = Sum.inr ⟨c, hn⟩ ∧ e b = Sum.inl c)) :
    Diagram.HasSlabValue hθ ((squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
        h hreg d' hobj).drawing
      (mirrorWindows W) L
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hQ).row
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hQ).trans hwq)).hom ≫
        listWhiskerLeft signedObj Lc ((appIso signedObj [] Rc).hom ≫
          ((valuation θ V).gen (.cup p) : listObj signedObj [] ⟶
              listObj signedObj [(V, p), (V, !p)]) ▷ listObj signedObj Rc ≫
            (appIso signedObj [(V, p), (V, !p)] Rc).inv) ≫
        (castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hP).trans hwp)).inv) :=
  ((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
      h hreg d' hobj).hasSlabValue_cup hP hQ
    (strictMono_columnLevel hlt) (fun t _ hq => plaque_notMem_tilt ho hc hs h t (hbands t) hq)
    (notMem_mirrorWindows hW)
    (hasOneHorizontalBetween_tilt ho hc hs hrun h (faceLevel_far ho hap) hn hin hout) V p hwp hwq
    fun a b ha hb => exists_join_tilt ho hc hs hrun h hn (hjoin a b ha hb) hin

include hap hlt hW in
/-- **Upside down a coupon** is the coupon of the mirrored cell, when the two branches above it
are the first ones of its outgoing legs. -/
theorem hasSlabValue_coupon_tilt_mirror
    (t : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card)
    (hlow : z < middleLevel (plan.places.symm (missed P i t)) -
      |plan.couponRate (plan.places.symm (missed P i t))| / 1000)
    (hhigh : middleLevel (plan.places.symm (missed P i t)) +
      |plan.couponRate (plan.places.symm (missed P i t))| / 1000 < z')
    (honly : ∀ t', t' ≠ t → middleLevel (plan.places.symm (missed P i t')) +
          |plan.couponRate (plan.places.symm (missed P i t'))| / 1000 < z ∨
      z' < middleLevel (plan.places.symm (missed P i t')) -
          |plan.couponRate (plan.places.symm (missed P i t'))| / 1000)
    (hturns : ∀ c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4,
      plan.IsTurned (missed P i c.1) c.2 →
      plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∉ Icc z z')
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : b₀ ⊗ b₁ ⟶ a₀ ⊗ a₁)
    (hg : Arrow.mk g = Arrow.mk (d'.coupon t))
    (ha₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 0) = a₀)
    (ha₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 1) = a₁)
    (hb₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 0) = b₀)
    (hb₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 1) = b₁)
    (hwp : hP.row.word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (hwq : hQ.row.word = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ a : Fin m, a.1 = Lc.length ∨ a.1 = Lc.length + 1 →
      ∃ k, e' a = Sum.inl (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true k)) :
    Diagram.HasSlabValue hθ ((squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
        h hreg d' hobj).drawing
      (mirrorWindows W) L
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hQ).row
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hQ).trans hwq)).hom ≫
        listWhiskerLeft signedObj Lc ((appIso signedObj [(b₀, true), (b₁, true)] Rc).hom ≫
          ((tensorListIso signedObj [(b₀, true), (b₁, true)]).inv ≫ g ≫
            (tensorListIso signedObj [(a₀, true), (a₁, true)]).hom) ▷ listObj signedObj Rc ≫
          (appIso signedObj [(a₀, true), (a₁, true)] Rc).inv) ≫
        (castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hP).trans hwp)).inv) := by
  have hq₀ : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hq₁ : ((1 : ℝ), (1 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩
  have hcorner : ∀ t, ∀ q ∈ unitSquare, ∃ w,
      middleLevel (plan.places.symm (missed P i t)) -
          |plan.couponRate (plan.places.symm (missed P i t))| / 1000 ≤ w ∧
      w ≤ middleLevel (plan.places.symm (missed P i t)) +
          |plan.couponRate (plan.places.symm (missed P i t))| / 1000 ∧
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
        ((bands ht).shape.turnedRead E) t q).2.2 = columnLevel w := fun t q hq => by
    obtain ⟨w, hw, e⟩ := readSquare_height_tilt ho hc hs (ht := ht) (E := E) t hq
    exact ⟨w, by linarith [(abs_le.1 hw).1], by linarith [(abs_le.1 hw).2], e⟩
  refine FiveCells.hasSlabValue_coupon_mirror _ σ i h hreg d' hobj hP hQ
    (strictMono_columnLevel hlt) (notMem_mirrorWindows hW)
    (fun r s hs' hz => deriv_height_ne_zero_tilt ho hc hs hrun h hap hturns r hs' hz) t ?_ ?_
    (fun t' ht' => ?_) g hg ha₀ ha₁ hb₀ hb₁ hwp hwq fun a ha => ?_
  · obtain ⟨w, hw, -, e₀⟩ := hcorner t _ hq₀
    rw [e₀]
    exact strictMono_columnLevel (by linarith)
  · obtain ⟨w, -, hw, e₁⟩ := hcorner t _ hq₁
    rw [e₁]
    exact strictMono_columnLevel (by linarith)
  · rcases honly t' ht' with h' | h'
    · obtain ⟨w, -, hw, e₁⟩ := hcorner t' _ hq₁
      rw [e₁]
      exact Or.inl (strictMono_columnLevel (by linarith))
    · obtain ⟨w, hw, -, e₀⟩ := hcorner t' _ hq₀
      rw [e₀]
      exact Or.inr (strictMono_columnLevel (by linarith))
  · obtain ⟨k, hk⟩ := hend a ha
    refine ⟨⟨k, by rw [Function.comp_apply, hk]; rfl⟩, Or.inl ?_⟩
    rw [Function.comp_apply, hk]
    simp only [tiltBranch, Sum.elim_inl]
    unfold firstBranch
    exact h.start_legBranch_of_outgoing _ _ _ _ _ _ _
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing_port t true k) rfl

include hap hlt hbands in
/-- **Upside down a crossing** is the inverse crossing. -/
theorem hasSlabValue_crossing_tilt_mirror
    (hturns : ∀ c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4,
      plan.IsTurned (missed P i c.1) c.2 →
      plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∉ Icc z z')
    (hmid : Icc z z' ⊆ Icc (17 / 40 : ℝ) (143 / 40)) (p : Bool) {Lc Rc : List (C × Bool)}
    {y x : C × Bool}
    (hyp : hP.row.word = Lc ++ y :: x :: Rc) (hyq : hQ.row.word = Lc ++ x :: y :: Rc)
    (hswap : ∀ (a : Fin n) (b : Fin m),
      b.1 = Equiv.swap Lc.length (Lc.length + 1) a.1 → e' b = e a)
    (hpair : ∀ a a', a ≠ a' → ∀ u ∈ tiltTimes ho cut (e a), ∀ u' ∈ tiltTimes ho cut (e a'),
      plan.legZ (missed P i (tiltLeg ho (e a)).1) (tiltLeg ho (e a)).2 u =
        plan.legZ (missed P i (tiltLeg ho (e a')).1) (tiltLeg ho (e a')).2 u' →
      plan.legZ (missed P i (tiltLeg ho (e a)).1) (tiltLeg ho (e a)).2 u ∈ Icc z z' →
      (bands ht).along (plan.legZ (missed P i (tiltLeg ho (e a)).1) (tiltLeg ho (e a)).2 u)
        (((plan.cellSpace (missed P i (tiltLeg ho (e a)).1) (leg (tiltLeg ho (e a)).2 u)).1,
            (plan.cellSpace (missed P i (tiltLeg ho (e a)).1) (leg (tiltLeg ho (e a)).2 u)).2.1) -
          ((plan.cellSpace (missed P i (tiltLeg ho (e a')).1) (leg (tiltLeg ho (e a')).2 u')).1,
            (plan.cellSpace (missed P i (tiltLeg ho (e a')).1)
              (leg (tiltLeg ho (e a')).2 u')).2.1)) = 0 →
      (bands ht).aside (plan.legZ (missed P i (tiltLeg ho (e a)).1) (tiltLeg ho (e a)).2 u)
        (((plan.cellSpace (missed P i (tiltLeg ho (e a)).1) (leg (tiltLeg ho (e a)).2 u)).1,
            (plan.cellSpace (missed P i (tiltLeg ho (e a)).1) (leg (tiltLeg ho (e a)).2 u)).2.1) -
          ((plan.cellSpace (missed P i (tiltLeg ho (e a')).1) (leg (tiltLeg ho (e a')).2 u')).1,
            (plan.cellSpace (missed P i (tiltLeg ho (e a')).1)
              (leg (tiltLeg ho (e a')).2 u')).2.1)) < 0 →
      a.1 = (if p then Lc.length + 1 else Lc.length) ∧
        a'.1 = if p then Lc.length else Lc.length + 1) :
    Diagram.HasSlabValue hθ ((squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
        h hreg d' hobj).drawing
      (mirrorWindows W) L
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hQ).row
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hQ).trans hyq)).hom ≫
        listWhiskerLeft signedObj Lc (passMap signedObj (!p) x [y] Rc) ≫
        (castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hP).trans hyp)).inv) :=
  ((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
      h hreg d' hobj).hasSlabValue_crossing hP hQ
    (strictMono_columnLevel hlt) (fun t _ hq => plaque_notMem_tilt ho hc hs h t (hbands t) hq)
    (fun r _ hs' hz => deriv_height_ne_zero_tilt ho hc hs hrun h hap hturns r hs' hz) p hyp hyq
    (fun a b hab => congrArg (tiltBranch ho hc hs hrun h) (hswap a b hab))
    (front_tilt ho hc hs hrun h hmid _ hpair)

end DefectTQFT.MoveBall.PatternPlan

end
