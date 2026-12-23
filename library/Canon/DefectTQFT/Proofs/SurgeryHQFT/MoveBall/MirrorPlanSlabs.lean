/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.MirrorChain
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.PlanRows

/-!
# Slabs of the mirror image of an untilted drawing

The mirror image of the drawing of an untilted plan has at the opposite heights the coupon of the
mirrored cell where the original has a coupon and the inverse crossing where it has a crossing,
from the same numbers.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_coupon_plan_mirror`: the slab of a coupon.
* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_crossing_plan_mirror`: the slab of a crossing.
-/

open Set CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable {plan : PatternPlan} {P : Finset (Fin 5)} {i : Bool}
  (ht : plan.IsTurning) (hc : plan.IsCoreTilt) (hf : plan.IsFanned)
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) (σ : Bool) (E : EndTurns)
  {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}
  (hout : ∀ t j, outward (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (t, j)) =
      plan.slotSign (missed P i t) j)
  (hp : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsPlumbed (bands ht) E cut
    (fun t => bandPos.symm (plan.places.symm (missed P i t)))
    (fun c => plan.faceSpot (missed P i c.1) c.2))
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)
  (hr : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsRising
    ((bands ht).shape.turnedRead E) cut)
  (hreg : ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).IsInnerRegular)
  (d' : ((squeezedCells plan.isTilt_tiltMap ho).mirror.system (!σ) i).DualData C)
  (hobj : ∀ a, d'.obj a = d.obj a)
  [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {hθ : TensorCat.IsRibbon θ} {W : Finset (ℝ × ℝ)} {L : Set ℝ} (hap : plan.IsApart P i)
  {z z' : ℝ} {n m : ℕ}
  {e : Fin n → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
  {e' : Fin m → Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
  (hP : h.drawing.IsRowOf (columnLevel z) (h.risingBranch hr ∘ e))
  (hQ : h.drawing.IsRowOf (columnLevel z') (h.risingBranch hr ∘ e'))

include hc hf hp hout hap in
/-- **Upside down a coupon** is the coupon of the mirrored cell, when the two branches above it
start at it or join there its legs at a face. -/
theorem hasSlabValue_coupon_plan_mirror
    (t : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card)
    (hlow : z ≤ middleLevel (plan.places.symm (missed P i t)) - 1 / 50)
    (hhigh : middleLevel (plan.places.symm (missed P i t)) + 1 / 50 ≤ z')
    (honly : ∀ t', t' ≠ t → middleLevel (plan.places.symm (missed P i t')) + 1 / 50 ≤ z ∨
      z' ≤ middleLevel (plan.places.symm (missed P i t')) - 1 / 50)
    (hW : ∀ w ∈ W, w.2 < columnLevel z ∨ columnLevel z' < w.1)
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : b₀ ⊗ b₁ ⟶ a₀ ⊗ a₁)
    (hg : Arrow.mk g = Arrow.mk (d'.coupon t))
    (ha₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 0) = a₀)
    (ha₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 1) = a₁)
    (hb₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 0) = b₀)
    (hb₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 1) = b₁)
    (hwp : hP.row.word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (hwq : hQ.row.word = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ a : Fin m, a.1 = Lc.length ∨ a.1 = Lc.length + 1 → ∃ k,
      e' a = (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true k) ∨
        ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate (t, ((squeezedCells
            plan.isTilt_tiltMap ho).system σ i).port t true k) = some (e' a) ∧
          plan.endLevel P i (missed P i t) (((squeezedCells plan.isTilt_tiltMap ho).system σ
              i).port t true k) ∈ Icc z z') :
    Diagram.HasSlabValue hθ ((squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
        h hreg d' hobj).drawing (mirrorWindows W) L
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
  have hcorner : ∀ t, ∀ q ∈ unitSquare, ∃ w,
      middleLevel (plan.places.symm (missed P i t)) - 1 / 100 ≤ w ∧
      w ≤ middleLevel (plan.places.symm (missed P i t)) + 1 / 100 ∧
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare ((bands ht).shape.turnedRead
          E) t q).2.2 = columnLevel w := fun t q hq => by
    obtain ⟨w, hw, e⟩ := readSquare_height ht hc hf ho σ E t hq
    exact ⟨w, by linarith [(abs_le.1 hw).1], by linarith [(abs_le.1 hw).2], e⟩
  have hq₀ : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hq₁ : ((1 : ℝ), (1 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩
  refine FiveCells.hasSlabValue_coupon_mirror _ σ i h hreg d' hobj hP hQ
    (strictMono_columnLevel (by linarith)) (fun x hx w hw hx' => ?_)
    (fun r s hs _ => TetraSystem.IsDrawnBy.deriv_height_ne_zero hp h hr
      (face_far ho σ hap) r hs) t ?_ ?_ (fun t' ht' => ?_) g hg ha₀ ha₁ hb₀ hb₁ hwp hwq
    fun a ha => ?_
  · rcases mirrorWindows_clear hW w hw with h' | h' <;>
      linarith [hx.1, hx.2, hx'.1, hx'.2]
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
  · obtain ⟨k, hk | ⟨hk, hlev⟩⟩ := hend a ha
    · refine ⟨⟨k, by rw [Function.comp_apply, hk]; rfl⟩, Or.inl ?_⟩
      rw [Function.comp_apply, hk]
      exact h.start_legBranch_of_outgoing _ _ _ _ _ _ _ (((squeezedCells plan.isTilt_tiltMap
          ho).system σ i).outgoing_port t true k) rfl
    -- the branch above goes on past the face in the branch of the leg of the coupon
    have hm := ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate_symm _ _ hk
    have hin : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing (e' a) = false := by
      rw [((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing_mate hm,
        ((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing_port t true k]
      rfl
    obtain ⟨hβ, -, s, hs, hs', hh⟩ := joins_at_face (plan := plan) ht ho σ E h hr hm hin
    refine ⟨⟨k, congrArg (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcEquiv ·)
        (TetraSystem.arcOf_eq_of_mate hk).symm⟩,
      Or.inr ⟨h.risingBranch hr (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true
          k), hβ.symm,
        h.start_legBranch_of_outgoing _ _ _ _ _ _ _ (((squeezedCells plan.isTilt_tiltMap ho).system
            σ i).outgoing_port t true k) rfl,
        s, hs', hs, ?_⟩⟩
    have hend' := height_legEnd ht ho σ E hout hp h hr (t, ((squeezedCells plan.isTilt_tiltMap
        ho).system σ i).port t true k)
    simp only [TetraSystem.IsDrawnBy.legEnd, hk, Option.elim] at hend'
    show (h.risingBranch hr (e' a)).height s ∈ _
    rw [show (h.risingBranch hr (e' a)).height s = _ from
      congrArg (fun r => (h.drawing.strand r s).2.2) hβ]
    refine mem_of_eq_of_mem (hh.trans (congrArg columnLevel hend')) ?_
    exact ⟨strictMono_columnLevel.monotone hlev.1, strictMono_columnLevel.monotone hlev.2⟩

include hc hf hp hap in
/-- **Upside down a crossing** is the inverse crossing. -/
theorem hasSlabValue_crossing_plan_mirror (hlt : z < z')
    (hbands : ∀ t, middleLevel (plan.places.symm (missed P i t)) + 1 / 50 ≤ z ∨
      z' ≤ middleLevel (plan.places.symm (missed P i t)) - 1 / 50)
    (p : Bool) {Lc Rc : List (C × Bool)} {y t : C × Bool}
    (hyp : hP.row.word = Lc ++ y :: t :: Rc) (hyq : hQ.row.word = Lc ++ t :: y :: Rc)
    (hswap : ∀ (a : Fin n) (b : Fin m),
      b.1 = Equiv.swap Lc.length (Lc.length + 1) a.1 → e' b = e a)
    (hpair : ∀ a a', a ≠ a' → ∀ x ∈ Icc z z',
      (bands ht).along x (plan.faceSpot (missed P i (e a).1) (e a).2 -
        plan.faceSpot (missed P i (e a').1) (e a').2) = 0 →
      x ∈ Icc (17 / 40 : ℝ) (143 / 40) ∧
        ((bands ht).aside x (plan.faceSpot (missed P i (e a).1) (e a).2 -
          plan.faceSpot (missed P i (e a').1) (e a').2) < 0 →
        a.1 = (if p then Lc.length + 1 else Lc.length) ∧
          a'.1 = if p then Lc.length else Lc.length + 1)) :
    Diagram.HasSlabValue hθ ((squeezedCells plan.isTilt_tiltMap ho).isDrawnBy_mirror σ i
        h hreg d' hobj).drawing (mirrorWindows W) L
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hQ).row
      (((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
          h hreg d' hobj).isRowOf hP).row
      ((castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hQ).trans hyq)).hom ≫
        listWhiskerLeft signedObj Lc (passMap signedObj (!p) t [y] Rc) ≫
        (castIso signedObj
          ((((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i
              h hreg d' hobj).row_word hP).trans hyp)).inv) := by
  refine ((squeezedCells plan.isTilt_tiltMap ho).isUpsideDown_mirror σ i h hreg d'
      hobj).hasSlabValue_crossing hP hQ
    (strictMono_columnLevel hlt) (fun t _ hq => plaque_notMem ht hc hf ho σ E h t (hbands t) hq)
    (fun r _ hs _ => TetraSystem.IsDrawnBy.deriv_height_ne_zero hp h hr (face_far ho σ hap) r hs)
    p hyp hyq (fun a b hab => congrArg (h.risingBranch hr) (hswap a b hab))
    (TetraSystem.IsDrawnBy.front_risingBranch hp h hr (fun a x hx => ?_) _ hpair)
  rw [bandHeight_symm, le_abs]
  rcases hbands (e a).1 with h' | h'
  · exact Or.inl (by linarith [hx.1])
  · exact Or.inr (by linarith [hx.2])

end DefectTQFT.MoveBall.PatternPlan

end
