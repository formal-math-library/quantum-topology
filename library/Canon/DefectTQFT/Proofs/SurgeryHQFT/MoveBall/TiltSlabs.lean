/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.TiltPlumb

/-!
# Slabs of a drawing with turns

Between two rows of a drawing with turns one event happens: a turn joins the two branches of its
leg in a cup or a cap, the branches below a coupon end at it, or two branches change places.
A coupon lies within a thousandth of its rate from its middle level, so each slab is decided by
the heights of the turns and of the coupons and by the signs of finitely many pairings.

## Main results

* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_cup_tilt`,
  `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_cap_tilt`: the slab of a turn.
* `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_coupon_tilt`: the slab of a coupon.
* `DefectTQFT.MoveBall.PatternPlan.front_tilt`,
  `DefectTQFT.MoveBall.PatternPlan.hasSlabValue_crossing_tilt`: the slab of a crossing.
-/

open Set Function CategoryTheory MonoidalCategory RibbonGraphB Autonomous
open DefectTQFT.MoveBall (Bands EndTurns)
open TangleB.RibbonCat (signedObj valuation)
open DefectTQFT.FrobeniusNetwork (HasOneHorizontalBetween)

universe v u

noncomputable section

namespace DefectTQFT.MoveBall.PatternPlan

open DualModel (leg)

variable {plan : PatternPlan} {P : Finset (Fin 5)}
  (ho : ∀ m, plan.places m ∈ P ↔ layerSide m = false) {σ i : Bool} {ht : plan.IsTurning}
  {E : EndTurns} {cut : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4 → ℝ}
  (hc : plan.IsCoreTilt) (hs : plan.IsSteep) (hrun : IsRunning ho σ i cut)

include hc hs in
/-- A coupon is within a thousandth of its rate of the middle level of its position. -/
theorem readSquare_height_tilt (t : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ∃ z, |z - middleLevel (plan.places.symm (missed P i t))| ≤
        |plan.couponRate (plan.places.symm (missed P i t))| / 1000 ∧
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
        ((bands ht).shape.turnedRead E) t q).2.2 = columnLevel z := by
  set q' : ℝ × ℝ := (q.1,
    if ((squeezedCells plan.isTilt_tiltMap ho).system σ i).positive t then q.2 else 1 - q.2)
  have hq' : q' ∈ unitSquare := by
    refine ⟨hq.1, ?_⟩
    show (if _ then q.2 else 1 - q.2) ∈ Icc (0 : ℝ) 1
    split
    · exact hq.2
    · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  obtain ⟨h₁, h₂, -⟩ := square_core hq'
  refine ⟨(plan.cellSpace (missed P i t) (DualModel.square q')).2.2, ?_,
    congrArg (fun x : ℝ × ℝ × ℝ => columnLevel x.2.2)
      (plan.cellChart_squeezedCells_eq _ ho h₁)⟩
  rw [plan.cellSpace_core _ hc hs.slow h₁ h₂]
  dsimp only [DualModel.square]
  rw [add_sub_cancel_left, abs_div, abs_mul, abs_of_pos (show (0 : ℝ) < 50 by norm_num),
    div_le_iff₀ (by norm_num)]
  have hb : |(q'.2 - 1 / 2) / 10| ≤ 1 / 20 :=
    abs_le.2 ⟨by linarith [hq'.2.1], by linarith [hq'.2.2]⟩
  calc |plan.couponRate (plan.places.symm (missed P i t))| * |(q'.2 - 1 / 2) / 10|
      ≤ |plan.couponRate (plan.places.symm (missed P i t))| * (1 / 20) :=
        mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    _ = _ := by ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {d : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).DualData C} {A B : Boundary C}
  (h : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).IsDrawnBy
    ((bands ht).shape.turnedRead E) cut d A B)

include hc hs hrun h in
/-- The height at the turn of a leg. -/
theorem strand_turn {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) :
    (h.strand (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcEquiv
        (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcOf c))
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c
        (plan.turnTime (missed P i c.1) c.2))).2.2 =
      columnLevel (plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2)) := by
  have hu := (h.mem_legTimes_iff c).2 ⟨by linarith [(turnTime_spec hc hs hn).1.1],
    (turnTime_lt_legEnd ho hc hs hrun hn).le⟩
  rw [(h.strand_readParam c hu.1 hu.2).2]
  exact legHeight_eq_legZ ho ht E c hu.1

omit hc hs hrun h in
/-- In a side that keeps bands apart no sewn face is at the height of its coupon. -/
theorem faceLevel_far (hap : plan.IsApart P i)
    (c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4)
    (hm : ((squeezedCells plan.isTilt_tiltMap ho).system σ i).mate c ≠ none) :
    1 / 50 < |faceLevel (plan.places.symm (missed P i c.1))
        (faceSlot plan.places (missed P i c.1) c.2) -
      middleLevel (plan.places.symm (missed P i c.1))| := by
  have hmem : (missed P i c.1).succAbove c.2 ∈ sideSet P i := by
    by_contra hn
    exact hm (dif_neg hn)
  have := hap.face _ (missed_mem P i c.1) c.2 hmem
  rwa [endLevel, if_pos hmem] at this

include hc hs hrun h in
/-- Between heights with no turn nothing is horizontal. -/
theorem deriv_height_ne_zero_tilt (hap : plan.IsApart P i) {z z' : ℝ}
    (hturns : ∀ c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4,
      plan.IsTurned (missed P i c.1) c.2 →
      plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∉ Icc z z')
    (r : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).dualGraph.ribbons) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) 1) (hz : (h.strand r s).2.2 ∈ Icc (columnLevel z) (columnLevel z')) :
    (deriv (h.strand r) s).2.2 ≠ 0 := by
  intro h0
  obtain ⟨c, hn, rfl, rfl⟩ := eq_turn_of_deriv_eq_zero ho hc hs hrun h (faceLevel_far ho hap) r
    hs' h0
  rw [strand_turn ho hc hs hrun h hn] at hz
  exact hturns c hn ⟨strictMono_columnLevel.le_iff_le.1 hz.1,
    strictMono_columnLevel.le_iff_le.1 hz.2⟩

variable [RightRigidCategory C]

include hc hs h in
/-- A coupon stays out of the slabs that avoid it. -/
theorem plaque_notMem_tilt {z z' : ℝ}
    (t : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card)
    (hab : middleLevel (plan.places.symm (missed P i t)) +
          |plan.couponRate (plan.places.symm (missed P i t))| / 1000 < z ∨
      z' < middleLevel (plan.places.symm (missed P i t)) -
          |plan.couponRate (plan.places.symm (missed P i t))| / 1000)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    (h.drawing.plaque t q).2.2 ∉ Icc (columnLevel z) (columnLevel z') := by
  intro hmem
  obtain ⟨w₀, hw₀, e₀⟩ := readSquare_height_tilt ho hc hs (ht := ht) (E := E) t (q := (0, 0))
    ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  obtain ⟨w₁, hw₁, e₁⟩ := readSquare_height_tilt ho hc hs (ht := ht) (E := E) t (q := (1, 1))
    ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩
  obtain ⟨h₀, h₁⟩ := h.plaque_height_mem t hq
  rw [e₀] at h₀
  rw [e₁] at h₁
  have k₀ := strictMono_columnLevel.le_iff_le.1 (h₀.trans hmem.2)
  have k₁ := strictMono_columnLevel.le_iff_le.1 (hmem.1.trans h₁)
  obtain ⟨a₀, -⟩ := abs_le.1 hw₀
  obtain ⟨-, b₁⟩ := abs_le.1 hw₁
  rcases hab with h' | h' <;> linarith

include hc hs hrun h in
/-- The two branches of a turned leg join at its turn. -/
theorem exists_join_tilt {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2) {a b : TiltIndex ho σ i}
    (hab : (a = Sum.inl c ∧ b = Sum.inr ⟨c, hn⟩) ∨ (a = Sum.inr ⟨c, hn⟩ ∧ b = Sum.inl c))
    {z z' : ℝ}
    (hin : plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∈ Ioo z z') :
    (tiltBranch ho hc hs hrun h a).ribbon = (tiltBranch ho hc hs hrun h b).ribbon ∧
      ∃ s, s ∈ Icc (tiltBranch ho hc hs hrun h a).start (tiltBranch ho hc hs hrun h a).stop ∧
        s ∈ Icc (tiltBranch ho hc hs hrun h b).start (tiltBranch ho hc hs hrun h b).stop ∧
        (tiltBranch ho hc hs hrun h a).height s ∈ Icc (columnLevel z) (columnLevel z') := by
  set τ := plan.turnTime (missed P i c.1) c.2
  have hlt := turnTime_lt_legEnd ho hc hs hrun hn
  have hτ₀ : 0 ≤ τ := by linarith [(turnTime_spec hc hs hn).1.1]
  have hribbon : ∀ x, x = Sum.inl c ∨ x = Sum.inr ⟨c, hn⟩ →
      (tiltBranch ho hc hs hrun h x).ribbon =
        ((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcEquiv
          (((squeezedCells plan.isTilt_tiltMap ho).system σ i).arcOf c) := by
    rintro x (rfl | rfl) <;> rfl
  have hmem : ∀ x, x = Sum.inl c ∨ x = Sum.inr ⟨c, hn⟩ →
      ((squeezedCells plan.isTilt_tiltMap ho).system σ i).readParam cut c τ ∈
        Icc (tiltBranch ho hc hs hrun h x).start (tiltBranch ho hc hs hrun h x).stop := by
    rintro x (rfl | rfl) <;> refine (mem_tiltBranch_iff ho hc hs hrun h _).2 ⟨τ, ?_, rfl⟩
    · exact ⟨hτ₀, (firstEnd_of_turned ho hc hs hrun hn).ge⟩
    · exact ⟨le_rfl, hlt.le⟩
  have ha : a = Sum.inl c ∨ a = Sum.inr ⟨c, hn⟩ := hab.imp And.left And.left
  have hb : b = Sum.inl c ∨ b = Sum.inr ⟨c, hn⟩ := (hab.imp And.right And.right).symm
  refine ⟨(hribbon a ha).trans (hribbon b hb).symm, _, hmem a ha, hmem b hb, ?_⟩
  show (h.strand (tiltBranch ho hc hs hrun h a).ribbon _).2.2 ∈ _
  rw [hribbon a ha, strand_turn ho hc hs hrun h hn]
  exact ⟨strictMono_columnLevel.monotone hin.1.le, strictMono_columnLevel.monotone hin.2.le⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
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

include hap hlt hW hbands in
/-- **The slab of a cup**: the two branches of a turned leg join in it. -/
theorem hasSlabValue_cup_tilt
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2)
    (hin : plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∈ Ioo z z')
    (hout : ∀ c', c' ≠ c → plan.IsTurned (missed P i c'.1) c'.2 →
      plan.legZ (missed P i c'.1) c'.2 (plan.turnTime (missed P i c'.1) c'.2) ∉ Icc z z')
    {Lc Rc : List (C × Bool)} (V : C) (p : Bool)
    (hwp : hP.row.word = Lc ++ ([] ++ Rc)) (hwq : hQ.row.word = Lc ++ ([(V, p), (V, !p)] ++ Rc))
    (hjoin : ∀ a b : Fin m, a.1 = Lc.length → b.1 = Lc.length + 1 →
      (e' a = Sum.inl c ∧ e' b = Sum.inr ⟨c, hn⟩) ∨
        (e' a = Sum.inr ⟨c, hn⟩ ∧ e' b = Sum.inl c)) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hwp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [] Rc).hom ≫
        ((valuation θ V).gen (.cup p) : listObj signedObj [] ⟶
            listObj signedObj [(V, p), (V, !p)]) ▷ listObj signedObj Rc ≫
          (appIso signedObj [(V, p), (V, !p)] Rc).inv) ≫ (castIso signedObj hwq).inv) :=
  Diagram.hasSlabValue_cup_of_branches hP hQ (strictMono_columnLevel hlt)
    (fun x hx w hw hx' => by rcases hW w hw with h' | h' <;> linarith [hx.1, hx.2, hx'.1, hx'.2])
    (fun t q hq => plaque_notMem_tilt ho hc hs h t (hbands t) hq)
    (hasOneHorizontalBetween_tilt ho hc hs hrun h (faceLevel_far ho hap) hn hin hout) V p hwp hwq
    fun a b ha hb => exists_join_tilt ho hc hs hrun h hn (hjoin a b ha hb) hin

include hap hlt hW hbands in
/-- **The slab of a cap**: the two branches of a turned leg join in it. -/
theorem hasSlabValue_cap_tilt
    {c : Fin ((squeezedCells plan.isTilt_tiltMap ho).system σ i).card × Fin 4}
    (hn : plan.IsTurned (missed P i c.1) c.2)
    (hin : plan.legZ (missed P i c.1) c.2 (plan.turnTime (missed P i c.1) c.2) ∈ Ioo z z')
    (hout : ∀ c', c' ≠ c → plan.IsTurned (missed P i c'.1) c'.2 →
      plan.legZ (missed P i c'.1) c'.2 (plan.turnTime (missed P i c'.1) c'.2) ∉ Icc z z')
    {Lc Rc : List (C × Bool)} (V : C) (p : Bool)
    (hwp : hP.row.word = Lc ++ ([(V, !p), (V, p)] ++ Rc)) (hwq : hQ.row.word = Lc ++ ([] ++ Rc))
    (hjoin : ∀ a b : Fin n, a.1 = Lc.length → b.1 = Lc.length + 1 →
      (e a = Sum.inl c ∧ e b = Sum.inr ⟨c, hn⟩) ∨
        (e a = Sum.inr ⟨c, hn⟩ ∧ e b = Sum.inl c)) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hwp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [(V, !p), (V, p)] Rc).hom ≫
        ((valuation θ V).gen (.cap p) : listObj signedObj [(V, !p), (V, p)] ⟶
            listObj signedObj []) ▷ listObj signedObj Rc ≫
          (appIso signedObj [] Rc).inv) ≫ (castIso signedObj hwq).inv) :=
  Diagram.hasSlabValue_cap_of_branches hP hQ (strictMono_columnLevel hlt)
    (fun x hx w hw hx' => by rcases hW w hw with h' | h' <;> linarith [hx.1, hx.2, hx'.1, hx'.2])
    (fun t q hq => plaque_notMem_tilt ho hc hs h t (hbands t) hq)
    (hasOneHorizontalBetween_tilt ho hc hs hrun h (faceLevel_far ho hap) hn hin hout) V p hwp hwq
    fun a b ha hb => exists_join_tilt ho hc hs hrun h hn (hjoin a b ha hb) hin

include hap hlt hW in
/-- **The slab of a coupon**, with no turn in it. -/
theorem hasSlabValue_coupon_tilt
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
    {Lc Rc : List (C × Bool)} {a₀ a₁ b₀ b₁ : C} (g : a₀ ⊗ a₁ ⟶ b₀ ⊗ b₁)
    (hg : Arrow.mk g = Arrow.mk (d.coupon t))
    (ha₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 0) = a₀)
    (ha₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false 1) = a₁)
    (hb₀ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 0) = b₀)
    (hb₁ : d.obj (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t true 1) = b₁)
    (hwp : hP.row.word = Lc ++ ([(a₀, true), (a₁, true)] ++ Rc))
    (hwq : hQ.row.word = Lc ++ ([(b₀, true), (b₁, true)] ++ Rc))
    (hend : ∀ a : Fin n, a.1 = Lc.length ∨ a.1 = Lc.length + 1 →
      ∃ k, e a = Sum.inl (t, ((squeezedCells plan.isTilt_tiltMap ho).system σ i).port t false k)) :
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hwp).hom ≫
      listWhiskerLeft signedObj Lc ((appIso signedObj [(a₀, true), (a₁, true)] Rc).hom ≫
        ((tensorListIso signedObj [(a₀, true), (a₁, true)]).inv ≫ g ≫
          (tensorListIso signedObj [(b₀, true), (b₁, true)]).hom) ▷ listObj signedObj Rc ≫
        (appIso signedObj [(b₀, true), (b₁, true)] Rc).inv) ≫
      (castIso signedObj hwq).inv) := by
  have hcorner : ∀ t, ∀ q ∈ unitSquare, ∃ w,
      middleLevel (plan.places.symm (missed P i t)) -
          |plan.couponRate (plan.places.symm (missed P i t))| / 1000 ≤ w ∧
      w ≤ middleLevel (plan.places.symm (missed P i t)) +
          |plan.couponRate (plan.places.symm (missed P i t))| / 1000 ∧
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).readSquare
        ((bands ht).shape.turnedRead E) t q).2.2 = columnLevel w := fun t q hq => by
    obtain ⟨w, hw, e⟩ := readSquare_height_tilt ho hc hs (ht := ht) (E := E) t hq
    obtain ⟨h₀, h₁⟩ := abs_le.1 hw
    exact ⟨w, by linarith, by linarith, e⟩
  have hq₀ : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hq₁ : ((1 : ℝ), (1 : ℝ)) ∈ unitSquare := ⟨⟨zero_le_one, le_rfl⟩, zero_le_one, le_rfl⟩
  refine h.hasSlabValue_coupon_drawing hP hQ (strictMono_columnLevel hlt) ?_
    (fun r s hs' hz => deriv_height_ne_zero_tilt ho hc hs hrun h hap hturns r hs' hz) t ?_ ?_ ?_
    g hg ha₀ ha₁ hb₀ hb₁ hwp hwq ?_
  · intro x hx w hw hx'
    rcases hW w hw with h' | h' <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  · obtain ⟨w, hw, -, e₀⟩ := hcorner t _ hq₀
    rw [e₀]
    exact strictMono_columnLevel (by linarith)
  · obtain ⟨w, -, hw, e₁⟩ := hcorner t _ hq₁
    rw [e₁]
    exact strictMono_columnLevel (by linarith)
  · intro t' ht'
    rcases honly t' ht' with h' | h'
    · obtain ⟨w, -, hw, e₁⟩ := hcorner t' _ hq₁
      rw [e₁]
      exact Or.inl (strictMono_columnLevel (by linarith))
    · obtain ⟨w, hw, -, e₀⟩ := hcorner t' _ hq₀
      rw [e₀]
      exact Or.inr (strictMono_columnLevel (by linarith))
  · intro a ha
    obtain ⟨k, hk⟩ := hend a ha
    refine ⟨⟨k, by rw [Function.comp_apply, hk]; rfl⟩, Or.inl ?_⟩
    rw [Function.comp_apply, hk]
    simp only [tiltBranch, Sum.elim_inl]
    unfold firstBranch
    exact h.stop_legBranch_of_incoming _ _ _ _ _ _ _
      (((squeezedCells plan.isTilt_tiltMap ho).system σ i).outgoing_port t false k) rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **Who is in front in a slab in the middle of the column**: where two branches of a row are
seen at one place the pairing at a right angle to the direction tells. -/
theorem front_tilt (hmid : Icc z z' ⊆ Icc (17 / 40 : ℝ) (143 / 40)) (q : Fin n → Fin n → Prop)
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
      q a a') (a a' : Fin n) (s : ℝ)
    (hs₀ : s ∈ Icc (tiltBranch ho hc hs hrun h (e a)).start (tiltBranch ho hc hs hrun h (e a)).stop)
    (s' : ℝ) (hs₁ : s' ∈ Icc (tiltBranch ho hc hs hrun h (e a')).start
      (tiltBranch ho hc hs hrun h (e a')).stop)
    (hz : (tiltBranch ho hc hs hrun h (e a)).height s ∈ Icc (columnLevel z) (columnLevel z'))
    (heq : (h.drawing.strand (tiltBranch ho hc hs hrun h (e a)).ribbon s).2 =
      (h.drawing.strand (tiltBranch ho hc hs hrun h (e a')).ribbon s').2)
    (hlt' : (h.drawing.strand (tiltBranch ho hc hs hrun h (e a)).ribbon s).1 <
      (h.drawing.strand (tiltBranch ho hc hs hrun h (e a')).ribbon s').1) : q a a' := by
  obtain ⟨u, hu, -, hpt⟩ := exists_point_tiltBranch ho hc hs hrun h (e a) hs₀
  obtain ⟨u', hu', -, hpt'⟩ := exists_point_tiltBranch ho hc hs hrun h (e a') hs₁
  simp only [Diagram.Branch.height, hpt, hpt'] at hz heq hlt'
  have hne : a ≠ a' := fun e' => by
    subst e'
    have := (tiltBranch ho hc hs hrun h (e a)).injOn hs₀ hs₁ (by
      simp only [Diagram.Branch.height, hpt, hpt', heq])
    subst this
    rw [hpt.symm.trans hpt'] at hlt'
    exact lt_irrefl _ hlt'
  set c := tiltLeg ho (e a)
  set c' := tiltLeg ho (e a')
  set X := plan.cellSpace (missed P i c.1) (leg c.2 u) with hX
  set X' := plan.cellSpace (missed P i c'.1) (leg c'.2 u') with hX'
  have hxx : X'.2.2 = X.2.2 :=
    (strictMono_columnLevel.injective (congrArg Prod.snd heq)).symm
  have hx : X.2.2 ∈ Icc z z' :=
    ⟨strictMono_columnLevel.le_iff_le.1 hz.1, strictMono_columnLevel.le_iff_le.1 hz.2⟩
  rw [(bands ht).turnedRead_middle E (hmid hx),
    (bands ht).turnedRead_middle E (hxx.symm ▸ hmid hx)] at heq hlt'
  have hside := congrArg Prod.fst heq
  have hsub := (bands ht).sidePlace_sub (X.1, X.2.1) (X'.1, X'.2.1) X.2.2
  have e : ((X.1, X.2.1, X.2.2) : ℝ × ℝ × ℝ) = X := rfl
  have e' : ((X'.1, X'.2.1, X.2.2) : ℝ × ℝ × ℝ) = X' := by rw [← hxx]
  rw [e, e'] at hsub
  have hs_eq : (bands ht).shape.sidePlace X = (bands ht).shape.sidePlace X' := hside
  have hread := (bands ht).read_sub (p := (X.1, X.2.1)) (q := (X'.1, X'.2.1)) (z := X.2.2)
    (by rw [e, e']; exact hs_eq)
  rw [e, e'] at hread
  exact hpair a a' hne u hu u' hu' hxx.symm hx (by
    rw [hs_eq, sub_self] at hsub
    show (bands ht).along X.2.2 _ = 0
    linarith) (by
    show (bands ht).aside X.2.2 _ < 0
    linarith)

include hap hlt hbands in
/-- **The slab of a crossing**, with no turn in it: where two of its branches are seen at one
place the pairing at a right angle to the direction tells which is nearer. -/
theorem hasSlabValue_crossing_tilt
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
    Diagram.HasSlabValue hθ h.drawing W L hP.row hQ.row ((castIso signedObj hyp).hom ≫
      listWhiskerLeft signedObj Lc (passMap signedObj p y [x] Rc) ≫
        (castIso signedObj hyq).inv) := by
  exact Diagram.hasSlabValue_crossing_of_branches hP hQ (strictMono_columnLevel hlt)
    (fun t q hq => plaque_notMem_tilt ho hc hs h t (hbands t) hq)
    (fun r s hs' hz => deriv_height_ne_zero_tilt ho hc hs hrun h hap hturns r hs' hz) p hyp hyq
    (fun a b hab => congrArg (tiltBranch ho hc hs hrun h) (hswap a b hab))
    (front_tilt ho hc hs hrun h hmid _ hpair)

end DefectTQFT.MoveBall.PatternPlan

end
