import Canon.CobordismLow.DimensionOne.Proofs.Open.Straighten
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Moving
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Region
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.TurnedFrame

/-!
# Frames and labels over a straight fold of sign one become those of a pair

The region of the model of a straight fold of sign one contracts onto a point of the fold over the
box: the first time moves linearly to it while the second coordinate keeps its sign and is cut to
the heights which stay in the box, and then the second coordinate shrinks.  For aligned frames
oriented along the region the labels move linearly to the first coordinates of the frames; then
the frames are read along the contraction and turn to the rotated ones with the same first
coordinates.  At the end they are constant on each member.

## Main definitions

* `CobordismLow.Sites.straightContraction`: the contraction of the region.
* `CobordismLow.Sites.BirthData.contracted`, `centreDirection`: the data along the deformation,
  and the first coordinates of the frame at the point the region shrinks to.

## Main results

* `CobordismLow.Sites.BirthData.contracted_zero`, `contracted_one`: it goes from the data to
  those of the rotated frames.
* `CobordismLow.Sites.BirthData.contracted_comap`: it is natural in the parameters.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (shiftStage moveStage moveStage_mem shiftStage_eq_one stage_zero_one)
open CobordismLow.Slices (Directions)
open scoped Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {k : Fin 2 → ℕ}

/-- A straight fold read along a map of parameters is straight. -/
theorem IsStraightFold.comap {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}
    (h : IsStraightFold D μ p q) (φ : C(P', P)) :
    IsStraightFold (D.comap φ) (fun z ↦ μ (z.1, φ z.2)) (p.comp φ) (q.comp φ) where
  smooth := (h.smooth.pullback φ.continuous).mono fun _ _ ↦ trivial
  third s := h.third (φ s)
  inside s := h.inside (φ s)
  first s := h.first (φ s)
  left s := h.left (φ s)
  right s := h.right (φ s)
  rise s := h.rise (φ s)
  window s := h.window (φ s)

section Contraction

/-- The first time moved linearly to `c`, by twice the share until all is done. -/
def slideFirst (c : P → ℝ) (t : I) (x : (Fin 2 → ℝ) × P) : ℝ :=
  c x.2 + (1 - shiftStage t) * (x.1 0 - c x.2)

/-- The second coordinate over a first time `Z`: of the same sign, at most the height of the
last time over the fold, and beyond the lower end of the box. -/
def slideSecond (D : MovingGrid P k) (μ : ℝ × P → ℝ) (Z : ℝ) (x : (Fin 2 → ℝ) × P) : ℝ :=
  if 0 ≤ x.1 1 then
    min √(μ (x.1 0, x.2) + x.1 1 ^ 2 - μ (Z, x.2)) (x.1 1 + √(D.lo 1 0 x.2 - μ (Z, x.2)))
  else max (-√(μ (x.1 0, x.2) + x.1 1 ^ 2 - μ (Z, x.2)))
    (x.1 1 - √(D.lo 1 0 x.2 - μ (Z, x.2)))

/-- The contraction of the region of a straight fold onto the point of the fold at `c`. -/
def straightContraction (D : MovingGrid P k) (μ : ℝ × P → ℝ) (c : P → ℝ) (t : I)
    (x : (Fin 2 → ℝ) × P) : Fin 2 → ℝ :=
  ![slideFirst c t x, (1 - moveStage t) * slideSecond D μ (slideFirst c t x) x]

/-- Unmoved, the contraction is the identity. -/
theorem straightContraction_zero (D : MovingGrid P k) (μ : ℝ × P → ℝ) (c : P → ℝ)
    (x : (Fin 2 → ℝ) × P) : straightContraction D μ c 0 x = x.1 := by
  obtain ⟨h₁, h₂, -⟩ := stage_zero_one
  have hX : slideFirst c 0 x = x.1 0 := by simp [slideFirst, h₁]
  refine funext (Fin.forall_fin_two.2 ⟨hX, ?_⟩)
  simp only [straightContraction, Matrix.cons_val_one, Matrix.cons_val_fin_one, h₂, sub_zero,
    one_mul, hX, slideSecond, add_sub_cancel_left, Real.sqrt_sq_eq_abs]
  split_ifs with hY
  · rw [abs_of_nonneg hY, min_eq_left (le_add_of_nonneg_right (Real.sqrt_nonneg _))]
  · rw [abs_of_neg (not_le.1 hY), neg_neg,
      max_eq_left (sub_le_self _ (Real.sqrt_nonneg _))]

/-- At the end it is the point of the fold. -/
theorem straightContraction_one (D : MovingGrid P k) (μ : ℝ × P → ℝ) (c : P → ℝ)
    (x : (Fin 2 → ℝ) × P) : straightContraction D μ c 1 x = ![c x.2, 0] := by
  obtain ⟨-, -, h₂⟩ := stage_zero_one
  simp [straightContraction, slideFirst, h₂, shiftStage_eq_one (h₂.symm ▸ zero_lt_one)]

variable {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)} (h : IsStraightFold D μ p q)
  {c : P → ℝ} (hc : ∀ s, c s ∈ spanFold D μ s)

omit [TopologicalSpace P] in
/-- The moved first time lies between `c` and the given one. -/
theorem slideFirst_mem_uIcc (c : P → ℝ) (t : I) (x : (Fin 2 → ℝ) × P) :
    slideFirst c t x ∈ uIcc (c x.2) (x.1 0) := by
  have ht : shiftStage t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  exact (convex_uIcc _ _).add_smul_sub_mem left_mem_uIcc right_mem_uIcc
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩

include h hc

/-- The moved second coordinate stays over the box, and the fold is in it where this vanishes. -/
theorem slideSecond_spec {x : (Fin 2 → ℝ) × P} (hx : foldTimes 1 μ x ∈ D.span x.2) {Z : ℝ}
    (hZ : Z ∈ uIcc (c x.2) (x.1 0)) :
    μ (Z, x.2) + slideSecond D μ Z x ^ 2 ∈ Ioo (D.lo 1 0 x.2) (D.hi 1 (Fin.last _) x.2) ∧
      (x.1 1 = 0 → D.lo 1 0 x.2 < μ (Z, x.2)) := by
  obtain ⟨u, s⟩ := x
  have hu₀ : u 0 ∈ Ioo (D.lo 0 0 s) (D.hi 0 (Fin.last _) s) := hx 0
  have hu₁ : μ (u 0, s) + 1 * u 1 ^ 2 ∈ Ioo (D.lo 1 0 s) (D.hi 1 (Fin.last _) s) := hx 1
  rw [one_mul] at hu₁
  have htop : μ (Z, s) < D.hi 1 (Fin.last _) s :=
    h.lt_top_of_mem_uIcc (hc s) hu₀.1 hu₀.2
      (by linarith [hu₁.2, sq_nonneg (u 1)]) hZ
  have hzero : u 1 = 0 → D.lo 1 0 s < μ (Z, s) := fun h₀ ↦
    h.bottom_lt_of_mem_uIcc (hc s) hu₀.1 hu₀.2 (by simpa [h₀] using hu₁.1) hZ
  refine ⟨?_, hzero⟩
  set S := √(μ (u 0, s) + u 1 ^ 2 - μ (Z, s))
  set E := √(D.lo 1 0 s - μ (Z, s))
  have hsq : slideSecond D μ Z (u, s) ^ 2 = min S (|u 1| + E) ^ 2 := by
    simp only [slideSecond]
    split_ifs with hY
    · rw [abs_of_nonneg hY]
    · rw [abs_of_neg (not_le.1 hY), ← neg_sq]
      congr 1
      rw [show u 1 - E = -(-u 1 + E) by ring, max_neg_neg, neg_neg]
  show μ (Z, s) + slideSecond D μ Z (u, s) ^ 2 ∈ _
  rw [hsq]
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (D.lo 1 0 s) (μ (Z, s)) with hlo | hlo
    · linarith [sq_nonneg (min S (|u 1| + E))]
    · have hY : 0 < |u 1| := abs_pos.2 fun h₀ ↦ (hzero h₀).not_ge hlo
      have hlt : E < min S (|u 1| + E) := lt_min
        (Real.sqrt_lt_sqrt (sub_nonneg.2 hlo) (by linarith [hu₁.1]))
        (lt_add_of_pos_left E hY)
      have : D.lo 1 0 s - μ (Z, s) < min S (|u 1| + E) ^ 2 :=
        (Real.sq_sqrt (sub_nonneg.2 hlo)).symm.trans_lt
          (pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero)
      linarith
  · have hle : min S (|u 1| + E) ^ 2 ≤ S ^ 2 :=
      pow_le_pow_left₀ (le_min (Real.sqrt_nonneg _)
        (add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))) (min_le_left _ _) 2
    rcases le_total 0 (μ (u 0, s) + u 1 ^ 2 - μ (Z, s)) with e | e
    · rw [Real.sq_sqrt e] at hle
      linarith [hu₁.2]
    · rw [show S = 0 from Real.sqrt_eq_zero'.2 e] at hle ⊢
      linarith

/-- **The contraction stays in the region.** -/
theorem foldTimes_straightContraction_mem_span {x : (Fin 2 → ℝ) × P}
    (hx : foldTimes 1 μ x ∈ D.span x.2) (t : I) :
    foldTimes 1 μ (straightContraction D μ c t x, x.2) ∈ D.span x.2 := by
  have hZ := slideFirst_mem_uIcc c t x
  intro r
  fin_cases r
  · exact ⟨(lt_min (hc x.2 0).1 (hx 0).1).trans_le hZ.1,
      hZ.2.trans_lt (max_lt (hc x.2 0).2 (hx 0).2)⟩
  · show μ (slideFirst c t x, x.2) +
      1 * ((1 - moveStage t) * slideSecond D μ (slideFirst c t x) x) ^ 2 ∈ Ioo _ _
    rw [one_mul]
    rcases (moveStage_mem t).1.eq_or_lt with e | e
    · rw [← e, sub_zero, one_mul]
      exact (slideSecond_spec h hc hx hZ).1
    · have hs : slideFirst c t x = c x.2 := by simp [slideFirst, shiftStage_eq_one e]
      rw [hs, mul_pow]
      exact (convex_Ioo _ _).add_smul_mem (x := μ (c x.2, x.2)) (hc x.2 1)
        (y := slideSecond D μ (c x.2) x ^ 2) (slideSecond_spec h hc hx left_mem_uIcc).1
        ⟨sq_nonneg _, pow_le_one₀ (sub_nonneg.2 (moveStage_mem t).2)
          (sub_le_self _ (moveStage_mem t).1)⟩

/-- **The contraction is continuous on the region.** -/
theorem continuousOn_straightContraction (hcont : Continuous c) :
    ContinuousOn (fun z : ((Fin 2 → ℝ) × P) × I ↦ straightContraction D μ c z.2 z.1)
      {z | foldTimes 1 μ z.1 ∈ D.span z.1.2} := by
  have hμ : Continuous μ := continuousOn_univ.1 h.smooth.continuousOn
  have hX : Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦ slideFirst c z.2 z.1 := by
    unfold slideFirst shiftStage
    fun_prop
  have hY : Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦ z.1.1 1 := by fun_prop
  have hS : Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦
      √(μ (z.1.1 0, z.1.2) + z.1.1 1 ^ 2 - μ (slideFirst c z.2 z.1, z.1.2)) := by fun_prop
  have hE : Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦
      √(D.lo 1 0 z.1.2 - μ (slideFirst c z.2 z.1, z.1.2)) := by fun_prop
  have hmove : Continuous fun z : ((Fin 2 → ℝ) × P) × I ↦ (1 : ℝ) - moveStage z.2 := by
    unfold moveStage
    fun_prop
  refine continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨hX.continuousOn, hmove.continuousOn.mul ?_⟩)
  refine ContinuousOn.if (fun z hz ↦ ?_) (hS.min (hY.add hE)).continuousOn
    (hS.neg.max (hY.sub hE)).continuousOn
  have h₀ : (0 : ℝ) = z.1.1 1 := frontier_le_subset_eq continuous_const hY hz.2
  have hlo := (slideSecond_spec h hc hz.1 (slideFirst_mem_uIcc c z.2 z.1)).2 h₀.symm
  rw [← h₀, Real.sqrt_eq_zero'.2 (sub_nonpos.2 hlo.le), sub_zero, add_zero,
    min_eq_right (Real.sqrt_nonneg _), max_eq_right (neg_nonpos.2 (Real.sqrt_nonneg _))]

end Contraction

/-- The first coordinates of a frame label it aligned for `ε = 1`. -/
theorem isAligned_firstColumn {M : Fin 2 → Fin 2 → ℝ} (h : frameDet M ≠ 0) (c : ℝ) :
    IsAligned 1 c M (M 0 0, M 1 0) := by
  have hX : labelX M (M 0 0, M 1 0) = 1 := by
    rw [labelX, div_eq_one_iff_eq h, frameDet]
    ring
  have hY : labelY M (M 0 0, M 1 0) = 0 := by simp [labelY, mul_comm]
  exact ⟨h, Or.inl ⟨rfl, by rw [hX]; exact one_pos, by rw [hX, hY]; norm_num⟩⟩

namespace BirthData

variable {m : ℕ} (X : BirthData P k m 1) {p q : C(P, ℝ)}
  (h : IsStraightFold X.grid X.profile p q) (c : C(P, ℝ))
  (hc : ∀ s, c s ∈ spanFold X.grid X.profile s)
  (hpos : ∀ x, foldTimes 1 X.profile x ∈ X.grid.span x.2 → 0 < frameDet (X.frame x))

/-- The share of the contraction, which begins when the labels are standard. -/
def laterShare (w : I) : I :=
  ⟨moveStage w, moveStage_mem w⟩

/-- The frame along the deformation. -/
def contractedFrame (x : (Fin 2 → ℝ) × P × I) : Fin 2 → Fin 2 → ℝ :=
  turnedTowards (moveStage x.2.2)
    (X.frame (straightContraction X.grid X.profile c (laterShare x.2.2) (x.1, x.2.1), x.2.1))

/-- The label along the deformation. -/
def contractedTag (x : (Fin 2 → ℝ) × P × I) : ℝ × ℝ :=
  (1 - shiftStage x.2.2) • X.tag (x.1, x.2.1) +
    shiftStage x.2.2 • (X.contractedFrame c x 0 0, X.contractedFrame c x 1 0)

/-- The continuous frame along the deformation. -/
theorem continuousOn_contractedFrame
    (h : IsStraightFold X.grid X.profile p q) (hc : ∀ s, c s ∈ spanFold X.grid X.profile s) :
    ContinuousOn (X.contractedFrame c)
      {x | foldTimes 1 X.profile (x.1, x.2.1) ∈ X.grid.span x.2.1} := by
  have hσ : Continuous fun x : (Fin 2 → ℝ) × P × I ↦ moveStage x.2.2 := by
    unfold moveStage
    fun_prop
  have hK := (continuousOn_straightContraction h hc c.continuous).comp
    (f := fun x : (Fin 2 → ℝ) × P × I ↦ ((x.1, x.2.1), laterShare x.2.2))
    (Continuous.continuousOn (Continuous.prodMk (by fun_prop) (hσ.subtype_mk _)))
    (fun x hx ↦ hx)
  have hF := X.model.continuousOn_frame.comp (hK.prodMk
    (continuous_fst.comp continuous_snd).continuousOn)
    fun x hx ↦ foldTimes_straightContraction_mem_span h hc hx _
  have hT : Continuous fun z : ℝ × (Fin 2 → Fin 2 → ℝ) ↦ turnedTowards z.1 z.2 := by
    unfold turnedTowards
    fun_prop
  exact hT.comp_continuousOn (hσ.continuousOn.prodMk hF)

include hpos in
/-- The frames along the deformation are positively oriented. -/
theorem frameDet_contractedFrame_pos
    (h : IsStraightFold X.grid X.profile p q) (hc : ∀ s, c s ∈ spanFold X.grid X.profile s)
    {x : (Fin 2 → ℝ) × P × I} (hx : foldTimes 1 X.profile (x.1, x.2.1) ∈ X.grid.span x.2.1) :
    0 < frameDet (X.contractedFrame c x) :=
  frameDet_turnedTowards_pos
    (hpos _ (foldTimes_straightContraction_mem_span h hc (x := (x.1, x.2.1)) hx _))
    (moveStage_mem _)

/-- Before the contraction begins the frame is the given one. -/
theorem contractedFrame_of_le {x : (Fin 2 → ℝ) × P × I} (hx : moveStage x.2.2 = 0) :
    X.contractedFrame c x = X.frame (x.1, x.2.1) := by
  have e : laterShare x.2.2 = 0 := Subtype.ext hx
  simp only [contractedFrame, hx, e, straightContraction_zero]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [turnedTowards]

/-- **The deformation of the data to those of rotated frames.** -/
def contracted : BirthData (P × I) k m 1 :=
  ofStraight (Or.inl rfl) (h.comap ⟨Prod.fst, continuous_fst⟩) X.colour (X.contractedFrame c)
    (X.contractedTag c) (X.continuousOn_contractedFrame c h hc)
    (by
      have hσ : Continuous fun x : (Fin 2 → ℝ) × P × I ↦ shiftStage x.2.2 := by
        unfold shiftStage
        fun_prop
      have hF := X.continuousOn_contractedFrame c h hc
      exact ((continuous_const.sub hσ).continuousOn.smul
        (X.continuousOn_tag.comp (by fun_prop) fun x hx ↦ hx)).add
          (hσ.continuousOn.smul (((continuous_apply_apply 0 0).comp_continuousOn hF).prodMk
            ((continuous_apply_apply 1 0).comp_continuousOn hF))))
    fun x hx ↦ by
      have hd := (X.frameDet_contractedFrame_pos c hpos h hc hx).ne'
      rcases (moveStage_mem x.2.2).1.eq_or_lt with e | e
      · have hM := X.contractedFrame_of_le c e.symm
        rw [hM] at hd
        have hA := X.aligned (x.1, x.2.1) hx
        simp only [contractedTag, hM]
        exact hA.combine (isAligned_firstColumn hd _) (fun e ↦ by norm_num at e)
          (sub_nonneg.2 (min_le_right _ _)) (le_min (by linarith [x.2.2.2.1]) zero_le_one)
          (sub_add_cancel _ _)
      · simp only [contractedTag, shiftStage_eq_one e, sub_self, zero_smul, one_smul, zero_add]
        exact isAligned_firstColumn hd _

/-- The first coordinates of the frame at the point the region shrinks to. -/
def centreDirection : C(P, Directions) where
  toFun s := ⟨![X.frame (![c s, 0], s) 0 0, X.frame (![c s, 0], s) 1 0], fun e ↦ by
    have hd := hpos (![c s, 0], s) (by simpa [foldTimes, spanFold] using hc s)
    simp [frameDet, show X.frame (![c s, 0], s) 0 0 = 0 from congrFun e 0,
      show X.frame (![c s, 0], s) 1 0 = 0 from congrFun e 1] at hd⟩
  continuous_toFun := by
    have hF : Continuous fun s ↦ X.frame (![c s, 0], s) :=
      X.model.continuousOn_frame.comp_continuous (by fun_prop) fun s ↦ by
        simpa [foldTimes, spanFold] using hc s
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · show Continuous fun s ↦ X.frame (![c s, 0], s) 0 0
      exact (continuous_apply_apply (0 : Fin 2) (0 : Fin 2)).comp hF
    · show Continuous fun s ↦ X.frame (![c s, 0], s) 1 0
      exact (continuous_apply_apply (1 : Fin 2) (0 : Fin 2)).comp hF

/-- The centre directions are natural in the parameters. -/
theorem centreDirection_comap {X' : BirthData P' k m 1} {φ : C(P', P)} (hX : X'.Agrees (X.comap φ))
    {c' : C(P', ℝ)} (hc' : ∀ s, c' s ∈ spanFold X'.grid X'.profile s)
    (hpos' : ∀ x, foldTimes 1 X'.profile x ∈ X'.grid.span x.2 → 0 < frameDet (X'.frame x))
    (hφ : ∀ s, c' s = c (φ s)) (s : P') :
    X'.centreDirection c' hc' hpos' s = X.centreDirection c hc hpos (φ s) := by
  have e := (hX.coords ![c' s, 0] s (by simpa [foldTimes, spanFold] using hc' s)).1
  refine Subtype.ext ?_
  show ![X'.frame (![c' s, 0], s) 0 0, X'.frame (![c' s, 0], s) 1 0] =
    ![X.frame (![c (φ s), 0], φ s) 0 0, X.frame (![c (φ s), 0], φ s) 1 0]
  rw [← e, hφ]
  rfl

/-- **It starts at the data.** -/
theorem contracted_zero :
    X.Agrees ((X.contracted h c hc hpos).comap
      ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))) where
  colour := rfl
  grid := rfl
  profile _ _ := rfl
  coords u s _ := by
    obtain ⟨h₁, h₂, -⟩ := stage_zero_one
    have hM : X.contractedFrame c (u, s, 0) = X.frame (u, s) := X.contractedFrame_of_le c h₂
    refine ⟨hM, ?_⟩
    show X.contractedTag c (u, s, 0) = _
    simp [contractedTag, h₁]

/-- **It ends at the data of the rotated frames at the point the region shrinks to.** -/
theorem contracted_one :
    (ofPair rotatedFrames (Or.inl rfl) h X.colour (X.centreDirection c hc hpos)).Agrees
      ((X.contracted h c hc hpos).comap
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1))) where
  colour := rfl
  grid := rfl
  profile _ _ := rfl
  coords u s _ := by
    obtain ⟨-, -, h₂⟩ := stage_zero_one
    have e : laterShare (1 : I) = 1 := Subtype.ext h₂
    have hM : X.contractedFrame c (u, s, 1) =
        rotatedFrames.frame (X.centreDirection c hc hpos s) := by
      simp only [contractedFrame, e, straightContraction_one, h₂]
      funext i j
      fin_cases i <;> fin_cases j <;> simp [turnedTowards, rotatedFrames, centreDirection]
    refine ⟨hM, ?_⟩
    show X.contractedTag c (u, s, 1) = _
    simp [contractedTag, hM, shiftStage_eq_one (h₂.symm ▸ zero_lt_one), ofPair, ofStraight,
      rotatedFrames, centreDirection]

/-- **The deformation is natural in the parameters.** -/
theorem contracted_comap {X' : BirthData P' k m 1} {φ : C(P', P)} (hX : X'.Agrees (X.comap φ))
    {p' q' : C(P', ℝ)} (h' : IsStraightFold X'.grid X'.profile p' q') {c' : C(P', ℝ)}
    (hc' : ∀ s, c' s ∈ spanFold X'.grid X'.profile s)
    (hpos' : ∀ x, foldTimes 1 X'.profile x ∈ X'.grid.span x.2 → 0 < frameDet (X'.frame x))
    (hφ : ∀ s, c' s = c (φ s)) :
    (X'.contracted h' c' hc' hpos').Agrees
      ((X.contracted h c hc hpos).comap (φ.prodMap (ContinuousMap.id I))) where
  colour := hX.colour
  grid := congrArg (fun D : MovingGrid P' k ↦ D.comap ⟨Prod.fst, continuous_fst⟩) hX.grid
  profile x s := hX.profile x s.1
  coords u s hu := by
    obtain ⟨s, w⟩ := s
    have hK : ∀ t : I, straightContraction X.grid X.profile c t (u, φ s) =
        straightContraction X'.grid X'.profile c' t (u, s) := fun t ↦ by
      have hD : X'.grid.lo 1 0 s = X.grid.lo 1 0 (φ s) := by rw [← hX.grid]; rfl
      simp only [straightContraction, slideFirst, slideSecond, hφ, hD, ← hX.profile]
      rfl
    have hmem := foldTimes_straightContraction_mem_span h' hc' (x := (u, s)) hu (laterShare w)
    have hM : X.contractedFrame c (u, φ s, w) = X'.contractedFrame c' (u, s, w) := by
      simp only [contractedFrame, hK]
      exact congrArg _ (hX.coords _ s hmem).1
    refine ⟨hM, ?_⟩
    show X.contractedTag c (u, φ s, w) = X'.contractedTag c' (u, s, w)
    simp only [contractedTag, hM]
    rw [show X.tag (u, φ s) = X'.tag (u, s) from (hX.coords u s hu).2]

end BirthData

end CobordismLow.Sites
