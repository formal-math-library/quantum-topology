import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Contract
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Window

/-!
# Frames and labels over a straight fold of sign minus one become those of four signs

For `ε = -1` the frames and labels at each point of the region move by themselves.  The label moves
linearly to one whose value on the normal of the second vector is one and whose value on the
second vector is a sign; then, this label following, the first vector moves linearly to plus or
minus the first coordinate vector and the second one to the second coordinate vector.  The two
signs, that of the determinant and that of the label on the second vector, are constant on each
member, as the region of a straight fold in one member is connected.

## Main definitions

* `CobordismLow.Sites.BirthData.signed`, `centreSigns`: the data along the deformation, and the two
  signs at a point of the fold.

## Main results

* `CobordismLow.Sites.BirthData.signed_zero`, `signed_one`: it goes from the data to those of the
  four frames.
* `CobordismLow.Sites.BirthData.signed_comap`: it is natural in the parameters.
-/

open Set Filter Canon Canon.Bordism
open CobordismLow.DimensionOne (shiftStage moveStage moveStage_mem shiftStage_eq_one stage_zero_one)
open scoped Topology unitInterval

noncomputable section

namespace CobordismLow.Sites

variable {P P' : Type} [TopologicalSpace P] [TopologicalSpace P'] {k : Fin 2 → ℕ}

/-- A continuous function without zeros on the region has in each member the sign it has at a
point of the fold. -/
theorem IsStraightFold.pos_iff_centre {D : MovingGrid P k} {μ : ℝ × P → ℝ} {p q : C(P, ℝ)}
    (h : IsStraightFold D μ p q) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {c : P → ℝ}
    (hc : ∀ s, c s ∈ spanFold D μ s) {f : (Fin 2 → ℝ) × P → ℝ}
    (hf : ContinuousOn f {x | foldTimes ε μ x ∈ D.span x.2})
    (hne : ∀ x, foldTimes ε μ x ∈ D.span x.2 → f x ≠ 0) {u : Fin 2 → ℝ} {s : P}
    (hu : foldTimes ε μ (u, s) ∈ D.span s) : 0 < f (u, s) ↔ 0 < f (![c s, 0], s) := by
  set R := {x : (Fin 2 → ℝ) × Unit |
    foldTimes ε (fun z ↦ μ (z.1, s)) x ∈ (D.comap (ContinuousMap.const Unit s)).span x.2}
  have hR : IsPreconnected R := (h.comap (ContinuousMap.const Unit s)).isPreconnected_region hε
    (ContinuousMap.const Unit (c s)) fun _ ↦ hc s
  have hfR : ContinuousOn (fun x : (Fin 2 → ℝ) × Unit ↦ f (x.1, s)) R :=
    hf.comp (by fun_prop) fun x hx ↦ hx
  have hcs : (![c s, 0], ()) ∈ R := by
    show foldTimes ε μ (![c s, 0], s) ∈ D.span s
    simpa [foldTimes, spanFold] using hc s
  have key : ∀ {a b : (Fin 2 → ℝ) × Unit}, a ∈ R → b ∈ R → 0 < f (a.1, s) → 0 < f (b.1, s) :=
    fun {a b} ha hb h₀ ↦ by
      by_contra! hle
      obtain ⟨y, hy, e⟩ := hR.intermediate_value hb ha hfR ⟨hle, h₀.le⟩
      exact hne (y.1, s) hy e
  exact ⟨key (a := (u, ())) hu hcs, key (b := (u, ())) hcs hu⟩

/-- A non-zero number over its absolute value is the value of its sign. -/
theorem div_abs_eq_signValue {d : ℝ} (hd : d ≠ 0) {b : Bool} (hb : b = true ↔ 0 < d) :
    d / |d| = signValue b := by
  rcases hd.lt_or_gt with h | h
  · rw [abs_of_neg h, div_neg, div_self hd, signValue, if_neg (mt hb.1 h.not_gt)]
  · rw [abs_of_pos h, div_self hd, signValue, if_pos (hb.2 h)]

/-- The label with value `τ` on the second vector and one on its normal, turned to increasing
first coordinate, for the curvature `c` and `ε = -1`. -/
def normalisedLabel (τ c : ℝ) (M : Fin 2 → Fin 2 → ℝ) : ℝ × ℝ :=
  ((2 * M 1 1 * frameDet M - τ * (c * M 1 0 * M 0 0 - 2 * M 1 1 * M 0 1)) /
    (2 * M 1 1 ^ 2 - c * M 1 0 ^ 2), τ)

/-- That label is aligned. -/
theorem isAligned_normalisedLabel {M : Fin 2 → Fin 2 → ℝ} {τ c : ℝ} (hd : frameDet M ≠ 0)
    (hM : M 1 1 ≠ 0) (hneg : c * M 1 0 ^ 2 < 2 * M 1 1 ^ 2) (hτ : τ ≠ 0) :
    IsAligned (-1) c M (normalisedLabel τ c M) := by
  refine ⟨hd, Or.inr ⟨rfl, hM, hneg, hτ, ?_⟩⟩
  have hD : 2 * M 1 1 ^ 2 - c * M 1 0 ^ 2 ≠ 0 := (sub_pos.2 hneg).ne'
  rw [show labelX M (normalisedLabel τ c M) +
    labelY M (normalisedLabel τ c M) * (c * M 1 0 / (2 * M 1 1)) = 1 by
      simp only [labelX, labelY, normalisedLabel]
      field_simp
      simp only [frameDet]
      ring]
  exact one_pos

/-- A frame whose first vector moves to plus or minus the first coordinate vector and then its
second one to the second coordinate vector. -/
def straightenedFrame (t : I) (M : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![(1 - shiftStage t) * M 0 0 + shiftStage t * (frameDet M / |frameDet M|),
      (1 - shiftStage t) * M 0 1],
    ![(1 - moveStage t) * M 1 0, (1 - moveStage t) * M 1 1 + moveStage t]]

/-- Unmoved, the straightened frame is the given one. -/
theorem straightenedFrame_zero (M : Fin 2 → Fin 2 → ℝ) : straightenedFrame 0 M = M := by
  obtain ⟨h₁, h₂, -⟩ := stage_zero_one
  funext i j
  fin_cases i <;> fin_cases j <;> simp [straightenedFrame, h₁, h₂]

/-- The straightened frames stay independent, with positive second coordinate and negative second
vector. -/
theorem straightenedFrame_spec {M : Fin 2 → Fin 2 → ℝ} {c : ℝ} (t : I) (hd : frameDet M ≠ 0)
    (hM : 0 < M 1 1) (hneg : c * M 1 0 ^ 2 < 2 * M 1 1 ^ 2) :
    frameDet (straightenedFrame t M) ≠ 0 ∧ 0 < straightenedFrame t M 1 1 ∧
      c * straightenedFrame t M 1 0 ^ 2 < 2 * straightenedFrame t M 1 1 ^ 2 := by
  have ha : shiftStage t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  obtain ⟨hb₀, hb₁⟩ := moveStage_mem t
  have h11 : 0 < straightenedFrame t M 1 1 := by
    show 0 < (1 - moveStage t) * M 1 1 + moveStage t
    rcases hb₁.lt_or_eq with e | e
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 e) hM) hb₀
    · simp [e]
  refine ⟨?_, h11, ?_⟩
  · rcases hb₀.eq_or_lt with e | e
    · rw [show frameDet (straightenedFrame t M) = frameDet M / |frameDet M| *
          ((1 - shiftStage t) * |frameDet M| + shiftStage t * M 1 1) by
        have := abs_ne_zero.2 hd
        simp [frameDet, straightenedFrame, ← e] at this ⊢
        field_simp
        ring]
      refine mul_ne_zero (div_ne_zero hd (abs_ne_zero.2 hd)) (ne_of_gt ?_)
      exact (convex_Ioi (0 : ℝ)) (abs_pos.2 hd) hM (sub_nonneg.2 ha.2) ha.1 (sub_add_cancel _ _)
    · rw [show frameDet (straightenedFrame t M) =
          frameDet M / |frameDet M| * straightenedFrame t M 1 1 by
        simp [frameDet, straightenedFrame, shiftStage_eq_one e]]
      exact mul_ne_zero (div_ne_zero hd (abs_ne_zero.2 hd)) h11.ne'
  · show c * ((1 - moveStage t) * M 1 0) ^ 2 < 2 * ((1 - moveStage t) * M 1 1 + moveStage t) ^ 2
    rcases hb₁.lt_or_eq with e | e
    · refine (show _ < 2 * ((1 - moveStage t) * M 1 1) ^ 2 from ?_).trans_le
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos (sub_pos.2 e) hM).le
          (le_add_of_nonneg_right hb₀) 2) two_pos.le)
      rw [mul_pow, mul_pow, mul_left_comm, mul_left_comm 2]
      exact mul_lt_mul_of_pos_left hneg (pow_pos (sub_pos.2 e) 2)
    · simp [e]

namespace BirthData

variable {m : ℕ} (X : BirthData P k m (-1)) {p q : C(P, ℝ)}
  (h : IsStraightFold X.grid X.profile p q) (c : C(P, ℝ))
  (hc : ∀ s, c s ∈ spanFold X.grid X.profile s)
  (hpos : ∀ x, foldTimes (-1) X.profile x ∈ X.grid.span x.2 → 0 < X.frame x 1 1)

/-- The frame along the deformation. -/
def signedFrame (x : (Fin 2 → ℝ) × P × I) : Fin 2 → Fin 2 → ℝ :=
  straightenedFrame (laterShare x.2.2) (X.frame (x.1, x.2.1))

/-- The normalised label of the frame along the deformation. -/
def signedTarget (x : (Fin 2 → ℝ) × P × I) : ℝ × ℝ :=
  normalisedLabel ((X.tag (x.1, x.2.1)).2 / |(X.tag (x.1, x.2.1)).2|)
    (iteratedDeriv 2 (fun y ↦ X.profile (y, x.2.1)) (x.1 0)) (X.signedFrame x)

/-- The label along the deformation. -/
def signedTag (x : (Fin 2 → ℝ) × P × I) : ℝ × ℝ :=
  (1 - shiftStage x.2.2) • X.tag (x.1, x.2.1) + shiftStage x.2.2 • X.signedTarget x

include hpos in
/-- The frames along the deformation stay negative on the second vector. -/
theorem signedFrame_spec {x : (Fin 2 → ℝ) × P × I}
    (hx : foldTimes (-1) X.profile (x.1, x.2.1) ∈ X.grid.span x.2.1) :
    frameDet (X.signedFrame x) ≠ 0 ∧ 0 < X.signedFrame x 1 1 ∧
      iteratedDeriv 2 (fun y ↦ X.profile (y, x.2.1)) (x.1 0) * X.signedFrame x 1 0 ^ 2 <
        2 * X.signedFrame x 1 1 ^ 2 :=
  have hA := X.aligned (x.1, x.2.1) hx
  straightenedFrame_spec (laterShare x.2.2) hA.1 (hpos (x.1, x.2.1) hx) hA.negative.2.1

include hpos in
/-- Frames and labels along the deformation are continuous on the region. -/
theorem continuousOn_signed :
    ContinuousOn (X.signedFrame) {x : (Fin 2 → ℝ) × P × I |
        foldTimes (-1) X.profile (x.1, x.2.1) ∈ X.grid.span x.2.1} ∧
      ContinuousOn (X.signedTag) {x : (Fin 2 → ℝ) × P × I |
        foldTimes (-1) X.profile (x.1, x.2.1) ∈ X.grid.span x.2.1} := by
  set R := {x : (Fin 2 → ℝ) × P × I |
    foldTimes (-1) X.profile (x.1, x.2.1) ∈ X.grid.span x.2.1}
  have hF₀ : ContinuousOn (fun x : (Fin 2 → ℝ) × P × I ↦ X.frame (x.1, x.2.1)) R :=
    X.model.continuousOn_frame.comp (by fun_prop) fun x hx ↦ hx
  have ha₀ : ContinuousOn (fun x : (Fin 2 → ℝ) × P × I ↦ X.tag (x.1, x.2.1)) R :=
    X.continuousOn_tag.comp (by fun_prop) fun x hx ↦ hx
  have hσ : Continuous fun x : (Fin 2 → ℝ) × P × I ↦ shiftStage x.2.2 := by
    unfold shiftStage
    fun_prop
  have hshift : Continuous shiftStage := by
    unfold shiftStage
    fun_prop
  have hmove : Continuous moveStage := by
    unfold moveStage
    fun_prop
  have hl : Continuous fun x : (Fin 2 → ℝ) × P × I ↦ laterShare x.2.2 :=
    (hmove.comp (continuous_snd.comp continuous_snd)).subtype_mk _
  have ht₁ : Continuous fun x : (Fin 2 → ℝ) × P × I ↦ shiftStage (laterShare x.2.2) :=
    hshift.comp hl
  have ht₂ : Continuous fun x : (Fin 2 → ℝ) × P × I ↦ moveStage (laterShare x.2.2) :=
    hmove.comp hl
  have happ : ∀ {F : (Fin 2 → ℝ) × P × I → Fin 2 → Fin 2 → ℝ}, ContinuousOn F R →
      ∀ i j, ContinuousOn (fun x ↦ F x i j) R := fun hF i j ↦
    (continuous_apply_apply i j).comp_continuousOn hF
  have hdet : ContinuousOn (fun x : (Fin 2 → ℝ) × P × I ↦ frameDet (X.frame (x.1, x.2.1))) R :=
    ((happ hF₀ 0 0).mul (happ hF₀ 1 1)).sub ((happ hF₀ 0 1).mul (happ hF₀ 1 0))
  have hs := hdet.div hdet.abs fun x hx ↦ abs_ne_zero.2 (X.aligned (x.1, x.2.1) hx).1
  have hF : ContinuousOn X.signedFrame R := by
    refine continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact ((continuous_const.sub ht₁).continuousOn.mul (happ hF₀ 0 0)).add
        (ht₁.continuousOn.mul hs)
    · exact (continuous_const.sub ht₁).continuousOn.mul (happ hF₀ 0 1)
    · exact (continuous_const.sub ht₂).continuousOn.mul (happ hF₀ 1 0)
    · exact ((continuous_const.sub ht₂).continuousOn.mul (happ hF₀ 1 1)).add ht₂.continuousOn
  refine ⟨hF, ((continuous_const.sub hσ).continuousOn.smul ha₀).add (hσ.continuousOn.smul ?_)⟩
  have hκ : Continuous fun x : (Fin 2 → ℝ) × P × I ↦
      iteratedDeriv 2 (fun y ↦ X.profile (y, x.2.1)) (x.1 0) :=
    continuous_iteratedDeriv_slice X.model.smooth 2 (by fun_prop) (by fun_prop)
  have hτ := ha₀.snd.div ha₀.snd.abs fun x hx ↦
    abs_ne_zero.2 (X.aligned (x.1, x.2.1) hx).negative.2.2.1
  have m := happ hF
  refine ContinuousOn.prodMk (ContinuousOn.div ?_ ?_ fun x hx ↦
    (sub_pos.2 (X.signedFrame_spec hpos hx).2.2).ne') hτ
  · exact (((m 1 1).const_mul 2).mul (((m 0 0).mul (m 1 1)).sub ((m 0 1).mul (m 1 0)))).sub
      (hτ.mul (((hκ.continuousOn.mul (m 1 0)).mul (m 0 0)).sub
        (((m 1 1).const_mul 2).mul (m 0 1))))
  · exact (((m 1 1).pow 2).const_mul 2).sub (hκ.continuousOn.mul ((m 1 0).pow 2))

/-- Before the frame begins to move it is the given one. -/
theorem signedFrame_of_eq {x : (Fin 2 → ℝ) × P × I} (hx : moveStage x.2.2 = 0) :
    X.signedFrame x = X.frame (x.1, x.2.1) := by
  rw [signedFrame, show laterShare x.2.2 = 0 from Subtype.ext hx, straightenedFrame_zero]

/-- **The deformation of the data to those of the four frames.** -/
def signed : BirthData (P × I) k m (-1) :=
  ofStraight (Or.inr rfl) (h.comap ⟨Prod.fst, continuous_fst⟩) X.colour X.signedFrame X.signedTag
    (X.continuousOn_signed hpos).1 (X.continuousOn_signed hpos).2 fun x hx ↦ by
      have hA := X.aligned (x.1, x.2.1) hx
      obtain ⟨hd, h11, hneg⟩ := X.signedFrame_spec hpos (x := x) hx
      have hg := hA.negative.2.2.1
      have hτ : (X.tag (x.1, x.2.1)).2 / |(X.tag (x.1, x.2.1)).2| ≠ 0 :=
        div_ne_zero hg (abs_ne_zero.2 hg)
      have hT : IsAligned (-1) _ (X.signedFrame x) (X.signedTarget x) :=
        isAligned_normalisedLabel hd h11.ne' hneg hτ
      rcases (moveStage_mem x.2.2).1.eq_or_lt with e | e
      · have hM := X.signedFrame_of_eq e.symm
        rw [hM] at hT
        rw [show X.signedFrame x = X.frame (x.1, x.2.1) from hM, signedTag]
        refine hA.combine hT (fun _ ↦ ?_) (sub_nonneg.2 (min_le_right _ _))
          (le_min (by linarith [x.2.2.2.1]) zero_le_one) (sub_add_cancel _ _)
        show 0 < _ * (_ / _)
        rw [← mul_div_assoc]
        exact div_pos (mul_self_pos.2 hg) (abs_pos.2 hg)
      · simp only [signedTag, shiftStage_eq_one e, sub_self, zero_smul, one_smul, zero_add]
        exact hT

/-- The signs of the determinant and of the label on the second vector at a point of the
fold. -/
def centreSigns : C(P, Bool × Bool) where
  toFun s := (decide (0 < frameDet (X.frame (![c s, 0], s))),
    decide (0 < (X.tag (![c s, 0], s)).2))
  continuous_toFun := by
    have hmem : ∀ s, foldTimes (-1) X.profile (![c s, 0], s) ∈ X.grid.span s := fun s ↦ by
      simpa [foldTimes, spanFold] using hc s
    have hsign : ∀ f : P → ℝ, Continuous f → (∀ s, f s ≠ 0) →
        Continuous fun s ↦ decide (0 < f s) := fun f hf hne ↦ by
      refine continuous_discrete_rng.2 fun b ↦ ?_
      cases b
      · exact (show (fun s ↦ decide (0 < f s)) ⁻¹' {false} = f ⁻¹' Iio 0 by
          ext s
          simp [not_lt, (hne s).le_iff_lt]) ▸ isOpen_Iio.preimage hf
      · exact (show (fun s ↦ decide (0 < f s)) ⁻¹' {true} = f ⁻¹' Ioi 0 by ext s; simp) ▸
          isOpen_Ioi.preimage hf
    have hF : Continuous fun s ↦ X.frame (![c s, 0], s) :=
      X.model.continuousOn_frame.comp_continuous (by fun_prop) hmem
    have happ : ∀ i j, Continuous fun s ↦ X.frame (![c s, 0], s) i j := fun i j ↦
      (continuous_apply_apply i j).comp hF
    exact (hsign _ (((happ 0 0).mul (happ 1 1)).sub ((happ 0 1).mul (happ 1 0)))
      fun s ↦ (X.aligned _ (hmem s)).1).prodMk
        (hsign _ (X.continuousOn_tag.comp_continuous (by fun_prop) hmem).snd
          fun s ↦ (X.aligned _ (hmem s)).negative.2.2.1)

/-- The signs at the centres are natural in the parameters. -/
theorem centreSigns_comap {X' : BirthData P' k m (-1)} {φ : C(P', P)} (hX : X'.Agrees (X.comap φ))
    {c' : C(P', ℝ)} (hc' : ∀ s, c' s ∈ spanFold X'.grid X'.profile s)
    (hφ : ∀ s, c' s = c (φ s)) (s : P') :
    X'.centreSigns c' hc' s = X.centreSigns c hc (φ s) := by
  obtain ⟨e, e'⟩ := hX.coords ![c' s, 0] s (by simpa [foldTimes, spanFold] using hc' s)
  show (decide (0 < frameDet (X'.frame (![c' s, 0], s))),
      decide (0 < (X'.tag (![c' s, 0], s)).2)) =
    (decide (0 < frameDet (X.frame (![c (φ s), 0], φ s))),
      decide (0 < (X.tag (![c (φ s), 0], φ s)).2))
  rw [← e, ← e', hφ]
  rfl

/-- **It starts at the data.** -/
theorem signed_zero :
    X.Agrees ((X.signed h hpos).comap
      ((ContinuousMap.id P).prodMk (ContinuousMap.const P 0))) where
  colour := rfl
  grid := rfl
  profile _ _ := rfl
  coords u s _ := by
    obtain ⟨h₁, h₂, -⟩ := stage_zero_one
    refine ⟨X.signedFrame_of_eq (x := (u, s, 0)) h₂, ?_⟩
    show X.signedTag (u, s, 0) = _
    simp [signedTag, h₁]

/-- **It ends at the data of the four frames.** -/
theorem signed_one :
    (ofPair signFrames (Or.inr rfl) h X.colour (X.centreSigns c hc)).Agrees
      ((X.signed h hpos).comap
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P 1))) where
  colour := rfl
  grid := rfl
  profile _ _ := rfl
  coords u s hu := by
    obtain ⟨-, -, h₂⟩ := stage_zero_one
    have e : laterShare (1 : I) = 1 := Subtype.ext h₂
    have h₁ : shiftStage (1 : I) = 1 := shiftStage_eq_one (h₂.symm ▸ zero_lt_one)
    have hA := X.aligned (u, s) hu
    have hσ : frameDet (X.frame (u, s)) / |frameDet (X.frame (u, s))| =
        signValue (decide (0 < frameDet (X.frame (![c s, 0], s)))) := by
      refine div_abs_eq_signValue hA.1 (decide_eq_true_iff.trans (h.pos_iff_centre (Or.inr rfl) hc
        (f := fun x ↦ frameDet (X.frame x)) ?_ (fun x hx ↦ (X.aligned x hx).1) hu).symm)
      exact (by unfold frameDet; fun_prop : Continuous frameDet).comp_continuousOn
        X.model.continuousOn_frame
    have hτ : (X.tag (u, s)).2 / |(X.tag (u, s)).2| =
        signValue (decide (0 < (X.tag (![c s, 0], s)).2)) :=
      div_abs_eq_signValue hA.negative.2.2.1 (decide_eq_true_iff.trans
        (h.pos_iff_centre (Or.inr rfl) hc (f := fun x ↦ (X.tag x).2) X.continuousOn_tag.snd
          (fun x hx ↦ (X.aligned x hx).negative.2.2.1) hu).symm)
    have hM : X.signedFrame (u, s, 1) = signFrames.frame (X.centreSigns c hc s) := by
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [signedFrame, straightenedFrame, e, h₁, h₂, signFrames, centreSigns, hσ]
      all_goals rfl
    refine ⟨hM, ?_⟩
    show X.signedTag (u, s, 1) = signFrames.label (X.centreSigns c hc s)
    simp [signedTag, signedTarget, hM, h₁, normalisedLabel, signFrames, centreSigns, hτ, frameDet]

/-- **The deformation is natural in the parameters.** -/
theorem signed_comap {X' : BirthData P' k m (-1)} {φ : C(P', P)} (hX : X'.Agrees (X.comap φ))
    {p' q' : C(P', ℝ)} (h' : IsStraightFold X'.grid X'.profile p' q')
    (hpos' : ∀ x, foldTimes (-1) X'.profile x ∈ X'.grid.span x.2 → 0 < X'.frame x 1 1) :
    (X'.signed h' hpos').Agrees
      ((X.signed h hpos).comap (φ.prodMap (ContinuousMap.id I))) where
  colour := hX.colour
  grid := congrArg (fun D : MovingGrid P' k ↦ D.comap ⟨Prod.fst, continuous_fst⟩) hX.grid
  profile x s := hX.profile x s.1
  coords u s hu := by
    obtain ⟨s, w⟩ := s
    have hF : X.frame (u, φ s) = X'.frame (u, s) := (hX.coords u s hu).1
    have ha : X.tag (u, φ s) = X'.tag (u, s) := (hX.coords u s hu).2
    have hM : X.signedFrame (u, φ s, w) = X'.signedFrame (u, s, w) := by
      simp only [signedFrame, hF]
    refine ⟨hM, ?_⟩
    show X.signedTag (u, φ s, w) = X'.signedTag (u, s, w)
    have hμ : (fun y ↦ X.profile (y, φ s)) = fun y ↦ X'.profile (y, s) :=
      funext fun y ↦ hX.profile y s
    simp only [signedTag, signedTarget, hM, ha, hμ]

end BirthData

end CobordismLow.Sites
