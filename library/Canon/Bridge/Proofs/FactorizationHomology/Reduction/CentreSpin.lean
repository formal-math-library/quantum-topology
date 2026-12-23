/-
The loop of a disc round the centre of the plane is the attachment turned once.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.PolarPaths
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Tame
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Alexander

/-!
# The centre loop as a spin

The loop that shrinks the marked plane and the attached one to squares, carries the second square
round the first by translations and grows them back is homotopic, among the embeddings of two
planes in one, to the attachment conjugated by the rotations of a full clockwise turn: the squares
are first deformed into round discs, which rotations carry into each other.

* `spinEmbedding`: two planes shrunk, rounded and turned round.
* `centreLoopPlanes`, `complexMap_centreLoopPlanes_zero`, `complexMap_centreLoopPlanes_one`: the
  loop, on planes.
* `centreSpin`, `centreLoopPlanes_homotopic`: the spin and the homotopy.
-/

universe u

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval Real

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op FactorizationHomology.Surface IncreasingMap Mfld2Op

namespace CentreSpin

/-- The map of the plane by increasing maps of both coordinates. -/
def rectMap (a b : IncreasingMap) (z : ℂ) : ℂ :=
  ⟨a z.re, b z.im⟩

theorem isPlaneEmbedding_rectMap (a b : IncreasingMap) : IsPlaneEmbedding (rectMap a b) := by
  have h := isPlaneEmbedding_planeComplexMap (Surface.planeProd.{0} a b)
  rwa [funext (planeComplexMap_planeProd a b)] at h

theorem continuous_rectMap {T : Type*} [TopologicalSpace T] {a b : T → IncreasingMap}
    (ha : Continuous fun q : T × ℝ => a q.1 q.2) (hb : Continuous fun q : T × ℝ => b q.1 q.2) :
    Continuous fun q : T × ℂ => rectMap (a q.1) (b q.1) q.2 :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((ha.comp (continuous_fst.prodMk (Complex.continuous_re.comp continuous_snd))).prodMk
      (hb.comp (continuous_fst.prodMk (Complex.continuous_im.comp continuous_snd))))

/-- The state of the two planes: how far they are shrunk, how far rounded, and the direction of
the second from the first. -/
structure State where
  /-- The extent of the shrinking. -/
  shrink : I
  /-- The extent of the rounding. -/
  round : I
  /-- The angle of the second plane. -/
  angle : ℝ
  /-- The planes are rounded and turned only when they are shrunk. -/
  valid : shrink = 1 ∨ (round = 0 ∧ Complex.exp (angle * Complex.I) = 1)

/-- The strength of the squeeze at a stage of rounding. -/
def bend (p : I) : ℝ :=
  (projIcc 0 1 zero_le_one (2 * (p : ℝ)) : I)

/-- The squares straightened at a stage of rounding. -/
def straight (p : I) : IncreasingMap :=
  mix (projIcc 0 1 zero_le_one (2 * (p : ℝ) - 1)) bounded IncreasingMap.id

/-- The two planes in a state. -/
def stateMap (st : State) (i : Fin 2) (z : ℂ) : ℂ :=
  (![0, 4 * Complex.exp (st.angle * Complex.I)] : Fin 2 → ℂ) i +
    squeeze (bend st.round) (rectMap
      (mix st.shrink ((![IncreasingMap.squeeze, beyond.comp (translate (-4))] :
        Fin 2 → IncreasingMap) i) (straight st.round))
      (mix st.shrink IncreasingMap.id (straight st.round)) z)

theorem isPlaneEmbedding_stateMap (st : State) (i : Fin 2) : IsPlaneEmbedding (stateMap st i) :=
  ((isPlaneEmbedding_squeeze _).comp (isPlaneEmbedding_rectMap _ _)).const_add _

theorem norm_squeeze_le (k : ℝ) (z : ℂ) : ‖squeeze k z‖ ≤ ‖z‖ := by
  rw [squeeze, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ?_)
  exact Real.one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))

/-- A shrunk plane lies within distance `2` of its centre. -/
theorem norm_shrunk_lt (p : I) (z : ℂ) :
    ‖squeeze (bend p) (rectMap (straight p) (straight p) z)‖ < 2 := by
  rcases le_total ((p : ℝ) * 2) 1 with h | h
  · rw [straight, projIcc_of_le_left _ (show 2 * (p : ℝ) - 1 ≤ 0 by linarith)]
    refine (norm_squeeze_le _ _).trans_lt ?_
    have h₁ := abs_bounded_lt z.re
    have h₂ := abs_bounded_lt z.im
    have hm : ∀ x, mix (⟨0, left_mem_Icc.2 zero_le_one⟩ : I) bounded IncreasingMap.id x =
        bounded x := fun x => congrArg (fun a : IncreasingMap => a x) (mix_zero _ _)
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    simp only [rectMap, hm]
    linarith
  · rw [bend, projIcc_of_right_le _ (show (1 : ℝ) ≤ 2 * p by linarith)]
    exact (norm_squeeze_one_lt _).trans one_lt_two

/-- The two planes stay apart. -/
theorem stateMap_ne (st : State) (i i' : Fin 2) (h : i < i') (z w : ℂ) :
    stateMap st i z ≠ stateMap st i' w := by
  obtain ⟨rfl, rfl⟩ := fin_two_lt h
  intro e
  simp only [stateMap, Matrix.cons_val_zero, Matrix.cons_val_one, zero_add] at e
  rcases st.valid with hs | ⟨hp, hθ⟩
  · simp only [hs, mix_one] at e
    have h₀ := norm_shrunk_lt st.round z
    have h₁ := norm_shrunk_lt st.round w
    rw [e] at h₀
    have h4 : ‖4 * Complex.exp (st.angle * Complex.I)‖ = 4 := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num
    have := norm_sub_norm_le (4 * Complex.exp (st.angle * Complex.I))
      (-squeeze (bend st.round) (rectMap (straight st.round) (straight st.round) w))
    rw [sub_neg_eq_add, norm_neg, h4] at this
    linarith
  · have hb : bend st.round = 0 := by simp [bend, hp]
    have ht : straight st.round = bounded := by
      rw [straight, projIcc_of_le_left _ (by simp [hp])]
      exact mix_zero _ _
    simp only [hθ, hb, ht, squeeze_zero_left, mul_one] at e
    have hre := congrArg Complex.re e
    simp only [rectMap, Complex.add_re, Complex.re_ofNat, mix_apply] at hre
    have hs := st.shrink.2
    have h₁ : (1 - (st.shrink : ℝ)) * IncreasingMap.squeeze z.re ≤ (1 - st.shrink) * 2 :=
      mul_le_mul_of_nonneg_left (squeeze_lt z.re).le (sub_nonneg.2 hs.2)
    have h₂ : (1 - (st.shrink : ℝ)) * (-2) ≤ (1 - st.shrink) * (beyond w.re + -4) :=
      mul_le_mul_of_nonneg_left (by linarith [two_lt_beyond w.re]) (sub_nonneg.2 hs.2)
    have h₃ : (st.shrink : ℝ) * bounded z.re ≤ st.shrink * 1 :=
      mul_le_mul_of_nonneg_left (abs_lt.1 (abs_bounded_lt _)).2.le hs.1
    have h₄ : (st.shrink : ℝ) * (-1) ≤ st.shrink * bounded w.re :=
      mul_le_mul_of_nonneg_left (abs_lt.1 (abs_bounded_lt _)).1.le hs.1
    have hb' : (beyond.comp (translate (-4))) w.re = beyond w.re + -4 := rfl
    rw [hb'] at hre
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1] at hre
      linarith [(abs_lt.1 (abs_bounded_lt z.re)).2, (abs_lt.1 (abs_bounded_lt w.re)).1]
    · linarith [mul_lt_mul_of_pos_left (squeeze_lt z.re) (sub_pos.2 h1), hs.1]

/-- The embedding of two planes in a state. -/
def spinEmbedding (st : State) : PlanesEmbedding 2 1 :=
  ofComplex (stateMap st) (isPlaneEmbedding_stateMap st) (stateMap_ne st)

theorem complexMap_spinEmbedding (st : State) : complexMap (spinEmbedding st) = stateMap st :=
  complexMap_ofComplex _ _ _

theorem continuous_stateMap {T : Type*} [TopologicalSpace T] {st : T → State}
    (hs : Continuous fun t => (st t).shrink) (hp : Continuous fun t => (st t).round)
    (hθ : Continuous fun t => (st t).angle) (i : Fin 2) :
    Continuous fun q : T × ℂ => stateMap (st q.1) i q.2 := by
  have hstraight : Continuous fun q : T × ℝ => straight (st q.1).round q.2 :=
    (continuous_mix bounded IncreasingMap.id).comp ((((continuous_projIcc (h := zero_le_one)).comp
      ((continuous_const.mul (continuous_subtype_val.comp hp)).sub continuous_const)).comp
        continuous_fst).prodMk continuous_snd)
  have hs' : Continuous fun q : T × ℝ => ((st q.1).shrink : ℝ) :=
    continuous_subtype_val.comp (hs.comp continuous_fst)
  have hmix : ∀ a : IncreasingMap, Continuous fun q : T × ℝ =>
      mix (st q.1).shrink a (straight (st q.1).round) q.2 := fun a => by
    simp only [mix_apply]
    exact ((continuous_const.sub hs').mul (a.contDiff.continuous.comp continuous_snd)).add
      (hs'.mul hstraight)
  refine Continuous.add ?_ (continuous_squeeze ?_ (continuous_rectMap
    (a := fun t => mix (st t).shrink ((![IncreasingMap.squeeze, beyond.comp (translate (-4))] :
      Fin 2 → IncreasingMap) i) (straight (st t).round))
    (b := fun t => mix (st t).shrink IncreasingMap.id (straight (st t).round))
    (hmix _) (hmix _)))
  · fin_cases i
    · exact continuous_const
    · exact continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (hθ.comp continuous_fst)).mul continuous_const))
  · exact continuous_subtype_val.comp (((continuous_projIcc (h := zero_le_one)).comp
      (continuous_const.mul (continuous_subtype_val.comp hp))).comp continuous_fst)

theorem continuous_spinEmbedding {T : Type*} [TopologicalSpace T] {st : T → State}
    (hs : Continuous fun t => (st t).shrink) (hp : Continuous fun t => (st t).round)
    (hθ : Continuous fun t => (st t).angle) :
    Continuous fun t => (spinEmbedding (st t)).toHom.{u} :=
  continuous_ofComplex_toHom _ _ _ (continuous_stateMap hs hp hθ)

/-- The state of attaching. -/
def attachState : State :=
  ⟨0, 0, 0, Or.inr ⟨rfl, by simp⟩⟩

theorem exp_mul_I_of_eq {x : ℝ} (h : x = 0 ∨ x = -(2 * π)) : Complex.exp (x * Complex.I) = 1 := by
  rcases h with rfl | rfl
  · simp
  · push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

/-- The clockwise angle of the loop. -/
def loopAngle (t : ℝ) : ℝ :=
  -LoopTime.angle t

/-- The rounding of the middle third of the loop. -/
def ramp (t : ℝ) : I :=
  projIcc 0 1 zero_le_one (min (9 * t - 3) (6 - 9 * t))

/-- The clockwise angle turned while the planes are round. -/
def roundAngle (t : ℝ) : ℝ :=
  -(2 * π * (projIcc 0 1 zero_le_one (9 * t - 4) : I))

theorem ramp_zero : ramp 0 = 0 :=
  projIcc_of_le_left _ (by norm_num)

theorem ramp_one : ramp 1 = 0 :=
  projIcc_of_le_left _ (by norm_num)

theorem roundAngle_zero : roundAngle 0 = 0 := by
  rw [roundAngle, projIcc_of_le_left _ (by norm_num)]
  simp

theorem roundAngle_one : roundAngle 1 = -(2 * π) := by
  rw [roundAngle, projIcc_of_right_le _ (by norm_num)]
  simp

theorem continuous_ramp : Continuous ramp :=
  continuous_projIcc.comp (by fun_prop)

theorem continuous_roundAngle : Continuous roundAngle :=
  (continuous_const.mul
    (continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop)))).neg

theorem ramp_eq_zero_of_shrink_ne {t : ℝ} (h : LoopTime.shrink t ≠ 1) :
    ramp t = 0 ∧ ((LoopTime.angle t = 0 ∧ roundAngle t = 0) ∨
      (LoopTime.angle t = 2 * π ∧ roundAngle t = -(2 * π))) := by
  rcases le_or_gt t (1 / 3) with h₁ | h₁
  · exact ⟨projIcc_of_le_left _ ((min_le_left _ _).trans (by linarith)),
      .inl ⟨LoopTime.angle_of_le h₁, by
        rw [roundAngle, projIcc_of_le_left _ (by linarith)]
        simp⟩⟩
  rcases le_or_gt (2 / 3) t with h₂ | h₂
  · exact ⟨projIcc_of_le_left _ ((min_le_right _ _).trans (by linarith)),
      .inr ⟨LoopTime.angle_of_ge h₂, by
        rw [roundAngle, projIcc_of_right_le _ (by linarith)]
        simp⟩⟩
  exact absurd (LoopTime.shrink_of_mem h₁.le h₂.le) h

theorem roundAngle_of_ramp_ne {t : ℝ} (h : ramp t ≠ 1) :
    Complex.exp (roundAngle t * Complex.I) = 1 := by
  rcases le_or_gt t (4 / 9) with h₁ | h₁
  · refine exp_mul_I_of_eq (.inl ?_)
    rw [roundAngle, projIcc_of_le_left _ (by linarith)]
    simp
  rcases le_or_gt (5 / 9) t with h₂ | h₂
  · refine exp_mul_I_of_eq (.inr ?_)
    rw [roundAngle, projIcc_of_right_le _ (by linarith)]
    simp
  exact absurd (projIcc_of_right_le _ (le_min (by linarith) (by linarith))) h

/-- The states between the loop and the loop of round discs. -/
def roundingState (x : I × I) : State where
  shrink := LoopTime.shrink x.2
  round := ⟨x.1 * ramp x.2, unitInterval.mul_mem x.1.2 (ramp x.2).2⟩
  angle := (1 - (x.1 : ℝ)) * loopAngle x.2 + x.1 * roundAngle x.2
  valid := by
    by_cases h : LoopTime.shrink x.2 = 1
    · exact .inl h
    obtain ⟨hr, ha⟩ := ramp_eq_zero_of_shrink_ne h
    refine .inr ⟨Subtype.ext (by simp [hr]), exp_mul_I_of_eq ?_⟩
    rcases ha with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [loopAngle, h₁, h₂]
    · exact .inl (by ring)
    · exact .inr (by ring)

/-- The extent of the rounding while the loop of round discs is contracted. -/
def contractRound (w : I) : I :=
  projIcc 0 1 zero_le_one (1 - 2 * w)

theorem contractRound_one : contractRound 1 = 0 :=
  projIcc_of_le_left _ (by norm_num)

/-- The extent of the shrinking while the loop of round discs is contracted. -/
def contractShrink (w : I) : I :=
  projIcc 0 1 zero_le_one (2 - 2 * w)

/-- The states of the two planes, not turned, while the loop of round discs is contracted. -/
def contractState (x : I × I) : State where
  shrink := ⟨contractShrink x.1 * LoopTime.shrink x.2,
    unitInterval.mul_mem (contractShrink x.1).2 (LoopTime.shrink x.2).2⟩
  round := ⟨contractRound x.1 * ramp x.2, unitInterval.mul_mem (contractRound x.1).2 (ramp x.2).2⟩
  angle := 0
  valid := by
    by_cases h : LoopTime.shrink x.2 = 1
    · rcases le_total (x.1 : ℝ) (1 / 2) with hw | hw
      · refine .inl (Subtype.ext ?_)
        simp [h, contractShrink, projIcc_of_right_le zero_le_one
          (show (1 : ℝ) ≤ 2 - 2 * x.1 by linarith)]
      · refine .inr ⟨Subtype.ext ?_, by simp⟩
        simp [contractRound, projIcc_of_le_left zero_le_one
          (show 1 - 2 * (x.1 : ℝ) ≤ 0 by linarith)]
    · exact .inr ⟨Subtype.ext (by simp [(ramp_eq_zero_of_shrink_ne h).1]), by simp⟩

/-- The angle while the loop of round discs is contracted. -/
def contractAngle (x : I × I) : ℝ :=
  (1 - (x.1 : ℝ)) * roundAngle x.2 + x.1 * -(2 * π * x.2)

/-- An embedding of two planes in one turned by an angle about the origins. -/
def turnedPair (θ : ℝ) (f : PlanesEmbedding 2 1) : PlanesEmbedding 2 1 :=
  (turn 2 (-θ)).comp (f.comp (turn 1 θ))

theorem complexMap_turnedPair (θ : ℝ) (f : PlanesEmbedding 2 1) (i : Fin 2) (z : ℂ) :
    complexMap (turnedPair θ f) i z = Complex.exp (θ * Complex.I) *
      complexMap f i ((Complex.exp (θ * Complex.I))⁻¹ * z) := by
  rw [turnedPair, complexMap_comp, Function.comp_apply, complexMap_turn, complexMap_comp,
    Function.comp_apply, complexMap_turn, show (turn 2 (-θ)).index i = i from rfl,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg]

theorem continuous_turnedPair {T : Type*} [TopologicalSpace T] {θ : T → ℝ} {st : T → State}
    (hθ : Continuous θ) (hs : Continuous fun t => (st t).shrink)
    (hp : Continuous fun t => (st t).round) (hφ : Continuous fun t => (st t).angle) :
    Continuous fun t => (turnedPair (θ t) (spinEmbedding (st t))).toHom.{u} := by
  refine PlanesEmbedding.continuous_toHom _ (fun _ => 0)
    (fun t => funext fun _ => Subsingleton.elim (α := Fin 1) _ _) fun i => ?_
  have e : ∀ q : T × EuclideanSpace ℝ (Fin 2),
      (turnedPair (θ q.1) (spinEmbedding (st q.1))).map i q.2 =
        planeCoords (Complex.exp (θ q.1 * Complex.I) *
          stateMap (st q.1) i ((Complex.exp (θ q.1 * Complex.I))⁻¹ * planeCoords.symm q.2)) :=
    fun q => by
      refine planeCoords.symm.injective ?_
      rw [planeCoords.symm_apply_apply, ← complexMap_spinEmbedding, ← complexMap_turnedPair]
      simp [complexMap]
  simp only [e]
  have hw : Continuous fun q : T × EuclideanSpace ℝ (Fin 2) =>
      Complex.exp (θ q.1 * Complex.I) := by fun_prop
  refine planeCoords.continuous.comp (hw.mul ((continuous_stateMap hs hp hφ i).comp
    (f := fun q : T × EuclideanSpace ℝ (Fin 2) =>
      (q.1, (Complex.exp (θ q.1 * Complex.I))⁻¹ * planeCoords.symm q.2))
    (continuous_fst.prodMk ((hw.inv₀ fun q => Complex.exp_ne_zero _).mul
      (planeCoords.symm.continuous.comp continuous_snd)))))

/-- Round discs are carried into each other by rotations. -/
theorem turnedPair_round {st st' : State} {θ : ℝ} (hs : st.shrink = st'.shrink)
    (hp : st.round = st'.round) (hθ : st'.angle = 0) (hst : st.angle = θ)
    (h : st.round = 1 ∨ Complex.exp (θ * Complex.I) = 1) :
    turnedPair θ (spinEmbedding st') = spinEmbedding st := by
  refine eq_of_complexMap (funext fun _ => Subsingleton.elim (α := Fin 1) _ _) fun i z => ?_
  rw [complexMap_turnedPair, complexMap_spinEmbedding, complexMap_spinEmbedding]
  simp only [stateMap, hθ, hst, ← hs, ← hp, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one]
  rcases h with h | h
  · have hb : bend st.round = 1 := by simp [bend, h]
    have ht : straight st.round = IncreasingMap.id := by
      rw [straight, projIcc_of_right_le _ (by simp [h]; norm_num)]
      exact mix_one _ _
    have hs1 : st.shrink = 1 := by
      rcases st.valid with h' | ⟨h', -⟩
      · exact h'
      · rw [h] at h'
        exact absurd (congrArg Subtype.val h') (by simp)
    have hid : ∀ u, rectMap IncreasingMap.id IncreasingMap.id u = u := fun u => rfl
    simp only [hs1, mix_one, hb, ht, hid]
    rw [squeeze_one_mul (by rw [norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one]), mul_add,
      mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]
    fin_cases i <;> simp [mul_comm]
  · rw [h, inv_one, one_mul, one_mul]
    fin_cases i <;> simp

end CentreSpin

open CentreSpin

/-- Two planes attached along the plane itself. -/
def attachPlanes : PlanesEmbedding 2 1 :=
  spinEmbedding attachState

/-- The loop round the centre, on planes. -/
def centreLoopPlanes : Path attachPlanes.toHom.{u} attachPlanes.toHom.{u} where
  toFun t := (spinEmbedding (roundingState (0, t))).toHom
  continuous_toFun := continuous_spinEmbedding
    (LoopTime.continuous_shrink.comp (continuous_subtype_val))
    ((continuous_const.mul (continuous_subtype_val.comp
      (continuous_ramp.comp continuous_subtype_val))).subtype_mk _)
    (by
      have := LoopTime.continuous_angle
      have := continuous_roundAngle
      simp only [roundingState, loopAngle]
      fun_prop)
  source' := congrArg PlanesEmbedding.toHom (eq_of_complexMap rfl fun i z => by
    rw [complexMap_spinEmbedding, attachPlanes, complexMap_spinEmbedding]
    simp only [stateMap, roundingState, attachState, loopAngle]
    norm_num [LoopTime.shrink_of_le (le_refl (0 : ℝ)),
      LoopTime.angle_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)])
  target' := congrArg PlanesEmbedding.toHom (eq_of_complexMap rfl fun i z => by
    rw [complexMap_spinEmbedding, attachPlanes, complexMap_spinEmbedding]
    simp only [stateMap, roundingState, attachState, loopAngle]
    norm_num [LoopTime.shrink_of_ge (le_refl (1 : ℝ)),
      LoopTime.angle_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num),
      exp_mul_I_of_eq (.inr rfl : -(2 * π) = 0 ∨ -(2 * π) = -(2 * π)), Complex.exp_neg,
      Complex.exp_two_pi_mul_I])

/-- The attachment turned clockwise once round. -/
def centreSpin : Path attachPlanes.toHom.{u} attachPlanes.toHom.{u} where
  toFun t := (turnedPair (-(2 * π * t)) attachPlanes).toHom
  continuous_toFun := continuous_turnedPair (θ := fun t : I => -(2 * π * t))
    (st := fun _ => attachState) (by fun_prop) continuous_const continuous_const continuous_const
  source' := congrArg PlanesEmbedding.toHom
    (turnedPair_round (st := attachState) (st' := attachState) rfl rfl rfl
      (show attachState.angle = -(2 * π * (0 : I)) by simp [attachState]) (.inr (by simp)))
  target' := congrArg PlanesEmbedding.toHom (eq_of_complexMap
    (funext fun _ => Subsingleton.elim (α := Fin 1) _ _) fun i z => by
      rw [complexMap_turnedPair,
        show Complex.exp ((-(2 * π * ((1 : I) : ℝ)) : ℝ) * Complex.I) = 1 from
        exp_mul_I_of_eq (.inr (by simp)), inv_one, one_mul, one_mul])

/-- The loop round the centre is homotopic to the spin. -/
theorem centreLoopPlanes_homotopic :
    Path.Homotopic centreLoopPlanes.{u} centreSpin.{u} := by
  have hfst : Continuous fun x : I × I => (x.1 : ℝ) := by fun_prop
  have hsnd : Continuous fun x : I × I => (x.2 : ℝ) := by fun_prop
  have hshrink : Continuous fun x : I × I => (LoopTime.shrink x.2 : ℝ) :=
    continuous_subtype_val.comp (LoopTime.continuous_shrink.comp hsnd)
  have hramp : Continuous fun x : I × I => (ramp x.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_ramp.comp hsnd)
  have hs : Continuous fun x : I × I => (roundingState x).shrink :=
    LoopTime.continuous_shrink.comp hsnd
  have hp : Continuous fun x : I × I => (roundingState x).round :=
    (hfst.mul hramp).subtype_mk _
  have hθ : Continuous fun x : I × I => (roundingState x).angle :=
    ((continuous_const.sub hfst).mul (LoopTime.continuous_angle.comp hsnd).neg).add
      (hfst.mul (continuous_roundAngle.comp hsnd))
  -- the loop of round discs
  have hmid : ∀ t : I, spinEmbedding (roundingState (1, t)) =
      turnedPair (contractAngle (0, t)) (spinEmbedding (contractState (0, t))) := fun t => by
    refine (turnedPair_round ?_ ?_ rfl ?_ ?_).symm
    · exact Subtype.ext (by simp [roundingState, contractState, contractShrink,
        projIcc_of_right_le zero_le_one (show (1 : ℝ) ≤ 2 by norm_num)])
    · exact Subtype.ext (by simp [roundingState, contractState, contractRound])
    · simp [roundingState, contractAngle]
    · by_cases h : ramp (t : ℝ) = 1
      · exact .inl (Subtype.ext (by simp [roundingState, h]))
      · exact .inr (by simpa [contractAngle] using roundAngle_of_ramp_ne h)
  have hend : ∀ t : I, turnedPair (contractAngle (1, t)) (spinEmbedding (contractState (1, t))) =
      turnedPair (-(2 * π * t)) attachPlanes := fun t => by
    rw [show contractAngle (1, t) = -(2 * π * t) by simp [contractAngle]]
    refine congrArg (turnedPair _) (eq_of_complexMap rfl fun i z => ?_)
    rw [attachPlanes, complexMap_spinEmbedding, complexMap_spinEmbedding]
    norm_num [stateMap, contractState, attachState, contractShrink, contractRound_one]
  have hends : ∀ (x : I × I), x.2 = 0 ∨ x.2 = 1 →
      spinEmbedding (roundingState x) = attachPlanes ∧
        turnedPair (contractAngle x) (spinEmbedding (contractState x)) = attachPlanes := by
    intro x hx
    have hr : (roundingState x).shrink = 0 ∧ (roundingState x).round = 0 ∧
        Complex.exp ((roundingState x).angle * Complex.I) = 1 := by
      rcases hx with hx | hx
      · refine ⟨?_, Subtype.ext ?_, exp_mul_I_of_eq (.inl ?_)⟩
        · exact LoopTime.shrink_of_le (by simp [hx])
        · simp [roundingState, hx, ramp_zero]
        · simp [roundingState, hx, loopAngle, roundAngle_zero,
            LoopTime.angle_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]
      · refine ⟨?_, Subtype.ext ?_, exp_mul_I_of_eq (.inr ?_)⟩
        · exact LoopTime.shrink_of_ge (by simp [hx])
        · simp [roundingState, hx, ramp_one]
        · simp [roundingState, hx, loopAngle, roundAngle_one,
            LoopTime.angle_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
          ring
    have hc : (contractState x).shrink = 0 ∧ (contractState x).round = 0 ∧
        Complex.exp (contractAngle x * Complex.I) = 1 := by
      rcases hx with hx | hx
      · refine ⟨Subtype.ext ?_, Subtype.ext ?_, exp_mul_I_of_eq (.inl ?_)⟩
        · simp [contractState, hx, LoopTime.shrink_of_le]
        · simp [contractState, hx, ramp_zero]
        · simp [contractAngle, hx, roundAngle_zero]
      · refine ⟨Subtype.ext ?_, Subtype.ext ?_, exp_mul_I_of_eq (.inr ?_)⟩
        · simp [contractState, hx, LoopTime.shrink_of_ge]
        · simp [contractState, hx, ramp_one]
        · simp [contractAngle, hx, roundAngle_one]
          ring
    refine ⟨?_, eq_of_complexMap (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)
      fun i z => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hr
      refine eq_of_complexMap rfl fun i z => ?_
      rw [attachPlanes, complexMap_spinEmbedding, complexMap_spinEmbedding]
      simp only [stateMap, h₁, h₂, h₃, attachState, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
    · obtain ⟨h₁, h₂, h₃⟩ := hc
      rw [complexMap_turnedPair, h₃, inv_one, one_mul, one_mul, attachPlanes,
        complexMap_spinEmbedding, complexMap_spinEmbedding]
      simp only [stateMap, h₁, h₂]
      rfl
  let L : Path attachPlanes.toHom.{u} attachPlanes.toHom.{u} :=
    { toFun := fun t => (spinEmbedding (roundingState (1, t))).toHom
      continuous_toFun := (continuous_spinEmbedding hs hp hθ).comp
        (continuous_const.prodMk continuous_id)
      source' := congrArg PlanesEmbedding.toHom (hends _ (.inl rfl)).1
      target' := congrArg PlanesEmbedding.toHom (hends _ (.inr rfl)).1 }
  have h₁ : Path.Homotopic centreLoopPlanes.{u} L :=
    ⟨{ toFun := fun x => (spinEmbedding (roundingState x)).toHom
       continuous_toFun := continuous_spinEmbedding hs hp hθ
       map_zero_left := fun t => (rfl : (spinEmbedding (roundingState (0, t))).toHom = _)
       map_one_left := fun _ => rfl
       prop' := fun w t ht => by
        rcases ht with rfl | rfl
        · exact (congrArg PlanesEmbedding.toHom (hends _ (.inl rfl)).1).trans
            centreLoopPlanes.source.symm
        · exact (congrArg PlanesEmbedding.toHom (hends _ (.inr rfl)).1).trans
            centreLoopPlanes.target.symm }⟩
  have hcont : Continuous fun x : I × I =>
      (turnedPair (contractAngle x) (spinEmbedding (contractState x))).toHom.{u} :=
    continuous_turnedPair
      (((continuous_const.sub hfst).mul (continuous_roundAngle.comp hsnd)).add
        (hfst.mul (continuous_const.mul hsnd).neg))
      ((((continuous_subtype_val.comp (continuous_projIcc.comp
        ((continuous_const.sub (continuous_const.mul hfst))))).mul hshrink)).subtype_mk _)
      ((((continuous_subtype_val.comp (continuous_projIcc.comp
        ((continuous_const.sub (continuous_const.mul hfst))))).mul hramp)).subtype_mk _)
      continuous_const
  exact h₁.trans
    ⟨{ toFun := fun x => (turnedPair (contractAngle x) (spinEmbedding (contractState x))).toHom
       continuous_toFun := hcont
       map_zero_left := fun t => congrArg PlanesEmbedding.toHom (hmid t).symm
       map_one_left := fun t => congrArg PlanesEmbedding.toHom (hend t)
       prop' := fun w t ht => by
        rcases ht with rfl | rfl
        · exact (congrArg PlanesEmbedding.toHom (hends _ (.inl rfl)).2).trans L.source.symm
        · exact (congrArg PlanesEmbedding.toHom (hends _ (.inr rfl)).2).trans L.target.symm }⟩

/-- The first component of the loop round the centre is that on planes. -/
theorem complexMap_centreLoopPlanes_zero (t : I) :
    complexMap (spinEmbedding (roundingState (0, t))) 0 =
      planeComplexMap (rectComponent.{u} (mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
        (mix (LoopTime.shrink t) IncreasingMap.id bounded)
        ((mix (LoopTime.shrink t) beyond (boxAround 4)).comp
          (translate (4 * Real.cos (LoopTime.angle t) - 4)))
        ((mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
          (translate (-(4 * Real.sin (LoopTime.angle t))))) 0) := by
  funext z
  rw [complexMap_spinEmbedding]
  refine Eq.trans ?_ (planeComplexMap_planeProd _ _ z).symm
  simp [stateMap, roundingState, rectMap, bend, straight, projIcc_of_le_left]

/-- The second component of the loop round the centre is that on planes. -/
theorem complexMap_centreLoopPlanes_one (t : I) :
    complexMap (spinEmbedding (roundingState (0, t))) 1 =
      planeComplexMap (rectComponent.{u} (mix (LoopTime.shrink t) IncreasingMap.squeeze bounded)
        (mix (LoopTime.shrink t) IncreasingMap.id bounded)
        ((mix (LoopTime.shrink t) beyond (boxAround 4)).comp
          (translate (4 * Real.cos (LoopTime.angle t) - 4)))
        ((mix (LoopTime.shrink t) IncreasingMap.id bounded).comp
          (translate (-(4 * Real.sin (LoopTime.angle t))))) 1) := by
  funext z
  rw [complexMap_spinEmbedding]
  refine Eq.trans ?_ (planeComplexMap_planeProd _ _ z).symm
  apply Complex.ext
  · simp [stateMap, roundingState, rectMap, bend, straight, projIcc_of_le_left, loopAngle,
      Complex.exp_re, mix_apply]
    ring
  · simp [stateMap, roundingState, rectMap, bend, straight, projIcc_of_le_left, loopAngle,
      Complex.exp_im, mix_apply]
    ring

end FactorizationHomology.Bridge

end
