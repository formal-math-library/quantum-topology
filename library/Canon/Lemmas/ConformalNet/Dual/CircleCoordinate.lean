/-
Circle representations read along a coordinate of another length.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleStandard
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coordinates on the circle

An increasing diffeomorphism of the line that carries the translation by `p` to the translation by
four identifies the circle of length `p` with the circle of a representation of a net, so every
interval shorter than `p` acts.

## Main definitions

* `ConformalNet.CircleCoordinate`: such coordinates.
* `ConformalNet.Net.CircleRep.readAct`: the action read along one.
* `ConformalNet.CircleCoordinate.affineHalf`, `ConformalNet.CircleCoordinate.stretchUpper`: the
  coordinates of the circles with both halves, or the upper half, stretched.

## Main results

* `ConformalNet.Net.CircleRep.readAct_map`: embeddings that respect the coordinates.
* `ConformalNet.Net.CircleRep.readAct_comm`: locality.
-/

open Set VonNeumannAlgebra
open scoped ContDiff

noncomputable section

namespace ConformalNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- An increasing diffeomorphism of the line carrying the translation by `period` to the
translation by four. -/
structure CircleCoordinate where
  /-- The length of the circle. -/
  period : ℝ
  /-- The map. -/
  toFun : ℝ → ℝ
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ toFun
  /-- It increases everywhere. -/
  deriv_pos : ∀ x, 0 < deriv toFun x
  /-- It respects the periods. -/
  periodic : ∀ x, toFun (x + period) = toFun x + 4

namespace CircleCoordinate

variable (φ : CircleCoordinate)

/-- A coordinate is increasing. -/
theorem strictMono : StrictMono φ.toFun := strictMono_of_deriv_pos φ.deriv_pos

/-- An interval shorter than the circle has a short image. -/
theorem length_lt {J : Interval} (h : J.hi - J.lo < φ.period) :
    φ.toFun J.hi - φ.toFun J.lo < 4 := by
  have := φ.strictMono (show J.hi < J.lo + φ.period by linarith)
  rw [φ.periodic] at this
  linarith

/-- An inequality up to a turn of the circle goes to one in the coordinate. -/
theorem le_add_four {x y : ℝ} (h : x ≤ y + φ.period) : φ.toFun x ≤ φ.toFun y + 4 :=
  (φ.strictMono.monotone h).trans_eq (φ.periodic y)

/-- The image of an interval. -/
def image (J : Interval) : Interval := ⟨φ.toFun J.lo, φ.toFun J.hi, φ.strictMono J.lt⟩

/-- The coordinate as an embedding onto the image. -/
def emb (J : Interval) : Interval.Emb J (φ.image J) :=
  Interval.Emb.ofFun φ.toFun φ.contDiff (fun x _ => (φ.deriv_pos x).ne') fun _ hx =>
    ⟨φ.strictMono.monotone hx.1, φ.strictMono.monotone hx.2⟩

/-- The embedding onto the image preserves the orientation. -/
theorem isPreserving_emb (J : Interval) : (φ.emb J).IsPreserving := fun _ _ h => φ.strictMono h

/-- The coordinate as an embedding onto an interval with the image's ends. -/
def embTo {J L : Interval} (h₁ : φ.toFun J.lo = L.lo) (h₂ : φ.toFun J.hi = L.hi) :
    Interval.Emb J L :=
  (Interval.Emb.incl (I := φ.image J) h₁.ge h₂.le).comp (φ.emb J)

/-- The embedding onto prescribed ends preserves the orientation. -/
theorem isPreserving_embTo {J L : Interval} (h₁ : φ.toFun J.lo = L.lo)
    (h₂ : φ.toFun J.hi = L.hi) : (φ.embTo h₁ h₂).IsPreserving :=
  (Interval.Emb.isPreserving_comp _ _).2
    (iff_of_true (Interval.Emb.isPreserving_incl _ _) (φ.isPreserving_emb J))

/-- The embedding onto prescribed ends is onto. -/
theorem range_embTo {J L : Interval} (h₁ : φ.toFun J.lo = L.lo) (h₂ : φ.toFun J.hi = L.hi) :
    (φ.embTo h₁ h₂).range = L.carrier := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, rfl⟩
    exact (φ.embTo h₁ h₂ x).2
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc J.lt.le φ.contDiff.continuous.continuousOn
      (show y ∈ Icc (φ.toFun J.lo) (φ.toFun J.hi) by rw [h₁, h₂]; exact hy)
    exact ⟨⟨x, hx⟩, e⟩

/-- A coordinate precomposed with a translation. -/
def translate (c : ℝ) : CircleCoordinate where
  period := φ.period
  toFun x := φ.toFun (x + c)
  contDiff := φ.contDiff.comp (contDiff_id.add contDiff_const)
  deriv_pos x := by
    rw [deriv_comp_add_const]
    exact φ.deriv_pos _
  periodic x := by rw [add_right_comm, φ.periodic]

/-- The mirror image of a coordinate about the axes `2` in the source and `1` in the target. -/
def mirror : CircleCoordinate where
  period := φ.period
  toFun x := 2 - φ.toFun (4 - x)
  contDiff := contDiff_const.sub (φ.contDiff.comp (contDiff_const.sub contDiff_id))
  deriv_pos x := by
    rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
    exact φ.deriv_pos _
  periodic x := by
    have h := φ.periodic (4 - (x + φ.period))
    rw [show 4 - (x + φ.period) + φ.period = 4 - x by ring] at h
    rw [h]
    ring

/-- The coordinate of the circle of length four. -/
protected def id : CircleCoordinate where
  period := 4
  toFun x := x
  contDiff := contDiff_id
  deriv_pos x := by simp
  periodic _ := rfl

/-- The coordinate of the circle with both halves stretched by two. -/
def affineHalf : CircleCoordinate where
  period := 8
  toFun x := (x - 1) / 2
  contDiff := (contDiff_id.sub contDiff_const).div_const 2
  deriv_pos x := by
    simp
  periodic x := by ring

/-- The coordinate of the circle with the upper half stretched by two: it sends `-1` to `-1` and
`3` to `1`. -/
def stretchUpper : CircleCoordinate where
  period := 6
  toFun x := (2 * x - 2) / 3 - 2 * Real.sqrt 3 / 9 * Real.sin (Real.pi / 3 * (x - 1))
  contDiff := ((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 3 |>.sub
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul
      (contDiff_id.sub contDiff_const))))
  deriv_pos x := by
    have h : HasDerivAt
        (fun x => (2 * x - 2) / 3 - 2 * Real.sqrt 3 / 9 * Real.sin (Real.pi / 3 * (x - 1)))
        (2 * 1 / 3 - 2 * Real.sqrt 3 / 9 *
          (Real.cos (Real.pi / 3 * (x - 1)) * (Real.pi / 3 * 1))) x :=
      ((((hasDerivAt_id x).const_mul 2).sub_const 2).div_const 3).sub
        (((Real.hasDerivAt_sin _).comp x
          (((hasDerivAt_id x).sub_const 1).const_mul (Real.pi / 3))).const_mul _)
    rw [h.deriv]
    have hc := Real.cos_le_one (Real.pi / 3 * (x - 1))
    have hs : Real.sqrt 3 * Real.pi < 9 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3, Real.pi_lt_d2,
        Real.pi_pos]
    nlinarith [mul_nonneg (mul_nonneg (Real.sqrt_nonneg 3) Real.pi_pos.le) (sub_nonneg.2 hc)]
  periodic x := by
    rw [show Real.pi / 3 * (x + 6 - 1) = Real.pi / 3 * (x - 1) + 2 * Real.pi by ring,
      Real.sin_add_two_pi]
    ring

/-- The left cut of the stretched upper half. -/
theorem stretchUpper_neg_one : stretchUpper.toFun (-1) = -1 := by
  show (2 * (-1 : ℝ) - 2) / 3 - 2 * Real.sqrt 3 / 9 * Real.sin (Real.pi / 3 * (-1 - 1)) = -1
  rw [show Real.pi / 3 * (-1 - 1) = -(Real.pi - Real.pi / 3) by ring, Real.sin_neg,
    Real.sin_pi_sub, Real.sin_pi_div_three]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

/-- The right cut of the stretched upper half. -/
theorem stretchUpper_three : stretchUpper.toFun 3 = 1 := by
  show (2 * (3 : ℝ) - 2) / 3 - 2 * Real.sqrt 3 / 9 * Real.sin (Real.pi / 3 * (3 - 1)) = 1
  rw [show Real.pi / 3 * (3 - 1) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]

end CircleCoordinate

namespace Net.CircleRep

variable {A : Net} (C : CircleRep A)

/-- The action of an interval of the circle of length `φ.period`. -/
def readAct (φ : CircleCoordinate) (J : Interval) (h : J.hi - J.lo < φ.period) :
    (A.alg J).Elements →⋆ₐ[ℂ] (C.space →L[ℂ] C.space) :=
  (C.act (φ.image J) (φ.length_lt h)).comp (A.mapHom (φ.emb J) (φ.isPreserving_emb J))

/-- The actions read along a coordinate are normal. -/
theorem readAct_normal (φ : CircleCoordinate) (J : Interval) (h : J.hi - J.lo < φ.period) :
    IsNormalMap fun x => C.readAct φ J h x :=
  (C.act_normal _ _).comp (A.normalMapHom (φ.emb J) (φ.isPreserving_emb J))

/-- An embedding between intervals that agrees with the coordinates, up to turns of the circle,
respects the actions. -/
theorem readAct_map {φ ψ : CircleCoordinate} {J K : Interval} (hJ : J.hi - J.lo < φ.period)
    (hK : K.hi - K.lo < ψ.period) (f : Interval.Emb J K) (k : ℤ)
    (hf : ∀ t, ψ.toFun (f t : ℝ) = φ.toFun t + 4 * (k : ℝ)) (x : (A.alg J).Elements) :
    C.readAct ψ K hK (A.map f x) = C.readAct φ J hJ x := by
  have hlo := hf ⟨J.lo, J.lo_mem⟩
  have hhi := hf ⟨J.hi, J.hi_mem⟩
  let g : Interval.Emb (φ.image J) (ψ.image K) :=
    Interval.Emb.shift (4 * (k : ℝ))
      ((ψ.strictMono.monotone (f ⟨J.lo, J.lo_mem⟩).2.1).trans_eq hlo)
      (hhi.symm.trans_le (ψ.strictMono.monotone (f ⟨J.hi, J.hi_mem⟩).2.2))
  show C.act _ _ (A.map (ψ.emb K) (A.map f x)) = C.act _ _ (A.map (φ.emb J) x)
  rw [← C.act_translate_int (φ.length_lt hJ) (ψ.length_lt hK) k g fun _ => rfl, ← A.map_comp,
    ← A.map_comp]
  exact congrArg _ (A.map_congr hf x)

/-- An embedding that agrees with the coordinates respects the actions. -/
theorem readAct_map_eq {φ ψ : CircleCoordinate} {J K : Interval} (hJ : J.hi - J.lo < φ.period)
    (hK : K.hi - K.lo < ψ.period) (f : Interval.Emb J K)
    (hf : ∀ t, ψ.toFun (f t : ℝ) = φ.toFun t) (x : (A.alg J).Elements) :
    C.readAct ψ K hK (A.map f x) = C.readAct φ J hJ x :=
  C.readAct_map hJ hK f 0 (fun t => by simp [hf]) x

/-- An action read along a coordinate, as the action of an arc that holds the image. -/
theorem act_map_eq_readAct {φ : CircleCoordinate} {J L : Interval}
    (hJ : J.hi - J.lo < φ.period) (hL : L.hi - L.lo < 4) (g : Interval.Emb J L)
    (hg : ∀ t, (g t : ℝ) = φ.toFun t) (x : (A.alg J).Elements) :
    C.act L hL (A.map g x) = C.readAct φ J hJ x := by
  let i : Interval.Emb (φ.image J) L :=
    Interval.Emb.incl ((g ⟨J.lo, J.lo_mem⟩).2.1.trans_eq (hg _))
      ((hg _).symm.trans_le (g ⟨J.hi, J.hi_mem⟩).2.2)
  show _ = C.act _ _ (A.map (φ.emb J) x)
  rw [← C.act_incl (φ.length_lt hJ) hL i fun _ => rfl, ← A.map_comp]
  exact congrArg _ (A.map_congr hg x)

/-- Locality in a coordinate: intervals in cyclic order commute. -/
theorem readAct_comm {φ ψ : CircleCoordinate} {J K : Interval} (hJ : J.hi - J.lo < φ.period)
    (hK : K.hi - K.lo < ψ.period) (h₁ : φ.toFun J.hi ≤ ψ.toFun K.lo)
    (h₂ : ψ.toFun K.hi ≤ φ.toFun J.lo + 4) (x : (A.alg J).Elements) (y : (A.alg K).Elements) :
    Commute (C.readAct φ J hJ x) (C.readAct ψ K hK y) :=
  C.act_comm (φ.length_lt hJ) (ψ.length_lt hK) h₁ h₂ _ _

end Net.CircleRep

end ConformalNet
