/-
The centre of the gadget of characters which are units on the regular fibre.
-/
import Canon.Lemmas.CassonGordon.Gadget.End.Tube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# The ball centre

The centre is the product of space, without the three rays from the centres of the discs outwards,
with the circle, in the real coordinates `z` of `ℂ²` with `z₂ ≠ 0`: the position is
`(z₁, log |z₂|)` and the angle the direction of `z₂`, which the roots of unity rotate.  In an arm
with invariant coordinates of length `λ` and second entry `w` the position is `S` times the point
of the disc at `w / ((1 + λ) S)`, where `S² = |w|² + λ / (1 + λ) χ(|w|²)` with a cutoff `χ`.

## Main definitions

* `CassonGordon.ballDomain`, `CassonGordon.BallCentre`, `CassonGordon.BallCentre.coords`.
* `CassonGordon.IsBallCutoff`, `CassonGordon.ballCutoff`.
* `CassonGordon.ballArmPos`, `CassonGordon.BallCentre.armMap`.
-/

open Set Function Filter Topology Manifold
open Knot.CassonGordon.SquareSurface Knot.PretzelCover
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- The ray from the centre of a disc outwards. -/
def centreRay (i : Fin 3) : Set (ℂ × ℝ) :=
  (fun t : ℝ => ((t : ℂ) * (bandDirection i : ℂ), (0 : ℝ))) '' Ici 1

/-- A point of the ray is given by the length of its first entry. -/
theorem mem_centreRay {i : Fin 3} {X : ℂ × ℝ} :
    X ∈ centreRay i ↔ 1 ≤ ‖X.1‖ ∧ X.1 = (‖X.1‖ : ℂ) * bandDirection i ∧ X.2 = 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h : ‖(t : ℂ) * (bandDirection i : ℂ)‖ = t := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (zero_le_one.trans ht)]
    exact ⟨by rw [h]; exact ht, by rw [h], rfl⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨_, h1, Prod.ext h2.symm h3.symm⟩

/-- The rays are closed. -/
theorem isClosed_centreRay (i : Fin 3) : IsClosed (centreRay i) := by
  have h : centreRay i =
      {X : ℂ × ℝ | 1 ≤ ‖X.1‖ ∧ X.1 = (‖X.1‖ : ℂ) * bandDirection i ∧ X.2 = 0} :=
    Set.ext fun _ => mem_centreRay
  rw [h]
  exact (isClosed_le continuous_const continuous_fst.norm).inter
    ((isClosed_eq continuous_fst ((Complex.continuous_ofReal.comp continuous_fst.norm).mul
      continuous_const)).inter (isClosed_eq continuous_snd continuous_const))

/-- Space without the three rays. -/
def ballDomain : Set (ℂ × ℝ) := {X | ∀ i, X ∉ centreRay i}

/-- It is open. -/
theorem isOpen_ballDomain : IsOpen ballDomain := by
  have h : ballDomain = (⋃ i, centreRay i)ᶜ := by
    ext X
    simp [ballDomain]
  rw [h]
  exact (isClosed_iUnion_of_finite isClosed_centreRay).isOpen_compl

/-- It contains the origin. -/
theorem zero_mem_ballDomain : (0 : ℂ × ℝ) ∈ ballDomain := fun i h => by
  have := (mem_centreRay.1 h).1
  norm_num at this

/-- It is star-shaped about the origin. -/
theorem starConvex_ballDomain : StarConvex ℝ (0 : ℂ × ℝ) ballDomain := by
  refine starConvex_zero_iff.2 fun X hX s hs0 hs1 i h => ?_
  rcases hs0.eq_or_lt with rfl | hs
  · exact zero_mem_ballDomain i (by simpa using h)
  · obtain ⟨t, ht, e⟩ := h
    refine hX i ⟨t / s, ?_, ?_⟩
    · exact (one_le_div hs).2 (hs1.trans ht)
    · have e1 := congrArg (fun Y : ℂ × ℝ => s⁻¹ • Y) e
      simp only [inv_smul_smul₀ hs.ne', Prod.smul_mk, Complex.real_smul, smul_zero] at e1
      rw [← e1]
      push_cast
      ring_nf

/-- The position of a point of `ℂ²` with `z₂ ≠ 0`. -/
def ballPos (v : EuclideanSpace ℝ (Fin 4)) : ℂ × ℝ := (Leg.fst v, Real.log ‖Leg.snd v‖)

/-- The position is continuous where the second coordinate does not vanish. -/
theorem continuousAt_ballPos {v : EuclideanSpace ℝ (Fin 4)} (hv : Leg.snd v ≠ 0) :
    ContinuousAt ballPos v :=
  Leg.contDiff_fst.continuous.continuousAt.prodMk
    (Leg.contDiff_snd.continuous.continuousAt.norm.log (norm_ne_zero_iff.2 hv))

/-- The points of the ball centre. -/
def ballPoints : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨{v | Leg.snd v ≠ 0 ∧ ballPos v ∈ ballDomain}, isOpen_iff_mem_nhds.2 fun v hv =>
    Filter.inter_mem ((isOpen_ne.preimage Leg.contDiff_snd.continuous).mem_nhds hv.1)
      ((continuousAt_ballPos hv.1).preimage_mem_nhds (isOpen_ballDomain.mem_nhds hv.2))⟩

/-- The ball centre. -/
abbrev BallCentre : Type := ↥ballPoints

namespace BallCentre

/-- The position. -/
def pos (z : BallCentre) : ballDomain := ⟨ballPos z, z.2.2⟩

/-- The angle. -/
def angle (z : BallCentre) : Circle := axisUnit (Leg.snd (z : EuclideanSpace ℝ (Fin 4)))

/-- The point of `ℂ²` with given position and angle. -/
def point (X : ℂ × ℝ) (u : Circle) : EuclideanSpace ℝ (Fin 4) :=
  pairEquiv (X.1, (Real.exp X.2 : ℂ) * u)

/-- The second coordinate of the point. -/
theorem norm_snd_point (X : ℂ × ℝ) (u : Circle) : ‖Leg.snd (point X u)‖ = Real.exp X.2 := by
  rw [point, Leg.snd_pairEquiv, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Its position. -/
theorem ballPos_point (X : ℂ × ℝ) (u : Circle) : ballPos (point X u) = X :=
  Prod.ext (Leg.fst_pairEquiv _) (by
    show Real.log ‖Leg.snd (point X u)‖ = X.2
    rw [norm_snd_point, Real.log_exp])

/-- It is a point of the centre if the position is in the domain. -/
theorem point_mem {X : ℂ × ℝ} (hX : X ∈ ballDomain) (u : Circle) : point X u ∈ ballPoints :=
  ⟨norm_ne_zero_iff.1 (by rw [norm_snd_point]; exact (Real.exp_pos _).ne'), by
    rw [ballPos_point]; exact hX⟩

/-- Its angle. -/
theorem axisUnit_snd_point (X : ℂ × ℝ) (u : Circle) : axisUnit (Leg.snd (point X u)) = u := by
  rw [point, Leg.snd_pairEquiv, axisUnit_real_mul (Real.exp_pos _)]
  refine Circle.ext ?_
  rw [coe_axisUnit (Circle.coe_ne_zero _), Circle.norm_coe, Complex.ofReal_one, div_one]

/-- **Position and angle** are coordinates of the centre. -/
def coords : BallCentre ≃ₜ ballDomain × Circle where
  toFun z := (z.pos, z.angle)
  invFun q := ⟨point q.1 q.2, point_mem q.1.2 q.2⟩
  left_inv z := by
    refine Subtype.ext ?_
    show pairEquiv (Leg.fst (z : EuclideanSpace ℝ (Fin 4)), _) = (z : EuclideanSpace ℝ (Fin 4))
    rw [show (Real.exp (z.pos : ℂ × ℝ).2 : ℂ) = (‖Leg.snd (z : EuclideanSpace ℝ (Fin 4))‖ : ℂ) from
      congrArg _ (Real.exp_log (norm_pos_iff.2 z.2.1))]
    simp only [angle]
    rw [norm_mul_axisUnit,
      Leg.pairEquiv_fst_snd]
  right_inv q := Prod.ext (Subtype.ext (ballPos_point _ _)) (axisUnit_snd_point _ _)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_
    · exact continuous_iff_continuousAt.2 fun z =>
        (continuousAt_ballPos z.2.1).comp continuous_subtype_val.continuousAt
    · exact continuous_iff_continuousAt.2 fun z => ContinuousAt.comp' (g := axisUnit)
        (f := fun z : BallCentre => Leg.snd (z : EuclideanSpace ℝ (Fin 4)))
        (continuousAt_axisUnit z.2.1)
        (Leg.contDiff_snd.continuous.comp continuous_subtype_val).continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk (pairEquiv.continuous.comp ?_) _
    fun_prop

variable {n : ℕ} [NeZero n]

/-- A root of unity as a point of the circle. -/
def twist (g : rootsOfUnity n ℂ) : Circle :=
  ⟨((g : ℂˣ) : ℂ), mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one
    (by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n _).1 g.2, Units.val_one])
    (NeZero.ne n))⟩

/-- The roots of unity rotate the second coordinate. -/
theorem smul_mem (g : rootsOfUnity n ℂ) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ ballPoints) :
    pairEquiv (Leg.fst v, (twist g : ℂ) * Leg.snd v) ∈ ballPoints := by
  refine ⟨?_, ?_⟩
  · rw [Leg.snd_pairEquiv]
    exact mul_ne_zero (Circle.coe_ne_zero _) hv.1
  · rw [ballPos, Leg.fst_pairEquiv, Leg.snd_pairEquiv, norm_mul, Circle.norm_coe, one_mul]
    exact hv.2

instance : MulAction (rootsOfUnity n ℂ) BallCentre where
  smul g z := ⟨_, smul_mem g z.2⟩
  one_smul z := Subtype.ext (by
    show pairEquiv (_, ((1 : ℂˣ) : ℂ) * Leg.snd (z : EuclideanSpace ℝ (Fin 4))) = _
    rw [Units.val_one, one_mul, Leg.pairEquiv_fst_snd])
  mul_smul g h z := Subtype.ext (by
    show pairEquiv (_, (((g : ℂˣ) * (h : ℂˣ) : ℂˣ) : ℂ) * _) =
      pairEquiv (Leg.fst (pairEquiv _), _ * Leg.snd (pairEquiv _))
    rw [Units.val_mul, Leg.fst_pairEquiv, Leg.snd_pairEquiv, mul_assoc]
    rfl)

/-- The action on a point. -/
theorem coe_smul (g : rootsOfUnity n ℂ) (z : BallCentre) :
    ((g • z : BallCentre) : EuclideanSpace ℝ (Fin 4)) =
      pairEquiv (Leg.fst (z : EuclideanSpace ℝ (Fin 4)),
        (twist g : ℂ) * Leg.snd (z : EuclideanSpace ℝ (Fin 4))) := rfl

/-- The action keeps the position and turns the angle. -/
theorem coords_smul (g : rootsOfUnity n ℂ) (z : BallCentre) :
    coords (g • z) = ((coords z).1, twist g * (coords z).2) := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show ballPos _ = ballPos _
    rw [coe_smul, ballPos, ballPos, Leg.fst_pairEquiv, Leg.snd_pairEquiv, norm_mul,
      Circle.norm_coe, one_mul]
  · show axisUnit _ = _ * axisUnit _
    rw [coe_smul, Leg.snd_pairEquiv, axisUnit_circle_mul _ z.2.1]

end BallCentre

/-! ### The arms -/

/-- A smooth cutoff with values between zero and one, one at zero, zero from a level on, whose
derivative is less than one in absolute value. -/
structure IsBallCutoff (A : ℝ) (χ : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ χ
  /-- It is one at zero. -/
  apply_zero : χ 0 = 1
  /-- Its values are between zero and one. -/
  mem_Icc : ∀ a, χ a ∈ Icc (0 : ℝ) 1
  /-- The level is at least one. -/
  one_le : 1 ≤ A
  /-- It vanishes from the level on. -/
  eq_zero : ∀ a, A ≤ a → χ a = 0
  /-- It is flat. -/
  abs_deriv_lt : ∀ a, |deriv χ a| < 1

/-- Cutoffs exist. -/
theorem exists_isBallCutoff : ∃ A χ, IsBallCutoff A χ := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv (by simp)).continuousOn
  set A : ℝ := max M 0 + 1
  have hA : 0 < A := by positivity
  refine ⟨A, fun a => Real.smoothTransition (1 - a / A),
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const A)),
    by simp [Real.smoothTransition.one_of_one_le],
    fun a => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    by simp [A], fun a ha => Real.smoothTransition.zero_of_nonpos
      (sub_nonpos.2 ((one_le_div hA).2 ha)), fun a => ?_⟩
  have hd : HasDerivAt (fun a => Real.smoothTransition (1 - a / A))
      (deriv Real.smoothTransition (1 - a / A) * (-(1 / A))) a :=
    (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)) _).hasDerivAt.comp a
      (((hasDerivAt_id a).div_const A).const_sub 1)
  rw [hd.deriv, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 hA), mul_one_div, div_lt_one hA]
  rcases le_or_gt (1 - a / A) 0 with h0 | h0
  · have : deriv Real.smoothTransition (1 - a / A) = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => by
          rw [Real.smoothTransition.zero_of_nonpos h0]; exact Real.smoothTransition.nonneg x)
    rw [this, abs_zero]
    exact hA
  · rcases le_or_gt (1 - a / A) 1 with h1 | h1
    · have := hM _ ⟨h0.le, h1⟩
      rw [Real.norm_eq_abs] at this
      exact this.trans_lt (by simp only [A]; linarith [le_max_left M 0])
    · have : deriv Real.smoothTransition (1 - a / A) = 0 :=
        IsLocalMax.deriv_eq_zero (Eventually.of_forall fun x => by
          rw [Real.smoothTransition.one_of_one_le h1.le]; exact Real.smoothTransition.le_one x)
      rw [this, abs_zero]
      exact hA

/-- A cutoff. -/
def ballCutoff : ℝ → ℝ := exists_isBallCutoff.choose_spec.choose

/-- The level from which it vanishes. -/
def cutoffLevel : ℝ := exists_isBallCutoff.choose

/-- It is a cutoff. -/
theorem isBallCutoff_ballCutoff : IsBallCutoff cutoffLevel ballCutoff :=
  exists_isBallCutoff.choose_spec.choose_spec

/-- The distance from the origin of the position with invariant coordinates `(l, w)`. -/
def ballArmSize (q : ℝ × ℂ) : ℝ :=
  √(‖q.2‖ ^ 2 + q.1 / (1 + q.1) * ballCutoff (‖q.2‖ ^ 2))

/-- The position of the point with invariant coordinates `(l, w)` in the arm at the `i`-th disc. -/
def ballArmPos (σ : ℝ) (i : Fin 3) (q : ℝ × ℂ) : ℂ × ℝ :=
  ballArmSize q • disc σ i ((((1 + q.1) * ballArmSize q)⁻¹ : ℝ) * q.2)

namespace BallCentre

/-- The arm of a leg with exponent `m` at the `i`-th disc. -/
def armMap {G : Type} [CommGroup G] (σ : ℝ) (L : Leg G) (m : ℕ) (i : Fin 3)
    (v : EuclideanSpace ℝ (Fin 4)) : BallCentre :=
  open scoped Classical in
  if h : ballArmPos σ i (‖(L.coord v).1‖, (L.coord v).2) ∈ ballDomain then
    ⟨_, point_mem h (axisUnit (Leg.fst v) ^ m)⟩
  else ⟨_, point_mem zero_mem_ballDomain 1⟩

end BallCentre

end CassonGordon

end
