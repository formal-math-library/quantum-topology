/-
The exterior of the unknot in the 3-sphere as `D² × S¹`, with the collar of its boundary.
-/
import Canon.Lemmas.Gauge.KirkKlassen.CollarModel
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Manifold.Models.ClosedBallCollar

/-!
# The collar of the exterior of the unknot

The exterior of the standard tube of the great circle of `S³` is `D² × S¹`.  In it the meridian of
the tube is the circle of the second factor and the longitude the boundary of the disc.

* `Gauge.CollarModel.unknotIncl`: the embedding of `D² × S¹` onto the exterior.
* `Gauge.CollarModel.unknotCollar`: the coordinates
  `(x, y, r) ↦ ((1 - r/2) e^{-2πiy}, e^{2πix})` near the boundary.
-/

open scoped Manifold ContDiff
open Set Topology Manifold

noncomputable section

namespace Gauge.CollarModel

/-- The model with corners of `D² × S¹`. -/
abbrev discModel := (𝓡∂ 2).prod (𝓡 1)

/-- A point of the closed disc as a complex number of norm at most one. -/
def discCoord : ClosedBall 2 ≃ₜ Metric.closedBall (0 : ℂ) 1 where
  toFun x := ⟨ClosedBall.planeEquiv.symm x.val, by
    simpa [LinearIsometryEquiv.norm_map] using x.norm_val_le⟩
  invFun w := ClosedBall.mk (ClosedBall.planeEquiv (w : ℂ)) (by
    rw [LinearIsometryEquiv.norm_map]
    exact mem_closedBall_zero_iff.1 w.2)
  left_inv x := ClosedBall.ext (by simp)
  right_inv w := Subtype.ext (by simp)
  continuous_toFun :=
    (ClosedBall.planeEquiv.symm.continuous.comp ClosedBall.continuous_val).subtype_mk fun x => by
      simpa [LinearIsometryEquiv.norm_map] using x.norm_val_le
  continuous_invFun :=
    Continuous.subtype_mk (ClosedBall.planeEquiv.continuous.comp continuous_subtype_val) _

/-- The embedding of `D² × S¹` in the 3-sphere as the exterior of the great circle. -/
def unknotIncl (z : ClosedBall 2 × Circle) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Complex.cliffordInner (discCoord z.1, z.2)

theorem isEmbedding_unknotIncl : IsEmbedding unknotIncl :=
  Complex.isClosedEmbedding_cliffordInner.isEmbedding.comp
    (discCoord.isEmbedding.prodMap IsEmbedding.id)

/-- The image is the whole exterior. -/
theorem range_unknotIncl : range unknotIncl = (Knot.SphereTube.tube 0).exterior := by
  rw [← Surgery.Unknot.range_cliffordInner_eq_exterior]
  exact (discCoord.surjective.prodMap Function.surjective_id).range_comp _

/-- The collar of the boundary of `D² × S¹`, meridian and longitude of the great circle. -/
def unknotCollar (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) : ClosedBall 2 × Circle :=
  (ClosedBall.collar (turn (-p.1.2), p.2), turn p.1.1)

theorem contMDiff_unknotCollar :
    ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) discModel ∞ unknotCollar :=
  (ClosedBall.contMDiff_collar.comp
    (((contDiff_const.mul contDiff_snd.neg :
      ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * Real.pi * -q.2).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)).prodMk
    ((contMDiff_turn.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff).comp contMDiff_fst)

theorem unknotCollar_eq_iff (p q : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    unknotCollar p = unknotCollar q ↔
      p.2 = q.2 ∧ (∃ k : ℤ, p.1.1 - q.1.1 = k) ∧ ∃ k : ℤ, p.1.2 - q.1.2 = k := by
  simp only [unknotCollar, Prod.mk.injEq, ClosedBall.injective_collar.eq_iff, turn_eq_iff]
  constructor
  · rintro ⟨⟨⟨k, hk⟩, hr⟩, hx⟩
    exact ⟨hr, hx, -k, by push_cast; linarith⟩
  · rintro ⟨hr, hx, k, hk⟩
    exact ⟨⟨⟨-k, by push_cast; linarith⟩, hr⟩, hx⟩

/-- The face `r = 0` is the boundary. -/
theorem boundary_unknotCollar :
    discModel.boundary (ClosedBall 2 × Circle) = unknotCollar '' {p | (p.2 : ℝ) = 0} := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, ← ClosedBall.range_collar_zero]
  ext ⟨a, b⟩
  constructor
  · rintro ⟨⟨u, rfl⟩, -⟩
    refine ⟨((Complex.arg (b : ℂ) / (2 * Real.pi), -(Complex.arg (u : ℂ) / (2 * Real.pi))), 0),
      rfl, ?_⟩
    simp [unknotCollar, turn, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  · rintro ⟨p, hp, h⟩
    obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h
    exact ⟨⟨turn (-p.1.2), congrArg (fun r => ClosedBall.collar (turn (-p.1.2), r))
      (Subtype.ext hp : p.2 = 0).symm⟩, mem_univ _⟩

/-- The open collar is the part of radius above `1/2`. -/
theorem isOpen_unknotCollar : IsOpen (unknotCollar '' {p | (p.2 : ℝ) < 1}) := by
  have e : unknotCollar '' {p | (p.2 : ℝ) < 1} =
      Prod.fst ⁻¹' {x : ClosedBall 2 | 1 / 2 < ‖x.val‖} := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨p, hp, h⟩
      obtain ⟨rfl, -⟩ := Prod.ext_iff.1 h
      show 1 / 2 < ‖(1 - (p.2 : ℝ) / 2) • ClosedBall.planeEquiv _‖
      rw [ClosedBall.norm_collar]
      linarith [show (p.2 : ℝ) < 1 from hp]
    · intro ha
      have ha' : 1 / 2 < ‖a.val‖ := ha
      set w := ClosedBall.planeEquiv.symm a.val with hw
      have hn : ‖w‖ = ‖a.val‖ := LinearIsometryEquiv.norm_map _ _
      have hr : 2 * (1 - ‖w‖) ∈ Icc (0 : ℝ) 1 :=
        ⟨by linarith [a.norm_val_le], by linarith⟩
      refine ⟨((Complex.arg (b : ℂ) / (2 * Real.pi), -(Complex.arg w / (2 * Real.pi))), ⟨_, hr⟩),
        show 2 * (1 - ‖w‖) < 1 by linarith, Prod.ext ?_ ?_⟩
      · refine ClosedBall.ext ?_
        simp only [unknotCollar, ClosedBall.collar, ClosedBall.val_mk, turn, neg_neg,
          mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
        rw [show 1 - 2 * (1 - ‖w‖) / 2 = ‖w‖ by ring, ← map_smul, Complex.real_smul,
          Complex.norm_mul_exp_arg_mul_I, hw, LinearIsometryEquiv.apply_symm_apply]
      · simp [unknotCollar, turn, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  rw [e]
  exact (isOpen_lt continuous_const ClosedBall.continuous_val.norm).preimage continuous_fst

/-- The collar read in `ℂ × ℂ`. -/
def planeReading (q : (ℝ × ℝ) × ℝ) : ℂ × ℂ :=
  ((1 - (q.2 : ℂ) / 2) * Complex.exp (-(2 * Real.pi * q.1.2 * Complex.I)),
    Complex.exp (2 * Real.pi * q.1.1 * Complex.I))

theorem injective_fderiv_planeReading (q : (ℝ × ℝ) × ℝ) (hq : q.2 ≤ 1) :
    Function.Injective (fderiv ℝ planeReading q) := by
  let X : (ℝ × ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _))
  let Z : (ℝ × ℝ) × ℝ →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ _ _))
  let R : (ℝ × ℝ) × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ _ _)
  have h1 := ((R.hasFDerivAt (x := q)).mul_const (2 : ℂ)⁻¹).const_sub 1
  have h2 := ((((Z.hasFDerivAt (x := q)).const_mul (2 * Real.pi : ℂ)).mul_const Complex.I).neg).cexp
  have h3 := (((X.hasFDerivAt (x := q)).const_mul (2 * Real.pi : ℂ)).mul_const Complex.I).cexp
  have h := (h1.mul h2).prodMk h3
  have he : planeReading = fun z => ((1 - R z * 2⁻¹) * Complex.exp (-(2 * Real.pi * Z z * Complex.I)),
      Complex.exp (2 * Real.pi * X z * Complex.I)) := by
    funext z
    simp [planeReading, X, Z, R, div_eq_mul_inv]
  rw [he]
  erw [h.fderiv]
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, b⟩, r⟩ hv
  obtain ⟨hu, hx⟩ := Prod.ext_iff.1 hv
  simp [X, Z, R, Complex.exp_ne_zero, Real.pi_ne_zero, Complex.I_ne_zero] at hx
  subst hx
  have hu' : Complex.exp (-(2 * Real.pi * (q.1.2 : ℂ) * Complex.I)) *
      ((1 - (q.2 : ℂ) * 2⁻¹) * -(2 * Real.pi * (b : ℂ) * Complex.I) - (r : ℂ) * 2⁻¹) = 0 := by
    refine Eq.trans ?_ hu
    simp [X, Z, R]
    ring
  have h4 := (mul_eq_zero.1 hu').resolve_left (Complex.exp_ne_zero _)
  have hr : r = 0 := by simpa using congrArg Complex.re h4
  have hb : b = 0 := by
    have h5 := congrArg Complex.im h4
    simp [hr] at h5
    rcases h5 with h5 | h5
    · linarith
    · exact h5
  simp [hr, hb]

open Module in
theorem injective_mfderiv_unknotCollar (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) discModel unknotCollar p) := by
  have := finrank_real_complex_fact'
  obtain ⟨φ, ⟨e, he⟩, hd⟩ := hasMFDerivAt_collarVal p
  let Ψ : ClosedBall 2 × Circle → ℂ × ℂ := fun z =>
    (ClosedBall.planeEquiv.symm z.1.val, (z.2 : ℂ))
  have hΨ : ContMDiff discModel 𝓘(ℝ, ℂ × ℂ) ∞ Ψ :=
    ((ClosedBall.planeEquiv.symm.contDiff.contMDiff.comp ClosedBall.contMDiff_val).comp
      contMDiff_fst).prodMk_space ((contMDiff_coe_sphere (E := ℂ) (n := 1)).comp contMDiff_snd)
  have hval : Ψ ∘ unknotCollar =
      planeReading ∘ fun q : (ℝ × ℝ) × Icc (0 : ℝ) 1 => (q.1, (q.2 : ℝ)) := by
    funext q
    simp [Ψ, planeReading, unknotCollar, ClosedBall.collar, ClosedBall.val_mk, coe_turn,
      map_smul]
  have hc := mfderiv_comp p (hΨ.mdifferentiableAt (x := unknotCollar p) (by simp))
    (contMDiff_unknotCollar.mdifferentiableAt (x := p) (by simp))
  have hP : DifferentiableAt ℝ planeReading (p.1, (p.2 : ℝ)) := by
    unfold planeReading
    fun_prop
  rw [hval, mfderiv_comp p hP.mdifferentiableAt hd.mdifferentiableAt, hd.mfderiv,
    mfderiv_eq_fderiv] at hc
  have hi : Function.Injective ((fderiv ℝ planeReading (p.1, (p.2 : ℝ))) ∘
      fun v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1) => (v.1, φ v.2)) :=
    (injective_fderiv_planeReading _ p.2.2.2).comp fun v w h => Prod.ext (Prod.ext_iff.1 h).1
      (injective_of_apply_ne_zero φ (v := e) (he ▸ one_ne_zero) (Prod.ext_iff.1 h).2)
  refine fun v w h => hi ?_
  exact (DFunLike.congr_fun hc v).trans ((congrArg (mfderiv discModel 𝓘(ℝ, ℂ × ℂ) Ψ (unknotCollar p)) h).trans
    (DFunLike.congr_fun hc w).symm)

end Gauge.CollarModel
