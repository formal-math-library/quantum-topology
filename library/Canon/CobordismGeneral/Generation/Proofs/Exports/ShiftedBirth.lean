import Canon.CobordismGeneral.Generation.Proofs.Exports.PlanarData

/-!
# Births in the shifted placement

In the plane of the two times before the last, the square of the first plus a profile `μ` of the
second is the planar function of a birth one index lower, in the placement of the old handle of a
step: its critical points are those of `μ` on the axis, of index `c` where `μ` is convex.  So
conditions on `μ` and the intervals as for births make it a planar model.

## Main definitions

* `CobordismGeneral.Generation.shiftedProfile μ`: the planar function.

## Main results

* `CobordismGeneral.Generation.isPlanarModel_shiftedProfile`: the models.
* `CobordismGeneral.Generation.isMorse_shifted_of_pos`: the index of a minimum on the axis.
-/

open Set Matrix Canon Canon.Bordism CobordismLow
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {μ : ℝ × P → ℝ}

/-- The square of the first time plus the profile of the second. -/
def shiftedProfile (μ : ℝ × P → ℝ) (z : Coord 2 × P) : ℝ :=
  z.1 0 ^ 2 + μ (z.1 1, z.2)

section Calculus

variable (hμ : IsSmoothAlongFibres μ univ)
include hμ

/-- The planar function is smooth along fibres. -/
theorem isSmoothAlongFibres_shiftedProfile : IsSmoothAlongFibres (shiftedProfile μ) univ := by
  have h₁ : IsSmoothAlongFibres (fun z : Coord 2 × P ↦ μ (z.1 1, z.2)) univ :=
    (hμ.comp_right isOpen_univ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)).mono fun _ _ ↦ trivial
  have h₀ : IsSmoothAlongFibres (fun z : Coord 2 × P ↦ z.1 0 ^ 2) univ :=
    IsSmoothAlongFibres.of_contDiff ((contDiff_apply ℝ ℝ 0).pow 2)
  exact h₀.add h₁

/-- The derivative of the planar function. -/
theorem hasFDerivAt_shiftedProfile (v : Coord 2) (p : P) :
    HasFDerivAt (fun v ↦ shiftedProfile μ (v, p))
      ((2 * v 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
        deriv (fun t ↦ μ (t, p)) (v 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) v := by
  have hg : ContDiff ℝ 1 fun t ↦ μ (t, p) :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hμ.1 (z, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  refine HasFDerivAt.congr_fderiv (((hasFDerivAt_apply (0 : Fin 2) v).pow 2).add
    (((hg.differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt v
      (hasFDerivAt_apply (1 : Fin 2) v))) ?_
  ext s
  simp

/-- Its values on vectors. -/
theorem fibreDeriv_shiftedProfile (z : Coord 2 × P) (w : Coord 2) :
    fibreDeriv (shiftedProfile μ) z w =
      2 * z.1 0 * w 0 + deriv (fun t ↦ μ (t, z.2)) (z.1 1) * w 1 := by
  rw [fibreDeriv, (hasFDerivAt_shiftedProfile hμ z.1 z.2).fderiv]
  simp

/-- It is critical where the first time is zero and the profile is critical. -/
theorem fibreDeriv_shiftedProfile_eq_zero_iff (z : Coord 2 × P) :
    fibreDeriv (shiftedProfile μ) z = 0 ↔
      z.1 0 = 0 ∧ deriv (fun t ↦ μ (t, z.2)) (z.1 1) = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L (Pi.single 0 1)) h
    have h1 := congrArg (fun L : Coord 2 →L[ℝ] ℝ ↦ L (Pi.single 1 1)) h
    simp only [fibreDeriv_shiftedProfile hμ] at h0 h1
    exact ⟨by simpa using h0, by simpa using h1⟩
  · rintro ⟨h0, h1⟩
    ext w
    rw [fibreDeriv_shiftedProfile hμ, h0, h1]
    simp

/-- Its second derivative. -/
theorem fderiv_fderiv_shiftedProfile (p : P) (v x y : Coord 2) :
    fderiv ℝ (fderiv ℝ fun v ↦ shiftedProfile μ (v, p)) v x y =
      2 * (x 0 * y 0) + deriv (deriv fun t ↦ μ (t, p)) (v 1) * (x 1 * y 1) := by
  let π : Fin 2 → Coord 2 →L[ℝ] ℝ :=
    fun s ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) s
  have hg : ContDiff ℝ 2 fun t ↦ μ (t, p) :=
    contDiff_iff_contDiffAt.2 fun z ↦ (hμ.1 (z, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
  have h₀ : HasFDerivAt (fun v : Coord 2 ↦ (2 * v 0) • π 0) (((2 : ℝ) • π 0).smulRight (π 0)) v :=
    ((hasFDerivAt_apply (0 : Fin 2) v).const_mul 2).smul_const (π 0)
  have h₁ : HasFDerivAt (fun v : Coord 2 ↦ deriv (fun t ↦ μ (t, p)) (v 1) • π 1)
      ((deriv (deriv fun t ↦ μ (t, p)) (v 1) • π 1).smulRight (π 1)) v :=
    (((hg.differentiable_deriv_two _).hasDerivAt.comp_hasFDerivAt v
      (hasFDerivAt_apply (1 : Fin 2) v)).smul_const (π 1))
  rw [funext fun w ↦ (hasFDerivAt_shiftedProfile hμ w p).fderiv, (h₀.fun_add h₁).fderiv]
  simp [π]
  ring

end Calculus

variable {k : Fin (j + 3) → ℕ} {D : MovingGrid P k} {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- **Births in the shifted placement are planar models**: zero avoids the untimed intervals,
the squares of the timed ones dominate, over the intervals of the first time of the plane the
values leave the span, so does the axis over those of the second, and critical values avoid the
intervals of the last time. -/
theorem isPlanarModel_shiftedProfile (hμ : IsSmoothAlongFibres μ univ) (hc : c ≤ j + 1)
    (untimed : ∀ i : Fin (j + 2), (i : ℕ) + c < j → ∀ y p,
      (0 : ℝ) ∉ Icc (D.lo i.castSucc y p) (D.hi i.castSucc y p))
    (timed : ∀ i : Fin (j + 2), (i : ℕ) < j → j ≤ (i : ℕ) + c → ∀ y p, ∀ z ∈ planeSpan D p,
      ∀ x ∈ Icc (D.lo i.castSucc y p) (D.hi i.castSucc y p),
        shiftedProfile μ (z, p) - x ^ 2 ≤ D.lo (Fin.last (j + 2)) 0 p)
    (side : ∀ y p, ∀ z ∈ planeSpan D p,
      z 0 ∈ Icc (D.lo (planeDir j 0).castSucc y p) (D.hi (planeDir j 0).castSucc y p) →
        shiftedProfile μ (z, p) ∉ lastSpan D p)
    (first : ∀ p X, X ∈ Ioo (D.lo (planeDir j 1).castSucc 0 p)
        (D.hi (planeDir j 1).castSucc (Fin.last _) p) → μ (X, p) ∈ lastSpan D p →
      ∀ y, X ∉ Icc (D.lo (planeDir j 1).castSucc y p) (D.hi (planeDir j 1).castSucc y p))
    (last : ∀ p X, X ∈ Ioo (D.lo (planeDir j 1).castSucc 0 p)
        (D.hi (planeDir j 1).castSucc (Fin.last _) p) → deriv (fun t ↦ μ (t, p)) X = 0 →
      ∀ y, μ (X, p) ∉ Icc (D.lo (Fin.last (j + 2)) y p) (D.hi (Fin.last (j + 2)) y p)) :
    IsPlanarModel D (shiftedProfile μ) B where
  smooth := isSmoothAlongFibres_shiftedProfile hμ
  le := hc
  untimed := untimed
  timed := timed
  first_plane := side
  second_plane y p z hz hy hd hI := by
    have h0 : z 0 = 0 := by simpa [fibreDeriv_shiftedProfile hμ] using hd
    simp only [shiftedProfile, h0, zero_pow two_ne_zero, zero_add] at hI
    exact first p _ (hz 1) hI y hy
  critical y p z hz hd := by
    obtain ⟨h0, h1⟩ := (fibreDeriv_shiftedProfile_eq_zero_iff hμ (z, p)).1 hd
    simp only [shiftedProfile, show z 0 = 0 from h0, zero_pow two_ne_zero, zero_add]
    exact last p _ (hz 1) h1 y

/-! ### The indices -/

variable {V : Fin (c + 2) → Coord (j + 3)} {J : CriticalData (j + 3)} {a : ℝ}
  (hV : ∀ i l, V i ⬝ᵥ V l = if i = l then 1 else 0)
  (hH : ∀ x y, J.hessian x y =
    2 * (plane j (timedRow V x) 0 * plane j (timedRow V y) 0) +
      a * (plane j (timedRow V x) 1 * plane j (timedRow V y) 1) + 2 * modelBilin c V x y)

/-- The second derivative at a critical point on the axis, as a form. -/
def axisForm (a : ℝ) : Coord 2 →L[ℝ] Coord 2 →L[ℝ] ℝ :=
  ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) +
    (a • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)

/-- Its values. -/
theorem axisForm_apply (a : ℝ) (x y : Coord 2) :
    axisForm a x y = 2 * (x 0 * y 0) + a * (x 1 * y 1) := by
  simp [axisForm]
  ring

include hV hH

/-- **The index where the profile is convex.** -/
theorem isMorse_shifted_of_pos (ha : 0 < a)
    (hlabel : ∀ i : Fin c, ∀ hi : (i : ℕ) < j + 3, J.label ⟨i, hi⟩ = V (Fin.castAdd 2 i)) :
    J.IsMorse c := by
  refine isMorse_of_plane (r := 0) hV (G := axisForm a) (fun x y ↦ by rw [hH, axisForm_apply])
    (e := Fin.elim0) (fun s ↦ s.elim0) (lam := Fin.elim0) (fun s ↦ s.elim0) (fun s ↦ s.elim0)
    (fun y _ hy ↦ ?_) (w := Fin.elim0) (linearIndependent_empty_type) (fun i hi ↦ ?_)
  · rw [axisForm_apply]
    rcases Fin.exists_fin_two.1 (Function.ne_iff.1 hy) with h | h
    · nlinarith [mul_self_pos.2 h, mul_nonneg ha.le (mul_self_nonneg (y 1))]
    · nlinarith [mul_pos ha (mul_self_pos.2 h), mul_self_nonneg (y 0)]
  · rw [hlabel i hi]
    exact (Fin.append_left (fun i ↦ V (Fin.castAdd 2 i))
      (fun s : Fin 0 ↦ planeVector V s.elim0) i).symm

end CobordismGeneral.Generation
