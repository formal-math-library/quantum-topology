import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeModels

/-!
# The members of the exchange and their critical points

Over orthonormal vectors the families of a planar model of the exchange, labelled by the negative
vectors and a planar covector, have only Morse points of index one more than these vectors: for
every parameter the origin is a saddle, and one constant covector serves along the path and along
the deformation in the box on the negative side.  On the positive side the covector turns to that
of the deformation.

## Main definitions

* `CobordismGeneral.Generation.exchangeCovector`, `turningCovector`: the covectors.

## Main results

* `CobordismGeneral.Generation.hasCriticalPointsIn_exchange`: the members lie in the filtration at
  `c + 2`.
* `CobordismGeneral.Generation.planeForm_bentProfile`: the second derivative of the deformation.
-/

open CategoryTheory Set Function Matrix Canon Canon.Bordism CobordismLow CobordismGeneral.Sites
  CobordismGeneral.Sites.ExchangePlane

noncomputable section

namespace CobordismGeneral.Generation

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {σ τ : C(P, ℝ)} {p : P}

/-- The covector of the path of the exchange. -/
def exchangeCovector (P : Type) [TopologicalSpace P] : C(P, Coord 2) :=
  ContinuousMap.const P ![2, -1]

/-- The covector turning from that of the path to `(1, -2)` with a parameter. -/
def turningCovector (t : C(P, ℝ)) : C(P, Coord 2) :=
  ⟨fun p ↦ ![2 - t p, -1 - t p], continuous_pi fun s ↦ by fin_cases s <;> simp <;> fun_prop⟩

/-- The second derivative of the planar function at the origin. -/
theorem planeForm_exchangeProfile (σ : C(P, ℝ)) (p : P) (x y : Coord 2) :
    fderiv ℝ (fderiv ℝ fun z ↦ exchangeProfile σ (z, p)) 0 x y =
      (2 * σ p * x 0 + (1 - 2 * σ p * (3 / 16 * σ p)) * x 1) * y 0 +
        ((1 - 2 * σ p * (3 / 16 * σ p)) * x 0 -
          3 / 16 * σ p * (2 - 2 * σ p * (3 / 16 * σ p)) * x 1) * y 1 := by
  set s := σ p
  let π : Fin 2 → Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hu : HasFDerivAt (fun z : Coord 2 ↦ z 0 - 3 / 16 * s * z 1)
      (π 0 - (3 / 16 * s) • π 1) 0 :=
    ((π 0).hasFDerivAt).sub (((π 1).hasFDerivAt).const_mul _)
  have hg : HasFDerivAt (fun z : Coord 2 ↦ slope s (z 0 - 3 / 16 * s * z 1) (z 1))
      ((2 * s) • (π 0 - (3 / 16 * s) • π 1) + π 1) 0 := by
    refine (((((hu.pow 2).const_mul (-3)).add (hu.const_mul (2 * s))).add
      (π 1).hasFDerivAt)).congr_fderiv ?_
    simp
  rw [planeForm_eq (fibreDeriv_exchangeProfile σ p) hg (hu.sub (hg.const_mul (3 / 16 * s)))]
  simp [π]
  ring

/-- The second derivative of the deformation at the origin. -/
theorem planeForm_bentProfile {ε : ℝ} (hε : ε * ε = 1) (τ : C(P, ℝ)) (p : P) (x y : Coord 2) :
    fderiv ℝ (fderiv ℝ fun z ↦ bentProfile ε τ (z, p)) 0 x y =
      (2 * ε * x 0 + (1 - τ p - 2 * (3 / 16 * (1 - τ p))) * x 1) * y 0 +
        ((1 - τ p - 2 * (3 / 16 * (1 - τ p))) * x 0 -
          ε * (3 / 16 * (1 - τ p) * (2 * (1 - τ p) - 2 * (3 / 16 * (1 - τ p))) + 2 * τ p) *
            x 1) * y 1 := by
  set t := τ p
  let π : Fin 2 → Coord 2 →L[ℝ] ℝ := ContinuousLinearMap.proj
  have hu : HasFDerivAt (fun z : Coord 2 ↦ ε * z 0 - 3 / 16 * (1 - t) * z 1)
      (ε • π 0 - (3 / 16 * (1 - t)) • π 1) 0 :=
    (((π 0).hasFDerivAt).const_mul ε).sub (((π 1).hasFDerivAt).const_mul _)
  have hg : HasFDerivAt (fun z : Coord 2 ↦ bentSlope t (ε * z 0 - 3 / 16 * (1 - t) * z 1) (z 1))
      ((2 : ℝ) • (ε • π 0 - (3 / 16 * (1 - t)) • π 1) + (1 - t) • π 1) 0 := by
    refine ((((hu.pow 2).const_mul (-3 * (1 - t))).add (hu.const_mul 2)).add
      (((π 1).hasFDerivAt).const_mul (1 - t))).congr_fderiv ?_
    simp
  have hr : HasFDerivAt
      (fun z : Coord 2 ↦ bentSlopeRight t (ε * z 0 - 3 / 16 * (1 - t) * z 1) (z 1))
      ((1 - t) • (ε • π 0 - (3 / 16 * (1 - t)) • π 1) - (2 * t) • π 1) 0 :=
    (hu.const_mul (1 - t)).sub (((π 1).hasFDerivAt).const_mul (2 * t))
  rw [planeForm_eq (fibreDeriv_bentProfile hε τ p) hg
    ((hr.sub (hg.const_mul (3 / 16 * (1 - t)))).const_mul ε)]
  simp [π]
  linear_combination (1 - t - 2 * (3 / 16 * (1 - t))) * x 0 * y 1 * hε

/-- The constant covector works along the whole path. -/
theorem exchangeCovector_pos (hσ : |σ p| ≤ 1) :
    0 < hessianForm (σ p) (-(exchangeCovector P p 1) - 3 / 16 * σ p * exchangeCovector P p 0)
      (exchangeCovector P p 0) := by
  simpa [exchangeCovector] using
    shearedHessianForm_pos (x := 1) (y := 2) hσ le_rfl two_pos le_rfl (Or.inr ⟨rfl, rfl⟩)

/-- At the end `1` the turning covector works. -/
theorem turningCovector_pos {t : C(P, ℝ)} (ht : t p ∈ Icc (0 : ℝ) 1) (hσ : σ p = 1) :
    0 < hessianForm (σ p) (-(turningCovector t p 1) - 3 / 16 * σ p * turningCovector t p 0)
      (turningCovector t p 0) := by
  simpa [turningCovector, hσ, add_comm] using shearedHessianForm_pos (s := 1) (x := 1 + t p)
    (y := 2 - t p) (by simp) (by linarith [ht.1]) (by linarith [ht.2]) (by linarith [ht.1])
    (Or.inl rfl)

/-- Once turned, the turning covector works along the deformation on the side `1`. -/
theorem turningCovector_bent_pos {t : C(P, ℝ)} (ht : t p = 1) (hτ : τ p ∈ Icc (0 : ℝ) 1) :
    0 < (1 : ℝ) * bentHessianForm (τ p)
      (-((1 : ℝ) * turningCovector t p 1) - 3 / 16 * (1 - τ p) * turningCovector t p 0)
      (turningCovector t p 0) := by
  have h := bentHessianForm_pos hτ
  norm_num [turningCovector, ht] at h ⊢
  exact h

variable [T2Space P] {k : Fin (j + 3) → ℕ} {D : MovingGrid P k}
  {B : C(P, FramingSpace (c + 2) (j + 3))}
  (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0) {m : ℕ} {o : Option (Fin m)}
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))

include hB

/-- **The members of the exchange lie in the filtration at `c + 2`.** -/
theorem hasCriticalPointsIn_exchange (h : IsPlanarModel D (exchangeProfile σ) B)
    (w : C(P, Coord 2))
    (hw : ∀ p, 0 < hessianForm (σ p) (-(w p 1) - 3 / 16 * σ p * w p 0) (w p 0)) :
    HasCriticalPointsIn (CriticalData.IsInFiltration (c + 2))
      ((h.isProfileModel (o := o) (standardFrame (j + 2) P).continuous
        linearIndependent_standardFrame).family (saddleLabel B w).continuous.continuousOn g) := by
  refine h.hasCriticalPointsIn_saddle hB (fun _ _ _ ↦ exchangeProfile_eq_zero_of_critical) w
    (fun p _ ↦ ⟨?_, ?_⟩) g fun J hJ ↦ (CriticalData.isInFiltration_succ J).2
      (Or.inl ⟨c + 1, le_rfl, hJ⟩)
  · simp [planeForm_exchangeProfile]
    linarith
  · refine lt_of_lt_of_eq (hw p) ?_
    simp [planeForm_exchangeProfile, crossVector, hessianForm]
    ring

end CobordismGeneral.Generation
