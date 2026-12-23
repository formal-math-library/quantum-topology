import Canon.CobordismGeneral.Generation.Proofs.Exports.SaddleFamily
import Canon.CobordismGeneral.Generation.Proofs.Exports.ShiftedBirth
import Canon.CobordismGeneral.Generation.Proofs.Models.BirthModelData

/-!
# The critical points of births in the shifted placement

Over orthonormal vectors the square of the first time of the plane counts to the positive part.
So with the second vector of the plane after the negative ones as label, a planar model of a
shifted profile has at each critical point the data of a fold of the vectors without the first of
the plane, with second and third derivative those of the profile.

## Main definitions

* `CobordismGeneral.Generation.axisVectors`: the vectors without the first of the plane.

## Main results

* `CobordismGeneral.Generation.isFoldData_shifted`: the data.
* `CobordismGeneral.Generation.IsPlanarModel.hasCriticalPointsIn_shifted`: the critical points.
* `CobordismGeneral.Generation.IsPlanarModel.hasCriticalPointsIn_shifted_isInFiltration`: folds
  give the end of the step.
-/

open CategoryTheory Set Function Matrix Canon Canon.Bordism CobordismLow
open scoped ContDiff

noncomputable section

namespace CobordismGeneral.Generation

variable {j c n : ℕ}

/-- The vectors without the first of the plane. -/
def axisVectors (B : Fin (c + 2) → Coord n) (l : Fin (c + 1)) : Coord n :=
  B ((Fin.last c).castSucc.succAbove l)

/-- The first of them are the negative vectors. -/
theorem axisVectors_castSucc (B : Fin (c + 2) → Coord n) (l : Fin c) :
    axisVectors B l.castSucc = B l.castSucc.castSucc := by
  rw [axisVectors, Fin.succAbove_of_castSucc_lt]
  exact Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last l)

/-- The last is the second vector of the plane. -/
theorem axisVectors_last (B : Fin (c + 2) → Coord n) :
    axisVectors B (Fin.last c) = B (Fin.natAdd c 1) := by
  rw [axisVectors, Fin.succAbove_of_le_castSucc _ _ le_rfl]
  exact congrArg B (Fin.ext rfl)

variable {B : Fin (c + 2) → Coord (j + 3)} {J : CriticalData (j + 3)} {a : ℝ}

/-- **The data of a shifted birth are those of a fold.** -/
theorem isFoldData_shifted (hB : ∀ i l, B i ⬝ᵥ B l = if i = l then 1 else 0)
    (hH : ∀ x y, J.hessian x y =
      2 * (plane j (timedRow B x) 0 * plane j (timedRow B y) 0) +
        a * (plane j (timedRow B x) 1 * plane j (timedRow B y) 1) + 2 * modelBilin c B x y)
    (hlabel : ∀ (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3), J.label ⟨l, hl⟩ = axisVectors B l) :
    IsFoldData (axisVectors B) a J where
  indep := (linearIndependent_of_orthonormal hB).comp _ (Fin.succAbove_right_injective)
  label_eq := hlabel
  hessian_eq u v := by
    have hB' : ∀ i l, axisVectors B i ⬝ᵥ axisVectors B l = if i = l then 1 else 0 := fun i l ↦ by
      simp [axisVectors, hB]
    have e₀ : (Fin.natAdd c (0 : Fin 2)) = (Fin.last c).castSucc := Fin.ext rfl
    rw [hH, plane_timedRow, plane_timedRow, plane_timedRow, plane_timedRow, axisVectors_last, e₀,
      modelBilin_apply, modelBilin_apply, frameProjection_orthonormal hB,
      frameProjection_orthonormal hB', Fin.sum_univ_succAbove _ (Fin.last c).castSucc,
      Fin.sum_univ_succAbove _ (Fin.last c).castSucc]
    have hlt : ∀ l : Fin (c + 1),
        (((Fin.last c).castSucc.succAbove l : Fin (c + 2)) : ℕ) < c ↔ (l : ℕ) < c := fun l ↦ by
      cases l using Fin.lastCases with
      | last => simp [Fin.succAbove_of_le_castSucc]
      | cast l =>
        rw [Fin.succAbove_of_castSucc_lt _ _
          (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last l))]
        simp
    simp only [Fin.val_castSucc, Fin.val_last, lt_irrefl, if_false, zero_add, hlt, axisVectors,
      sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring

variable {P : Type} [TopologicalSpace P] {μ : ℝ × P → ℝ} {k : Fin (j + 3) → ℕ}
  {D : MovingGrid P k} {V : C(P, FramingSpace (c + 2) (j + 3))}

/-- The label of a shifted birth: the vectors without the first of the plane. -/
abbrev shiftedLabel (V : C(P, FramingSpace (c + 2) (j + 3))) :
    C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)) :=
  saddleLabel V (ContinuousMap.const P (Pi.single 1 1))

/-- Its first values are these vectors. -/
theorem shiftedLabel_apply (x : Coord (j + 3) × P) (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3) :
    shiftedLabel V x ⟨l, hl⟩ = axisVectors (V x.2).1 l := by
  rw [shiftedLabel, saddleLabel_apply]
  cases l using Fin.lastCases with
  | last =>
    rw [axisVectors_last, show Fin.last c = Fin.natAdd c (0 : Fin 1) from Fin.ext rfl,
      Fin.append_right]
    simp [planeVector]
  | cast l =>
    rw [axisVectors_castSucc, show l.castSucc = Fin.castAdd 1 l from rfl, Fin.append_left]
    rfl

variable [T2Space P]

/-- **The critical points of a shifted birth.** A class which holds the folds at the critical
values of the profile over the box holds the families. -/
theorem IsPlanarModel.hasCriticalPointsIn_shifted (hμ : IsSmoothAlongFibres μ univ)
    (h : IsPlanarModel D (shiftedProfile μ) V)
    (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0) {m : ℕ}
    {o : Option (Fin m)} {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    {Q : CriticalData (j + 3) → Prop}
    (hQ : ∀ p (z : Coord 2), p ∈ Set.range g → z ∈ planeSpan D p → z 0 = 0 →
      μ (z 1, p) ∈ lastSpan D p →
      deriv (fun t ↦ μ (t, p)) (z 1) = 0 → ∀ J : CriticalData (j + 3),
        IsFoldData (axisVectors (V p).1) (deriv (deriv fun t ↦ μ (t, p)) (z 1)) J →
        (∀ x, (∀ y, J.hessian x y = 0) → J.cubic x =
          (axisVectors (V p).1 (Fin.last c) ⬝ᵥ x) ^ 3 *
            iteratedDeriv 3 (fun t ↦ μ (t, p)) (z 1)) → Q J) :
    HasCriticalPointsIn Q ((h.isProfileModel (o := o) (standardFrame (j + 2) P).continuous
      linearIndependent_standardFrame).family (shiftedLabel V).continuous.continuousOn g) := by
  refine h.hasCriticalPointsIn (shiftedLabel V).continuous.continuousOn g
    fun u p hp _ _ hz hlast hd J hl hJ hcub ↦ ?_
  obtain ⟨h0, hd⟩ := (fibreDeriv_shiftedProfile_eq_zero_iff hμ _).1 hd
  have h0' : plane j (timedRows V p u) 0 = 0 := h0
  refine hQ p _ hp hz h0' ?_ hd J (isFoldData_shifted (hV p) (fun x y ↦ ?_)
    fun l hl' ↦ by rw [hl]; exact shiftedLabel_apply (u, p) l hl') fun x hx ↦ (hcub x hx).trans ?_
  · simp only [shiftedProfile, h0', zero_pow two_ne_zero, zero_add] at hlast
    exact hlast
  · rw [hJ, planeHessian, fderiv_fderiv_shiftedProfile hμ, timedRows_apply]
  · rw [axisVectors_last, ← plane_timedRow]
    let f : ℝ → ℝ := fun t ↦ μ (t, p)
    have hf : ContDiff ℝ 3 f :=
      contDiff_iff_contDiffAt.2 fun t ↦ (hμ.1 (t, p) trivial).of_le (WithTop.coe_le_coe.2 le_top)
    set z := plane j (timedRows V p u)
    set w := plane j (timedRows V p x) with hw
    have e : (fun r : ℝ ↦ shiftedProfile μ (z + r • w, p)) =
        (fun r : ℝ ↦ w 0 ^ 2 * r ^ 2) + fun r ↦ f (z 1 + w 1 * r) := funext fun r ↦ by
      simp only [shiftedProfile, Pi.add_apply, Pi.smul_apply, h0', smul_eq_mul, f]
      ring_nf
    have hg : ContDiff ℝ 3 fun t ↦ f (z 1 + t) := hf.comp (contDiff_const.add contDiff_id)
    have hg' : ContDiff ℝ 3 fun r ↦ f (z 1 + w 1 * r) :=
      hg.comp (contDiff_const.mul contDiff_id)
    rw [e, iteratedDeriv_add (by fun_prop) hg'.contDiffAt,
      iteratedDeriv_comp_const_mul (f := fun t ↦ f (z 1 + t)) hg,
      iteratedDeriv_comp_const_add]
    simp [iteratedDeriv_succ', f, hw, timedRows_apply]

/-- **Folds over the box give the end of the step.** -/
theorem IsPlanarModel.hasCriticalPointsIn_shifted_isInFiltration (hμ : IsSmoothAlongFibres μ univ)
    (h : IsPlanarModel D (shiftedProfile μ) V)
    (hV : ∀ p i l, (V p).1 i ⬝ᵥ (V p).1 l = if i = l then 1 else 0) {m : ℕ}
    {o : Option (Fin m)} {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P))
    (hd : ∀ p (z : Coord 2), z ∈ planeSpan D p → μ (z 1, p) ∈ lastSpan D p →
      deriv (fun t ↦ μ (t, p)) (z 1) = 0 → deriv (deriv fun t ↦ μ (t, p)) (z 1) = 0 →
        0 < iteratedDeriv 3 (fun t ↦ μ (t, p)) (z 1)) :
    HasCriticalPointsIn (CriticalData.IsInFiltration (c + 2))
      ((h.isProfileModel (o := o) (standardFrame (j + 2) P).continuous
        linearIndependent_standardFrame).family (shiftedLabel V).continuous.continuousOn g) :=
  h.hasCriticalPointsIn_shifted hμ hV g fun p z _ hz _ hT hd' J hJ hcub ↦ by
    refine J.isInFiltration_succ.2 ?_
    rcases lt_trichotomy (deriv (deriv fun t ↦ μ (t, p)) (z 1)) 0 with hc | hc | hc
    · exact Or.inl ⟨c + 1, le_rfl, hJ.isMorse_of_neg hc⟩
    · refine Or.inr ⟨c, c.lt_succ_self, hJ.isBirth hc fun v hv hl hpos ↦ ?_⟩
      rw [hcub v (hJ.hessian_eq_zero hc hv hl)]
      exact mul_pos (pow_pos hpos 3) (hd p z hz hT hd' hc)
    · exact Or.inl ⟨c, c.le_succ, hJ.isMorse_of_pos hc⟩

end CobordismGeneral.Generation
