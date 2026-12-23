/-
Small changes of an almost complex structure are conjugations by a field of endomorphisms.
-/
import Canon.Lemmas.BareCurves.Coefficient
import Canon.Lemmas.BareCurves.Freezing.TubeFields
import Canon.Lemmas.BareCurves.Persistence.TangentPart

/-!
# Fields of endomorphisms for changes of the structure

Two almost complex structures near each other are joined by conjugations with the multiples of one
field of endomorphisms.  Where the structures agree along a curve, its linearised equation changes
linearly on the way.

## Main results

* `BareCurves.exists_changeField`: the field of endomorphisms.
* `BareCurves.exists_changePotential`: the change of the linearised equation.
-/

open Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The coefficient of two complex structures is antilinear for the first one. -/
theorem coefficient_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A B : E →L[ℝ] E}
    (hA : A * A = -1) (hB : B * B = -1) (h : IsUnit (A + B)) :
    coefficient A B * A = -(A * coefficient A B) := by
  obtain ⟨u, hu⟩ := h
  have h1 : SemiconjBy (u : E →L[ℝ] E) A B := by
    rw [SemiconjBy, hu, add_mul, mul_add, hA, hB, add_comm]
  have h2 : (A - B) * A = -(B * (A - B)) := by
    rw [sub_mul, mul_sub, hA, hB]
    abel
  rw [coefficient, ← hu, Ring.inverse_unit, mul_assoc, h2, mul_neg, ← mul_assoc, ← mul_assoc,
    h1.units_inv_symm_left.eq]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {σ : SymplecticForm 𝓘(ℝ, E) X} {J J₁ : EndoField E X}

/-- **Fields of endomorphisms for changes of the structure.**  The multiples of the field `T` join
the structure `J` with the structure `J₁` near it. -/
theorem exists_changeField (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hJ₁ : IsAlmostComplexStructure J₁) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (h : ∀ x, IsWithin σ J ε x (J₁ x) (J x)) :
    ∃ T : EndoField E X, (∀ x, IsSmoothEndoAt T x) ∧ (∀ x, J₁ x = J x → T x = 0) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, ∀ x, IsWithin σ J ε x (c • T x) 0) ∧
      movedField (fun _ : Fin 1 => T) J 1 = J₁ ∧ ∀ c ∈ Icc (0 : ℝ) 1,
        let J' : EndoField E X := movedField (fun _ : Fin 1 => T) J fun _ => c
        IsAlmostComplexStructure J' ∧ ∀ (u : S → X) (w : S → E) (p : S), J₁ (u p) = J (u p) →
          linearisedEquation J' u w p = linearisedEquation J u w p +
            c • (linearisedEquation J₁ u w p - linearisedEquation J u w p) := by
  have hA (x) : structureAt J x * structureAt J x = -1 := hJ.comp_self x
  have hB (x) : structureAt J₁ x * structureAt J₁ x = -1 := hJ₁.comp_self x
  have hp (x) (v : E) : structureNorm hσ x v = 0 → v = 0 := eq_zero_of_structureNorm_eq_zero hσ
  have hAp (x) (v : E) : structureNorm hσ x (structureAt J x v) = structureNorm hσ x v :=
    structureNorm_apply hσ hJ v
  have hBp (x) (v : E) : structureNorm hσ x ((structureAt J₁ x - structureAt J x) v) ≤
    ε * structureNorm hσ x v := (isWithin_iff_structureNorm hσ hε).1 (h x) v
  have hu (x) : IsUnit (structureAt J x + structureAt J₁ x) := by
    refine isUnit_add (hAp x) (hp x) (a := 0) (b := ε) (by linarith) (fun v => ?_) (hBp x)
    rw [sub_self, zero_apply, map_zero, zero_mul]
  let T (x : X) : E →L[ℝ] E := coefficient (structureAt J x) (structureAt J₁ x)
  let K (x : X) : E →L[ℝ] E := (-2 : ℝ) • (structureAt J x * T x)
  have hT (x) : IsSmoothEndoAt T x := by
    have h1 {F : EndoField E X} (hF : IsAlmostComplexStructure F) := (hF.contMDiff x).comp
      ((0 : ℝ), x) (contMDiffAt_snd (I := 𝓘(ℝ, ℝ)))
    exact (contMDiffAt_coefficient (Y := ℝ) (A := fun _ => J) (B := fun _ => J₁) (q := (0, x))
      (h1 hJ) (h1 hJ₁) (hu x)).comp x (contMDiffAt_const.prodMk contMDiffAt_id)
  have hT0 (x) (hx : J₁ x = J x) : T x = 0 := by
    have h1 : structureAt J₁ x = structureAt J x := hx
    simp only [T, coefficient, h1, sub_self, mul_zero]
  have hTJ (x) : T x * structureAt J x = -(structureAt J x * T x) :=
    coefficient_mul (hA x) (hB x) (hu x)
  have hTK (x) : (1 / 2 : ℝ) • (structureAt J x * K x) = T x := by
    simp only [K, mul_smul_comm, ← mul_assoc, hA, neg_one_mul]
    module
  have hKJ (x) : K x * structureAt J x = -(structureAt J x * K x) := by
    simp only [K, mul_smul_comm, smul_mul_assoc, mul_assoc, hTJ, mul_neg]
    module
  have hK (x) : IsSmoothEndoAt K x := by
    refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun A B => (-2 : ℝ) • (A * B))
      (fun T a b => ?_) (fun T => by fun_prop) (hJ.contMDiff x) (hT x)
    ext v
    simp
  have hmoved (c : Fin 1 → ℝ) : movedField (fun _ => T) J c = fun x =>
      changedStructure (structureAt J x) (c 0 • K x) := by
    funext x
    refine Eq.trans (congrArg (conjugateStructure (structureAt J x)) ?_)
      (conjugateStructure_eq_changedStructure (hA x) (K := c 0 • K x) ?_)
    · simp only [Fin.sum_univ_one, mul_smul_comm]
      rw [smul_comm, hTK]
      rfl
    · simp only [smul_mul_assoc, mul_smul_comm, hKJ, smul_neg]
  have hTp (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (x) (v : E) :
      structureNorm hσ x ((c • T x - 0) v) ≤ ε * structureNorm hσ x v := by
    have h1 := mul_coefficient_le (hAp x) (hp x) (by linarith) (hBp x) v
    have h2 := apply_nonneg (structureNorm hσ x) (T x v)
    rw [sub_zero, smul_apply, map_smul_eq_mul, Real.norm_of_nonneg hc.1]
    refine (mul_le_of_le_one_left h2 hc.2).trans ?_
    nlinarith
  have hKp (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) (x) (v : E) :
      structureNorm hσ x ((c • K x - 0) v) ≤ 2 * ε * structureNorm hσ x v := by
    have h1 := hTp c hc x v
    rw [sub_zero] at h1 ⊢
    have h2 : (c • K x) v = (-2 : ℝ) • structureAt J x ((c • T x) v) := by
      simp only [K, smul_apply, map_smul, mul_apply_eq_comp]
      exact smul_comm _ _ _
    rw [h2, map_smul_eq_mul, hAp, norm_neg, Real.norm_of_nonneg two_pos.le]
    linarith
  have key (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1) :
      let J' : EndoField E X := movedField (fun _ : Fin 1 => T) J fun _ => c
      IsAlmostComplexStructure J' ∧ ∀ x, J₁ x = J x → ∀ e w,
        fderiv ℝ (structureInChart J' x) (extChartAt 𝓘(ℝ, E) x x) e w =
          fderiv ℝ (structureInChart J x) (extChartAt 𝓘(ℝ, E) x x) e w +
            c • fderiv ℝ (structureInChart K x) (extChartAt 𝓘(ℝ, E) x x) e w := by
    obtain ⟨h2, -, h4⟩ := isAlmostComplexStructure_changedStructure hJ hσ
      (K := fun x => c • K x) (fun x => (hK x).smul contMDiffAt_const) (fun x v => by
        refine (congrArg (c • ·) (congrArg (fun A : E →L[ℝ] E => A v) (hKJ x))).trans ?_
        exact (smul_neg c _).trans (congrArg Neg.neg (map_smul (structureAt J x) c _).symm))
      (δ := 2 * ε) (by positivity) (by linarith) fun x v =>
        (congrArg (fun A : E →L[ℝ] E => σ.toFun x ![A v, J x (A v)])
          (sub_zero (c • K x))).symm.trans_le
            ((isWithin_iff_structureNorm hσ (by positivity)).2 (hKp c hc x) v)
    have h5 (x) (hx : J₁ x = J x) : K x = 0 := by simp only [K, hT0 x hx, mul_zero, smul_zero]
    refine hmoved (fun _ => c) ▸ ⟨h2, fun x hx e w => (h4 x ?_ e w).trans ?_⟩
    · exact (congrArg (c • ·) (h5 x hx)).trans (smul_zero c)
    · exact congrArg (_ + ·) (IsSmoothEndoAt.fderiv_smul (f := fun _ => c) (hK x) (h5 x hx)
        mdifferentiableAt_const e w)
  have h1 : movedField (fun _ : Fin 1 => T) J 1 = J₁ := funext fun x => by
    refine Eq.trans (congrArg (conjugateStructure (structureAt J x)) ?_)
      (conjugateStructure_coefficient (hA x) (hB x) (hu x))
    exact (Fin.sum_univ_one _).trans (one_smul ℝ (T x))
  refine ⟨T, hT, hT0, fun c hc x => (isWithin_iff_structureNorm hσ hε).2 (hTp c hc x), h1,
    fun c hc => ?_⟩
  obtain ⟨h2, h4⟩ := key c hc
  refine ⟨h2, fun u w p hup => ?_⟩
  have h5 : structureAt (movedField (fun _ : Fin 1 => T) J fun _ => c) (u p) =
      structureAt J (u p) := movedField_eq fun _ => .inr (hT0 _ hup)
  have h6 := (key 1 (by simp)).2 _ hup
  have h7 : structureAt J₁ (u p) = structureAt J (u p) := hup
  rw [show (fun _ : Fin 1 => (1 : ℝ)) = 1 from rfl, h1] at h6
  ext1 v
  simp only [linearisedEquation, h5, h7, add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.comp_apply, h4 _ hup, h6]
  module

/-- On compact sets the distances for two structures that are tamed by one form are similar. -/
theorem exists_forall_isWithin_of_isTamed (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
    (hJ₁ : IsAlmostComplexStructure J₁) (hσ₁ : σ.IsTamed J₁) {C : Set X} (hC : IsCompact C) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ x ∈ C, ∀ A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x,
      IsWithin σ J₁ δ x A B → IsWithin σ J ε x A B := by
  obtain ⟨a, ha, haC⟩ := exists_forall_apply_le_mul hJ₁ hσ₁ hJ.contMDiff hC
  obtain ⟨b, hb, hbC⟩ := exists_forall_apply_le_mul hJ hσ hJ₁.contMDiff hC
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  refine ⟨ε / (a * b + 1), by positivity, fun x hx A B h v => ?_⟩
  calc _ ≤ a * σ.toFun x ![(A - B) v, J₁ x ((A - B) v)] := haC x hx _
    _ ≤ a * ((ε / (a * b + 1)) ^ 2 * σ.toFun x ![v, J₁ x v]) := by gcongr; exact h v
    _ ≤ a * ((ε / (a * b + 1)) ^ 2 * (b * σ.toFun x ![v, J x v])) := by gcongr; exact hbC x hx v
    _ = ε ^ 2 * (a * b / (a * b + 1) ^ 2) * σ.toFun x ![v, J x v] := by
      rw [div_pow]
      ring
    _ ≤ _ := by
      have h1 := apply_nonneg_of_isTamed σ hσ x v
      gcongr
      refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ?_)
      nlinarith

variable [BorderedRiemannSurface S] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {u : S → X} {π : S → E →L[ℝ] E}

/-- **The change of the equation of a curve** with the structure is a term of order zero, if the
structures agree along the curve. -/
theorem exists_changePotential (hu : IsBorderedCurve J i u) (hu₁ : IsBorderedCurve J₁ i u)
    (h : ∀ p, J₁ (u p) = J (u p)) (hπ : IsSubbundle J i u π) :
    ∃ A ∈ bundlePotentials J u π, (∀ p, (∀ᶠ x in 𝓝 (u p), J₁ x = J x) → A p = 0) ∧
      ∀ w p, A p (w p) =
        (π p).comp (linearisedEquation J₁ u w p - linearisedEquation J u w p) := by
  let D (p : S) : E →L[ℝ] E →L[ℝ] E :=
    fderiv ℝ (structureInChart J₁ (u p)) (extChartAt 𝓘(ℝ, E) (u p) (u p)) -
      fderiv ℝ (structureInChart J (u p)) (extChartAt 𝓘(ℝ, E) (u p) (u p))
  let A (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) E E (π p)).comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) E E).flip
        ((curveDeriv u p).comp turn))).comp (D p)
  have hA (w : S → E) (p) : A p (w p) =
      (π p).comp (linearisedEquation J₁ u w p - linearisedEquation J u w p) := by
    have h1 : structureAt J₁ (u p) = structureAt J (u p) := h p
    ext v
    simp [A, D, linearisedEquation, h1]
  refine ⟨A, fun w hw => ?_, fun p hp => ?_, hA⟩
  · have h1 := linearisedEquation_mem hu₁ hw
    have h2 : linearisedEquation J₁ u w ∈ formSpace hu fun _ => .id ℝ E :=
      ⟨h1.1, fun p v => ⟨rfl, (h1.2 p v).2.trans (congrArg (fun B : E →L[ℝ] E => -B _) (h p))⟩⟩
    have h3 := (formSpace hu _).sub_mem h2 (linearisedEquation_mem hu hw)
    simp only [hA]
    refine ⟨contMDiff_field_apply hu.contMDiff hπ.isSmoothAlong (Bundle.contMDiff_proj _) h3.1,
      fun p v => ⟨hπ.apply_apply p _, ?_⟩⟩
    have h4 := congrArg (π p) (h3.2 p v).2
    rw [map_neg, hπ.map_structure] at h4
    exact h4
  · have h1 : D p = 0 := sub_eq_zero.2 (fderiv_structureInChart_congr hp)
    simp only [A, h1, ContinuousLinearMap.comp_zero]

end BareCurves
