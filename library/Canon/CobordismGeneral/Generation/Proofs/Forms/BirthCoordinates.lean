import Canon.CobordismGeneral.Generation.Proofs.Classes.Disjoint
import Canon.CobordismGeneral.Generation.Proofs.Classes.FrameChart
import Canon.CobordismGeneral.Generation.Proofs.Forms.AxisExtension
import Canon.CobordismGeneral.Generation.Proofs.Forms.BirthFrame
import Canon.CobordismGeneral.Generation.Proofs.Forms.CoordinatesNear
import Canon.CobordismGeneral.Sites.Proofs.Patches.Basic

/-!
# Coordinates around a birth with the slope of its step

At a birth of indices `j` and `j + 1` with the slope of its step the times of the rows up to `j`
are coordinates, and in these moved along the curve on which the derivative across the coordinate
of index `j` vanishes the last time has a fold along this axis. So the point has a patch in which
the last time is a function with such a fold on all coordinates and the times of the rows are the
coordinates up to `j` moved along the axis.

## Main results

* `CobordismGeneral.Generation.exists_rowCoordinates`: the linear coordinates.
* `CobordismGeneral.Generation.exists_axisFold`: the fold in the moved coordinates.
* `CobordismGeneral.Generation.exists_foldPatch_of_rows`: the patch from rows.
* `CobordismGeneral.Generation.exists_foldPatch_nhds`: the patch at a birth with its slope.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism CobordismLow
open CobordismGeneral.Sites (IsPatchOf exists_isPatchOf_of_immersion)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismGeneral.Generation

variable {n : ℕ}

/-- **Linear coordinates by the rows at a birth with the slope of its step.** The differentials of
the times of the rows up to the axis are coordinates, the Hessian is negative before the axis and
positive after it, and a kernel vector rises by one along the axis and has positive cubic term. -/
theorem exists_rowCoordinates {j : ℕ} {J : CriticalData (n + 1)} (hJ : J.IsRegular)
    (T : Coord (n + 1) →L[ℝ] Coord (n + 1)) (hT : ∀ u, J.slope u = T u) (hb : J.IsBirth j)
    (hs : J.IsBirthSlope j) :
    ∃ (e : Coord (n + 1) ≃L[ℝ] Coord (n + 1)) (p : Fin (n + 1)) (u₀ : Coord (n + 1)),
      (p : ℕ) = j ∧
      (∀ i : Fin ((p : ℕ) + 1), (p : ℕ) + 1 ≤ n + i →
        ∀ u, J.slope u (rowDir i) = e u (i.castLE p.isLt)) ∧
      (∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) → J.hessian (e.symm v) (e.symm v) < 0) ∧
      (∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) → 0 < J.hessian (e.symm v) (e.symm v)) ∧
      e u₀ p = 1 ∧ (∀ w, J.hessian u₀ w = 0) ∧ 0 < J.cubic u₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hj, -, v, z, -, -, hv, hker, -, -, -, -, -, hrise⟩ := hb
    obtain rfl : j = 0 := by omega
    have hc : J.cubic v ≠ 0 := right_ne_zero_of_mul hrise.ne'
    have hv0 : v 0 ≠ 0 := fun h ↦ hv (funext fun i ↦ (Fin.eq_zero i).symm ▸ h)
    have hzero : ∀ w : Coord (0 + 1), (∀ i, (0 : Fin (0 + 1)) ≤ i → w i = 0) → w = 0 :=
      fun w hw ↦ funext fun i ↦ hw i (Fin.zero_le i)
    refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (J.cubic v * v 0)⁻¹
        (inv_ne_zero (mul_ne_zero hc hv0))), 0, J.cubic v • v, rfl,
      fun i hi ↦ absurd hi (by omega), fun w hw h ↦ (hw (hzero w h)).elim,
      fun w hw h ↦ (hw (funext fun i ↦ h i (Fin.eq_zero i).le)).elim,
      ?_, fun w ↦ ?_, ?_⟩
    · change ((J.cubic v * v 0)⁻¹ • J.cubic v • v) 0 = 1
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    · rw [hJ.hessian_eq, smul_dotProduct, ← hJ.hessian_eq, hker, smul_zero]
    · rw [hJ.cubic_smul, show J.cubic v ^ 3 * J.cubic v = (J.cubic v ^ 2) ^ 2 by ring]
      positivity
  obtain ⟨e, a, p, h⟩ := exists_isAxisFrame hn hJ T hT hb hs
  obtain rfl := h.val_p
  let A : Coord (n + 1) := fun i ↦ if hi : (i : ℕ) < p then a ⟨i, hi⟩ else 0
  have hA : A p = 0 := dif_neg (lt_irrefl _)
  let S : Coord (n + 1) ≃L[ℝ] Coord (n + 1) := ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.id ℝ _ + (ContinuousLinearMap.proj p).smulRight A)
    (ContinuousLinearMap.id ℝ _ - (ContinuousLinearMap.proj p).smulRight A)
    (fun v ↦ by simp [hA]) (fun v ↦ by simp [hA])
  have hS : ∀ v, S v = v + v p • A := fun _ ↦ rfl
  have hS' : ∀ v : Coord (n + 1), v p = 0 → S.symm v = v := fun v hv ↦ by
    rw [S.symm_apply_eq, hS, hv, zero_smul, add_zero]
  refine ⟨e.trans S, p, e.symm (Pi.single p 1), rfl, fun i hi u ↦ ?_, fun v hv hz ↦ ?_,
    fun v hv hz ↦ ?_, ?_, h.kernel, h.cubic_pos⟩
  · rw [ContinuousLinearEquiv.trans_apply, hS, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    induction i using Fin.lastCases with
    | last =>
      rw [h.axis_row, show (Fin.last (p : ℕ)).castLE p.isLt = p from rfl, hA, mul_zero, add_zero]
    | cast i =>
      rw [h.rows i (lt_trans i.isLt p.isLt) (by simpa using hi),
        show A (i.castSucc.castLE p.isLt) = a i from dif_pos i.isLt, mul_comm]
      rfl
  · rw [ContinuousLinearEquiv.symm_trans_apply, hS' v (hz p le_rfl)]
    exact h.neg v hv hz
  · rw [ContinuousLinearEquiv.symm_trans_apply, hS' v (hz p le_rfl)]
    exact h.pos v hv hz
  · rw [ContinuousLinearEquiv.trans_apply, e.apply_symm_apply, hS]
    simp [hA]

/-- Along a curve leaving a critical point in the direction of a kernel vector with positive cubic
term a function has second derivative zero and third positive. -/
theorem flat_and_cubic_along_curve {T : Coord (n + 1) → ℝ} {γ : ℝ → Coord (n + 1)}
    {X₀ : ℝ} {u₀ : Coord (n + 1)} (hT : ContDiffAt ℝ 3 T 0) (hT₀ : fderiv ℝ T 0 = 0)
    (hker : fderiv ℝ (fderiv ℝ T) 0 u₀ = 0)
    (hcub : 0 < fderiv ℝ (fderiv ℝ (fderiv ℝ T)) 0 u₀ u₀ u₀) (hγ : ContDiffAt ℝ ∞ γ X₀)
    (hγ₀ : γ X₀ = 0) (hγd : deriv γ X₀ = u₀) :
    deriv (deriv (T ∘ γ)) X₀ = 0 ∧ 0 < iteratedDeriv 3 (T ∘ γ) X₀ := by
  have hT' : ContDiffAt ℝ 3 T (γ X₀) := hγ₀.symm ▸ hT
  refine ⟨?_, hcub.trans_eq (Eq.symm ?_)⟩
  · have := FramedFunctions.iteratedDeriv_two_comp (hT'.of_le (by norm_num))
      (hγ.of_le (WithTop.coe_le_coe.2 le_top))
    rw [iteratedDeriv_succ, iteratedDeriv_one, hγd, hγ₀, hT₀] at this
    exact this.trans (by simp [hker] : _)
  · refine (Sites.iteratedDeriv_three_comp_curve (f := T) (c := γ) hT'
      (hγ.of_le (WithTop.coe_le_coe.2 le_top)) hγd ?_ ?_).trans ?_
    all_goals rw [hγ₀]
    · exact hT₀
    · exact hker

/-- The differential of a smooth local right inverse of coordinates is inverse to theirs. -/
theorem fderiv_eq_symm_of_comp_eq {χ ρ : Coord (n + 1) → Coord (n + 1)}
    {e : Coord (n + 1) ≃L[ℝ] Coord (n + 1)} {y : Coord (n + 1)}
    (hχ : HasFDerivAt χ (e : Coord (n + 1) →L[ℝ] Coord (n + 1)) (ρ y))
    (hρ : DifferentiableAt ℝ ρ y) (h : ∀ᶠ z in 𝓝 y, χ (ρ z) = z) :
    fderiv ℝ ρ y = (e.symm : Coord (n + 1) →L[ℝ] Coord (n + 1)) := by
  have h' := ((hasFDerivAt_id y).congr_of_eventuallyEq h).unique (hχ.comp y hρ.hasFDerivAt)
  ext v i
  exact congrFun (e.symm_apply_eq.2 (DFunLike.congr_fun h' v)).symm i

/-- A map after a curve moved off the axis has the image of the curve's derivative as derivative. -/
theorem deriv_comp_axisCurve {a : ℝ → Coord (n + 1)} {p : Fin (n + 1)} {X : ℝ}
    {w : Coord (n + 1)} (ha : DifferentiableAt ℝ a X) (had : deriv a X = w - Pi.single p 1)
    {ρ : Coord (n + 1) → Coord (n + 1)} {L : Coord (n + 1) →L[ℝ] Coord (n + 1)}
    (hρ : HasFDerivAt ρ L (Pi.single p X + a X)) :
    deriv (fun t ↦ ρ (Pi.single p t + a ((Pi.single p t : Coord (n + 1)) p))) X = L w := by
  have h := (hasDerivAt_single p X).add ha.hasDerivAt
  rw [had, add_sub_cancel] at h
  have e : (fun t ↦ ρ (Pi.single p t + a ((Pi.single p t : Coord (n + 1)) p))) =
      fun t ↦ ρ (Pi.single p t + a t) := funext fun t ↦ by simp
  rw [e]
  exact (hρ.comp_hasDerivAt X h).deriv

/-- **A fold in coordinates moved along a curve.** Let `T` be critical at zero and, in the linear
coordinates `e`, have a Hessian with the signs across the axis and a kernel vector rising by one
along it with positive cubic term. In coordinates with differential `e` there, moved along a
curve, it agrees near the point with a function with a fold along the axis. -/
theorem exists_axisFold {D : Set (Coord (n + 1))} (hD : IsOpen D) (h0D : 0 ∈ D)
    {T : Coord (n + 1) → ℝ} (hTD : ContDiffOn ℝ ∞ T D) (hT₀ : fderiv ℝ T 0 = 0)
    {e : Coord (n + 1) ≃L[ℝ] Coord (n + 1)} {p : Fin (n + 1)} {u₀ : Coord (n + 1)}
    (hneg : ∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) →
      fderiv ℝ (fderiv ℝ T) 0 (e.symm v) (e.symm v) < 0)
    (hpos : ∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) →
      0 < fderiv ℝ (fderiv ℝ T) 0 (e.symm v) (e.symm v))
    (hu₀ : e u₀ p = 1) (hker : ∀ w, fderiv ℝ (fderiv ℝ T) 0 u₀ w = 0)
    (hcub : 0 < fderiv ℝ (fderiv ℝ (fderiv ℝ T)) 0 u₀ u₀ u₀)
    {y₀ : Coord (n + 1)} {r₁ : ℝ} (hy₀ : y₀ ∈ Metric.ball y₀ r₁)
    {ρ : Coord (n + 1) → Coord (n + 1)} (hρ : ContDiffOn ℝ ∞ ρ (Metric.ball y₀ r₁))
    (hρ0 : ρ y₀ = 0) (hρD : MapsTo ρ (Metric.ball y₀ r₁) D)
    (hdρ : fderiv ℝ ρ y₀ = (e.symm : Coord (n + 1) →L[ℝ] Coord (n + 1))) :
    ∃ (a : ℝ → Coord (n + 1)) (F : Coord (n + 1) → ℝ), ContDiff ℝ ∞ a ∧ (∀ X, a X p = 0) ∧
      Pi.single p (y₀ p) + a (y₀ p) = y₀ ∧ ContDiff ℝ ∞ F ∧ IsAxisFunction F p ∧
      deriv (deriv (axisRestriction F p)) (y₀ p) = 0 ∧
      ∀ᶠ z in 𝓝 (Pi.single p (y₀ p)),
        z + a (z p) ∈ Metric.ball y₀ r₁ ∧ F z = T (ρ (z + a (z p))) := by
  have hρat := hρ.contDiffAt (Metric.isOpen_ball.mem_nhds hy₀)
  have hTat : ContDiffAt ℝ ∞ T (ρ y₀) := hρ0.symm ▸ hTD.contDiffAt (hD.mem_nhds h0D)
  have hTρ : fderiv ℝ T (ρ y₀) = 0 := hρ0.symm ▸ hT₀
  set B := fderiv ℝ (fderiv ℝ T) 0
  set f₀ : Coord (n + 1) → ℝ := T ∘ ρ
  have hf₀ : ContDiffOn ℝ ∞ f₀ (Metric.ball y₀ r₁) := hTD.comp hρ hρD
  have hf₀crit : fderiv ℝ f₀ y₀ = 0 := by
    rw [fderiv_comp _ (hTat.differentiableAt (by simp)) (hρat.differentiableAt (by simp)), hTρ,
      ContinuousLinearMap.zero_comp]
  have hH : ∀ v w, fderiv ℝ (fderiv ℝ f₀) y₀ v w = B (e.symm v) (e.symm w) := fun v w ↦ by
    have := CobordismLow.DimensionTwo.Framed.fderiv_fderiv_comp_of_fderiv_eq_zero
      (hTat.of_le (m := 3) (WithTop.coe_le_coe.2 le_top))
      (hρat.of_le (m := 3) (WithTop.coe_le_coe.2 le_top)) hTρ v w
    rw [hdρ, hρ0] at this
    exact this
  -- the curve of the axis
  have hsign : Sites.IsAxisSigned p (fderiv ℝ (fderiv ℝ f₀) y₀) :=
    ⟨fun v hv hz ↦ (hH v v).trans_lt (hneg v hv hz), fun v hv hz ↦ (hpos v hv hz).trans_eq
      (hH v v).symm⟩
  obtain ⟨a, ha, hap, hay, had, haxis⟩ := Sites.exists_axisCurve Metric.isOpen_ball hf₀ hy₀
    hf₀crit hsign hu₀ (ContinuousLinearMap.ext fun w ↦ by
      rw [hH, e.symm_apply_apply]
      exact hker _)
  set X₀ := y₀ p
  set z₀ : Coord (n + 1) := Pi.single p X₀
  let σ : Coord (n + 1) → Coord (n + 1) := fun z ↦ z + a (z p)
  have hσc : ContDiff ℝ ∞ σ := contDiff_id.add (ha.comp (contDiff_apply ℝ ℝ p))
  have hσ₀ : σ z₀ = y₀ := by simp [σ, z₀, hay]
  set D₁ := σ ⁻¹' Metric.ball y₀ r₁
  have hD₁ : IsOpen D₁ := Metric.isOpen_ball.preimage hσc.continuous
  have hz₁ : z₀ ∈ D₁ := by
    change σ z₀ ∈ Metric.ball y₀ r₁
    rw [hσ₀]
    exact hy₀
  set f₁ : Coord (n + 1) → ℝ := f₀ ∘ σ
  have hf₁ : ContDiffOn ℝ ∞ f₁ D₁ := hf₀.comp hσc.contDiffOn Subset.rfl
  have hsign₁ : Sites.IsAxisSigned p (fderiv ℝ (fderiv ℝ f₁) z₀) := by
    have hsnd : ∀ v : Coord (n + 1), v p = 0 →
        fderiv ℝ (fderiv ℝ f₁) z₀ v v = fderiv ℝ (fderiv ℝ f₀) y₀ v v := fun v hv ↦
      (Sites.fderiv_fderiv_comp_shear ha Metric.isOpen_ball hf₀ hz₁ hv).trans (by rw [← hσ₀])
    exact ⟨fun v hv hz ↦ (hsnd v (hz p le_rfl)).trans_lt (hsign.1 v hv hz),
      fun v hv hz ↦ (hsign.2 v hv hz).trans_eq (hsnd v (hz p le_rfl)).symm⟩
  have hline₀ : Tendsto (fun X : ℝ ↦ (Pi.single p X : Coord (n + 1))) (𝓝 X₀) (𝓝 z₀) :=
    (continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).continuousAt
  have haxis₁ : ∀ᶠ X in 𝓝 X₀, ∀ v, v p = 0 → fderiv ℝ f₁ (Pi.single p X) v = 0 := by
    filter_upwards [haxis, hline₀.eventually (hD₁.eventually_mem hz₁)] with X hX hXD v hv
    refine (Sites.fderiv_comp_shear ha Metric.isOpen_ball hf₀ hXD hv).trans ?_
    simpa [σ] using hX v hv
  -- along the axis
  set γ : ℝ → Coord (n + 1) := fun X ↦ ρ (σ (Pi.single p X))
  have hγ₀ : γ X₀ = 0 := by rw [← hρ0, ← hσ₀]
  have hγc : ContDiffAt ℝ ∞ γ X₀ :=
    ((hσ₀.symm ▸ hρat : ContDiffAt ℝ ∞ ρ (σ z₀))).comp X₀
      (hσc.comp (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin (n + 1) ↦ ℝ) ∞ p)).contDiffAt
  have hγd : deriv γ X₀ = u₀ := by
    refine (deriv_comp_axisCurve (L := (e.symm : Coord (n + 1) →L[ℝ] Coord (n + 1)))
      (ha.differentiable (by simp) X₀) had ?_).trans (e.symm_apply_apply u₀)
    rw [hay, ← hdρ]
    exact (hρat.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨hflat₁, hthird⟩ := flat_and_cubic_along_curve
    ((hTD.contDiffAt (hD.mem_nhds h0D)).of_le (WithTop.coe_le_coe.2 le_top)) hT₀
    (ContinuousLinearMap.ext hker) hcub hγc hγ₀ hγd
  obtain ⟨F, hFc, hFfold, hFf⟩ :=
    Sites.exists_axisFunction_eventuallyEq hD₁ hf₁ hz₁ hsign₁ haxis₁ hthird
  have hflat : deriv (deriv (axisRestriction F p)) X₀ = 0 := by
    have hev : axisRestriction F p =ᶠ[𝓝 X₀] T ∘ γ := hline₀.eventually hFf
    exact hev.deriv.deriv_eq.trans hflat₁
  exact ⟨a, F, ha, hap, hay, hFc, hFfold, hflat, (hD₁.eventually_mem hz₁).and hFf⟩

/-- Immersions after a move along a curve across the axis are immersive along fibres. -/
theorem injective_fibreDeriv_comp_shear {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → Coord (n + 1)} (ha : ContDiff ℝ ∞ a) {p : Fin (n + 1)}
    (hap : ∀ t, a t p = 0) {ψ : Coord (n + 1) → E} {ρ : Coord (n + 1) → Coord (n + 1)}
    (q : Coord (n + 1) × X) (hψ : DifferentiableAt ℝ ψ (ρ (q.1 + a (q.1 p))))
    (hρ : DifferentiableAt ℝ ρ (q.1 + a (q.1 p)))
    (hψi : Function.Injective (fderiv ℝ ψ (ρ (q.1 + a (q.1 p)))))
    (hρi : Function.Injective (fderiv ℝ ρ (q.1 + a (q.1 p)))) :
    Function.Injective (fibreDeriv (fun q : Coord (n + 1) × X ↦ ψ (ρ (q.1 + a (q.1 p)))) q) := by
  have hσ : DifferentiableAt ℝ (fun z : Coord (n + 1) ↦ z + a (z p)) q.1 :=
    (contDiff_id.add (ha.comp (contDiff_apply ℝ ℝ p))).differentiable (by simp) q.1
  rw [show fibreDeriv (fun q : Coord (n + 1) × X ↦ ψ (ρ (q.1 + a (q.1 p)))) q = _ from
    (fderiv_comp q.1 hψ (hρ.comp q.1 hσ)).trans (congrArg _ (fderiv_comp q.1 hρ hσ))]
  exact hψi.comp (hρi.comp (Sites.injective_fderiv_shear ha hap q.1))

/-- At a birth with the slope of its step the jet in every frame chart is critical, regular, a
birth and has this slope. -/
theorem jet_of_frameChart {m : ℕ} {k₀ : Fin (n + 1) → ℕ}
    {y : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ ⦋0⦌} {x : y.family.total}
    {j : ℕ} (hcrit : ∃ c, IsFrameChart (fibre y.family.total x.1.2) x.1.1 (value y x).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hdata : IsCriticalIn (fun J ↦ J.IsBirth j ∧ J.IsBirthSlope j) y x)
    {c : Coord (n + 1) → Ambient (n + 1)}
    (hc : IsFrameChart (fibre y.family.total x.1.2) x.1.1 (value y x).1 c) :
    fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
      (ofJet (chartJet c (value y x).2)).IsRegular ∧
      (ofJet (chartJet c (value y x).2)).IsBirth j ∧
      (ofJet (chartJet c (value y x).2)).IsBirthSlope j := by
  obtain ⟨c', hc', hcrit'⟩ := hcrit
  have hT₀ := (fderiv_time_eq_zero_iff hc _).2 ((fderiv_time_eq_zero_iff hc' _).1 hcrit')
  have h := hdata c hc hT₀
  rw [← criticalData_eq_ofJet hc.contDiffAt_snd]
  exact ⟨hT₀, isRegular_criticalData hc.contDiffAt_snd _, h.1, h.2⟩

/-- **Coordinates around a critical point with rows up to an axis**: where in each frame chart the
rows with times complete coordinates in which the Hessian has the signs of a birth along the axis
and the cubic term rises along it, they move to coordinates of a patch with a global function
with a fold along the axis. -/
theorem exists_foldPatch_of_rows {m : ℕ} {k₀ : Fin (n + 1) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ ⦋0⦌) (x : y.family.total)
    {p : Fin (n + 1)}
    (hdata : ∀ c, IsFrameChart (fibre y.family.total x.1.2) x.1.1 (value y x).1 c →
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 ∧
        ∃ (e : Coord (n + 1) ≃L[ℝ] Coord (n + 1)) (u₀ : Coord (n + 1)),
          (∀ i : Fin ((p : ℕ) + 1), (p : ℕ) + 1 ≤ n + i → ∀ u,
            (ofJet (chartJet c (value y x).2)).slope u (rowDir i) = e u (i.castLE p.isLt)) ∧
          (∀ v, v ≠ 0 → (∀ i, p ≤ i → v i = 0) →
            (ofJet (chartJet c (value y x).2)).hessian (e.symm v) (e.symm v) < 0) ∧
          (∀ v, v ≠ 0 → (∀ i, i ≤ p → v i = 0) →
            0 < (ofJet (chartJet c (value y x).2)).hessian (e.symm v) (e.symm v)) ∧
          e u₀ p = 1 ∧ (∀ w, (ofJet (chartJet c (value y x).2)).hessian u₀ w = 0) ∧
          0 < (ofJet (chartJet c (value y x).2)).cubic u₀) :
    ∃ (N : ℕ) (W : Set (Point (n + 1) 0)) (X₀ r : ℝ)
      (φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N → ℝ) × Coord (n + 1))
      (F : Coord (n + 1) → ℝ) (a : ℝ → Coord (n + 1)),
      IsOpen W ∧ x.1 ∈ W ∧ 0 < r ∧
      IsPatchOf y.family.total W (Metric.ball (Pi.single p X₀) r ×ˢ univ) φ ∧
      inclPoint N (φ (Pi.single p X₀, x.1.2), x.1.2) = x.1 ∧
      ContDiff ℝ ∞ F ∧ IsAxisFunction F p ∧ deriv (deriv (axisRestriction F p)) X₀ = 0 ∧
      ContDiff ℝ ∞ a ∧ (∀ X, a X p = 0) ∧
      (∀ q ∈ Metric.ball (Pi.single p X₀) r ×ˢ univ, (φ q).2 (Fin.last n) = F q.1) ∧
      ∀ q ∈ Metric.ball (Pi.single p X₀) r ×ˢ univ, ∀ i : Fin ((p : ℕ) + 1),
        (p : ℕ) + 1 ≤ n + i →
          (φ q).2 (rowDir i) = q.1 (i.castLE p.isLt) + a (q.1 p) (i.castLE p.isLt) := by
  obtain ⟨N, hN, hfam⟩ := y.family.isBordismFamily_total.exists_chart
  obtain ⟨D, ψ, hD, h0D, hψ, hψinj, hψimm, hψM, hc⟩ := exists_smooth_isFrameChart y hN hfam x
  set c : Coord (n + 1) → Ambient (n + 1) := fun ξ ↦ inclLinear (n + 1) N (ψ ξ)
  obtain ⟨hT₀, e, u₀, hrows, hneg, hpos, hu₀, hker, hcub⟩ := hdata c hc
  set T : Coord (n + 1) → ℝ := fun ξ ↦ (ψ ξ).2 (Fin.last n)
  -- coordinates by the rows
  obtain ⟨χ, hχ, hχ₀, hχt⟩ := exists_timeCoordinates hD h0D hψ.snd e
    (S := fun i : Fin (n + 1) ↦ (i : ℕ) ≤ p ∧ (p : ℕ) + 1 ≤ n + i)
    (fun i h ↦ rowDir (⟨i, Nat.lt_succ_of_le h.1⟩ : Fin ((p : ℕ) + 1)))
    fun i h u ↦ hrows ⟨i, Nat.lt_succ_of_le h.1⟩ h.2 u
  have hTD : ContDiffOn ℝ ∞ T D := (contDiff_apply ℝ ℝ _).comp_contDiffOn hψ.snd
  obtain ⟨r₁, ρ, hr₁, hρ, hρ0, hρD, hχρ, -, hρimm, -⟩ :=
    Sites.exists_chart_secondDeriv_mem e hD h0D hTD hχ hχ₀ hT₀ isOpen_univ fun _ _ ↦ trivial
  set y₀ := χ 0
  have hy₀ : y₀ ∈ Metric.ball y₀ r₁ := Metric.mem_ball_self hr₁
  have hρat := hρ.contDiffAt (Metric.isOpen_ball.mem_nhds hy₀)
  have hdρ : fderiv ℝ ρ y₀ = (e.symm : Coord (n + 1) →L[ℝ] Coord (n + 1)) := by
    refine fderiv_eq_symm_of_comp_eq ?_ (hρat.differentiableAt (by simp))
      (eventually_of_mem (Metric.isOpen_ball.mem_nhds hy₀) fun z hz ↦ hχρ z hz)
    rw [hρ0, ← hχ₀]
    exact ((hχ.contDiffAt (hD.mem_nhds h0D)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨a, F, ha, hap, hay, hFc, hFfold, hflat, hev⟩ :=
    exists_axisFold hD h0D hTD hT₀ hneg hpos hu₀ hker hcub hy₀ hρ hρ0 hρD hdρ
  set X₀ := y₀ p
  set z₀ : Coord (n + 1) := Pi.single p X₀
  let σ : Coord (n + 1) → Coord (n + 1) := fun z ↦ z + a (z p)
  have hσc : ContDiff ℝ ∞ σ := contDiff_id.add (ha.comp (contDiff_apply ℝ ℝ p))
  have hσ₀ : σ z₀ = y₀ := by simp [σ, z₀, hay]
  have hσinv : ∀ z, σ z - a (σ z p) = z := fun z ↦ by
    rw [show σ z p = z p by simp [σ, hap]]
    simp [σ]
  -- the patch
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set φ₁ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N → ℝ) × Coord (n + 1) :=
    fun q ↦ ψ (ρ (σ q.1))
  set dom : Set (Coord (n + 1) × Canon.TopologicalSimplex 0) := Metric.ball z₀ r ×ˢ univ
  have hmap : ∀ z ∈ Metric.ball z₀ r, ρ (σ z) ∈ D := fun z hz ↦ hρD (hball z hz).1
  have hφ : IsSmoothAlongFibres φ₁ dom := IsSmoothAlongFibres.of_contDiffOn_fst Metric.isOpen_ball
    (hψ.comp (hρ.comp hσc.contDiffOn fun z hz ↦ (hball z hz).1) hmap) fun q hq ↦ hq.1
  have : Subsingleton (Canon.TopologicalSimplex 0) :=
    inferInstanceAs (Subsingleton (stdSimplex ℝ (Fin 1)))
  obtain ⟨W, hW, hpatch⟩ := exists_isPatchOf_of_immersion hN hfam
    (Metric.isOpen_ball.prod isOpen_univ) hφ
    (fun q hq q' hq' h ↦ by
      refine Prod.ext ?_ (congrArg Prod.snd h :)
      rw [← hσinv q.1, ← hσinv q'.1, ← hχρ (σ q.1) (hball _ hq.1).1,
        ← hχρ (σ q'.1) (hball _ hq'.1).1,
        hψinj (hmap _ hq.1) (hmap _ hq'.1) (congrArg Prod.fst h :)])
    (fun q hq ↦ injective_fibreDeriv_comp_shear ha hap q
      ((hψ.contDiffAt (hD.mem_nhds (hmap _ hq.1))).differentiableAt (by simp))
      ((hρ.contDiffAt (Metric.isOpen_ball.mem_nhds (hball _ hq.1).1)).differentiableAt (by simp))
      (hψimm _ (hmap _ hq.1)) (hρimm _ (hball _ hq.1).1))
    (fun q hq ↦ by
      rw [Subsingleton.elim q.2 x.1.2]
      exact hψM _ (hmap _ hq.1))
  have hcentre : inclPoint N (φ₁ (z₀, x.1.2), x.1.2) = x.1 := by
    simp only [φ₁, hσ₀, hρ0, inclPoint_eq]
    exact Prod.ext hc.apply_zero rfl
  refine ⟨N, W, X₀, r, φ₁, F, a, hW, ?_, hr, hpatch, hcentre, hFc, hFfold, hflat, ha, hap,
    fun q hq ↦ (hball _ hq.1).2.symm, fun q hq i hi ↦ ?_⟩
  · have := (hpatch.mem_inter (σ := y.family) (q := (z₀, x.1.2))
      ⟨Metric.mem_ball_self hr, trivial⟩).1
    rwa [hcentre] at this
  · have := congrFun (hχρ (σ q.1) (hball _ hq.1).1) (i.castLE p.isLt)
    rw [hχt _ _ ⟨Nat.lt_succ_iff.1 i.isLt, hi⟩] at this
    exact this

/-- **Coordinates around a birth with the slope of its step**, with a global function with a fold
along the axis. -/
theorem exists_foldPatch_nhds {m : ℕ} {k₀ : Fin (n + 1) → ℕ}
    (y : StructuredFamily (fieldStructure (labelType (n + 1))) m k₀ ⦋0⦌) (x : y.family.total)
    {j : ℕ} (hcrit : ∃ c, IsFrameChart (fibre y.family.total x.1.2) x.1.1 (value y x).1 c ∧
      fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0)
    (hdata : IsCriticalIn (fun J ↦ J.IsBirth j ∧ J.IsBirthSlope j) y x) :
    ∃ (N : ℕ) (p : Fin (n + 1)) (W : Set (Point (n + 1) 0)) (X₀ r : ℝ)
      (φ : Coord (n + 1) × Canon.TopologicalSimplex 0 → (Fin N → ℝ) × Coord (n + 1))
      (F : Coord (n + 1) → ℝ) (a : ℝ → Coord (n + 1)),
      (p : ℕ) = j ∧ IsOpen W ∧ x.1 ∈ W ∧ 0 < r ∧
      IsPatchOf y.family.total W (Metric.ball (Pi.single p X₀) r ×ˢ univ) φ ∧
      inclPoint N (φ (Pi.single p X₀, x.1.2), x.1.2) = x.1 ∧
      ContDiff ℝ ∞ F ∧ IsAxisFunction F p ∧ deriv (deriv (axisRestriction F p)) X₀ = 0 ∧
      ContDiff ℝ ∞ a ∧ (∀ X, a X p = 0) ∧
      (∀ q ∈ Metric.ball (Pi.single p X₀) r ×ˢ univ, (φ q).2 (Fin.last n) = F q.1) ∧
      ∀ q ∈ Metric.ball (Pi.single p X₀) r ×ˢ univ, ∀ i : Fin ((p : ℕ) + 1),
        (p : ℕ) + 1 ≤ n + i →
          (φ q).2 (rowDir i) = q.1 (i.castLE p.isLt) + a (q.1 p) (i.castLE p.isLt) := by
  obtain ⟨c₀, hc₀⟩ := exists_isFrameChart y x
  obtain ⟨-, -, ⟨hj, -⟩, -⟩ := jet_of_frameChart hcrit hdata hc₀
  obtain ⟨N, W, X₀, r, φ, F, a, h⟩ := exists_foldPatch_of_rows (p := ⟨j, hj⟩) y x fun c hc ↦ by
    obtain ⟨hT₀, hJ, hb, hs⟩ := jet_of_frameChart hcrit hdata hc
    obtain ⟨e, p, u₀, hp, h⟩ := exists_rowCoordinates hJ
      (fderiv ℝ (fun ξ ↦ (c ξ).2) 0) (fun _ ↦ rfl) hb hs
    obtain rfl : p = ⟨j, hj⟩ := Fin.ext hp
    exact ⟨hT₀, e, u₀, h⟩
  exact ⟨N, _, W, X₀, r, φ, F, a, rfl, h⟩

end CobordismGeneral.Generation
