import Canon.CobordismGeneral.Generation.Proofs.Legs.AxisRetractionData
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkChart
import Canon.CobordismGeneral.Generation.Proofs.Legs.ShrinkEnd
import Canon.CobordismGeneral.Generation.Proofs.Star.BirthSlope

/-!
# The data at the end of the shrink of a star family

At a point of the axis over the span the data of the model at the end of the shrink are those of
the chart with the Hessian across the axis multiplied by the factor, the number along the axis
being divided by it.  So they lie in a condition which reads the Hessian up to positive multiples
when the inverse of the factor is a margin, births keep their slope, and the fold has the signs of
the slope of the chart.  The natural mark of the star part is such a factor.

## Main results

* `CobordismGeneral.Generation.BirthChart.axisDataAt_shrinkEnd`: the data.
* `CobordismGeneral.Generation.BirthChart.isAxisBirth_shrinkEnd`: they lie in the condition.
* `CobordismGeneral.Generation.BirthChart.isBirthSlope_shrinkEnd`: births keep their slope.
* `CobordismGeneral.Generation.BirthChart.deriv_profile_shrinkEnd_ne`,
  `exists_deriv_profile_shrinkEnd_neg`: the signs of the slope.
* `CobordismGeneral.Generation.isEndFactor_starMark`: the mark is large.
-/

open CategoryTheory Opposite Set Filter Function Canon Canon.Bordism CobordismLow
open CobordismLow.Sites (spanFold)
open CobordismGeneral.Sites (gridOf familyOf coordinateFrame coordinateValue)
open scoped Topology ContDiff

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

namespace BirthChart

variable {j m : ℕ} {k : Fin (j + 2) → ℕ} {a : SimplexCategory} {p : Fin (j + 2)}
  {Q : CriticalData (j + 2) → Prop}
  {σ : StructuredFamily (fieldStructure (labelType (j + 2))) m k a}
  (C : BirthChart p Q σ) {L : C(Canon.TopologicalSimplex a.len, ℝ)}
  {s : Canon.TopologicalSimplex a.len} {X : ℝ}

/-- Over the closed span the profile of the end has the derivatives of the profile. -/
theorem iteratedDeriv_extension_eq (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) (i : ℕ) :
    iteratedDeriv i (fun Y ↦ C.starProfile.extension (Y, s)) X =
      iteratedDeriv i (fun Y ↦ C.profile (Y, s)) X :=
  EventuallyEq.iteratedDeriv_eq i ((C.eventually_foldTime hX).mono fun _ hY ↦ hY.2)

/-- Over the closed span the second derivative of the profile of the end is that of the profile. -/
theorem profileSecond_shrinkEnd (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) :
    (C.shrinkEnd L).profileSecond (X, s) = C.profileSecond (X, s) := by
  have h := C.iteratedDeriv_extension_eq hX 2
  rwa [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h

variable (hL : C.IsEndFactor L)
include hL

/-- **The data at a point of the axis**: the Hessian is multiplied by the factor, with the number
along the axis divided by it; the label, the cubic term and the rows are those of the chart. -/
theorem axisDataAt_shrinkEnd (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s)) (c : ℝ)
    {J J₀ : CriticalData (j + 1 + 1)}
    (hJ : J = ofJet ((C.shrinkEnd L).axisDataAt p (X, s) c))
    (hJ₀ : J₀ = ofJet (C.axisData (X, s) (c / L s))) :
    (∀ u v, J.hessian u v = L s * J₀.hessian u v) ∧ J.label = J₀.label ∧ J.cubic = J₀.cubic ∧
      ∀ u (i : Fin ((p : ℕ) + 1)), J.slope u (rowDir i) = J₀.slope u (rowDir i) := by
  subst hJ hJ₀
  have h := (C.isAxisModel_shrinkEnd hL).isAxisBirth_true (fun _ ↦ rfl) fun _ ↦ rfl
  have hmem : (Pi.single p X, s) ∈ C.dom := C.axis_mem_dom hX
  have hax : C.foldAxis (X, s) = (axisLine p (X, s), s) := by
    rw [foldAxis, C.foldTime_of_mem hX]
    rfl
  have hframe : (C.shrinkEnd L).frame (X, s) = coordinateFrame σ C.map (axisLine p (X, s), s) :=
    congrArg (coordinateFrame σ C.map) hax
  set M := frameMap (coordinateFrame σ C.map (axisLine p (X, s), s))
  refine ⟨fun u v ↦ ?_, ?_, funext fun u ↦ ?_, fun u i ↦ ?_⟩
  · refine (h.hessian_axisDataAt (X, s) c u v).trans ?_
    change _ = L s * (C.axisData (X, s) (c / L s)).1 u v
    rw [show (C.axisData (X, s) (c / L s)).1 u v = _ from axisJet_hessian_eq
        ((C.contDiff_func s).of_le (WithTop.coe_le_coe.2 le_top : (2 : WithTop ℕ∞) ≤ ∞)) (C.axis s)
        u v, form_shrinkEnd, hframe, hax]
    have hc : ∀ w : Coord (j + 2), axisCross p w = Function.update w p 0 := fun w ↦
      funext fun l ↦ by
        rcases eq_or_ne l p with rfl | hl <;> simp [axisCross_apply, *]
    rw [hc, hc]
    change 2 * (L s / 2 * fibreDeriv (fibreDeriv C.func) (Pi.single p X, s) _ _) + _ =
      L s * (fibreDeriv (fibreDeriv C.func) (Pi.single p X, s) _ _ + _)
    have hne := (hL s).1.ne'
    field_simp
  · change (coordinateValue σ C.map (C.foldAxis (X, s))).2 = _
    rw [hax]
    rfl
  · rw [h.cubic_axisDataAt, hframe]
    refine Eq.trans ?_ (axisJet_cubic u).symm
    change iteratedDeriv 3 (fun Y ↦ C.starProfile.extension (Y, s)) X * _ = _
    rw [C.iteratedDeriv_extension_eq hX 3]
    rfl
  · rw [IsAxisBirth.slope_axisDataAt, hframe]
    change fibreDeriv (fun q ↦ (C.shrinkEnd L).axisTimes p q) (Pi.single p X, s) (M u) (rowDir i) =
      (fibreDeriv C.map (axisLine p (X, s), s) (M u)).2 (rowDir i)
    have he : (fun y ↦ (C.shrinkEnd L).axisTimes p (y, s)) =ᶠ[𝓝 (Pi.single p X : Coord (j + 2))]
        fun y ↦ scaledTimes p (fun q ↦ (C.map q).2) C.func (y, s, 0, L s) := by
      have hc : ∀ᶠ y in 𝓝 (Pi.single p X : Coord (j + 2)),
          C.foldTime (y p, s) = y p ∧ C.starProfile.extension (y p, s) = C.profile (y p, s) :=
        ((continuous_apply p).tendsto' (Pi.single p X : Coord (j + 2)) X
          (Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p X)).eventually
            (C.eventually_foldTime hX)
      exact hc.mono fun y hy ↦ C.axisTimes_shrinkEnd hy.1 hy.2
    have hD : fibreDeriv (fun q ↦ (C.shrinkEnd L).axisTimes p q) (Pi.single p X, s) =
        fibreDeriv (scaledTimes p (fun q ↦ (C.map q).2) C.func) (Pi.single p X, s, 0, L s) :=
      he.fderiv_eq
    have hq : ((Pi.single p X, s, 0, L s) :
        Coord (j + 2) × Canon.TopologicalSimplex a.len × ℝ × ℝ) ∈
        scaledDom p C.dom :=
      ⟨by simpa using hmem, by simpa [axisScale_zero] using hmem⟩
    rw [hD, show (axisLine p (X, s), s) = ((Pi.single p X, s) :
        Coord (j + 2) × Canon.TopologicalSimplex a.len) from rfl,
      ← fibreDeriv_snd_apply C.isPatch.smooth hmem]
    generalize hr : (rowDir i : Fin (j + 1 + 1)) = r
    have hrv : (r : ℕ) = j + 1 + (i : ℕ) - ((p : ℕ) + 1) := by rw [← hr]; rfl
    have hlt := i.isLt
    rcases Nat.lt_or_ge (r : ℕ) j with h' | h'
    · have h'' : j ≤ (r : ℕ) + p := by omega
      rw [C.isAxisPatch.fibreDeriv_scaledTimes_row hq h' h'',
        C.isAxisPatch.fibreDeriv_row hmem (by rw [Pi.single_eq_same]; exact hmem) h' h'']
    · obtain rfl : r = (Fin.last j).castSucc := Fin.ext (by simp; omega)
      rw [C.isAxisPatch.fibreDeriv_scaledTimes_pen hq, C.isAxisPatch.fibreDeriv_pen hmem]

/-- **The data lie in a condition which reads the Hessian up to positive multiples**, when the
inverse of the factor is a margin of the span. -/
theorem isAxisBirth_shrinkEnd
    (hQc : ∀ ⦃J J' : CriticalData (j + 1 + 1)⦄ ⦃c : ℝ⦄, 0 < c →
      (∀ u v, J'.hessian u v = c * J.hessian u v) → J'.label = J.label → J'.cubic = J.cubic →
        (∀ u (i : Fin ((p : ℕ) + 1)), J'.slope u (rowDir i) = J.slope u (rowDir i)) → Q J → Q J')
    (hmargin : ∀ s, C.IsAxisMargin C.axisStart C.axisEnd s (L s)⁻¹) :
    IsAxisBirth p Q (C.shrinkEnd L) :=
  { C.isAxisModel_shrinkEnd hL with
    coords_eq := fun _ ↦ rfl
    centre_eq := fun _ ↦ rfl
    data := fun s X hX Y hY c hc ↦ by
      obtain ⟨hH, hl, hC, hS⟩ := C.axisDataAt_shrinkEnd hL hY c rfl rfl
      refine hQc (hL s).1 hH hl hC hS ?_
      rw [C.profileSecond_shrinkEnd hX] at hc
      obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Icc (0 : ℝ) 1, r * C.profileSecond (X, s) = c := by
        rw [← segment_eq_uIcc, segment_eq_image] at hc
        obtain ⟨r, hr, rfl⟩ := hc
        exact ⟨r, hr, by simp⟩
      rw [show r * C.profileSecond (X, s) / L s = r / L s * C.profileSecond (X, s) by ring]
      refine (hmargin s).2 Y (Icc_subset_uIcc hY) X (Icc_subset_uIcc hX) _ ?_
      rw [abs_of_nonneg (div_nonneg hr.1 (hL s).1.le), div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 (hL s).1.le) hr.2 }

/-- **Births keep their slope.** -/
theorem isBirthSlope_shrinkEnd (hQ : ∀ J, Q J → J.IsAllowed ((p : ℕ) + 1))
    (hcrit : HasCriticalPointsIn
      (fun J : CriticalData (j + 1 + 1) ↦ J.IsAllowed ((p : ℕ) + 1) ∧ J.IsBirthSlope (p : ℕ)) σ)
    (hX : X ∈ Icc (C.axisStart s) (C.axisEnd s))
    (h₁ : deriv (fun Y ↦ (C.shrinkEnd L).profile (Y, s)) X = 0)
    (h₂ : (C.shrinkEnd L).profileSecond (X, s) = 0) :
    (ofJet ((C.shrinkEnd L).axisDataAt p (X, s) 0)).IsBirthSlope (p : ℕ) := by
  obtain ⟨hH, hl, hC, hS⟩ := C.axisDataAt_shrinkEnd hL hX 0 rfl rfl
  rw [zero_div] at hH hl hC hS
  rw [C.profileSecond_shrinkEnd hX] at h₂
  have e₁ := C.iteratedDeriv_extension_eq hX 1
  rw [iteratedDeriv_one, iteratedDeriv_one] at e₁
  exact ((C.hasCriticalPointsIn_birthStep_iff hQ).1 hcrit (X, s) (C.axis_mem_dom hX)
    (e₁.symm.trans h₁) h₂).of_smul_hessian (hL s).1 hH hl hC hS

omit hL

/-- **Without critical points in the chart there are none at the end.** -/
theorem deriv_profile_shrinkEnd_ne
    (h : ∀ Y ∈ C.foldSet s, deriv (fun Z ↦ C.profile (Z, s)) Y ≠ 0)
    (hX : X ∈ spanFold (lastTwoGrid (C.shrinkEnd L).grid) (C.shrinkEnd L).profile s) :
    deriv (fun Y ↦ (C.shrinkEnd L).profile (Y, s)) X ≠ 0 := by
  have hX' : X ∈ Icc (C.axisStart s) (C.axisEnd s) := Ioo_subset_Icc_self (hX 0)
  have e₁ := C.iteratedDeriv_extension_eq hX' 1
  rw [iteratedDeriv_one, iteratedDeriv_one] at e₁
  exact fun e ↦ h X (C.uIcc_axisStart_subset_foldSet s (Icc_subset_uIcc hX')) (e₁.symm.trans e)

/-- **Where the chart descends the end does.** -/
theorem exists_deriv_profile_shrinkEnd_neg
    (h : ∃ Y ∈ C.foldSet s, deriv (fun Z ↦ C.profile (Z, s)) Y < 0) :
    ∃ X ∈ spanFold (lastTwoGrid (C.shrinkEnd L).grid) (C.shrinkEnd L).profile s,
      deriv (fun Y ↦ (C.shrinkEnd L).profile (Y, s)) X < 0 := by
  obtain ⟨Y, hY, hd⟩ := h
  have hspan := C.map_mem_span_squeezed hY (Or.inl hd.le)
  have hp : (C.map (axisLine p (Y, s), s)).2 (Fin.last j).castSucc = Y :=
    (C.time_axis _ hY).trans (Pi.single_eq_same (M := fun _ : Fin (j + 2) ↦ ℝ) p _)
  have hlast : (C.map (axisLine p (Y, s), s)).2 (Fin.last (j + 1)) = C.profile (Y, s) :=
    C.time_last _ hY
  have h₀ : Y ∈ Ioo (C.axisStart s) (C.axisEnd s) := by
    have := hspan (Fin.last j).castSucc
    rwa [hp] at this
  have he := C.iteratedDeriv_extension_eq (Ioo_subset_Icc_self h₀)
  refine ⟨Y, fun r ↦ ?_, ?_⟩
  · match r with
    | 0 => exact h₀
    | 1 =>
      have := hspan (Fin.last (j + 1))
      rw [hlast] at this
      change C.starProfile.extension (Y, s) ∈ _
      rw [(C.eventually_foldTime (Ioo_subset_Icc_self h₀)).self_of_nhds.2]
      exact this
  · have e₁ := he 1
    rw [iteratedDeriv_one, iteratedDeriv_one] at e₁
    exact e₁.trans_lt hd

end BirthChart

variable {j : ℕ} {p : Fin (j + 2)} {Q : CriticalData (j + 2) → Prop} {d : Local.Index (j + 2)}
  (hQ : IsOpen {z : SymmetricJet (j + 2) | Q (ofJet z.1)}) {L : SimplexCategoryᵒᵖ}
  (x : (starPart p Q d : SSet.{0}).obj L)

/-- **The natural mark is large for the end of the shrink**, for every chart. -/
theorem isEndFactor_starMark (C : BirthChart p Q (familyOf (starPart p Q d).ι x)) :
    C.IsEndFactor (starMark hQ x) := fun s ↦
  ⟨one_pos.trans (one_lt_starMark hQ x s), fun _ hu hcrit _ hr hr' _ hi _ hY ↦
    (pair_lt_starMark hQ x C s ⟨le_rfl, zero_le_one⟩ hcrit hu hY hr hr' hi).le⟩

end CobordismGeneral.Generation
