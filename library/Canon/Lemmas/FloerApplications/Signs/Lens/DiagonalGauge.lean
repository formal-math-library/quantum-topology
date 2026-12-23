/-
Gauges in which the operator along a disc with one moving point is diagonal.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign
import Canon.Lemmas.FloerApplications.Signs.Lens.DiagonalPotential
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.LinearisedMaps

/-!
# Diagonal gauges

Let a holomorphic disc lie in the domain of holomorphic coordinates in which the frames of the two
tori are diagonal along it, all but one of their entries being constant.  The determinant of a gauge
is then a diagonal field with the same values on the edges and at the ends, and the operator is
diagonal in the gauge with this field.

## Main results

* `FarFloer.Signs.exists_isDiagonal_gauge`: the gauge.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ}

/-- The linear map that multiplies the coordinates by those of a vector. -/
abbrev mulMap (c : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.mul ℝ (Fin d → ℂ) c

/-- The determinant of a diagonal map. -/
theorem det_mulMap (c : Fin d → ℂ) : (toMatrixC (mulMap c)).det = ∏ k, c k := by
  have e : toMatrixC (mulMap c) = Matrix.diagonal c := by
    ext i j
    simp only [toMatrixC, Matrix.of_apply, ContinuousLinearMap.mul_apply', Pi.mul_apply,
      Matrix.diagonal_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [e, Matrix.det_diagonal]

/-- Products of diagonal maps. -/
theorem mulMap_mul (c c' : Fin d → ℂ) : mulMap c * mulMap c' = mulMap (c * c') := by
  ext v : 1
  simp [mul_assoc]

/-- A diagonal map without zeros is invertible. -/
theorem isUnit_mulMap {c : Fin d → ℂ} (hc : ∀ k, c k ≠ 0) : IsUnit (mulMap c) := by
  have h : c * c⁻¹ = 1 := funext fun k => mul_inv_cancel₀ (hc k)
  refine ⟨⟨mulMap c, mulMap c⁻¹, ?_, ?_⟩, rfl⟩
  · rw [mulMap_mul, h]
    ext v : 1
    simp
  · rw [mulMap_mul, mul_comm, h]
    ext v : 1
    simp

/-- The entries of an injective diagonal map are not zero. -/
theorem ne_zero_of_injective_mul {c : Fin d → ℂ} (hc : Function.Injective fun v => c * v)
    (j : Fin d) : c j ≠ 0 := fun h0 => by
  have h : c * Pi.single j 1 = c * 0 := by
    rw [mul_zero]
    funext l
    by_cases hl : l = j
    · subst hl
      simp [h0]
    · simp [hl]
  simpa using congrFun (hc h) j

/-- Diagonal maps are complex linear. -/
theorem commute_mulMap (c : Fin d → ℂ) : Commute (mulMap c) (Gauge.mulI d) := by
  ext v : 1
  show c * (Complex.I • v) = Complex.I • (c * v)
  simp

/-- **The determinant makes a field diagonal.** A field of complex linear maps that is diagonal on
the edges and at the ends, with prescribed entries but for one, becomes diagonal after a change. -/
theorem exists_isChange_mulMap {D : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hD : ContDiffOn ℝ ∞ D strip) (hu : ∀ p ∈ strip, IsUnit (D p))
    (hc : ∀ p ∈ strip, Commute (D p) (Gauge.mulI d)) {i : Fin d} {ρ : ℝ → Fin d → ℂ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ0 : ∀ s j, ρ s j ≠ 0)
    (hedge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 → ∃ c, D p = mulMap c ∧ ∀ j, j ≠ i → c j = ρ p.1 j)
    (hend : ∀ σ : ℤˣ, ∃ c : ℝ → Fin d → ℂ, EndLimit D (fun s => mulMap (c s)) σ ∧
      ∀ s, c s i ≠ 0 ∧ ∀ j, j ≠ i → c s j = ρ s j) :
    ∃ M, IsChange M ∧ ∀ p ∈ strip, ∃ c, D p * M p = mulMap c := by
  classical
  set q : ℝ → ℂ := fun s => ∏ j ∈ Finset.univ.erase i, ρ s j with hq
  have hq0 : ∀ s, q s ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun j _ => hρ0 s j
  have hqs : ContDiff ℝ ∞ q := contDiff_prod fun j _ => contDiff_pi.1 hρ j
  -- the diagonal of a map at the time `s`
  let E : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → Fin d → ℂ := fun a j =>
    if j = i then (toMatrixC a.2).det * (q a.1)⁻¹ else ρ a.1 j
  have hdet : ContDiff ℝ ∞ fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => (toMatrixC A).det :=
    CR.contDiff_matrix_det (A := fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => toMatrixC A)
      (contDiff_toMatrixC contDiff_id)
  have hE : ContDiff ℝ ∞ E := contDiff_pi.2 fun j => by
    by_cases hj : j = i
    · simp only [E, hj, if_true]
      exact (hdet.comp contDiff_snd).mul ((hqs.comp contDiff_fst).inv fun a => hq0 a.1)
    · simp only [E, hj, if_false]
      exact (contDiff_pi.1 hρ j).comp contDiff_fst
  have hEm : ContDiff ℝ ∞ fun a => mulMap (E a) :=
    (ContinuousLinearMap.mul ℝ (Fin d → ℂ)).contDiff.comp hE
  have hdiag : ∀ (c : Fin d → ℂ) s, (∀ j, j ≠ i → c j = ρ s j) → E (s, mulMap c) = c := by
    intro c s h
    funext j
    by_cases hj : j = i
    · subst hj
      simp only [E, if_true, det_mulMap]
      rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ j),
        show ∏ k ∈ Finset.univ.erase j, c k = q s from
          Finset.prod_congr rfl fun k hk => h k (Finset.ne_of_mem_erase hk),
        mul_inv_cancel_right₀ (hq0 s)]
    · simp only [E, hj, if_false]
      exact (h j hj).symm
  have hE0 : ∀ p ∈ strip, ∀ j, E (p.1, D p) j ≠ 0 := fun p hp j => by
    by_cases hj : j = i
    · simp only [E, hj, if_true]
      exact mul_ne_zero (det_toMatrixC_ne_zero (hc p hp) (hu p hp)) (inv_ne_zero (hq0 _))
    · simp only [E, hj, if_false]
      exact hρ0 _ _
  refine ⟨fun p => Ring.inverse (D p) * mulMap (E (p.1, D p)), ⟨?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp he => ?_, fun σ => ?_⟩, fun p hp => ⟨E (p.1, D p), ?_⟩⟩
  · exact (contDiffOn_inverse hD hu).mul (hEm.comp_contDiffOn (contDiffOn_fst.prodMk hD))
  · exact (hu p hp).ringInverse.mul (isUnit_mulMap (hE0 p hp))
  · exact (commute_inverse (hc p hp) (hu p hp)).mul_left (commute_mulMap _)
  · obtain ⟨c, hDc, h⟩ := hedge p hp he
    have h1 := hu p hp
    rw [hDc] at h1 ⊢
    rw [hdiag c _ h, Ring.inverse_mul_cancel _ h1]
  · obtain ⟨c, hDc, h⟩ := hend σ
    have hc0 : ∀ s ∈ Icc (0 : ℝ) 1, IsUnit (mulMap (c s)) := fun s _ => isUnit_mulMap fun j => by
      by_cases hj : j = i
      · exact hj ▸ (h s).1
      · rw [(h s).2 j hj]
        exact hρ0 s j
    refine ((hDc.inverse hc0).mul (hDc.comp (Φ := fun a => mulMap (E a)) isOpen_univ
      hEm.contDiffOn fun s _ => mem_univ _)).congr_limit fun s hs => ?_
    beta_reduce
    rw [hdiag _ _ (h s).2, Ring.inverse_mul_cancel _ (hc0 s hs)]
  · rw [← mul_assoc, Ring.mul_inverse_cancel _ (hu p hp), one_mul]

section Frame

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {r : StripRep d X}
  {φ : WhitneyClass Tα Tβ x y} {e : X → Fin d → ℂ} {O : Set X}

/-- The derivative of coordinates, on the model space. -/
def coordDeriv (e : X → Fin d → ℂ) (q : X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  SeidelSmith.derivAt e q

/-- The frame of a representative in the coordinates `e`. -/
def coordFrame (e : X → Fin d → ℂ) (r : StripRep d X) (p : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  (coordDeriv e (r.map p)).comp (r.frame p)

/-- It is the frame in a chart, followed by the derivative of the coordinates there. -/
theorem coordFrame_eq {q : ℝ × ℝ}
    (he : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e (r.map q))
    (hq : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    coordFrame e r q = (fderiv ℝ (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z (r.map q))).comp (r.frameInChart z q) :=
  ContinuousLinearMap.ext fun v => SeidelSmith.variation_eq_fderiv (ξ := fun _ => v) he hq

/-- The derivative of coordinates at a point is their derivative in the chart there. -/
theorem coordDeriv_eq_fderiv (he : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e z) :
    coordDeriv e z = fderiv ℝ (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z z) := by
  let r : StripRep d X := (fun _ => z, fun _ => 1, fun _ => 1, fun _ => 0)
  have h1 := coordFrame_eq (r := r) (q := 0) he (mem_extChartAt_source z)
  have h2 : r.frameInChart z 0 = 1 := by
    rw [frameInChart_eq]
    exact congrArg (fun A => A.comp (1 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) (chartDeriv_self z)
  rw [h2] at h1
  exact h1

/-- Smooth coordinates read in a chart are smooth. -/
theorem contDiffAt_comp_extChartAt_symm (hO : IsOpen O)
    (he : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e O) {q : X} (hq : q ∈ O)
    (hz : q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffAt ℝ ∞ (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm)
      (extChartAt 𝓘(ℝ, Fin d → ℂ) z q) := by
  have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e
      ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm (extChartAt 𝓘(ℝ, Fin d → ℂ) z q)) := by
    rw [(extChartAt 𝓘(ℝ, Fin d → ℂ) z).left_inv hz]
    exact he.contMDiffAt (hO.mem_nhds hq)
  exact contMDiffAt_iff_contDiffAt.1 (h1.comp _ ((contMDiffOn_extChartAt_symm z).contMDiffAt
    ((isOpen_extChartAt_target z).mem_nhds ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).map_source hz))))

/-- It is smooth. -/
theorem contDiffOn_coordFrame (hr : r.IsOver φ) (hO : IsOpen O)
    (he : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e O) (hrO : ∀ p ∈ strip, r.map p ∈ O) :
    ContDiffOn ℝ ∞ (coordFrame e r) strip := by
  intro p hp
  have hz := mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (r.map p)
  obtain ⟨h1, h2⟩ := contDiffWithinAt_frameInChart hr hp hz
  have h3 := (contDiffAt_comp_extChartAt_symm hO he (hrO p hp) hz).fderiv_right
    (m := ∞) le_rfl
  refine ((h3.comp_contDiffWithinAt p (contDiffWithinAt_chart_map hr hp hz)).clm_comp
    h1).congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [h2, self_mem_nhdsWithin] with q hq hqs
  exact coordFrame_eq ((he.contMDiffAt (hO.mem_nhds (hrO q hqs))).mdifferentiableAt (by simp)) hq

/-- The limit of a field in the coordinates from its limit in the chart at the end. -/
theorem endLimit_coordFrame_mul (hr : r.IsOver φ) (hO : IsOpen O)
    (he : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e O) (hrO : ∀ p ∈ strip, r.map p ∈ O)
    (hz : z ∈ O) {σ : ℤˣ} (hend : r.HasEnd z σ)
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {H : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (h : EndLimit (fun p => r.frameInChart z p * G p) H σ) :
    EndLimit (fun p => coordFrame e r p * G p)
      (fun s => coordDeriv e z * H s) σ := by
  obtain ⟨R, l, hR, -, hm, -⟩ := exists_rep_end hr hend
  set χ := extChartAt 𝓘(ℝ, Fin d → ℂ) z with hχ
  have hzs : z ∈ χ.source := mem_extChartAt_source z
  set V : Set (Fin d → ℂ) := χ '' (χ.source ∩ O) with hV
  have hVo : IsOpen V := by
    have := (chartAt (Fin d → ℂ) z).isOpen_image_of_subset_source
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) z).inter hO)
      (by rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]; exact inter_subset_left)
    simpa [hV, hχ] using this
  have hF : ContDiffOn ℝ ∞ (fderiv ℝ (e ∘ χ.symm)) V := by
    rintro _ ⟨q, hq, rfl⟩
    exact ((contDiffAt_comp_extChartAt_symm hO he hq.2 hq.1).fderiv_right
      (m := ∞) le_rfl).contDiffWithinAt
  have h1 := hm.comp (Φ := fun a : ℝ × (Fin d → ℂ) => fderiv ℝ (e ∘ χ.symm) a.2)
    (V := univ ×ˢ V) (isOpen_univ.prod hVo) (hF.comp contDiff_snd.contDiffOn fun a ha => ha.2.2)
    fun s _ => ⟨mem_univ _, mem_image_of_mem _ ⟨hzs, hz⟩⟩
  rw [coordDeriv_eq_fderiv ((he.contMDiffAt (hO.mem_nhds hz)).mdifferentiableAt (by simp))]
  refine (h1.mul h).congr (T₀ := R) fun p hp hT => ?_
  rw [coordFrame_eq ((he.contMDiffAt (hO.mem_nhds (hrO p hp))).mdifferentiableAt (by simp))
    (hR p hp hT)]
  rfl

section Gauge

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The potential is diagonal** in a gauge that is diagonal in holomorphic coordinates. -/
theorem isDiagonal_gaugePotential (hI : IsTamedPath Tα Tβ (complexPath d X)) (hr : r.IsOver φ)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexPath d X) u)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hlin : r.IsLinearization (complexPath d X)) (hO : IsOpen O)
    (he : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e O)
    (heI : ∀ q ∈ O, ∀ v, coordDeriv e q (Complex.I • v) = Complex.I • coordDeriv e q v)
    (hrO : ∀ p ∈ strip, r.map p ∈ O) (hG : IsGauge F r x y k G)
    (hd : ∀ p ∈ strip, ∃ c, (∀ j, c j ≠ 0) ∧ coordFrame e r p * G p = mulMap c) :
    IsDiagonal (gaugePotential r G) := by
  set S := gaugePotential r G with hS
  have hSc : ContinuousOn S strip := (hG.isPotential hr).contDiffOn.continuousOn
  have hcl : strip ⊆ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    rfl
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ strip := fun q hq =>
    ⟨Ioo_subset_Icc_self hq.1, hq.2⟩
  set T : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun p => coordFrame e r p * G p with hT
  have hTs : ContDiffOn ℝ ∞ T strip := (contDiffOn_coordFrame hr hO he hrO).mul hG.contDiffOn
  have hTd : ∀ p ∈ strip, ∀ v, T p v = T p 1 * v := fun p hp v => by
    obtain ⟨c, -, hc⟩ := hd p hp
    simp only [hT, hc]
    simp
  -- the equation for constant fields
  have key : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, T p (S p v) =
      (fderiv ℝ (fun q => T q 1) p (1, 0) +
        Complex.I • fderiv ℝ (fun q => T q 1) p (0, 1)) * v := by
    intro p hp v
    have hps := hsub hp
    have hsn : strip ∈ 𝓝 p := mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp) hsub
    obtain ⟨ζ, hζ, hζv⟩ := ContactIndependence.exists_section_eventuallyEq hp
      (contDiff_const (c := v))
    have hζc : ∀ w, fderivWithin ℝ ζ strip p w = 0 := fun w => by
      rw [fderivWithin_of_mem_nhds hsn, hζv.fderiv_eq]
      simp
    have hmodel : modelOperator S ζ p = S p v := by
      simp only [fieldOperator, if_pos hps, hζc, map_zero, zero_add, hζv.self_of_nhds]
    set C := hG.change hr
    have hback : C.back ζ ∈ stripSections d := C.bijOn_back.mapsTo hζ
    have hop : r.operator (complexPath d X) (C.back ζ) p = G p (S p v) := by
      rw [← hmodel, hG.modelOperator_eq hr (fun s _ q v => complexPath_apply s q v) hζ.1.2.1]
      exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hG.isUnit hps)) _).symm
    obtain ⟨-, heq⟩ := SeidelSmith.variation_equation (f := e) (A := fun _ => Gauge.mulI d) hI.1 hu
      hr hmap hlin hO he hp (hrO p hps) (differentiableAt_const _)
      (fun q hq w => heI q hq w) hback
    have hvar : SeidelSmith.variation e r (C.back ζ) =ᶠ[𝓝 p] fun q => T q 1 * v := by
      filter_upwards [hζv, hsn] with q hq hqs
      rw [← hTd q hqs v, ← hq]
      rfl
    have hT1 : DifferentiableAt ℝ (fun q => T q 1) p :=
      (((hTs p hps).contDiffAt hsn).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hder : ∀ w, fderiv ℝ (SeidelSmith.variation e r (C.back ζ)) p w =
        fderiv ℝ (fun q => T q 1) p w * v := fun w => by
      rw [hvar.fderiv_eq, fderiv_mul_const hT1]
      exact mul_comm _ _
    have hrhs : SeidelSmith.variation e r (r.operator (complexPath d X) (C.back ζ)) p =
        T p (S p v) := congrArg (coordFrame e r p) hop
    rw [hrhs, hder, hder] at heq
    rw [← heq, add_mul, smul_mul_assoc]
    simp
  have hdiag : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, S p v = S p 1 * v := by
    intro p hp v
    obtain ⟨c, hc0, hc⟩ := hd p (hsub hp)
    have h1 := key p hp v
    rw [show T p = mulMap c from hc, ← mul_one (fderiv ℝ (fun q => T q 1) p (1, 0) + _),
      ← key p hp 1, show T p = mulMap c from hc] at h1
    funext j
    have h2 := congrFun h1 j
    simp only [ContinuousLinearMap.mul_apply', Pi.mul_apply, mul_assoc] at h2
    exact mul_left_cancel₀ (hc0 j) h2
  intro p hp v
  exact Set.EqOn.of_subset_closure (f := fun p => S p v) (g := fun p => S p 1 * v)
    (fun q hq => hdiag q hq v) (hSc.clm_apply continuousOn_const)
    ((hSc.clm_apply continuousOn_const).mul continuousOn_const) hsub hcl hp

/-- **A diagonal gauge.** The frames of the two tori are diagonal in holomorphic coordinates along
the disc, and all but one of their entries are constant there. -/
theorem exists_isDiagonal_gauge (hI : IsTamedPath Tα Tβ (complexPath d X)) (hr : r.IsOver φ)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexPath d X) u)
    (hmap : ∀ p ∈ strip, r.map p = diskExtension u (stripPoint p))
    (hlin : r.IsLinearization (complexPath d X)) (hO : IsOpen O)
    (he : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e O)
    (heI : ∀ q ∈ O, ∀ v, coordDeriv e q (Complex.I • v) = Complex.I • coordDeriv e q v)
    (heb : ∀ q ∈ O, Function.Bijective (coordDeriv e q)) {K : Set X} (hKO : K ⊆ O)
    (hrK : ∀ p ∈ strip, r.map p ∈ K) (hx : x ∈ K) (hy : y ∈ K) (hG : IsGauge F r x y 0 G)
    {a b : X → Fin d → ℂ} {i : Fin d}
    (ha : ∀ q ∈ Tα ∩ K, ∀ v, coordDeriv e q (F.frameα q v) = a q * v)
    (hb : ∀ q ∈ Tβ ∩ K, ∀ v, coordDeriv e q (F.frameβ q v) = b q * v)
    (hconst : ∀ j, j ≠ i → b y j = b x j ∧ F.angle y j = F.angle x j ∧
      ∀ t, a (r.map (1, t)) j = a x j ∧ b (r.map (0, t)) j = b x j) :
    ∃ G', IsGauge F r x y 0 G' ∧ IsDiagonal (gaugePotential r G') := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hrO : ∀ p ∈ strip, r.map p ∈ O := fun p hp => hKO (hrK p hp)
  have hb0 : ∀ q ∈ Tβ ∩ K, ∀ j, b q j ≠ 0 := fun q hq => ne_zero_of_injective_mul <| by
    rw [← funext (hb q hq)]
    exact (heb q (hKO hq.2)).1.comp (F.bijective_β q hq.1).1
  -- the frames at the crossings
  have hrot : ∀ z ∈ Tα ∩ Tβ, z ∈ K →
      ∀ j, a z j = b z j * Complex.exp (F.angle z j * Complex.I) := by
    intro z hz hzO j
    have h1 := congrFun (ha z ⟨hz.1, hzO⟩ 1) j
    rw [F.rotation z hz, hb z ⟨hz.2, hzO⟩] at h1
    simpa using h1.symm
  set ρ : ℝ → Fin d → ℂ := fun s j => b x j * Complex.exp (F.angle x j * Complex.I * s) with hρ
  have hunit : ∀ p ∈ strip, IsUnit (coordFrame e r p * G p) := fun p hp => by
    refine IsUnit.mul (ContinuousLinearMap.isUnit_iff_bijective.2 ((heb _ (hrO p hp)).comp ?_))
      (hG.isUnit hp)
    exact ContinuousLinearMap.isUnit_iff_bijective.1 ⟨⟨r.frame p, r.coframe p, (hr.2.1 p hp).1,
      (hr.2.1 p hp).2⟩, rfl⟩
  have hcomm : ∀ p ∈ strip, Commute (coordFrame e r p * G p) (Gauge.mulI d) := fun p hp => by
    ext v : 1
    show coordDeriv e (r.map p) (r.frame p (G p (Complex.I • v))) =
      Complex.I • coordDeriv e (r.map p) (r.frame p (G p v))
    rw [hG.map_smul_I p hp, heI _ (hrO p hp)]
  have hends : ∀ (z : X) (σ : ℤˣ), z ∈ Tβ ∩ K → r.HasEnd z σ →
      (∀ j, j ≠ i → b z j = b x j ∧ F.angle z j = F.angle x j) →
      ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p)) (fun s =>
        ((F.frameβ z).restrictScalars ℝ).comp (TR.endRotation (F.angle z) s)) σ →
      ∃ c : ℝ → Fin d → ℂ, EndLimit (fun p => coordFrame e r p * G p) (fun s => mulMap (c s)) σ ∧
        ∀ s, c s i ≠ 0 ∧ ∀ j, j ≠ i → c s j = ρ s j := by
    intro z σ hz hend hj hlim
    refine ⟨fun s j => b z j * Complex.exp (F.angle z j * Complex.I * s),
      (endLimit_coordFrame_mul hr hO he hrO (hKO hz.2) hend (hG.endLimit_frameInChart_mul hr hend
        (contDiffOn_const.mul (contDiffOn_rotation _)) hlim)).congr_limit fun s _ => ?_,
      fun s => ⟨mul_ne_zero (hb0 z hz i) (Complex.exp_ne_zero _), fun j hji => ?_⟩⟩
    · ext v : 1
      show _ = coordDeriv e z (F.frameβ z (TR.endRotation (F.angle z) s v))
      rw [hb z hz]
      funext j
      simp [mul_assoc]
    · simp only [hρ, (hj j hji).1, (hj j hji).2]
  have hedge : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 →
      ∃ c, coordFrame e r p * G p = mulMap c ∧ ∀ j, j ≠ i → c j = ρ p.1 j := by
    rintro ⟨s, t⟩ hp (rfl | rfl)
    · refine ⟨b (r.map (0, t)), ?_, fun j hj => ?_⟩
      · ext v : 1
        show coordDeriv e _ (r.frame (0, t) (G (0, t) v)) = _
        rw [hG.edge_zero, hb _ ⟨(map_edge_mem hr t).2, hrK _ hp⟩]
        rfl
      · simp [hρ, ((hconst j hj).2.2 t).2]
    · refine ⟨a (r.map (1, t)), ?_, fun j hj => ?_⟩
      · ext v : 1
        show coordDeriv e _ (r.frame (1, t) (G (1, t) v)) = _
        rw [hG.edge_one, ha _ ⟨(map_edge_mem hr t).1, hrK _ hp⟩]
        rfl
      · simp [hρ, ((hconst j hj).2.2 t).1, hrot x hxI hx]
  have hend : ∀ σ : ℤˣ, ∃ c : ℝ → Fin d → ℂ,
      EndLimit (fun p => coordFrame e r p * G p) (fun s => mulMap (c s)) σ ∧
        ∀ s, c s i ≠ 0 ∧ ∀ j, j ≠ i → c s j = ρ s j := fun σ => by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact hends y 1 ⟨hyI.2, hy⟩ hr.2.2.2.2.2.2 (fun j hj => ⟨(hconst j hj).1, (hconst j hj).2.1⟩)
        (shiftEnd_zero (F.angle y) ▸ hG.right)
    · exact hends x (-1) ⟨hxI.2, hx⟩ hr.2.2.2.2.2.1 (fun _ _ => ⟨rfl, rfl⟩) hG.left
  obtain ⟨M, hM, hMd⟩ := exists_isChange_mulMap (i := i) (ρ := ρ)
    ((contDiffOn_coordFrame hr hO he hrO).mul hG.contDiffOn) hunit hcomm
    (contDiff_pi.2 fun j => contDiff_const.mul ((contDiff_const.mul
      Complex.ofRealCLM.contDiff).cexp)) (fun s j => mul_ne_zero (hb0 x ⟨hxI.2, hx⟩ j)
        (Complex.exp_ne_zero _)) hedge hend
  refine ⟨_, hG.mul_change hr hM, isDiagonal_gaugePotential hI hr hu hmap hlin hO he heI hrO
    (hG.mul_change hr hM) fun p hp => ?_⟩
  obtain ⟨c, hc⟩ := hMd p hp
  refine ⟨c, ne_zero_of_injective_mul ?_, by rw [← hc, mul_assoc]⟩
  have h1 := (ContinuousLinearMap.isUnit_iff_bijective.1 ((hunit p hp).mul (hM.isUnit p hp))).1
  rwa [hc] at h1

end Gauge

end Frame

end FarFloer.Signs

end
