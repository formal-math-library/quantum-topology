/-
The operator of a branched system on pulled sections.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.IntertwinerIndex
import Canon.Lemmas.BorderedFloer.Strips.Index.PushIntertwiner
import Canon.Lemmas.BorderedFloer.Strips.Linear.Operator
import Canon.Lemmas.FloerAnalysis.TR.SectionConvergence
import Canon.Lemmas.FloerAnalysis.TR.StructureGauge

/-!
# The operator on pulled sections

A pulled section is read in a chart as the reading of the map of the strip cut off by the plateau.
The operator of the chart takes it to the reading of the pulled value of `∂_s + J ∂_t` and a term of
order zero; glued, these terms are the prescribed values, so the operator takes a pulled section to
the pulled value of the operator of the strip with the pushed structure and coefficient.

## Main definitions and results

* `BorderedFloer.Strips.Index.BranchedSystem.IsReading`: readings and cut-offs of the system.
* `BorderedFloer.Strips.Index.BranchedSystem.IsCoeffs`: coefficients for its operator.
* `BorderedFloer.Strips.Index.PushFrame.operator_pull_ae`: the operator on pulled sections.
-/

open scoped ENNReal Manifold ContDiff Topology Matrix ComplexConjugate
open Set Filter Function FloerAnalysis HeegaardFloer StripCover MeasureTheory
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ} {S S' : GluingSystem ι 1}

namespace BranchedSystem

variable (D : BranchedSystem X g S S')

open Classical in
/-- Transfers that read a family in each chart by the plateaus and the changes of frame, and
cut-offs of values by the cut-off functions. -/
structure IsReading (r : ι → ι → Transfer 1) (ν : ι → Transfer 1) : Prop where
  /-- The fields of the readings. -/
  reading_mult : ∀ j i, ∀ x ∈ strip, (r j i).mult x =
    if x ∈ D.toBranchedCharts.dom j ∧ D.toBranchedCharts.point j x ∈ (D.chart i).source then
      (D.chi j (D.toBranchedCharts.point j x) * D.chi i (D.toBranchedCharts.point j x)) •
        D.change j i (D.toBranchedCharts.point j x)
    else 0
  /-- Their changes of coordinates. -/
  reading_map : ∀ j i, (r j i).map = (S.glue j i).map
  /-- The fields of the cut-offs. -/
  cutoff_mult : ∀ j, ∀ x ∈ strip, (ν j).mult x =
    if x ∈ D.toBranchedCharts.dom j then
      D.psi j (D.toBranchedCharts.point j x) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ)
    else 0
  /-- Their changes of coordinates. -/
  cutoff_map : ∀ j, (ν j).map = (S'.glue j j).map

/-- Coefficients for the operator of the system: bounded and continuous on the whole strip, and
those of the charts wherever the cut-off functions do not vanish. -/
structure IsCoeffs (Jc Ac : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) : Prop where
  /-- They are coefficients. -/
  coeff : ∀ j, IsCoeff (Jc j) (Ac j)
  /-- They are those of the charts where the cut-off function is not zero. -/
  agree : ∀ j, ∀ x ∈ D.toBranchedCharts.dom j, D.psi j (D.toBranchedCharts.point j x) ≠ 0 →
    Jc j x = D.lead j x ∧ Ac j x = D.zeroth j x

variable {r : ι → ι → Transfer 1} {ν : ι → Transfer 1} {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Classical in
/-- The reading of a family in a chart. -/
theorem IsReading.rep_reading (hr : D.IsReading r ν) (hp' : p ≠ ⊤)
    (η : ι → TR.StripSections 1 p) (j : ι) {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom j) :
    CR.rep (combine r p η j) x = ∑ i,
      if D.toBranchedCharts.point j x ∈ (D.chart i).source then
        (D.chi j (D.toBranchedCharts.point j x) * D.chi i (D.toBranchedCharts.point j x)) •
          D.change j i (D.toBranchedCharts.point j x)
            (CR.rep (η i) (D.toBranchedCharts.coords i (D.toBranchedCharts.point j x)))
      else 0 := by
  have hxs := D.toBranchedCharts.dom_subset j hx
  rw [rep_combine hp' _ _ _ hxs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr.reading_mult j i x hxs]
  by_cases hi : D.toBranchedCharts.point j x ∈ (D.chart i).source
  · rw [if_pos ⟨hx, hi⟩, if_pos hi, hr.reading_map, (D.glue_point hx hi).1, smul_apply]
  · rw [if_neg fun h => hi h.2, if_neg hi, zero_apply]

/-- Off the domain of a chart a reading vanishes. -/
theorem IsReading.rep_reading_eq_zero (hr : D.IsReading r ν) (hp' : p ≠ ⊤)
    (η : ι → TR.StripSections 1 p) (j : ι) {x : ℝ × ℝ} (hxs : x ∈ strip)
    (hx : x ∉ D.toBranchedCharts.dom j) : CR.rep (combine r p η j) x = 0 := by
  classical
  rw [rep_combine hp' _ _ _ hxs]
  exact Finset.sum_eq_zero fun i _ => by
    rw [hr.reading_mult j i x hxs, if_neg fun h => hx h.1, zero_apply]

end BranchedSystem

variable [DecidableEq ι] [CompactSpace X] {D : BranchedSystem X g S S'}
  {Jc Ac : ι → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
  {r : ι → ι → Transfer 1} {ν : ι → Transfer 1} {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [DecidableEq ι] [CompactSpace X] in
/-- The glued operator from the values of the cut-off operators of the strips. -/
theorem operator_ae_glue (hp' : p ≠ ⊤) (η : S.sections p) {G : ι → ℝ × ℝ → Fin 1 → ℂ}
    (h : ∀ j, ((ν j).pullValue p (chartOperator p (Jc j) (Ac j)
      (combine r p η.1 j)) : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip] G j) (k : ι) :
    ((S.operator S' p r ν Jc Ac η).1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip]
      fun x => ∑ j, (S'.glue k j).mult x (G j (holoMap (S'.glue k j).map x)) := by
  rw [GluingSystem.coe_operator_apply]
  filter_upwards [coeFn_combineValue hp' S'.glue (fun j => (ν j).pullValue p
      (chartOperator p (Jc j) (Ac j) (combine r p η.1 j))) k,
    ae_all_iff.2 fun j => (S'.glue k j).ae_mult_comp (h j)] with x h0 h1
  exact h0.trans (Finset.sum_congr rfl fun j _ => h1 j)

namespace PushFrame

variable (F : PushFrame D)

/-- At a point seen by a chart the pushed structure is `i`, or the chart reads by the identity. -/
theorem structure_or_deriv {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hseen : D.toBranchedCharts.point k x ∈ tsupport (D.psi k) ∪ tsupport (D.chi k)) :
    F.structureFamily (1, holoMap (D.toBranchedCharts.read k) x) =
        Complex.I • ContinuousLinearMap.id ℝ _ ∨
      deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x) = 1 := by
  set C := D.toBranchedCharts
  set y := holoMap (C.read k) x
  by_cases hc : |y.2| ≤ C.cut
  · exact .inl (F.structureFamily_eq_I (q := (1, y)) (C.holoMap_read_mem hx) hc)
  refine .inr ?_
  have hp : (C.proj (C.point k x)).im = y.2 := by
    rw [C.proj_point hx]
    simp [y, holoMap]
  have hb := (le_max_left C.height 0).trans_lt C.lt_cut
  have hk : k ∉ D.branched := by
    rcases lt_abs.1 (not_le.1 hc) with h | h
    · obtain ⟨j, -, -, hj⟩ := C.eq_endTop (C.point_notMem hx) (by linarith)
      exact hj k hseen ▸ (D.end_unbranched j).1
    · obtain ⟨j, -, -, hj⟩ := C.eq_endBot (C.point_notMem hx) (by linarith)
      exact hj k hseen ▸ (D.end_unbranched j).2
  rw [BranchedCharts.read, if_neg hk, deriv_id]

variable (I : Intertwiner S S' g) (hread : I.read = D.toBranchedCharts.read)
  (hfield : ∀ k, EqOn (I.field k) (D.toBranchedCharts.extend k (D.psi k) (F.reading k)) strip)
include hread hfield

omit [CompactSpace X] in
/-- A pulled map in the coordinates of a chart. -/
theorem pullFun_eq (c : ℝ × ℝ → Fin g → ℂ) (k : ι) {x : ℝ × ℝ}
    (hx : x ∈ D.toBranchedCharts.dom k) :
    pullFun (I.read k) (I.field k) c x = D.psi k (D.toBranchedCharts.point k x) •
      lineFrame (D.shape k x) (F.value k x (c (holoMap (D.toBranchedCharts.read k) x))) := by
  rw [pullFun, hread, hfield k (D.toBranchedCharts.dom_subset k hx), F.extend_reading_apply hx]

omit [CompactSpace X] in
/-- A pulled form in the coordinates of a chart. -/
theorem pullConj_eq (c : ℝ × ℝ → Fin g → ℂ) (k : ι) {x : ℝ × ℝ}
    (hx : x ∈ D.toBranchedCharts.dom k) :
    pullConj (I.read k) (I.field k) c x = D.psi k (D.toBranchedCharts.point k x) •
      lineFrame (D.shape k x)
        (conj (deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x)) *
          F.value k x (c (holoMap (D.toBranchedCharts.read k) x))) := by
  rw [pullConj, hread, hfield k (D.toBranchedCharts.dom_subset k hx), F.extend_reading_apply hx,
    map_smul, smul_eq_mul]

omit hread [CompactSpace X] in
/-- Off the domain pulled maps and forms vanish. -/
theorem pull_eq_zero (c : ℝ × ℝ → Fin g → ℂ) (k : ι) {x : ℝ × ℝ} (hxs : x ∈ strip)
    (hx : x ∉ D.toBranchedCharts.dom k) :
    pullFun (I.read k) (I.field k) c x = 0 ∧ pullConj (I.read k) (I.field k) c x = 0 := by
  constructor <;> simp [pullFun, pullConj, hfield k hxs, D.toBranchedCharts.extend_of_notMem hx]

omit [CompactSpace X] in
/-- A pulled section is read as the reading of the map cut off by the plateau. -/
theorem rep_reading_pull (hr : D.IsReading r ν) (hp' : p ≠ ⊤) {a : ℝ × ℝ → Fin g → ℂ}
    {η : ι → TR.StripSections 1 p}
    (hη : ∀ k, EqOn (CR.rep (η k)) (pullFun (I.read k) (I.field k) a) strip) (j : ι) :
    EqOn (CR.rep (combine r p η j)) (D.toBranchedCharts.extend j (D.chi j) fun z =>
      F.reading j z (a (holoMap (D.toBranchedCharts.read j) z))) strip := by
  classical
  intro x hxs
  set C := D.toBranchedCharts
  by_cases hx : x ∈ C.dom j
  swap
  · rw [hr.rep_reading_eq_zero D hp' η j hxs hx, C.extend_of_notMem hx]
  rw [hr.rep_reading D hp' η j hx, C.extend_of_mem hx, reading_apply]
  set q := C.point j x with hq_def
  set v := lineFrame (D.shape j x) (F.value j x (a (holoMap (C.read j) x)))
  have hq : q ∉ C.bot ∪ C.top := C.point_notMem hx
  have hterm : ∀ i, (if q ∈ (D.chart i).source then
      (D.chi j q * D.chi i q) • D.change j i q (CR.rep (η i) (C.coords i q)) else 0) =
        (D.psi i q * D.chi j q) • v := fun i => by
    by_cases hi : q ∈ (D.chart i).source
    swap
    · rw [if_neg hi, C.psi_eq_zero hq hi, zero_mul, zero_smul]
    have hci := C.coords_mem_dom hi
    rw [if_pos hi, hη i (C.dom_subset i hci), F.pullFun_eq I hread hfield a i hci,
      C.point_coords hi, map_smul, smul_smul]
    by_cases h0 : D.chi j q * D.chi i q * D.psi i q = 0
    · have h' : D.psi i q * D.chi j q = 0 := by
        rw [← C.psi_mul_chi (i := i) hq]
        linear_combination h0
      rw [h0, h', zero_smul, zero_smul]
    obtain ⟨h01, h3⟩ := mul_ne_zero_iff.1 h0
    obtain ⟨h1, -⟩ := mul_ne_zero_iff.1 h01
    have e := (D.change_glue hx hi (.inr (subset_tsupport _ h1)) (.inl (subset_tsupport _ h3))
      (lineFrame (D.shape i (C.coords i q)) (F.value i (C.coords i q)
        (a (holoMap (C.read i) (C.coords i q)))))).1
    rw [e, lineCoord_lineFrame (D.shape_pos hci), ← F.value_eq_factor_mul hx hi,
      C.holoMap_read_coords hx hi]
    congr 1
    rw [mul_assoc, mul_comm (D.chi i q), C.psi_mul_chi hq, mul_comm]
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_smul, ← Finset.sum_mul,
    C.sum_psi q hq, one_mul]

omit I hread hfield in
/-- **The operator of a chart on a reading:** the defect and the reading of the pulled form of
`∂_s + J ∂_t`. -/
theorem chartOperator_reading {j : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom j)
    (hxi : x ∈ interior strip) (hψ : D.psi j (D.toBranchedCharts.point j x) ≠ 0)
    {a : ℝ × ℝ → Fin g → ℂ} (ha : ContDiff ℝ ∞ a) {f : ℝ × ℝ → Fin 1 → ℂ}
    (hf : f = D.toBranchedCharts.extend j (D.chi j) fun z =>
      F.reading j z (a (holoMap (D.toBranchedCharts.read j) z))) :
    fderiv ℝ f x (1, 0) + D.lead j x (fderiv ℝ f x (0, 1)) + D.zeroth j x (f x) =
      F.defect j x (a (holoMap (D.toBranchedCharts.read j) x)) + lineFrame (D.shape j x)
        (conj (deriv (D.toBranchedCharts.read j) (equivRealProdCLM.symm x)) * F.value j x
          (fderiv ℝ a (holoMap (D.toBranchedCharts.read j) x) (1, 0) +
            F.structureFamily (1, holoMap (D.toBranchedCharts.read j) x)
              (fderiv ℝ a (holoMap (D.toBranchedCharts.read j) x) (0, 1)))) := by
  set C := D.toBranchedCharts
  set T := holoMap (C.read j)
  set d := deriv (C.read j) (equivRealProdCLM.symm x) with hd
  obtain ⟨U, hU, hUd⟩ := C.exists_open_dom j
  have hnhd : C.dom j ∈ 𝓝 x := mem_of_superset
    (inter_mem (hU.mem_nhds (hUd.subset hx).1) (mem_interior_iff_mem_nhds.1 hxi))
    fun z hz => hUd.symm.subset hz
  have hnear : f =ᶠ[𝓝 x] fun z => F.reading j z (a (T z)) := by
    filter_upwards [hnhd,
      ((D.smooth_cut j j).1.continuousOn.continuousAt hnhd).eventually_ne hψ] with z hz hzp
    rw [hf, C.extend_of_mem hz,
      C.chi_eq_one j _ (C.point_notMem hz) (subset_tsupport _ hzp), one_smul]
  have hseen := Or.inl (b := C.point j x ∈ tsupport (D.chi j)) (subset_tsupport _ hψ)
  have hR : DifferentiableAt ℝ (F.reading j) x :=
    ((F.smooth_reading j).differentiableOn (by simp) x hx).differentiableAt hnhd
  have hT : HasFDerivAt T (planeMul d) x :=
    hasFDerivAt_holoMap ((C.differentiable_read j) _).hasDerivAt
  have hfd := ((hR.hasFDerivAt.clm_apply
    (((ha.differentiable (by simp)) (T x)).hasFDerivAt.comp x hT)).congr_of_eventuallyEq
      hnear).fderiv
  have hder : ∀ e, fderiv ℝ f x e = fderivWithin ℝ (F.reading j) (C.dom j) x e (a (T x)) +
      F.reading j x (fderiv ℝ a (T x) (planeMul d e)) := fun e => by
    rw [hfd, fderivWithin_of_mem_nhds hnhd]
    simp [add_comm]
  set J₁ := F.structureFamily (1, T x)
  set as := fderiv ℝ a (T x) (1, 0)
  set at' := fderiv ℝ a (T x) (0, 1)
  have hsplit : ∀ u v : ℝ, fderiv ℝ a (T x) (u, v) = u • as + v • at' := fun u v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hp1 : planeMul d (1, 0) = (d.re, d.im) := by simp [planeMul_apply]
  have hp2 : planeMul d (0, 1) = (-d.im, d.re) := by simp [planeMul_apply]
  have key : d.re • as + d.im • at' + J₁ ((-d.im) • as + d.re • at') =
      conj d • (as + J₁ at') := by
    rcases F.structure_or_deriv hx (.inl (subset_tsupport _ hψ)) with h | h
    · rw [show J₁ = Complex.I • ContinuousLinearMap.id ℝ _ from h]
      funext l
      simp only [smul_apply, ContinuousLinearMap.id_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Complex.real_smul]
      apply Complex.ext <;> simp <;> ring
    · rw [show d = 1 from h]
      simp
  rw [hder, hder, hp1, hp2, hsplit, hsplit, map_add (D.lead j x),
    F.lead_reading hx (.inl (subset_tsupport _ hψ)), hnear.self_of_nhds]
  have e1 : F.reading j x (d.re • as + d.im • at') +
      F.reading j x (J₁ ((-d.im) • as + d.re • at')) =
        lineFrame (D.shape j x) (conj d * F.value j x (as + J₁ at')) := by
    rw [← map_add, key, reading_apply, map_smul, smul_eq_mul]
  rw [← e1]
  simp only [defect, add_apply, ContinuousLinearMap.comp_apply]
  abel

open Classical in
/-- The operator of a chart on a pulled section, cut off. -/
theorem cutoff_chartOperator_ae (hp' : p ≠ ⊤) (hr : D.IsReading r ν)
    (hc : D.IsCoeffs Jc Ac) {a : ℝ × ℝ → Fin g → ℂ}
    {η : ι → TR.StripSections 1 p}
    (ha : ContDiff ℝ ∞ a)
    (hη : ∀ k, EqOn (CR.rep (η k)) (pullFun (I.read k) (I.field k) a) strip) (j : ι) :
    ((ν j).pullValue p (chartOperator p (Jc j) (Ac j) (combine r p η j)) :
        ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip] fun z =>
      if z ∈ D.toBranchedCharts.dom j then D.psi j (D.toBranchedCharts.point j z) •
        (F.defect j z (a (holoMap (D.toBranchedCharts.read j) z)) + lineFrame (D.shape j z)
          (conj (deriv (D.toBranchedCharts.read j) (equivRealProdCLM.symm z)) * F.value j z
            (fderiv ℝ a (holoMap (D.toBranchedCharts.read j) z) (1, 0) +
              F.structureFamily (1, holoMap (D.toBranchedCharts.read j) z)
                (fderiv ℝ a (holoMap (D.toBranchedCharts.read j) z) (0, 1))))) else 0 := by
  set f := D.extend j (D.chi j) fun z => F.reading j z (a (holoMap (D.read j) z)) with hf
  have hfs : ContDiffOn ℝ ∞ f strip :=
    D.smooth_extend (D.support_subset j).2 (D.smooth_cut j j).2
      ((F.smooth_reading j).clm_apply (ha.comp (D.contDiff_holoMap_read j)).contDiffOn)
  filter_upwards [(ν j).coeFn_pullValue hp'
      (chartOperator p (Jc j) (Ac j) (combine r p η j)),
    (ν j).ae_mult_comp (TR.linOperator_ae_eq (hc.coeff j).continuousOn_lead
      (hc.coeff j).continuousOn_zero (hc.coeff j).bound (combine r p η j)),
    TR.jet_ae_eq_of_interior (combine r p η j) ((hfs.of_le (by simp)).mono interior_subset)
      ((F.rep_reading_pull I hread hfield hr hp' hη j).mono interior_subset),
    ae_restrict_mem_interior] with z h0 h1 h2 hzi
  refine h0.trans (h1.trans ?_)
  rw [hr.cutoff_mult j z (interior_subset hzi)]
  by_cases hz : z ∈ D.dom j
  swap
  · simp [hz]
  simp only [if_pos hz, smul_apply, ContinuousLinearMap.id_apply]
  by_cases hψ : D.psi j (D.point j z) = 0
  · simp [hψ]
  rw [hr.cutoff_map, (D.glue_point hz (D.point_mem_source hz)).2, D.coords_point hz, h2]
  rw [(hc.agree j z hz hψ).1, (hc.agree j z hz hψ).2]
  exact congrArg _ (F.chartOperator_reading hz hzi hψ ha hf)

omit I hread hfield [CompactSpace X] in
open Classical in
/-- One glued term. -/
theorem glue_term {k j : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hys : holoMap (D.toBranchedCharts.read k) x ∉ D.toBranchedCharts.sing)
    (c w : ℝ × ℝ → Fin g → ℂ) :
    (S'.glue k j).mult x ((fun z => if z ∈ D.toBranchedCharts.dom j then
        D.psi j (D.toBranchedCharts.point j z) • (F.defect j z
          (c (holoMap (D.toBranchedCharts.read j) z)) + lineFrame (D.shape j z)
            (conj (deriv (D.toBranchedCharts.read j) (equivRealProdCLM.symm z)) *
              F.value j z (w (holoMap (D.toBranchedCharts.read j) z)))) else 0)
        (holoMap (S'.glue k j).map x)) =
      D.psi k (D.toBranchedCharts.point k x) • lineFrame (D.shape k x)
        (conj (deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x)) *
          if D.toBranchedCharts.point k x ∈ (D.chart j).source then
            (D.psi j (D.toBranchedCharts.point k x) : ℂ) *
              (D.factor k j (D.toBranchedCharts.point k x) *
                  F.chartTerm j (D.toBranchedCharts.coords j (D.toBranchedCharts.point k x))
                    (c (holoMap (D.toBranchedCharts.read k) x)) +
                F.value k x (w (holoMap (D.toBranchedCharts.read k) x))) else 0) := by
  beta_reduce
  set q := D.point k x
  set dk := conj (deriv (D.read k) (equivRealProdCLM.symm x))
  have hq : q ∉ D.bot ∪ D.top := D.point_notMem hx
  rw [D.glue_field' k j x (D.dom_subset k hx), glueField]
  by_cases hj : q ∈ (D.chart j).source
  swap
  · rw [if_neg fun h => hj h.2, if_neg hj, mul_zero, map_zero, smul_zero, zero_apply]
  have hcj := D.coords_mem_dom hj
  have hyj := D.holoMap_read_coords hx hj
  rw [if_pos ⟨hx, hj⟩, if_pos hj, (D.glue_point hx hj).2, if_pos hcj, hyj, D.point_coords hj,
    smul_apply, ContinuousLinearMap.comp_apply, map_smul, map_smul, smul_smul]
  by_cases h0 : D.psi k q * D.chi j q * D.psi j q = 0
  · have h' : D.psi k q * D.psi j q = 0 := by
      rw [← D.psi_mul_chi (i := j) hq]
      linear_combination h0
    rw [show D.psi k (D.point k x) * D.chi j (D.point k x) * D.psi j q = 0 from h0, zero_smul]
    rcases mul_eq_zero.1 h' with h | h <;> simp [h]
  obtain ⟨h01, h3⟩ := mul_ne_zero_iff.1 h0
  obtain ⟨h1', -⟩ := mul_ne_zero_iff.1 h01
  rw [(D.change_glue hx hj (.inl (subset_tsupport _ h1')) (.inl (subset_tsupport _ h3)) _).2]
  set τ := conj (deriv (S'.glue k j).map (equivRealProdCLM.symm x))
  set dj := conj (deriv (D.read j) (equivRealProdCLM.symm (D.coords j q)))
  have hd : τ * dj = dk := by
    rw [← map_mul, mul_comm, D.deriv_read_glue hx hj]
  have hdj : dj ≠ 0 := (map_ne_zero _).2
    (D.deriv_read_ne_zero (D.mem_regularDom hcj (by rwa [hyj])).2)
  set c' := c (holoMap (D.read k) x)
  set w' := w (holoMap (D.read k) x)
  have hcoord : lineCoord (D.shape j (D.coords j q)) (F.defect j (D.coords j q) c' +
      lineFrame (D.shape j (D.coords j q)) (dj * F.value j (D.coords j q) w')) =
      dj * (F.chartTerm j (D.coords j q) c' + F.value j (D.coords j q) w') := by
    rw [← coordMap_apply, map_add, coordMap_apply (v := lineFrame _ _),
      lineCoord_lineFrame (D.shape_pos hcj), chartTerm, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul, mul_add, ← mul_assoc dj,
      mul_inv_cancel₀ hdj, one_mul]
  rw [hcoord, F.value_eq_factor_mul hx hj, mul_assoc (D.psi k q), mul_comm (D.chi j q),
    D.psi_mul_chi hq, mul_smul, ← map_smul]
  congr 2
  rw [Complex.real_smul, ← hd]
  ring

omit I hread hfield [CompactSpace X] in
open Classical in
/-- The glued terms at a point sum to the prescribed value and the value. -/
theorem sum_chartTerm {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k) (c w : Fin g → ℂ) :
    (∑ j, if D.toBranchedCharts.point k x ∈ (D.chart j).source then
      (D.psi j (D.toBranchedCharts.point k x) : ℂ) *
        (D.factor k j (D.toBranchedCharts.point k x) *
          F.chartTerm j (D.toBranchedCharts.coords j (D.toBranchedCharts.point k x)) c +
            F.value k x w) else 0) = F.target k x c + F.value k x w := by
  set q := D.point k x
  have hq : q ∉ D.bot ∪ D.top := D.point_notMem hx
  have hsum : F.value k x w =
      ∑ j, ((if q ∈ (D.chart j).source then D.psi j q else 0 : ℝ) : ℂ) * F.value k x w := by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, show (∑ j, if q ∈ (D.chart j).source then
      D.psi j q else 0) = 1 from ?_, Complex.ofReal_one, one_mul]
    rw [← D.sum_psi q hq]
    exact Finset.sum_congr rfl fun j _ => by
      split_ifs with h
      · rfl
      · exact (D.psi_eq_zero hq h).symm
  conv_rhs => rw [hsum, target, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rw [smul_apply, smul_eq_mul]
    ring
  · simp

omit I hread hfield [CompactSpace X] in
/-- The operator of the strip on a section with a smooth representative. -/
theorem pushedOperator_ae {A : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hJA : IsCoeff (fun x => F.structureFamily (1, x)) A) {a : ℝ × ℝ → Fin g → ℂ}
    {ξ : TR.StripSections g p} (ha : ContDiff ℝ ∞ a) (hξ : EqOn (CR.rep ξ) a strip) :
    (chartOperator p (fun x => F.structureFamily (1, x)) A ξ : ℝ × ℝ → Fin g → ℂ)
      =ᵐ[volume.restrict strip] fun y => fderiv ℝ a y (1, 0) +
        F.structureFamily (1, y) (fderiv ℝ a y (0, 1)) + A y (a y) := by
  filter_upwards [TR.linOperator_ae_eq hJA.continuousOn_lead hJA.continuousOn_zero hJA.bound ξ,
    TR.jet_ae_eq_of_interior ξ ((ha.of_le (by simp)).contDiffOn)
      (hξ.mono interior_subset)] with y h1 h2
  refine h1.trans ?_
  rw [h2]

omit I hread hfield [CompactSpace X] in
open Classical in
/-- The glued value at a point. -/
theorem sum_glue_term {k : ι} {x : ℝ × ℝ} (hx : x ∈ D.toBranchedCharts.dom k)
    (hys : holoMap (D.toBranchedCharts.read k) x ∉ D.toBranchedCharts.sing)
    (c w : ℝ × ℝ → Fin g → ℂ) :
    (∑ j, (S'.glue k j).mult x ((fun z => if z ∈ D.toBranchedCharts.dom j then
        D.psi j (D.toBranchedCharts.point j z) • (F.defect j z
          (c (holoMap (D.toBranchedCharts.read j) z)) + lineFrame (D.shape j z)
            (conj (deriv (D.toBranchedCharts.read j) (equivRealProdCLM.symm z)) *
              F.value j z (w (holoMap (D.toBranchedCharts.read j) z)))) else 0)
        (holoMap (S'.glue k j).map x))) =
      D.psi k (D.toBranchedCharts.point k x) • lineFrame (D.shape k x)
        (conj (deriv (D.toBranchedCharts.read k) (equivRealProdCLM.symm x)) *
          (F.target k x (c (holoMap (D.toBranchedCharts.read k) x)) +
            F.value k x (w (holoMap (D.toBranchedCharts.read k) x)))) := by
  rw [← F.sum_chartTerm hx, Finset.mul_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact F.glue_term (j := j) hx hys c w

/-- **The operator on pulled sections.** -/
theorem operator_pull_ae (hp' : p ≠ ⊤) (hr : D.IsReading r ν)
    (hc : D.IsCoeffs Jc Ac)
    {A : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}
    (hA : ∀ k, ∀ x ∈ D.toBranchedCharts.dom k,
      holoMap (D.toBranchedCharts.read k) x ∉ D.toBranchedCharts.sing → ∀ c,
        F.value k x (A (holoMap (D.toBranchedCharts.read k) x) c) = F.target k x c)
    (hJA : IsCoeff (fun x => F.structureFamily (1, x)) A)
    (a : ℝ × ℝ → Fin g → ℂ) (ξ : TR.StripSections g p) (η : S.sections p) (ha : ContDiff ℝ ∞ a)
    (hξ : EqOn (CR.rep ξ) a strip)
    (hη : ∀ k, EqOn (CR.rep (η.1 k)) (pullFun (I.read k) (I.field k) a) strip) (k : ι) :
    ((S.operator S' p r ν Jc Ac η).1 k : ℝ × ℝ → Fin 1 → ℂ) =ᵐ[volume.restrict strip]
      pullConj (I.read k) (I.field k)
        (chartOperator p (fun x => F.structureFamily (1, x)) A ξ) := by
  classical
  let W : ℝ × ℝ → Fin g → ℂ := fun y =>
    fderiv ℝ a y (1, 0) + F.structureFamily (1, y) (fderiv ℝ a y (0, 1))
  -- the operator of the strip
  have hD : (chartOperator p (fun x => F.structureFamily (1, x)) A ξ : ℝ × ℝ → Fin g → ℂ)
      =ᵐ[volume.restrict strip] fun y => W y + A y (a y) := F.pushedOperator_ae hJA ha hξ
  have hfin : {x | x ∈ D.dom k ∧ holoMap (D.read k) x ∈ D.sing}.Finite :=
    (D.sing.finite_toSet.biUnion fun b _ => D.finite_preimages k b).subset
      fun x hx => mem_biUnion hx.2 ⟨hx.1, rfl⟩
  filter_upwards [operator_ae_glue hp' η
      (F.cutoff_chartOperator_ae I hread hfield hp' hr hc ha hη) k,
    I.ae_pullConj_congr hD k,
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero volume)),
    ae_restrict_mem CR.measurableSet_strip] with x h0 h2 hns hxs
  refine h0.trans (Eq.trans ?_ h2.symm)
  by_cases hx : x ∈ D.dom k
  swap
  · refine Eq.trans (Finset.sum_eq_zero fun j _ => ?_) (F.pull_eq_zero I hfield _ k hxs hx).2.symm
    exact (congrArg (fun L : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) => L _)
      ((D.glue_field' k j x hxs).trans (if_neg fun h => hx h.1))).trans rfl
  have hys : holoMap (D.read k) x ∉ D.sing := fun h => hns ⟨hx, h⟩
  let y := holoMap (D.read k) x
  refine (F.sum_glue_term hx hys a W).trans (Eq.trans ?_ (F.pullConj_eq I hread hfield _ k hx).symm)
  refine congrArg (fun z => D.psi k (D.point k x) • lineFrame (D.shape k x)
    (conj (deriv (D.read k) (equivRealProdCLM.symm x)) * z)) ?_
  show F.target k x (a y) + F.value k x (W y) = F.value k x (W y + A y (a y))
  exact ((map_add (F.value k x) _ _).trans ((congrArg _ (hA k x hx hys _)).trans
    (add_comm _ _))).symm

end PushFrame

end BorderedFloer.Strips.Index
