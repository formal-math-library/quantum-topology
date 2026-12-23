/-
The Cauchy-Riemann operator of a system of transfers and its Fredholm property.
-/
import Canon.Lemmas.BorderedFloer.Strips.Linear.System
import Canon.Lemmas.FloerAnalysis.CR.EquicontinuousReps
import Canon.Lemmas.FloerAnalysis.TR.LinearisedFredholm
import Canon.Lemmas.FloerAnalysis.TRI.PuncturedFredholm

/-!
# The operator of a system

Each strip of a system has an operator `∂_s + J ∂_t + A`.  A section is read on each strip through
plateaus, the operator of the strip is applied, cut off and glued in the system of values.  When
the leading parts of the operators agree on overlaps, a transfer commutes with them up to
multiplication by a field of bounded support, a compact operator; so the glued operator differs by
a compact one from the compression of the sum of the operators of the strips and is Fredholm with
them.

## Main definitions

* `BorderedFloer.Strips.Linear.IsIntertwined`: a pair of transfers that commutes with two
  operators up to a field of bounded support.
* `BorderedFloer.Strips.Linear.GluingSystem.operator`: the glued operator.

## Main results

* `BorderedFloer.Strips.Linear.isCompactOperator_intertwined`: the defect is compact.
* `BorderedFloer.Strips.Linear.GluingSystem.isFredholm_operator`: the glued operator is Fredholm.
-/

open scoped ENNReal ContDiff Topology Manifold
open MeasureTheory Set Filter FloerAnalysis HeegaardFloer
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace BorderedFloer.Strips.Linear

private abbrev toC := Complex.equivRealProdCLM.symm

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Coefficients of an operator on the strip: continuous and bounded up to the edges. -/
structure IsCoeff (J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : Prop where
  /-- The leading coefficient is continuous. -/
  continuousOn_lead : ContinuousOn J strip
  /-- The term of order zero is continuous. -/
  continuousOn_zero : ContinuousOn A strip
  /-- Both are bounded. -/
  bound : ∃ C, ∀ x ∈ strip, ‖J x‖ ≤ C ∧ ‖A x‖ ≤ C

/-- The operator `∂_s + J ∂_t + A` on the sections of the strip with real boundary values. -/
abbrev chartOperator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (J A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    TR.StripSections d p →L[ℝ] Lp (Fin d → ℂ) p (volume.restrict strip) :=
  TR.linOperator J A

/-- The field by which the transfers `τ` of sections and `τ'` of values fail to commute with the
operators `∂_s + J ∂_t + A` and `∂_s + J' ∂_t + A'`. -/
def defect (τ τ' : Transfer d) (J A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (x : ℝ × ℝ) :
    (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  fderiv ℝ τ.mult x (1, 0) + (J x).comp (fderiv ℝ τ.mult x (0, 1)) + (A x).comp (τ.mult x) -
    (τ'.mult x).comp (A' (holoMap τ.map x))

/-- The transfers `τ` of sections and `τ'` of values, by one change of coordinates, carry the
leading part of `∂_s + J' ∂_t + A'` to that of `∂_s + J ∂_t + A`, and the defect vanishes far up
and down the strip. -/
structure IsIntertwined (τ τ' : Transfer d) (J A J' A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    Prop where
  /-- One change of coordinates. -/
  map_eq : τ'.map = τ.map
  /-- The leading parts agree. -/
  lead : ∀ x ∈ interior strip, ∀ a b : Fin d → ℂ,
    τ.mult x ((deriv τ.map (toC x)).re • a + (deriv τ.map (toC x)).im • b) +
        J x (τ.mult x ((-(deriv τ.map (toC x)).im) • a + (deriv τ.map (toC x)).re • b)) =
      τ'.mult x (a + J' (holoMap τ.map x) b)
  /-- The defect has bounded support. -/
  defect_eq_zero : ∃ R, ∀ x ∈ strip, R ≤ |x.2| → defect τ τ' J A A' x = 0

/-- A smooth field that is real on the edges, cut off outside a compact set in the domain of a
holomorphic change of coordinates preserving the strips, is the field of a transfer. -/
theorem Transfer.exists_of_compact (T : OpenPartialHomeomorph ℂ ℂ)
    (hT : DifferentiableOn ℂ T T.source) (hT' : DifferentiableOn ℂ T.symm T.target)
    (hopen : ∀ z ∈ T.source, T z ∈ complexStrip ↔ z ∈ complexStrip)
    (hclosed : ∀ z ∈ T.source, (T z).re ∈ Icc (0 : ℝ) 1 ↔ z.re ∈ Icc (0 : ℝ) 1)
    {F : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hF : ContDiff ℝ ∞ F) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKs : ∀ x ∈ K, toC x ∈ T.source)
    (hreal : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 →
      ∀ v ∈ CR.realSubspace d, F x v ∈ CR.realSubspace d) :
    ∃ τ : Transfer d, τ.map = T ∧ (∀ x ∈ K, τ.mult x = F x) ∧ ∀ {x}, F x = 0 → τ.mult x = 0 := by
  set O : Set (ℝ × ℝ) := (fun x : ℝ × ℝ => toC x) ⁻¹' T.source
  have hO : IsOpen O := T.open_source.preimage Complex.equivRealProdCLM.symm.continuous
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKs
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (n := (⊤ : ℕ∞)) 𝓘(ℝ, ℝ × ℝ) hK.isClosed hKL
  set m : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun x => χ x • F x
  have hms : ContDiff ℝ ∞ m := (contMDiff_iff_contDiff.1 χ.contMDiff).smul hF
  have hsupp : tsupport m ⊆ L := closure_minimal (fun x hx => by
    by_contra hxL
    refine hx ?_
    show χ x • F x = 0
    rw [hχ0 x hxL]
    exact zero_smul ℝ (F x)) hL.isClosed
  have hd : ContinuousOn (fun x : ℝ × ℝ => deriv T (toC x)) L :=
    (hT.deriv T.open_source).continuousOn.comp
      Complex.equivRealProdCLM.symm.continuous.continuousOn fun x hx => hLO hx
  have hne : ∀ x ∈ L, ‖deriv T (toC x)‖ ≠ 0 := fun x hx h0 => by
    have h := ((hT' _ (T.map_source (hLO hx))).differentiableAt
      (T.open_target.mem_nhds (T.map_source (hLO hx)))).hasDerivAt.comp (toC x)
      ((hT _ (hLO hx)).differentiableAt (T.open_source.mem_nhds (hLO hx))).hasDerivAt
    have h1 := h.unique ((hasDerivAt_id _).congr_of_eventuallyEq
      (eventuallyEq_of_mem (T.open_source.mem_nhds (hLO hx)) fun z hz => T.left_inv hz))
    simp [norm_eq_zero.1 h0] at h1
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn
    (f := fun x => ((m x, fderiv ℝ m x), deriv T (toC x), ‖deriv T (toC x)‖⁻¹))
    ((hms.continuous.continuousOn.prodMk (hms.continuous_fderiv (by simp)).continuousOn).prodMk
      (hd.prodMk (hd.norm.inv₀ hne)))
  refine ⟨
    { map := T
      differentiableOn := hT
      differentiableOn_symm := hT'
      mem_open_iff := hopen
      mem_closed_iff := hclosed
      mult := m
      smooth := hms
      support_subset := fun x hx => hLO (hsupp hx.1)
      real := fun x hx he v hv => by
        show χ x • F x v ∈ CR.realSubspace d
        exact Submodule.smul_mem _ _ (hreal x hx he v hv)
      bound := B + 1
      bounded := fun x hx => ?_ }, rfl, fun x hx => ?_, fun {x} hx => ?_⟩
  · have hxL := hsupp hx.1
    have h := hB x hxL
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_inv, abs_norm] at h
    refine ⟨h.1.1.trans (by linarith), h.1.2.trans (by linarith), h.2.1.trans_lt (by linarith), ?_⟩
    have hp : 0 < ‖deriv T (toC x)‖ := lt_of_le_of_ne (norm_nonneg _) (hne x hxL).symm
    have := mul_le_mul_of_nonneg_right h.2.2 hp.le
    rw [inv_mul_cancel₀ hp.ne'] at this
    nlinarith
  · show χ x • F x = _
    rw [show χ x = 1 from (eventually_nhdsSet_iff_forall.1 hχ1 x hx).self_of_nhds]
    exact one_smul ℝ (F x)
  · show χ x • F x = 0
    rw [hx]
    exact smul_zero (A := (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (χ x)

/-- A transfer by the same change of coordinates that is the identity on a given compact set. -/
theorem Transfer.exists_cutoff (τ : Transfer d) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : ∀ x ∈ K, toC x ∈ τ.map.source) :
    ∃ σ : Transfer d, σ.map = τ.map ∧ ∀ x ∈ K, σ.mult x = ContinuousLinearMap.id ℝ _ :=
  let ⟨σ, h, h', _⟩ := Transfer.exists_of_compact τ.map τ.differentiableOn τ.differentiableOn_symm
    τ.mem_open_iff τ.mem_closed_iff (F := fun _ => ContinuousLinearMap.id ℝ (Fin d → ℂ))
    contDiff_const hK hKs fun _ _ _ _ hv => hv
  ⟨σ, h, h'⟩

/-- **Intertwined transfers commute with the operators up to a compact one.** -/
theorem isCompactOperator_intertwined (hp2 : 2 < p) (hp : p ≠ ⊤) {τ τ' : Transfer d}
    {J A J' A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hc : IsCoeff J A) (hc' : IsCoeff J' A')
    (h : IsIntertwined τ τ' J A J' A') :
    IsCompactOperator (chartOperator p J A ∘L τ.pullSection p -
      τ'.pullValue p ∘L chartOperator p J' A') := by
  obtain ⟨R, hR⟩ := h.defect_eq_zero
  obtain ⟨C, hC⟩ := hc.bound
  obtain ⟨C', hC'⟩ := hc'.bound
  set c := defect τ τ' J A A' with hcdef
  set S : Set (ℝ × ℝ) := tsupport τ.mult ∪ tsupport τ'.mult
  have hSs : ∀ x ∈ S ∩ strip, toC x ∈ τ.map.source := fun x hx => by
    rcases hx.1 with hg | hg
    · exact τ.support_subset x ⟨hg, hx.2⟩
    · exact h.map_eq ▸ τ'.support_subset x ⟨hg, hx.2⟩
  have hoff : ∀ x ∉ S, c x = 0 := fun x hx => by
    simp only [S, mem_union, not_or] at hx
    simp [hcdef, defect, image_eq_zero_of_notMem_tsupport hx.1,
      image_eq_zero_of_notMem_tsupport hx.2, fderiv_of_notMem_tsupport ℝ hx.1]
  set W : Set (ℝ × ℝ) := S ∩ (Icc (0 : ℝ) 1 ×ˢ Icc (-|R|) |R|)
  have hW : IsCompact W := (isCompact_Icc.prod isCompact_Icc).inter_left
    ((isClosed_tsupport _).union (isClosed_tsupport _))
  obtain ⟨σ, hσm, hσ⟩ := τ.exists_cutoff hW fun x hx => hSs x ⟨hx.1, hx.2.1, trivial⟩
  have hout : ∀ x ∈ strip, x ∉ W → c x = 0 := fun x hx hxW => by
    by_cases hxS : x ∈ S
    · refine hR x hx ?_
      by_contra! hlt
      exact hxW ⟨hxS, hx.1, abs_le.1 (hlt.le.trans (le_abs_self R))⟩
    · exact hoff x hxS
  have hcont : ContinuousOn c strip := by
    intro x hx
    set O : Set (ℝ × ℝ) := (fun x : ℝ × ℝ => toC x) ⁻¹' τ.map.source
    have hO : IsOpen O := τ.map.open_source.preimage Complex.equivRealProdCLM.symm.continuous
    by_cases hxO : x ∈ O
    · have hmaps : MapsTo (holoMap τ.map) (strip ∩ O) strip := fun y hy =>
        ⟨by simpa [holoMap] using (τ.mem_closed_iff _ hy.2).2 (by
          simpa [Complex.equivRealProdCLM_symm_apply] using hy.1.1), trivial⟩
      have hT : ContinuousWithinAt (holoMap τ.map) (strip ∩ O) x :=
        Complex.equivRealProdCLM.continuous.continuousAt.comp_continuousWithinAt
          ((τ.map.continuousAt hxO).comp_continuousWithinAt
            Complex.equivRealProdCLM.symm.continuous.continuousWithinAt)
      have hd := fun e : ℝ × ℝ => (((τ.smooth.continuous_fderiv (by simp)).clm_apply
        (continuous_const (y := e))).continuousWithinAt (s := strip ∩ O) (x := x))
      exact ((((hd _).add (((hc.continuousOn_lead x hx).mono inter_subset_left).clm_comp
        (hd _))).add
        (((hc.continuousOn_zero x hx).mono inter_subset_left).clm_comp
          τ.smooth.continuous.continuousWithinAt)).sub
        (τ'.smooth.continuous.continuousWithinAt.clm_comp
          ((hc'.continuousOn_zero _ (hmaps ⟨hx, hxO⟩)).comp hT hmaps))).mono_of_mem_nhdsWithin
        (inter_mem_nhdsWithin strip (hO.mem_nhds hxO))
    · have hxS : x ∉ S := fun hS => hxO (hSs x ⟨hS, hx⟩)
      exact (continuousWithinAt_const (b := (0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)))
        ).congr_of_eventuallyEq
        ((eventually_of_mem (((isClosed_tsupport _).union
          (isClosed_tsupport _)).isOpen_compl.mem_nhds hxS) hoff).filter_mono nhdsWithin_le_nhds)
        (hoff x hxS)
  obtain ⟨M, hM⟩ := hW.exists_bound_of_continuousOn (hcont.mono fun x hx => ⟨hx.2.1, trivial⟩)
  have hb : ∃ M, ∀ x ∈ strip, ‖c x‖ ≤ M := ⟨max M 0, fun x hx => by
    by_cases hxW : x ∈ W
    · exact (hM x hxW).trans (le_max_left _ _)
    · rw [hout x hx hxW]
      exact norm_zero.trans_le (le_max_right _ _)⟩
  have hcpt : IsCompactOperator (CR.zeroOrder (F₀ := fun _ => CR.realSubspace d)
      (F₁ := fun _ => CR.realSubspace d) (p := p) c) :=
    CR.isCompactOperator_zeroOrder (CR.hasEquicontinuousReps hp2 hp _ _) hcont hb
      fun ε hε => ⟨R, fun x hx hxR => by rw [hR x hx hxR]; exact norm_zero.trans_le hε.le⟩
  have key : chartOperator p J A ∘L τ.pullSection p - τ'.pullValue p ∘L chartOperator p J' A' =
      CR.zeroOrder c ∘L σ.pullSection p := by
    refine ContinuousLinearMap.ext fun ξ => Lp.ext ?_
    simp only [sub_apply, ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_sub (chartOperator p J A (τ.pullSection p ξ))
        (τ'.pullValue p (chartOperator p J' A' ξ)),
      TR.linOperator_ae_eq hc.continuousOn_lead hc.continuousOn_zero ⟨C, hC⟩ (τ.pullSection p ξ),
      τ.jet_pullSection hp ξ, τ'.coeFn_pullValue hp (chartOperator p J' A' ξ),
      τ'.ae_mult_comp (TR.linOperator_ae_eq hc'.continuousOn_lead hc'.continuousOn_zero
        ⟨C', hC'⟩ ξ),
      CR.zeroOrder_ae_eq hcont hb (σ.pullSection p ξ), σ.ae_mult_comp (CR.rep_ae_eq ξ),
      ae_restrict_mem_interior] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hxi
    have hx : x ∈ strip := interior_subset hxi
    refine h₁.trans (Eq.trans ?_ h₆.symm)
    refine (congrArg₂ (· - ·) h₂ (h₄.trans h₅)).trans ?_
    rw [h₃, σ.rep_pullSection hp ξ hx, ← h₇, h.map_eq, hσm]
    set j := CR.jet ξ (holoMap τ.map x)
    have hcσ : c x (σ.mult x j.1) = c x j.1 := by
      by_cases hxW : x ∈ W
      · rw [hσ x hxW]
        rfl
      · simp [hout x hx hxW]
    rw [hcσ, Transfer.jetField_apply]
    have hl := h.lead x hxi j.2.1 j.2.2
    simp only [hcdef, defect, map_add, add_apply, sub_apply, ContinuousLinearMap.comp_apply] at hl ⊢
    rw [← hl]
    abel
  rw [key]
  exact hcpt.comp_clm _

/-- The cut-off operators of the strips depend continuously on coefficients that depend
continuously, uniformly on the strips, on a parameter. -/
theorem continuous_piMap_chartOperator {ι : Type*} [Fintype ι] (ν : ι → Transfer d) {Θ : Type*}
    [TopologicalSpace Θ]
    {J A : Θ → ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hc : ∀ t j, IsCoeff (J t j) (A t j))
    (hcont : ∀ t, ∀ ε > (0 : ℝ), ∀ᶠ t' in 𝓝 t, ∀ j, ∀ x ∈ strip,
      ‖J t' j x - J t j x‖ ≤ ε ∧ ‖A t' j x - A t j x‖ ≤ ε) :
    Continuous fun t => ContinuousLinearMap.piMap fun j =>
      (ν j).pullValue p ∘L chartOperator p (J t j) (A t j) := by
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have hl : ∀ j, Continuous fun t => chartOperator p (J t j) (A t j) := fun j => by
    refine Metric.continuous_iff'.2 fun t ε hε => ?_
    filter_upwards [hcont t (ε / 3) (by positivity)] with t' ht'
    obtain ⟨C, hC⟩ := (hc t j).bound
    obtain ⟨C', hC'⟩ := (hc t' j).bound
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (TR.norm_linOperator_sub_le (hc t' j).continuousOn_lead
      (hc t j).continuousOn_lead (hc t' j).continuousOn_zero (hc t j).continuousOn_zero
      (C := max C C') (ε := ε / 3) (by positivity) (fun x hx => ?_) fun x hx => ht' j x hx)
      (by linarith)
    exact ⟨(hC' x hx).1.trans (le_max_right _ _), (hC' x hx).2.trans (le_max_right _ _),
      (hC x hx).1.trans (le_max_left _ _), (hC x hx).2.trans (le_max_left _ _)⟩
  classical
  have hop : ∀ t, (ContinuousLinearMap.piMap fun j =>
      (ν j).pullValue p ∘L chartOperator p (J t j) (A t j)) = ∑ j,
        ContinuousLinearMap.single ℝ (fun _ : ι => Lp (Fin d → ℂ) p (volume.restrict strip)) j ∘L
          ((ν j).pullValue p ∘L chartOperator p (J t j) (A t j)) ∘L
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => TR.StripSections d p) j :=
      fun t => by
    refine ContinuousLinearMap.ext fun η => funext fun k => ?_
    simp [Finset.sum_pi_single]
  simp only [hop]
  exact continuous_finsetSum _ fun j _ => continuous_const.clm_comp
    ((continuous_const.clm_comp (hl j)).clm_comp continuous_const)

namespace GluingSystem

variable {ι : Type*} [Fintype ι] (S S' : GluingSystem ι d)

/-- The glued operator: read on the strips by `r`, differentiate, cut off by `ν`, glue. -/
def operator (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ι → ι → Transfer d) (ν : ι → Transfer d)
    (J A : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : S.sections p →L[ℝ] S'.values p :=
  (combineValue S'.glue p).rangeRestrict ∘L
    (ContinuousLinearMap.piMap fun j => (ν j).pullValue p ∘L chartOperator p (J j) (A j)) ∘L
      combine r p ∘L (S.sections p).subtypeL

/-- The value of the glued operator. -/
theorem coe_operator_apply (r : ι → ι → Transfer d) (ν : ι → Transfer d)
    (J A : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (η : S.sections p) :
    (S.operator S' p r ν J A η).1 = combineValue S'.glue p fun j =>
      (ν j).pullValue p (chartOperator p (J j) (A j) (combine r p η.1 j)) :=
  rfl

variable {S S'} {r : ι → ι → Transfer d} {μ ν : ι → Transfer d}
  {J A : ι → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- A section is recovered from its readings. -/
theorem pullSection_reading (hp2 : 2 < p) (hp : p ≠ ⊤)
    (hread : ∀ j, IsProduct (fun _ _ : Unit => μ j) (fun (_ : Unit) i => r j i)
      fun (_ : Unit) i => S.glue j i) (η : S.sections p) (j : ι) :
    (μ j).pullSection p (combine r p η.1 j) = η.1 j := by
  have h := congrFun (congrArg
    (fun f : (ι → TR.StripSections d p) →L[ℝ] (Unit → TR.StripSections d p) => f η.1)
    (combine_comp_combine hp2 hp (hread j))) ()
  simp only [ContinuousLinearMap.comp_apply, combine_apply, Fintype.sum_unique] at h
  rw [combine_apply, h, ← combine_apply, (S.mem_sections_iff hp2 hp).1 η.2]

/-- Matrices of intertwined transfers commute with the operators of the strips up to a compact
operator. -/
theorem isCompactOperator_combine (hp2 : 2 < p) (hp : p ≠ ⊤) (hc : ∀ j, IsCoeff (J j) (A j))
    {a b : ι → ι → Transfer d}
    (h : ∀ k i, IsIntertwined (a k i) (b k i) (J k) (A k) (J i) (A i)) :
    IsCompactOperator
      ((ContinuousLinearMap.piMap fun j => chartOperator p (J j) (A j)) ∘L combine a p -
        combineValue b p ∘L ContinuousLinearMap.piMap fun j => chartOperator p (J j) (A j)) := by
  classical
  refine FloerAnalysis.Punctured.isCompactOperator_pi (X := ι → TR.StripSections d p)
    (Y := fun _ : ι => Lp (Fin d → ℂ) p (volume.restrict strip)) fun k => ?_
  have hg : ∀ i, IsCompactOperator ((chartOperator p (J k) (A k) ∘L (a k i).pullSection p -
      (b k i).pullValue p ∘L chartOperator p (J i) (A i)) ∘L
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => TR.StripSections d p) i) := fun i =>
    (isCompactOperator_intertwined hp2 hp (hc k) (hc i) (h k i)).comp_clm _
  refine FloerAnalysis.Punctured.isCompactOperator_of_eq_add_sum
    (X := ι → TR.StripSections d p) (Z := Lp (Fin d → ℂ) p (volume.restrict strip))
    (f := fun _ => 0) isCompactOperator_zero hg fun η => ?_
  simp [sub_apply, Finset.sum_sub_distrib, map_sum]

/-- Cut-offs intertwined with the operators of the strips may be moved before them up to a compact
operator. -/
theorem isCompactOperator_cutoff (hp2 : 2 < p) (hp : p ≠ ⊤) (hc : ∀ j, IsCoeff (J j) (A j))
    (hcut : ∀ j, IsIntertwined (μ j) (ν j) (J j) (A j) (J j) (A j)) :
    IsCompactOperator
      ((ContinuousLinearMap.piMap fun j => (ν j).pullValue p ∘L chartOperator p (J j) (A j)) -
        ContinuousLinearMap.piMap fun j => chartOperator p (J j) (A j) ∘L (μ j).pullSection p) := by
  refine FloerAnalysis.Punctured.isCompactOperator_pi (X := ι → TR.StripSections d p)
    (Y := fun _ : ι => Lp (Fin d → ℂ) p (volume.restrict strip)) fun j => ?_
  have h := ((isCompactOperator_intertwined hp2 hp (hc j) (hc j) (hcut j)).comp_clm
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => TR.StripSections d p) j)).neg
  refine Eq.mpr (congrArg IsCompactOperator (funext fun η => ?_)) h
  simp [sub_apply]

/-- The glued operator is the compression of the operators of the strips, up to the cut-offs. -/
theorem coe_operator_eq (hp2 : 2 < p) (hp : p ≠ ⊤)
    (hread : ∀ j, IsProduct (fun _ _ : Unit => μ j) (fun (_ : Unit) i => r j i)
      fun (_ : Unit) i => S.glue j i) (η : S.sections p) :
    (S.operator S' p r ν J A η).1 =
      combineValue S'.glue p ((ContinuousLinearMap.piMap fun j => chartOperator p (J j) (A j))
          η.1) +
        combineValue S'.glue p (((ContinuousLinearMap.piMap fun j =>
            (ν j).pullValue p ∘L chartOperator p (J j) (A j)) -
          ContinuousLinearMap.piMap fun j => chartOperator p (J j) (A j) ∘L (μ j).pullSection p)
            (combine r p η.1)) := by
  rw [coe_operator_apply, ← map_add]
  refine congrArg _ (funext fun j => ?_)
  simp only [sub_apply, Pi.add_apply, Pi.sub_apply, ContinuousLinearMap.coe_piMap',
    Pi.map_apply, ContinuousLinearMap.comp_apply, pullSection_reading hp2 hp hread η j,
    add_sub_cancel]

/-- **The glued operator is Fredholm** when those of the strips are and the transfers of both
systems and the cut-offs intertwine them. -/
theorem isFredholm_operator (hp2 : 2 < p) (hp : p ≠ ⊤) (hc : ∀ j, IsCoeff (J j) (A j))
    (hF : ∀ j, IsFredholm (chartOperator p (J j) (A j)))
    (hglue : ∀ k i, IsIntertwined (S.glue k i) (S'.glue k i) (J k) (A k) (J i) (A i))
    (hcut : ∀ j, IsIntertwined (μ j) (ν j) (J j) (A j) (J j) (A j))
    (hread : ∀ j, IsProduct (fun _ _ : Unit => μ j) (fun (_ : Unit) i => r j i)
      fun (_ : Unit) i => S.glue j i) :
    IsFredholm (S.operator S' p r ν J A) := by
  classical
  let iG : NormedAddCommGroup (TR.StripSections d p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections d p) := inferInstance
  have := completeSpace_stripBoundarySpace (V := Fin d → ℂ) hp2 hp (fun _ => CR.realSubspace d)
    fun _ => CR.realSubspace d
  have := S.completeSpace_sections hp2 hp
  have := S'.completeSpace_values (p := p) hp
  have hC : IsFredholm (compression (𝕜 := ℝ) (X := ι → TR.StripSections d p)
      (Y := ι → Lp (Fin d → ℂ) p (volume.restrict strip))
      (ContinuousLinearMap.piMap fun j => chartOperator p (J j) (A j)) (combine S.glue p)
      (combineValue S'.glue p)) :=
    isFredholm_compression (isFredholm_piMap (fun j => chartOperator p (J j) (A j)) hF).1
      (S.isIdempotentElem_combine hp2 hp) (S'.isIdempotentElem_combineValue hp)
      (isCompactOperator_combine hp2 hp hc hglue)
  have hK := (((isCompactOperator_cutoff hp2 hp hc hcut).comp_clm
    (combine r p ∘L (S.sections p).subtypeL))).clm_comp (combineValue S'.glue p).rangeRestrict
  refine (congrArg IsFredholm (ContinuousLinearMap.ext fun η => Subtype.ext ?_)).mpr
    (isFredholm_add_compact hC (K := (combineValue S'.glue p).rangeRestrict ∘L
      ((ContinuousLinearMap.piMap fun j => (ν j).pullValue p ∘L chartOperator p (J j) (A j)) -
        ContinuousLinearMap.piMap fun j => chartOperator p (J j) (A j) ∘L (μ j).pullSection p) ∘L
      combine r p ∘L (S.sections p).subtypeL) hK).1
  exact coe_operator_eq hp2 hp hread η

end GluingSystem

end BorderedFloer.Strips.Linear
