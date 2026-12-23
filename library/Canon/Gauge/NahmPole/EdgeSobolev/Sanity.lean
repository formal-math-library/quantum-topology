/-
Tests of the weighted edge Sobolev spaces.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Gauge.NahmPole.EdgeSobolev.Witnesses.Ball
import Canon.Gauge.NahmPole.EdgeSobolev.Witnesses.BoundaryPower
import Canon.Gauge.NahmPole.EdgeSobolev.Witnesses.DilatedChart
import Canon.Lemmas.FloerAnalysis.EN.RiemannianMetric
import Canon.Lemmas.Gauge.NahmPole.ChartCover
import Canon.Lemmas.Gauge.NahmPole.Complete
import Canon.Lemmas.Gauge.NahmPole.Components
import Canon.Lemmas.Gauge.NahmPole.Operator
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Canon.Lemmas.Gauge.NahmPole.Refine.Cut
import Canon.Lemmas.Gauge.NahmPole.StarFrame
import Canon.Lemmas.Gauge.NahmPole.TrivialGroup
import Canon.Lemmas.Gauge.VectorSpace
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Tests for the weighted edge Sobolev spaces

* `nonempty_atlas`: every compact four-manifold with boundary has an atlas; only compact ones do
  (`compactSpace_of_atlas`), so the half space has none.
* `jet_rpow_smul`: the jet of `y^λ u` is read from `u` and its derivatives along `y ∂ᵤ`.
* `exists_rep_of_contDiffOn`: forms that are smooth in the interior and agree on overlaps, with
  square integrable weighted edge jets, lie in `y^λ H¹₀`; so do forms supported in one chart
  (`exists_rep_single`) and weighted adjoint one-forms with compact support in the interior
  (`exists_rep_fields`).
* `rep_ne_of_fderiv_eq_zero`: a non-constant bump with vanishing derivatives does not.
* `rep_eq_of_copy`, `exists_not_rep_copy`: the components agree on overlaps, so a bump in one of
  two copies of a chart and zero in the other is no element.
* `exists_edgeSobolev_specialUnitary_iff`, `subsingleton_of_trivialGroup`: the components lie in
  the Lie algebra.  For the group `SU(2)` they are traceless skew-Hermitian matrices, and for the
  trivial group both spaces are zero.
* `exists_rep_of_continuous`, `rep_mem_equationValues`: the values in `y^λ L²`; they too agree on
  overlaps (`rep_value_eq_of_copy`, `exists_not_value_copy`).
* `completeSpace`: both spaces are complete.
* `exists_edge_jet_element`, `exists_not_rep`, `exists_not_isLinearisationOn_zero`: on some
  manifold a bump has its edge jet in `y^λ H¹₀`, a two-form that is not skew is no value, and the
  zero operator is no linearisation.
* `exists_isLinearisationOn_of_nahmPole`: at a Nahm pole the linearisation exists for every
  weight.
* `IsLinearisationOn.unique`, `rep_apply_of_rep_eq`: the linearisation is determined, and on a
  smooth weighted form it is the operator `L` applied to its jet.
* `exists_edgeSobolev_power_iff`, `exists_edgeLebesgue_power_iff`: at a boundary point `y^a` is in
  `y^λ H¹₀`, and in `y^λ L²`, exactly for `λ - 1/2 < a`, so `y^λ₀` just fails at `λ = λ₀ + 1/2`.
* `exists_linearisation_power`: `L` takes `y^a` to `a y^{a-1}` there, so it lowers the weight by
  one.
* `exists_linearisation_second_ne_zero`: `L` does not vanish on all pairs `(0, ϕ)`.
* `exists_equiv_of_atlas`, `exists_equiv_edgeLebesgue_of_atlas`: two atlases give the same spaces,
  their elements being read in the union of the atlases.
* `edgeJet_dilate`: edge jets are invariant under dilations.
* `exists_edgeSobolev_dilated`, `exists_edgeLebesgue_dilated`,
  `exists_edgeLebesgue_dilated_twoForm`: in two charts that differ by a dilation an element is the
  same form, respectively value, times `y^{-λ}` of each chart.
* `exists_edgeLebesgue_turned`: in two trivialisations that differ by the constant `g` a value has
  the components `b X` and `b g⁻¹ X g`.
-/

noncomputable section

namespace KapustinWitten.EdgeSobolevSanity

open Set MeasureTheory Filter KapustinWitten
open scoped Manifold ContDiff Bundle Topology ENNReal

set_option maxSynthPendingDepth 3

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}

/-! ### Atlases -/

theorem nonempty_atlas [T2Space W] [CompactSpace W] [Nonempty W]
    (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (o : Manifold.Orientation (𝓡∂ 4) W) :
    Nonempty (Atlas P o) := by
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, -⟩ := exists_chartCover_bump P o
  exact ⟨⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩⟩

theorem compactSpace_of_atlas (𝒰 : Atlas P o) : CompactSpace W := by
  refine isCompact_univ_iff.1 ?_
  rw [show (univ : Set W) = ⋃ c, closure (𝒰.core c) from (eq_univ_of_forall fun x => by
    obtain ⟨c, hc⟩ := 𝒰.exists_mem_core x
    exact mem_iUnion.2 ⟨c, subset_closure hc⟩).symm]
  exact isCompact_iUnion 𝒰.isCompact_closure_core

theorem isEmpty_atlas [hW : NoncompactSpace W] (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G)
    (o : Manifold.Orientation (𝓡∂ 4) W) : IsEmpty (Atlas P o) :=
  ⟨fun 𝒰 => hW.noncompact_univ (compactSpace_of_atlas 𝒰).isCompact_univ⟩

/-- An interior point of a core has its coordinates in the region of that chart, and the points
of a region are interior points. -/
theorem coords_mem_region_iff (𝒰 : Atlas P o) (c : Fin 𝒰.size) {x : W} (hx : x ∈ 𝒰.core c) :
    coords (𝒰.chart c) x ∈ 𝒰.region c ↔ x ∈ interiorOpens W := by
  have hs := 𝒰.mem_source_of_mem_core hx
  have hd := coords_mem_domain hs
  have hiff := param_mem_interior_iff (𝒰.isOrientedChart c).1 hd
  rw [param_coords hs] at hiff
  exact ⟨fun h => hiff.2 h.2, fun h => ⟨⟨hd, by rwa [mem_preimage, param_coords hs]⟩, hiff.1 h⟩⟩

/-! ### The weighted space of one-forms -/

/-- `a = y^λ u` has the jet read from `u` and `y ∂ᵤ u`. -/
theorem jet_rpow_smul (lam : ℝ) {u : Coord → Fin 4 → 𝔸} {z : Coord}
    (hu : DifferentiableAt ℝ u z) (hz : 0 < z 3) :
    jet (fun v => v 3 ^ lam • u v) z =
      unweight lam (z 3) ((jet u z).1, z 3 • (jet u z).2) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have h3 : HasFDerivAt (fun v : Coord => v 3 ^ lam)
      ((lam * z 3 ^ (lam - 1)) • (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ)) z :=
    (hasFDerivAt_apply (3 : Fin 4) z).rpow_const (Or.inl hz.ne')
  have h := (h3.smul ((hasFDerivAt_pi'.1 hu.hasFDerivAt) ν)).fderiv
  show fderiv ℝ (fun v => v 3 ^ lam • u v ν) z (Pi.single μ 1) = _
  rw [show (fun v : Coord => v 3 ^ lam • u v ν) = (fun v : Coord => v 3 ^ lam) • fun v => u v ν
    from rfl, h]
  have hp : z 3 ^ lam = z 3 ^ (lam - 1) * z 3 := by
    rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
  have hν : fderiv ℝ (fun v => u v ν) z = (ContinuousLinearMap.proj ν).comp (fderiv ℝ u z) :=
    ((hasFDerivAt_pi'.1 hu.hasFDerivAt) ν).fderiv
  simp only [unweight, jet, hν, Pi.smul_apply, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rcases eq_or_ne μ 3 with rfl | hμ
  · simp [hp, smul_add, smul_smul, mul_comm]
  · simp [hp, hμ, smul_smul]

/-- Edge jets are invariant under the dilations `(x, y) ↦ (r x, r y)`: the jet of a dilated form is
the dilated jet. -/
theorem edgeJet_dilate (r : ℝ) {u : Coord → Fin 4 → 𝔸} (hu : Differentiable ℝ u) (z : Coord) :
    (((jet (fun v => u (r • v)) z).1, z 3 • (jet (fun v => u (r • v)) z).2) : OneJet 𝔸) =
      ((jet u (r • z)).1, (r • z) 3 • (jet u (r • z)).2) := by
  refine Prod.ext rfl (funext₂ fun μ ν => ?_)
  have hν := ((hasFDerivAt_pi'.1 (hu (r • z)).hasFDerivAt) ν)
  have h := hν.comp z ((hasFDerivAt_id z).const_smul r)
  simp only [jet, Pi.smul_apply]
  rw [show (fun v => u (r • v) ν) = (fun v => u v ν) ∘ fun v => r • v from rfl,
    h.fderiv, hν.fderiv]
  simp [smul_smul, mul_comm]

variable [CompleteSpace 𝔸] (𝒰 : Atlas P o) (lam : ℝ)

omit [CompleteSpace 𝔸] in
/-- The derivative of a function with values in a finite-dimensional subspace lies in it. -/
theorem fderiv_apply_mem [FiniteDimensional ℝ 𝔸] {V : Submodule ℝ 𝔸} {f : Coord → 𝔸}
    (hf : ∀ z, f z ∈ V) (z v : Coord) : fderiv ℝ f z v ∈ V := by
  by_cases hd : DifferentiableAt ℝ f z
  · have h : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 :=
      hd.hasFDerivAt.hasLineDerivAt v
    exact V.closed_of_finiteDimensional.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h)
      (Eventually.of_forall fun t =>
        (slope_def_module (fun t : ℝ => f (z + t • v)) 0 t).symm ▸
          V.smul_mem _ (V.sub_mem (hf _) (hf _)))
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- Local forms, smooth where `y > 0` and agreeing on overlaps after multiplication by `y^λ`,
satisfy the conditions on a weighted one-form with their edge jets. -/
theorem isWeightedForm_of_contDiffOn {u : Fin 𝒰.size → Coord → Fin 4 → 𝔸}
    (hu : ∀ c, ContDiffOn ℝ 1 (u c) (𝒰.region c))
    (hv : ∀ c z ν, u c z ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hv' : ∀ c, ∀ z ∈ 𝒰.region c, ∀ μ ν,
      fderiv ℝ (fun v => u c v ν) z (Pi.single μ 1) ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (ho : ∀ c d, ∀ z ∈ 𝒰.overlap c d, ∀ μ, z 3 ^ lam • u c z μ =
      ∑ ν, 𝒰.jacobian c d z μ ν •
        𝒰.carry c d z (𝒰.change c d z 3 ^ lam • u d (𝒰.change c d z) ν)) :
    𝒰.IsWeightedForm lam fun c z => ((jet (u c) z).1, z 3 • (jet (u c) z).2) := by
  refine ⟨fun c => ?_, fun c χ h1 h2 h3 μ ν => ?_, fun c d => ?_⟩
  · filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
    exact ⟨fun ν => hv c z ν, fun μ ν => Submodule.smul_mem _ _ (hv' c z hz μ ν)⟩
  · have hg : ContDiffOn ℝ 1 (fun z : Coord => z 3 ^ lam • u c z ν) (𝒰.region c) :=
      fun z hz => (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.rpow_const_of_ne
        hz.2.ne').contDiffWithinAt).smul (contDiffWithinAt_pi.1 (hu c z hz) ν)
    refine (integral_fderiv_smul_eq_neg (𝒰.isOpen_region c) h1 h2 h3 hg (Pi.single μ 1)).trans
      (congrArg Neg.neg (setIntegral_congr_fun (𝒰.isOpen_region c).measurableSet
        fun z hz => ?_))
    exact congrArg (χ z • ·) (congrFun (congrFun (congrArg Prod.snd (jet_rpow_smul lam
      (((hu c).contDiffAt ((𝒰.isOpen_region c).mem_nhds hz)).differentiableAt one_ne_zero)
      hz.2)) μ) ν)
  · filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hd μ
    exact ho c d z ⟨hz, hd⟩ μ

/-- Local forms, smooth where `y > 0` and agreeing on overlaps, with square integrable weighted
edge jets, give an element of `y^λ H¹₀`. -/
theorem exists_rep_of_contDiffOn {u : Fin 𝒰.size → Coord → Fin 4 → 𝔸}
    (hu : ∀ c, ContDiffOn ℝ 1 (u c) (𝒰.region c))
    (hm : ∀ c, MemLp (fun z => (((jet (u c) z).1, z 3 • (jet (u c) z).2) : OneJet 𝔸)) 2
      (volume.restrict (𝒰.region c)))
    (hv : ∀ c z ν, u c z ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (hv' : ∀ c, ∀ z ∈ 𝒰.region c, ∀ μ ν,
      fderiv ℝ (fun v => u c v ν) z (Pi.single μ 1) ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (ho : ∀ c d, ∀ z ∈ 𝒰.overlap c d, ∀ μ, z 3 ^ lam • u c z μ =
      ∑ ν, 𝒰.jacobian c d z μ ν •
        𝒰.carry c d z (𝒰.change c d z 3 ^ lam • u d (𝒰.change c d z) ν)) :
    ∃ f : EdgeSobolev 𝒰 lam, ∀ c, f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z =>
      (((jet (u c) z).1, z 3 • (jet (u c) z).2), ((jet (u c) z).1, z 3 • (jet (u c) z).2)) := by
  set j : Fin 𝒰.size → Coord → OneJet 𝔸 := fun c z => ((jet (u c) z).1, z 3 • (jet (u c) z).2)
  have hw : 𝒰.IsWeightedForm lam j := isWeightedForm_of_contDiffOn 𝒰 lam hu hv hv' ho
  have hp : ∀ c, MemLp (fun z => (j c z, j c z)) 2 (volume.restrict (𝒰.region c)) := fun c =>
    memLp_prod_iff.2 ⟨hm c, hm c⟩
  refine ⟨⟨fun c => (hp c).toLp _, fun c z => (j c z, j c z),
    fun c => (hp c).coeFn_toLp, hw, hw⟩, fun c => (hp c).coeFn_toLp⟩

/-- A form `u` supported in one chart away from the other cores gives a weighted one-form, with
weighted edge jet that of `u` there and zero in the other charts. -/
theorem exists_isWeightedForm_single [FiniteDimensional ℝ 𝔸] (c₀ : Fin 𝒰.size)
    {u : Coord → Fin 4 → 𝔸} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ 𝒰.region c₀)
    (hd : ∀ d, d ≠ c₀ → ∀ z ∈ tsupport u, param (𝒰.chart c₀) z ∉ 𝒰.core d)
    (hv : ∀ z ν, u z ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ j : Fin 𝒰.size → Coord → OneJet 𝔸, (∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c))) ∧
      𝒰.IsWeightedForm lam j ∧ j c₀ = fun z => ((jet u z).1, z 3 • (jet u z).2) := by
  classical
  refine ⟨fun c z => ((jet (if c = c₀ then u else 0) z).1,
      z 3 • (jet (if c = c₀ then u else 0) z).2), fun c => ?_,
    isWeightedForm_of_contDiffOn 𝒰 lam (u := fun c => if c = c₀ then u else 0) (fun c => ?_)
      (fun c z ν => ?_) (fun c z _ μ ν => ?_) fun c d z hz μ => ?_, by simp⟩
  · dsimp only
    split_ifs
    · have hd1 : ∀ μ ν, Continuous fun z => fderiv ℝ (fun v => u v ν) z (Pi.single μ 1) :=
        fun μ ν => ((contDiff_pi.1 hu ν).continuous_fderiv (by simp)).clm_apply continuous_const
      have hct : Continuous fun z : Coord => (((jet u z).1, z 3 • (jet u z).2) : OneJet 𝔸) :=
        hu.continuous.prodMk ((continuous_apply 3).smul
          (continuous_pi fun μ => continuous_pi fun ν => hd1 μ ν))
      refine (hct.memLp_of_hasCompactSupport ?_).restrict _
      refine HasCompactSupport.intro hc fun z hz => ?_
      have h0 : u =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      refine Prod.ext h0.eq_of_nhds (funext₂ fun μ ν => ?_)
      have : (fun v => u v ν) =ᶠ[𝓝 z] 0 := h0.mono fun v hv => by simp [hv]
      simp [jet, this.fderiv_eq]
    · rw [show (fun z : Coord => (((jet (0 : Coord → Fin 4 → 𝔸) z).1,
          z 3 • (jet (0 : Coord → Fin 4 → 𝔸) z).2) : OneJet 𝔸)) = 0 from
        funext fun z => Prod.ext rfl (funext₂ fun μ ν => by simp [jet])]
      exact MemLp.zero
  · split_ifs
    · exact (hu.of_le (by exact_mod_cast le_top)).contDiffOn
    · exact contDiffOn_const
  · split_ifs
    · exact hv z ν
    · exact zero_mem _
  · split_ifs
    · exact fderiv_apply_mem (fun v => hv v ν) z _
    · simp
  · by_cases hcd : c = d
    · subst hcd
      have hev : 𝒰.change c c =ᶠ[𝓝 z] id := by
        filter_upwards [(𝒰.isOpen_region c).mem_nhds hz.1] with v hv using coords_param hv.1.1
      have hb : param (𝒰.chart c) z ∈ P.baseSet (𝒰.triv c) :=
        𝒰.source_subset c (param_mem_source hz.1.1.1)
      rw [hev.eq_of_nhds]
      simp only [Atlas.jacobian, hev.fderiv_eq, fderiv_id, Atlas.carry,
        P.transition_self _ _ hb, ContinuousLinearMap.id_apply, id_eq, one_mul, mul_one]
      simp [Pi.single_apply]
    · have hz0 : ∀ (e : Fin 𝒰.size) (v : Coord), (e = c₀ → v ∈ tsupport u → False) →
          (if e = c₀ then u else 0) v = 0 := fun e v h => by
        split_ifs with he
        · exact image_eq_zero_of_notMem_tsupport (h he)
        · rfl
      rw [hz0 c z fun he hh => hd d (fun hd' => hcd (he.trans hd'.symm)) z hh (he ▸ hz.2),
        hz0 d _ fun he hh => hd c (fun hc' => hcd (hc'.trans he.symm)) _ hh (by
          subst he; rw [𝒰.param_change hz]; exact hz.1.1.2)]
      simp [Atlas.carry_zero]

/-- A form supported in one chart away from the other cores, times `y^λ`, is an element. -/
theorem exists_rep_single [FiniteDimensional ℝ 𝔸] (c₀ : Fin 𝒰.size) {u : Coord → Fin 4 → 𝔸} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ 𝒰.region c₀)
    (hd : ∀ d, d ≠ c₀ → ∀ z ∈ tsupport u, param (𝒰.chart c₀) z ∉ 𝒰.core d)
    (hv : ∀ z ν, u z ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ f : EdgeSobolev 𝒰 lam, f.rep c₀ =ᵐ[volume.restrict (𝒰.region c₀)] fun z =>
      (((jet u z).1, z 3 • (jet u z).2), ((jet u z).1, z 3 • (jet u z).2)) := by
  obtain ⟨j, hm, hw, hj⟩ := exists_isWeightedForm_single 𝒰 lam c₀ hu hc hs hd hv
  have hp : ∀ c, MemLp (fun z => (j c z, j c z)) 2 (volume.restrict (𝒰.region c)) := fun c =>
    memLp_prod_iff.2 ⟨hm c, hm c⟩
  exact ⟨⟨fun c => (hp c).toLp _, fun c z => (j c z, j c z), fun c => (hp c).coeFn_toLp, hw, hw⟩,
    (hp c₀).coeFn_toLp.trans (Eventually.of_forall fun z => by simp [hj])⟩

/-- At a boundary bump seen by one chart only, the edge jet of `y^{q} b X` gives a weighted form
when `-1/2 < q`. -/
theorem exists_isWeightedForm_power [FiniteDimensional ℝ 𝔸] (c₀ : Fin 𝒰.size) {b : Coord → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hs : tsupport b ∩ {z | 0 < z 3} ⊆ 𝒰.region c₀)
    (hd : ∀ d, d ≠ c₀ → ∀ z ∈ tsupport b, 0 < z 3 → param (𝒰.chart c₀) z ∉ 𝒰.core d)
    {X : 𝔸} (hX : X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) {q : ℝ} (hq : -(1 / 2) < q) :
    ∃ j : Fin 𝒰.size → Coord → OneJet 𝔸, (∀ c, MemLp (j c) 2 (volume.restrict (𝒰.region c))) ∧
      𝒰.IsWeightedForm lam j ∧ (j c₀ = fun z =>
        ((jet (fun v => Pi.single 0 ((v 3 ^ q * b v) • X)) z).1,
          z 3 • (jet (fun v => Pi.single 0 ((v 3 ^ q * b v) • X)) z).2)) ∧
        ∀ c, c ≠ c₀ → j c = 0 := by
  classical
  set u : Coord → Fin 4 → 𝔸 := fun v => Pi.single 0 ((v 3 ^ q * b v) • X) with hu
  have hmem : ∀ z ν, u z ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun z ν => by
    rcases eq_or_ne ν 0 with rfl | hν
    · simpa [hu] using Submodule.smul_mem _ (z 3 ^ q * b z) hX
    · simp [hu, hν]
  have hsm : ∀ c, ContDiffOn ℝ 1 u (𝒰.region c) := fun c => contDiffOn_pi.2 fun ν z hz => by
    rcases eq_or_ne ν 0 with rfl | hν
    · simp only [hu, Pi.single_eq_same]
      exact ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.rpow_const_of_ne hz.2.ne').mul
        (hb.contDiffAt.of_le (by exact_mod_cast le_top))).smul contDiffAt_const).contDiffWithinAt
    · simp only [hu, Pi.single_eq_of_ne hν]
      exact contDiffWithinAt_const
  refine ⟨fun c z => ((jet (if c = c₀ then u else 0) z).1,
      z 3 • (jet (if c = c₀ then u else 0) z).2), fun c => ?_,
    isWeightedForm_of_contDiffOn 𝒰 lam (u := fun c => if c = c₀ then u else 0) (fun c => ?_)
      (fun c z ν => ?_) (fun c z _ μ ν => ?_) fun c d z hz μ => ?_, by simp,
    fun c hc => funext fun z => Prod.ext (by simp [hc, jet]) (funext₂ fun μ ν => by simp [hc, jet])⟩
  · dsimp only
    split_ifs
    · exact BoundaryPower.memLp_edgeJet hb hbc X 0 hq (𝒰.isOpen_region c).measurableSet
        fun z hz => hz.2
    · rw [show (fun z : Coord => (((jet (0 : Coord → Fin 4 → 𝔸) z).1,
          z 3 • (jet (0 : Coord → Fin 4 → 𝔸) z).2) : OneJet 𝔸)) = 0 from
        funext fun z => Prod.ext rfl (funext₂ fun μ ν => by simp [jet])]
      exact MemLp.zero
  · split_ifs
    · exact hsm c
    · exact contDiffOn_const
  · split_ifs
    · exact hmem z ν
    · exact zero_mem _
  · split_ifs
    · exact fderiv_apply_mem (fun v => hmem v ν) z _
    · simp
  · by_cases hcd : c = d
    · subst hcd
      have hev : 𝒰.change c c =ᶠ[𝓝 z] id := by
        filter_upwards [(𝒰.isOpen_region c).mem_nhds hz.1] with v hv using coords_param hv.1.1
      have hb' : param (𝒰.chart c) z ∈ P.baseSet (𝒰.triv c) :=
        𝒰.source_subset c (param_mem_source hz.1.1.1)
      rw [hev.eq_of_nhds]
      simp only [Atlas.jacobian, hev.fderiv_eq, fderiv_id, Atlas.carry,
        P.transition_self _ _ hb', ContinuousLinearMap.id_apply, id_eq, one_mul, mul_one]
      simp [Pi.single_apply]
    · have hz0 : ∀ (e : Fin 𝒰.size) (v : Coord), (e = c₀ → v ∈ tsupport b → False) →
          (if e = c₀ then u else 0) v = 0 := fun e v h => by
        split_ifs with he
        · simp [hu, image_eq_zero_of_notMem_tsupport (h he)]
        · rfl
      rw [hz0 c z fun he hh => hd d (fun hd' => hcd (he.trans hd'.symm)) z hh hz.1.2 (he ▸ hz.2),
        hz0 d _ fun he hh => hd c (fun hc' => hcd (hc'.trans he.symm)) _ hh
          (𝒰.change_mem_region hz).2 (by subst he; rw [𝒰.param_change hz]; exact hz.1.1.2)]
      simp [Atlas.carry_zero]

/-- An adjoint one-form with compact support in the interior gives an element: the weighted edge
jets of `y^{-λ}` times its components in the charts. -/
theorem exists_rep_fields [T2Space W] [FiniteDimensional ℝ 𝔸] (F : Fields P) {K : Set W} (hK : IsCompact K)
    (hKi : K ⊆ interiorOpens W)
    (hF : ∀ i (x : interiorOpens W), (x : W) ∉ K → F.higgs.1 i x = 0) :
    ∃ f : EdgeSobolev 𝒰 lam, ∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      unweight lam (z 3) (f.rep c z).1 = jet (F.higgsIn (𝒰.chart c) (𝒰.triv c)) z := by
  set u : Fin 𝒰.size → Coord → Fin 4 → 𝔸 :=
    fun c z => z 3 ^ (-lam) • F.higgsIn (𝒰.chart c) (𝒰.triv c) z with hu'
  have hval : ∀ c z ν, u c z ν ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := fun c z ν => by
    refine Submodule.smul_mem _ _ ?_
    simp only [Fields.higgsIn, component]
    split_ifs
    · exact F.higgs.2.2.1 _ _ _
    · exact zero_mem _
  have hsm : ∀ c z, z ∈ domain (𝒰.chart c) → 0 < z 3 → ContDiffAt ℝ 1 (u c) z := fun c z hz hp =>
    (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.rpow_const_of_ne hp.ne').smul
      (contDiffAt_pi.2 fun μ => ((contDiffAt_connectionIn_higgsIn F (𝒰.isOrientedChart c).1
        (𝒰.source_subset c) hz hp μ).2).of_le (by exact_mod_cast le_top)))
  refine (exists_rep_of_contDiffOn 𝒰 lam (u := u)
    (fun c z hz => (hsm c z hz.1.1 hz.2).contDiffWithinAt) (fun c => ?_) hval
    (fun c z _ μ ν => fderiv_apply_mem (fun v => hval c v ν) z _) fun c d z hz μ => ?_).elim fun f hf => ?_
  · set S := coords (𝒰.chart c) '' (closure (𝒰.core c) ∩ K) with hSdef
    have hcpt : IsCompact S := ((𝒰.isCompact_closure_core c).inter_right hK.isClosed
      ).image_of_continuousOn ((contMDiffOn_coords (𝒰.isOrientedChart c).1).continuousOn.mono
        (inter_subset_left.trans (𝒰.closure_core_subset c)))
    have hSO : S ⊆ domain (𝒰.chart c) ∩ {z | 0 < z 3} := by
      rintro _ ⟨x, hx, rfl⟩
      have hxs := 𝒰.closure_core_subset c hx.1
      refine ⟨coords_mem_domain hxs, ?_⟩
      have h := (param_mem_interior_iff (𝒰.isOrientedChart c).1 (coords_mem_domain hxs)).1
      rw [param_coords hxs] at h
      exact h (hKi hx.2)
    have hO := isOpen_domain_inter_pos (𝒰.chart c)
    have hct : ContinuousOn (fun z => (((jet (u c) z).1, z 3 • (jet (u c) z).2) : OneJet 𝔸))
        (domain (𝒰.chart c) ∩ {z | 0 < z 3}) := by
      have hC : ContDiffOn ℝ 1 (u c) (domain (𝒰.chart c) ∩ {z | 0 < z 3}) :=
        fun z hz => (hsm c z hz.1 hz.2).contDiffWithinAt
      exact hC.continuousOn.prodMk ((continuous_apply 3).continuousOn.smul
        (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
          ((contDiffOn_pi.1 hC ν).continuousOn_fderiv_of_isOpen hO le_rfl).clm_apply
            continuousOn_const))
    have hsupp : ∀ z ∈ 𝒰.region c, z ∉ S →
        (((jet (u c) z).1, z 3 • (jet (u c) z).2) : OneJet 𝔸) = 0 := by
      intro z hz hzS
      have hzero : ∀ v ∈ 𝒰.region c \ S, u c v = 0 := fun v hv => by
        funext μ
        have hvK : param (𝒰.chart c) v ∉ K := fun h =>
          hv.2 ⟨_, ⟨subset_closure hv.1.1.2, h⟩, coords_param hv.1.1.1⟩
        simp only [hu', Fields.higgsIn, component, Pi.smul_apply]
        split_ifs with h
        · exact smul_eq_zero.2 (Or.inr (congrArg
            (fun η => η ![frame (𝒰.chart c) v μ]) (hF _ ⟨_, h⟩ hvK)))
        · simp
      have hev : u c =ᶠ[𝓝 z] 0 :=
        eventuallyEq_of_mem (((𝒰.isOpen_region c).sdiff hcpt.isClosed).mem_nhds ⟨hz, hzS⟩) hzero
      refine Prod.ext hev.eq_of_nhds (funext₂ fun μ ν => ?_)
      have : (fun v => u c v ν) =ᶠ[𝓝 z] 0 := hev.mono fun v hv => congrFun hv ν
      simp [jet, this.fderiv_eq]
    obtain ⟨C, hC⟩ := hcpt.exists_bound_of_continuousOn (hct.mono hSO)
    refine ((memLp_indicator_const 2 hcpt.measurableSet C (Or.inr ?_)).restrict
      (𝒰.region c)).of_le ((hct.mono fun z hz => ⟨hz.1.1, hz.2⟩).aestronglyMeasurable
        (𝒰.isOpen_region c).measurableSet) ?_
    · exact hcpt.measure_lt_top.ne
    filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
    by_cases hzS : z ∈ S
    · rw [indicator_of_mem hzS]
      exact (hC z hzS).trans (le_abs_self C)
    · simp [hsupp z hz hzS, indicator_of_notMem hzS]
  · have hz' := 𝒰.change_mem_region hz
    have hsd := 𝒰.mem_source_of_mem_core hz.2
    have hzc := param_mem_source hz.1.1.1
    have hcan : ∀ (r : ℝ), 0 < r → ∀ X : 𝔸, r ^ lam • r ^ (-lam) • X = X := fun r hr X => by
      rw [smul_smul, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_smul]
    simp only [hu', Pi.smul_apply, hcan _ hz.1.2, hcan _ hz'.2]
    rw [Fields.higgsIn, component_eq_sum _ (𝒰.isOrientedChart c).1 (𝒰.isOrientedChart d).1
      hz.1.1.1 hz.1.2 hsd μ]
    refine Finset.sum_congr rfl fun ν _ => ?_
    refine congrArg₂ (· • ·) ?_ ?_
    · have hn : domain (𝒰.chart c) ∩ param (𝒰.chart c) ⁻¹' (𝒰.chart d).source ∈ 𝓝 z :=
        mem_of_superset ((𝒰.isOpen_overlap c d).mem_nhds hz) fun v hv =>
          ⟨hv.1.1.1, 𝒰.mem_source_of_mem_core hv.2⟩
      rw [fderivWithin_of_mem_nhds hn]
      rfl
    · have h := higgsIn_change F (𝒰.isOrientedChart d).1 (i := 𝒰.triv c) (j := 𝒰.triv d)
        hz'.1.1 hz'.2 (by rw [𝒰.param_change hz]; exact 𝒰.source_subset c hzc)
        (by rw [𝒰.param_change hz]; exact 𝒰.source_subset d hsd) ν
      rw [𝒰.param_change hz] at h
      exact h
  refine ⟨f, fun c => ?_⟩
  filter_upwards [hf c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
  rw [hz, ← jet_rpow_smul lam ((hsm c z hzr.1.1 hzr.2).differentiableAt one_ne_zero) hzr.2]
  have hev : (fun v : Coord => v 3 ^ lam • u c v) =ᶠ[𝓝 z]
      F.higgsIn (𝒰.chart c) (𝒰.triv c) := by
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 3)).mem_nhds hzr.2] with v hv
    simp only [hu', smul_smul, ← Real.rpow_add hv, add_neg_cancel, Real.rpow_zero, one_smul]
  refine Prod.ext hev.eq_of_nhds (funext₂ fun μ ν => ?_)
  exact congrArg (fun L : Coord →L[ℝ] 𝔸 => L (Pi.single μ 1))
    (Filter.EventuallyEq.fderiv_eq (hev.mono fun v hv => congrFun hv ν))

omit [CompleteSpace 𝔸] in
/-- A bump with vanishing derivatives is no weighted form. -/
theorem not_isWeightedForm_of_bump (c₀ : Fin 𝒰.size) {b : Coord → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (hs : tsupport b ⊆ 𝒰.region c₀) {z₀ : Coord} (hb₀ : b z₀ ≠ 0)
    {X : 𝔸} (hX : X ≠ 0) [CompleteSpace 𝔸] (j : Fin 𝒰.size → Coord → OneJet 𝔸)
    (hj : j c₀ =ᵐ[volume.restrict (𝒰.region c₀)] fun z => (fun _ => b z • X, 0)) :
    ¬ 𝒰.IsWeightedForm 0 j := by
  intro h
  obtain ⟨χ, hχ, hχc, hχs, hne⟩ := exists_integral_fderiv_mul_ne_zero hb hbc hs hb₀
  have hw := h.2.1 c₀ χ hχ hχc hχs 3 0
  have e1 : ∫ z in 𝒰.region c₀, fderiv ℝ χ z (Pi.single 3 1) •
      (unweight 0 (z 3) (j c₀ z)).1 0 =
      ∫ z in 𝒰.region c₀, fderiv ℝ χ z (Pi.single 3 1) • b z • X :=
    integral_congr_ae (hj.mono fun z hz => by simp [unweight, hz])
  have e2 : ∫ z in 𝒰.region c₀, χ z • (unweight 0 (z 3) (j c₀ z)).2 3 0 = 0 :=
    integral_eq_zero_of_ae (hj.mono fun z hz => by simp [unweight, hz])
  have hg : ContDiff ℝ 1 fun z => b z • X :=
    (hb.smul contDiff_const).of_le (by exact_mod_cast le_top)
  rw [e1, e2, neg_zero,
    integral_fderiv_smul_eq_neg (𝒰.isOpen_region c₀) hχ hχc hχs hg.contDiffOn, neg_eq_zero] at hw
  simp only [fderiv_smul_const (hb.differentiable (by simp)).differentiableAt,
    ContinuousLinearMap.smulRight_apply, smul_smul, integral_smul_const] at hw
  exact hne ((smul_eq_zero.1 hw).resolve_right hX)

/-- The constant-derivative family of a bump is not in `y^0 H¹₀`. -/
theorem rep_ne_of_fderiv_eq_zero (c₀ : Fin 𝒰.size) {b : Coord → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbc : HasCompactSupport b) (hs : tsupport b ⊆ 𝒰.region c₀) {z₀ : Coord} (hb₀ : b z₀ ≠ 0)
    {X : 𝔸} (hX : X ≠ 0) (f : EdgeSobolev 𝒰 0) :
    ¬ f.rep c₀ =ᵐ[volume.restrict (𝒰.region c₀)] fun z =>
      ((fun _ => b z • X, 0), (fun _ => b z • X, 0)) := by
  intro hf
  obtain ⟨j, hj, h1, -⟩ := f.2
  refine not_isWeightedForm_of_bump 𝒰 c₀ hb hbc hs hb₀ hX _ ?_ h1
  filter_upwards [hj c₀, hf] with z hz hz'
  rw [← hz]
  exact congrArg Prod.fst hz'

/-- An element has the same components in two copies of a chart with one trivialisation and one
core: its local forms are those of one form. -/
theorem rep_eq_of_copy {c d : Fin 𝒰.size} (hφ : 𝒰.chart c = 𝒰.chart d)
    (ht : 𝒰.triv c = 𝒰.triv d) (hO : 𝒰.core c = 𝒰.core d) (f : EdgeSobolev 𝒰 lam) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c),
      (f.rep c z).1.1 = (f.rep d z).1.1 ∧ (f.rep c z).2.1 = (f.rep d z).2.1 := by
  obtain ⟨j, hj, h1, h2⟩ := f.2
  have hR : 𝒰.region d = 𝒰.region c := by simp only [Atlas.region, hφ, hO]
  have hjd : ∀ᵐ z ∂volume.restrict (𝒰.region c), f.1 d z = j d z := by
    rw [← hR]
    exact hj d
  filter_upwards [hj c, hjd, h1.2.2 c d, h2.2.2 c d,
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hzc hzd e1 e2 hz
  have hd : param (𝒰.chart c) z ∈ 𝒰.core d := hO ▸ hz.1.2
  have hev : 𝒰.change c d =ᶠ[𝓝 z] id := by
    filter_upwards [(𝒰.isOpen_region c).mem_nhds hz] with v hv
    show coords (𝒰.chart d) (param (𝒰.chart c) v) = v
    rw [← hφ]
    exact coords_param hv.1.1
  have hb : param (𝒰.chart c) z ∈ P.baseSet (𝒰.triv c) :=
    𝒰.source_subset c (param_mem_source hz.1.1)
  have hy : z 3 ^ lam ≠ 0 := (Real.rpow_pos_of_pos hz.2 lam).ne'
  have hchange : 𝒰.change c d z = z := hev.eq_of_nhds
  have hcarry : ∀ X, 𝒰.carry c d z X = X := fun X => by
    simp [Atlas.carry, ← ht, P.transition_self _ _ hb]
  have hjac : ∀ μ ν, 𝒰.jacobian c d z μ ν = (Pi.single μ 1 : Coord) ν := fun μ ν => by
    simp [Atlas.jacobian, hev.fderiv_eq]
  constructor
  · funext μ
    have e := e1 hd μ
    simp only [hchange, hcarry, hjac] at e
    simp [Pi.single_apply] at e
    show (f.1 c z).1.1 μ = (f.1 d z).1.1 μ
    rw [hzc, hzd]
    exact smul_right_injective 𝔸 hy e
  · funext μ
    have e := e2 hd μ
    simp only [hchange, hcarry, hjac] at e
    simp [Pi.single_apply] at e
    show (f.1 c z).2.1 μ = (f.1 d z).2.1 μ
    rw [hzc, hzd]
    exact smul_right_injective 𝔸 hy e

omit [CompleteSpace 𝔸] in
/-- A value has the same components in two copies of a chart with one trivialisation and one
core: its local components are those of one section. -/
theorem rep_value_eq_of_copy {c d : Fin 𝒰.size} (hφ : 𝒰.chart c = 𝒰.chart d)
    (ht : 𝒰.triv c = 𝒰.triv d) (hO : 𝒰.core c = 𝒰.core d) (f : EdgeLebesgue 𝒰 lam) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), f.rep c z = f.rep d z := by
  obtain ⟨v, hv, -, hr⟩ := f.2
  have hR : 𝒰.region d = 𝒰.region c := by simp only [Atlas.region, hφ, hO]
  have hvd : ∀ᵐ z ∂volume.restrict (𝒰.region c), f.1 d z = v d z := by
    rw [← hR]
    exact hv d
  filter_upwards [hv c, hvd, hr c d,
    ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hzc hzd e hz
  have hev : 𝒰.change c d =ᶠ[𝓝 z] id := by
    filter_upwards [(𝒰.isOpen_region c).mem_nhds hz] with w hw
    show coords (𝒰.chart d) (param (𝒰.chart c) w) = w
    rw [← hφ]
    exact coords_param hw.1.1
  have hb : param (𝒰.chart c) z ∈ P.baseSet (𝒰.triv c) :=
    𝒰.source_subset c (param_mem_source hz.1.1)
  have hy : z 3 ^ lam ≠ 0 := (Real.rpow_pos_of_pos hz.2 lam).ne'
  have hcarry : ∀ X, 𝒰.carry c d z X = X := fun X => by
    simp [Atlas.carry, ← ht, P.transition_self _ _ hb]
  have hjac : ∀ μ ν, 𝒰.jacobian c d z μ ν = (Pi.single μ 1 : Coord) ν := fun μ ν => by
    simp [Atlas.jacobian, hev.fderiv_eq]
  obtain ⟨e1, e2, e3⟩ := e (hO ▸ hz.1.2)
  simp only [hev.eq_of_nhds, id_eq, hcarry] at e1 e2 e3
  show f.1 c z = f.1 d z
  rw [hzc, hzd]
  refine Prod.ext (funext₂ fun μ ν => smul_right_injective 𝔸 hy ?_)
    (Prod.ext (smul_right_injective 𝔸 hy e2) (smul_right_injective 𝔸 hy e3))
  simpa [hjac, Pi.single_apply] using e1 μ ν

/-! ### The weighted space of values -/

omit [CompleteSpace 𝔸] in
/-- The values of an element are values of the equations. -/
theorem rep_mem_equationValues (f : EdgeLebesgue 𝒰 lam) (c : Fin 𝒰.size) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), f.rep c z ∈ equationValues G ∧
      ∀ μ, (f.rep c z).1 μ μ = 0 := by
  obtain ⟨v, hv, h, -⟩ := f.2
  filter_upwards [hv c, h c] with z hz hz'
  refine ⟨?_, fun μ => ?_⟩
  · show f.1 c z ∈ _
    rw [hz]
    exact hz'
  · show (f.1 c z).1 μ μ = 0
    rw [hz]
    have h0 := (hz'.1 μ μ).1
    have h2 : (2 : ℝ) • (v c z).1 μ μ = 0 := by
      rw [two_smul]; nth_rewrite 1 [h0]; exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

omit [CompleteSpace 𝔸] in
/-- A continuous value supported in one chart away from the other cores is an element. -/
theorem exists_rep_of_continuous (c₀ : Fin 𝒰.size) {v : Coord → Target 𝔸} (hv : Continuous v)
    (hc : HasCompactSupport v) (hs : tsupport v ⊆ 𝒰.region c₀)
    (hd : ∀ d, d ≠ c₀ → ∀ z ∈ tsupport v, param (𝒰.chart c₀) z ∉ 𝒰.core d)
    (hmem : ∀ z, v z ∈ equationValues G) :
    ∃ f : EdgeLebesgue 𝒰 lam, f.rep c₀ =ᵐ[volume.restrict (𝒰.region c₀)] v := by
  classical
  set w : Fin 𝒰.size → Coord → Target 𝔸 := fun c => if c = c₀ then v else 0 with hw
  have hzero : (0 : Target 𝔸) ∈ equationValues G :=
    ⟨fun μ ν => ⟨by simp, zero_mem _⟩, zero_mem _, zero_mem _⟩
  have hm : ∀ c, MemLp (w c) 2 (volume.restrict (𝒰.region c)) := fun c => by
    simp only [hw]
    split_ifs
    · exact (hv.memLp_of_hasCompactSupport hc).restrict _
    · exact MemLp.zero
  refine ⟨⟨fun c => (hm c).toLp _, w, fun c => (hm c).coeFn_toLp,
    fun c => Eventually.of_forall fun z => ?_, fun c d => ?_⟩,
    (hm c₀).coeFn_toLp.trans (Eventually.of_forall fun z => by simp [hw])⟩
  · simp only [hw]
    split_ifs
    · exact hmem z
    · exact hzero
  filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzd
  have hzo : z ∈ 𝒰.overlap c d := ⟨hz, hzd⟩
  by_cases hcd : c = d
  · subst hcd
    have hev : 𝒰.change c c =ᶠ[𝓝 z] id := by
      filter_upwards [(𝒰.isOpen_region c).mem_nhds hz] with y hy using coords_param hy.1.1
    have hb : param (𝒰.chart c) z ∈ P.baseSet (𝒰.triv c) :=
      𝒰.source_subset c (param_mem_source hz.1.1)
    rw [hev.eq_of_nhds]
    simp [Atlas.jacobian, hev.fderiv_eq, Atlas.carry, P.transition_self _ _ hb, Pi.single_apply]
  · have hz0 : ∀ (e : Fin 𝒰.size) (y : Coord), (e = c₀ → y ∈ tsupport v → False) →
        w e y = 0 := fun e y h => by
      simp only [hw]
      split_ifs with he
      · exact image_eq_zero_of_notMem_tsupport (h he)
      · rfl
    rw [hz0 c z fun he hh => hd d (fun hd' => hcd (he.trans hd'.symm)) z hh (he ▸ hzd),
      hz0 d _ fun he hh => hd c (fun hc' => hcd (hc'.trans he.symm)) _ hh (by
        subst he; rw [𝒰.param_change hzo]; exact hz.1.2)]
    simp [Atlas.carry_zero]

/-- In finite dimension both weighted spaces are Banach spaces. -/
theorem completeSpace [FiniteDimensional ℝ 𝔸] :
    CompleteSpace (EdgeSobolev 𝒰 lam) ∧ CompleteSpace (EdgeLebesgue 𝒰 lam) :=
  ⟨inferInstance, inferInstance⟩

/-! ### The linearisation -/

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}

theorem IsLinearisationOn.unique {T T' : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
    (h : IsLinearisationOn g F T) (h' : IsLinearisationOn g F T') : T = T' := by
  refine ContinuousLinearMap.ext fun f => Subtype.ext (funext fun c => Lp.ext ?_)
  filter_upwards [h f c, h' f c] with z hz hz'
  exact hz.trans hz'.symm

/-- On a smooth weighted form the linearisation is `L` applied to the jet of the form. -/
theorem rep_apply_of_rep_eq {T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)}
    (h : IsLinearisationOn g F T) {f : EdgeSobolev 𝒰 lam} {c : Fin 𝒰.size}
    {u : Coord → Fin 4 → 𝔸} (hu : Differentiable ℝ u)
    (hf : f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z =>
      (((jet u z).1, z 3 • (jet u z).2), ((jet u z).1, z 3 • (jet u z).2))) :
    ∀ᵐ z ∂volume.restrict (𝒰.region c), (T f).rep c z = z 3 ^ (1 - lam) •
      linearization g F (𝒰.chart c) (𝒰.triv c) z
        (jet (fun v => v 3 ^ lam • u v) z, jet (fun v => v 3 ^ lam • u v) z) := by
  filter_upwards [h f c, hf, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hz' hzr
  rw [hz, hz', jet_rpow_smul lam (hu z) hzr.2]

/-- **The source's case.**  At fields with a Nahm pole, where `L` has terms in `1/y`, the
linearisation is a bounded operator for every atlas and every weight. -/
theorem exists_isLinearisationOn_of_nahmPole [FiniteDimensional ℝ 𝔸]
    {t : Fin 3 → 𝔸} (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G)) :
    ∃ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1), IsLinearisationOn g F T :=
  exists_isLinearisationOn hpole hlie 𝒰 lam

/-! ### The closed four-ball and the half space -/

open BallModel

omit [CompleteSpace 𝔸] in
/-- The closed four-ball has atlases for the product bundle. -/
theorem nonempty_atlas_ball : Nonempty (Atlas (bundle G) (Manifold.ClosedBall.orientation 4)) :=
  have := nonempty_ball
  nonempty_atlas _ _

theorem noncompactSpace_halfSpace : NoncompactSpace (EuclideanHalfSpace 4) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨C, hC⟩ := (h.image (continuous_subtype_val : Continuous fun x : EuclideanHalfSpace 4 =>
    x.1)).isBounded.exists_norm_le
  let v : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 (|C| + 1)
  have hv : 0 ≤ v 0 := by simp [v]; positivity
  have := hC v ⟨⟨v, hv⟩, mem_univ _, rfl⟩
  simp [v, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |C| + 1)] at this
  linarith [le_abs_self C]

omit [CompleteSpace 𝔸] in
/-- The half space has no atlas. -/
theorem isEmpty_atlas_halfSpace (Q : Gauge.MatrixBundle.{w} (𝓡∂ 4) (EuclideanHalfSpace 4) G)
    (o : Manifold.Orientation (𝓡∂ 4) (EuclideanHalfSpace 4)) : IsEmpty (Atlas Q o) :=
  have := noncompactSpace_halfSpace
  isEmpty_atlas Q o

/-- The fields with zero connection and zero one-form on the ball. -/
def zeroFields (G : Submonoid 𝔸) : Fields (bundle G) where
  connection :=
    { form := fun _ _ => 0
      smoothOn := fun i x₀ => by
        refine (contDiffOn_const (c := 0)).congr fun q _ => ?_
        ext v
        rfl
      mem_lieAlgebra := fun _ _ _ _ t => by simp
      form_eq_zero := fun _ _ _ => rfl
      compatible := fun i j x _ v => by
        simp [interiorBundle, bundle]
        rfl }
  higgs := 0

omit [CompleteSpace 𝔸] in
theorem connectionIn_higgsIn_zeroFields (φ : OpenPartialHomeomorph Ball (EuclideanHalfSpace 4))
    (i : (bundle G).ι) (z : Coord) :
    (zeroFields G).connectionIn φ i z = 0 ∧ (zeroFields G).higgsIn φ i z = 0 := by
  constructor <;> funext μ <;> simp only [Fields.connectionIn, Fields.higgsIn, component] <;>
    split_ifs <;> rfl

/-- At zero fields on the ball the linearisation is a bounded operator between the weighted
spaces, for every metric and weight. -/
theorem exists_isLinearisationOn_ball
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x))
    (lam : ℝ) (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)) :
    ∃ T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1),
      IsLinearisationOn g (zeroFields ⊤) T := by
  refine exists_isLinearisationOn_of_isEdgeElliptic (isEdgeElliptic_of_continuousOn
    (fun X _ Y _ => Submodule.subset_span (Gauge.mem_lieAlgebra_top _))
    fun φ _ i _ => ⟨0, 0, continuousOn_const, continuousOn_const, fun z _ _ => ?_⟩)
    (fun X _ Y _ => Submodule.subset_span (Gauge.mem_lieAlgebra_top _)) 𝒰 lam
  simp [connectionIn_higgsIn_zeroFields φ i z]

/-- On the ball there are elements that are not zero in both spaces, and there the zero operator
is not the linearisation at zero fields. -/
theorem exists_ne_zero_ball
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x)) :
    ∃ 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4),
      (∃ f : EdgeSobolev 𝒰 0, f ≠ 0) ∧ (∃ v : EdgeLebesgue 𝒰 (0 - 1), v ≠ 0) ∧
        ¬ IsLinearisationOn g (zeroFields ⊤) (0 : EdgeSobolev 𝒰 0 →L[ℝ] EdgeLebesgue 𝒰 (0 - 1)) := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, hbd, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  set 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4) :=
    ⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩
  have hspan : ∀ X : ℝ, X ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
    fun X => Submodule.subset_span (Gauge.mem_lieAlgebra_top X)
  let u : Coord → Fin 4 → ℝ := fun z => Pi.single 0 (b z)
  have hu : ContDiff ℝ ∞ u := contDiff_pi.2 fun ν => by
    rcases eq_or_ne ν 0 with rfl | hν
    · simpa [u] using hb
    · simpa [u, hν] using contDiff_const
  have hus : tsupport u ⊆ tsupport b :=
    tsupport_comp_subset (g := fun r : ℝ => (Pi.single 0 r : Fin 4 → ℝ)) (by simp) b
  have huc : HasCompactSupport u :=
    hbc.comp_left (g := fun r : ℝ => (Pi.single 0 r : Fin 4 → ℝ)) (by simp)
  obtain ⟨j, hm, hw, hj⟩ := exists_isWeightedForm_single 𝒰 0 0 hu huc (hus.trans hbs)
    (fun d hd z hz => hbd d hd z (hus hz)) fun z ν => hspan _
  have hp : ∀ c, MemLp (fun z => (j c z, (0 : OneJet ℝ))) 2 (volume.restrict (𝒰.region c)) :=
    fun c => memLp_prod_iff.2 ⟨hm c, MemLp.zero⟩
  let f : EdgeSobolev 𝒰 0 := ⟨fun c => (hp c).toLp _, fun c z => (j c z, 0),
    fun c => (hp c).coeFn_toLp, hw, Atlas.IsWeightedForm.zero⟩
  obtain ⟨χ, hχ, hχc, hχs, hne⟩ :=
    exists_integral_fderiv_mul_ne_zero hb hbc hbs (hb₀ ▸ one_ne_zero : b z₀ ≠ 0)
  have hder : ¬ ∀ᵐ z ∂volume.restrict (𝒰.region 0), fderiv ℝ b z (Pi.single 3 1) = 0 := fun h =>
    hne (integral_eq_zero_of_ae (h.mono fun z hz => by simp [hz]))
  refine ⟨𝒰, ⟨f, fun hf => hder ?_⟩, ?_, fun hT => hder ?_⟩
  · filter_upwards [(hp 0).coeFn_toLp, Lp.coeFn_zero (OneJet ℝ × OneJet ℝ) 2
      (volume.restrict (𝒰.region 0)), ae_restrict_mem (𝒰.isOpen_region 0).measurableSet]
      with z hz hz' hzr
    have h0 : (hp 0).toLp _ = 0 := congrArg (fun F : EdgeSobolev 𝒰 0 => F.1 0) hf
    rw [h0, hz', hj] at hz
    have hy : z 3 ≠ 0 := (show (0 : ℝ) < z 3 from hzr.2).ne'
    simpa [jet, u, hy] using congrArg (fun J : OneJet ℝ × OneJet ℝ => J.1.2 3 0) hz.symm
  · let v : Coord → Target ℝ := fun z => (0, b z, 0)
    obtain ⟨e, he⟩ := exists_rep_of_continuous 𝒰 (0 - 1) 0 (v := v)
      (continuous_const.prodMk (hb.continuous.prodMk continuous_const))
      (hbc.comp_left (g := fun r : ℝ => ((0, r, 0) : Target ℝ)) rfl)
      ((tsupport_comp_subset (g := fun r : ℝ => ((0, r, 0) : Target ℝ)) rfl b).trans hbs)
      (fun d hd z hz => hbd d hd z
        (tsupport_comp_subset (g := fun r : ℝ => ((0, r, 0) : Target ℝ)) rfl b hz))
      fun z => ⟨fun μ ν => ⟨by simp [v], hspan _⟩, hspan _, hspan _⟩
    refine ⟨e, fun he0 => ?_⟩
    have hb0 : ∀ᵐ z ∂volume.restrict (𝒰.region 0), b z = 0 := by
      filter_upwards [he, Lp.coeFn_zero (Target ℝ) 2 (volume.restrict (𝒰.region 0))] with z hz hz'
      have h0 : e.1 0 = 0 := congrArg (fun F : EdgeLebesgue 𝒰 (0 - 1) => F.1 0) he0
      rw [EdgeLebesgue.rep, h0, hz'] at hz
      exact (congrArg (fun J : Target ℝ => J.2.1) hz).symm
    have heq := Measure.eqOn_of_ae_eq hb0 hb.continuous.continuousOn continuousOn_const
      (by rw [(𝒰.isOpen_region 0).interior_eq]; exact subset_closure)
      (hbs (subset_tsupport b (by rw [Function.mem_support, hb₀]; exact one_ne_zero)))
    simp [hb₀] at heq
  · filter_upwards [hT f 0, (hp 0).coeFn_toLp, Lp.coeFn_zero (Target ℝ) 2
      (volume.restrict (𝒰.region 0)), ae_restrict_mem (𝒰.isOpen_region 0).measurableSet]
      with z hz hz' hz0 hzr
    rw [show EdgeSobolev.rep f 0 z = _ from hz', hj] at hz
    have hL : (0 : Target ℝ) = _ := hz0.symm.trans hz
    have h30 := congrArg (fun J : Target ℝ => J.1 3 0) hL
    have hy : z 3 ≠ 0 := (show (0 : ℝ) < z 3 from hzr.2).ne'
    simpa [unweight, linearization, jetLinearization, starTwo, jet, u, hy,
      Real.rpow_neg_one,
      connectionIn_higgsIn_zeroFields] using h30.symm

/-! ### Values in the Lie algebra -/

/-- For the trivial group there are no adjoint one-forms and no values but zero. -/
theorem subsingleton_of_trivialGroup {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W (⊥ : Submonoid 𝔸)}
    (𝒰 : Atlas P o) (lam : ℝ) :
    Subsingleton (EdgeSobolev 𝒰 lam) ∧ Subsingleton (EdgeLebesgue 𝒰 lam) :=
  ⟨subsingleton_edgeSobolev_bot, subsingleton_edgeLebesgue_bot⟩

open scoped Matrix.Norms.L2Operator Matrix in
/-- On the closed four-ball with the group `SU(2)`, a bump times a matrix `X` is a component of an
element exactly when `X` is traceless and skew-Hermitian. -/
theorem exists_edgeSobolev_specialUnitary_iff :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c : Fin 𝒰.size) (b : Coord → ℝ),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ 𝒰.region c ∧
        (∀ d, d ≠ c → ∀ z ∈ tsupport b, param (𝒰.chart c) z ∉ 𝒰.core d) ∧
        ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (∃ f : EdgeSobolev 𝒰 0,
          ∀ᵐ z ∂volume.restrict (𝒰.region c), (f.rep c z).1.1 = Pi.single 0 (b z • X)) ↔
            Xᴴ = -X ∧ X.trace = 0 := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, hbd, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (Manifold.ClosedBall.orientation 4)
  set 𝒰 : Atlas (bundle (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (Manifold.ClosedBall.orientation 4) := ⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, (0 : Fin (n + 1)), b, hb, hbc, hbs, hbd,
    fun X => ⟨fun ⟨f, hf⟩ => ?_, fun hX => ?_⟩⟩
  · obtain ⟨j, hj, h, -⟩ := f.2
    by_contra hX
    have hz : ∀ᵐ z ∂volume.restrict (𝒰.region (0 : Fin (n + 1))), b z = 0 := by
      filter_upwards [hf, hj (0 : Fin (n + 1)), h.1 (0 : Fin (n + 1))] with z e1 e2 e3
      have e := e3.1 0
      rw [Gauge.span_lieAlgebra_specialUnitaryGroup_two, ← e2,
        show (f.1 (0 : Fin (n + 1)) z).1.1 = _ from e1, Pi.single_eq_same] at e
      exact by_contra fun hbz => hX ((SU2Rep.su2.smul_mem_iff hbz).1 e)
    have heq := Measure.eqOn_of_ae_eq hz hb.continuous.continuousOn continuousOn_const
      (by rw [(𝒰.isOpen_region _).interior_eq]; exact subset_closure)
      (hbs (subset_tsupport b (by rw [Function.mem_support, hb₀]; exact one_ne_zero)))
    simp [hb₀] at heq
  · have hu : ContDiff ℝ ∞ fun v => (Pi.single 0 (b v • X) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) :=
      contDiff_pi.2 fun ν => by
        rcases eq_or_ne ν 0 with rfl | hν
        · simp only [Pi.single_eq_same]
          exact hb.smul contDiff_const
        · simpa [hν] using contDiff_const
    let s : ℝ → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun r => Pi.single 0 (r • X)
    have hs : s 0 = 0 := by simp [s]
    have hus := tsupport_comp_subset hs b
    obtain ⟨f, hf⟩ := exists_rep_single 𝒰 0 (0 : Fin (n + 1)) hu (hbc.comp_left hs)
      (hus.trans hbs) (fun d hd z hz => hbd d hd z (hus hz)) fun z ν => by
        rw [Gauge.span_lieAlgebra_specialUnitaryGroup_two]
        rcases eq_or_ne ν 0 with rfl | hν
        · simpa using SU2Rep.su2.smul_mem (b z) hX
        · simp [hν]
    exact ⟨f, hf.mono fun z hz => congrArg (fun J => J.1.1) hz⟩

/-! ### The boundary -/

/-- An atlas of the ball with a bump at a boundary point that one chart only sees. -/
theorem exists_atlas_boundary :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (b : Coord → ℝ) (z₀ : Coord),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
        (∀ d, d ≠ c → ∀ z ∈ tsupport b, 0 < z 3 → param (𝒰.chart c) z ∉ 𝒰.core d) ∧
        z₀ 3 = 0 ∧ ∃ U, IsOpen U ∧ z₀ ∈ U ∧ U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
          ∀ z ∈ U, b z = 1 ∧ fderiv ℝ b z = 0 := by
  have := nonempty_ball
  obtain ⟨x, hx⟩ : ∃ x : Ball, x ∈ (𝓡∂ 4).boundary Ball :=
    ⟨Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp), by
      rw [Manifold.ClosedBall.boundary_eq]
      exact show ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 by simp⟩
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, z₀, hb, hbc, hbs, hbd, -, -, hz₀, hb₁⟩ :=
    BoundaryPower.exists_chartCover_boundary (bundle (⊤ : Submonoid ℝ))
      (Manifold.ClosedBall.orientation 4) hx
  obtain ⟨U, hU1, hUo, hUz⟩ := eventually_nhds_iff.1 hb₁
  refine ⟨⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩, (0 : Fin (n + 1)), b, z₀, hb, hbc, hbs, hbd,
    hz₀, U, hUo, hUz, fun z hz => hbs ⟨subset_tsupport b ?_, hz.2⟩, fun z hz => ⟨hU1 z hz, ?_⟩⟩
  · rw [Function.mem_support, hU1 z hz.1]
    exact one_ne_zero
  · have he : b =ᶠ[𝓝 z] fun _ => (1 : ℝ) := eventually_of_mem (hUo.mem_nhds hz) hU1
    rw [he.fderiv_eq, fderiv_fun_const]
    rfl

/-- **The marginal exponent of `y^λ H¹₀`.**  On some compact manifold a form equal to `y^a dx⁰`
near a boundary point lies in `y^λ H¹₀` exactly for `λ - 1/2 < a`. -/
theorem exists_edgeSobolev_power_iff :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c : Fin 𝒰.size) (b : Coord → ℝ)
      (z₀ : Coord), z₀ 3 = 0 ∧ b =ᶠ[𝓝 z₀] 1 ∧
      (∀ᶠ z in 𝓝 z₀, 0 < z 3 → z ∈ 𝒰.region c) ∧ ∀ lam a : ℝ,
        (∃ f : EdgeSobolev 𝒰 lam, ∀ᵐ z ∂volume.restrict (𝒰.region c),
          (unweight lam (z 3) (f.rep c z).1).1 = Pi.single 0 (z 3 ^ a * b z)) ↔
        lam - 1 / 2 < a := by
  obtain ⟨𝒰, c, b, z₀, hb, hbc, hs, hd, hz₀, U, hU, hUz, hUr, hU1⟩ := exists_atlas_boundary
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c, b, z₀, hz₀,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz => (hU1 z hz).1,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz hy => hUr ⟨hz, hy⟩,
    fun lam a => ⟨?_, fun ha => ?_⟩⟩
  · rintro ⟨f, hf⟩
    have hS : MeasurableSet (U ∩ {z : Coord | 0 < z 3}) :=
      (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet
    have hm := memLp_pi_iff.1 (memLp_prod_iff.1 (memLp_prod_iff.1 (Lp.memLp (f.1 c))).1).1 0
    have hp : MemLp (fun z : Coord => z 3 ^ (a - lam)) 2
        (volume.restrict (U ∩ {z | 0 < z 3})) := by
      refine (hm.mono_measure (Measure.restrict_mono hUr le_rfl)).ae_eq ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr hf, ae_restrict_mem hS]
        with z hz hzU
      have hy : z 3 ^ lam ≠ 0 := (Real.rpow_pos_of_pos hzU.2 lam).ne'
      have h0 := congrFun hz 0
      simp only [unweight, Pi.smul_apply, Pi.single_eq_same, (hU1 z hzU.1).1, smul_eq_mul,
        mul_one] at h0
      rw [Real.rpow_sub hzU.2, eq_div_iff hy, mul_comm]
      exact h0
    have := BoundaryPower.neg_half_lt_of_memLp hz₀ (hU.mem_nhds hUz) Subset.rfl hp
    linarith
  · obtain ⟨j, hm, hw, hj, -⟩ := exists_isWeightedForm_power 𝒰 lam c hb hbc hs hd
      (Submodule.subset_span (Gauge.mem_lieAlgebra_top (1 : ℝ)))
      (show -(1 / 2) < a - lam by linarith)
    have hp : ∀ c, MemLp (fun z => (j c z, (0 : OneJet ℝ))) 2 (volume.restrict (𝒰.region c)) :=
      fun c => memLp_prod_iff.2 ⟨hm c, MemLp.zero⟩
    obtain ⟨f, hf⟩ : ∃ f : EdgeSobolev 𝒰 lam,
        f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => (j c z, 0) :=
      ⟨⟨fun c => (hp c).toLp _, fun c z => (j c z, 0), fun c => (hp c).coeFn_toLp, hw,
        Atlas.IsWeightedForm.zero⟩, (hp c).coeFn_toLp⟩
    refine ⟨f, ?_⟩
    filter_upwards [hf, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
    rw [hz, hj]
    funext ν
    rcases eq_or_ne ν 0 with rfl | hν
    · simp only [unweight, jet, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ← mul_assoc,
        ← Real.rpow_add (show 0 < z 3 from hzr.2), add_sub_cancel]
    · simp [unweight, jet, hν]

/-- **The marginal exponent of `y^λ L²`.**  On some compact manifold a scalar value equal to `y^a`
near a boundary point lies in `y^λ L²` exactly for `λ - 1/2 < a`. -/
theorem exists_edgeLebesgue_power_iff :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c : Fin 𝒰.size) (b : Coord → ℝ)
      (z₀ : Coord), z₀ 3 = 0 ∧ b =ᶠ[𝓝 z₀] 1 ∧
      (∀ᶠ z in 𝓝 z₀, 0 < z 3 → z ∈ 𝒰.region c) ∧ ∀ lam a : ℝ,
        (∃ e : EdgeLebesgue 𝒰 lam, ∀ᵐ z ∂volume.restrict (𝒰.region c),
          z 3 ^ lam * (e.rep c z).2.1 = z 3 ^ a * b z) ↔
        lam - 1 / 2 < a := by
  classical
  obtain ⟨𝒰, c, b, z₀, hb, hbc, hs, hd, hz₀, U, hU, hUz, hUr, hU1⟩ := exists_atlas_boundary
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c, b, z₀, hz₀,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz => (hU1 z hz).1,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz hy => hUr ⟨hz, hy⟩,
    fun lam a => ⟨?_, fun ha => ?_⟩⟩
  · rintro ⟨e, he⟩
    have hS : MeasurableSet (U ∩ {z : Coord | 0 < z 3}) :=
      (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet
    have hm := (memLp_prod_iff.1 (memLp_prod_iff.1 (Lp.memLp (e.1 c))).2).1
    have hp : MemLp (fun z : Coord => z 3 ^ (a - lam)) 2
        (volume.restrict (U ∩ {z | 0 < z 3})) := by
      refine (hm.mono_measure (Measure.restrict_mono hUr le_rfl)).ae_eq ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr he, ae_restrict_mem hS]
        with z hz hzU
      rw [(hU1 z hzU.1).1, mul_one] at hz
      rw [Real.rpow_sub hzU.2, eq_div_iff (Real.rpow_pos_of_pos hzU.2 lam).ne', mul_comm]
      exact hz
    have := BoundaryPower.neg_half_lt_of_memLp hz₀ (hU.mem_nhds hUz) Subset.rfl hp
    linarith
  · set w : Fin 𝒰.size → Coord → Target ℝ := fun d z =>
      if d = c then z 3 ^ (a - lam) • ((0, b z, 0) : Target ℝ) else 0 with hw
    have hm : ∀ d, MemLp (w d) 2 (volume.restrict (𝒰.region d)) := fun d => by
      simp only [hw]
      split_ifs
      · exact BoundaryPower.memLp_rpow_smul (F := fun z => ((0, b z, 0) : Target ℝ))
          (continuous_const.prodMk (hb.continuous.prodMk continuous_const))
          (hbc.comp_left (g := fun r : ℝ => ((0, r, 0) : Target ℝ)) rfl)
          (𝒰.isOpen_region d).measurableSet (fun z hz => hz.2) (by linarith)
      · exact MemLp.zero
    have hspan : ∀ r : ℝ, r ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
      fun r => Submodule.subset_span (Gauge.mem_lieAlgebra_top r)
    suffices hv : 𝒰.IsWeightedValue lam w by
      obtain ⟨e, he⟩ : ∃ e : EdgeLebesgue 𝒰 lam, e.rep c =ᵐ[volume.restrict (𝒰.region c)] w c :=
        ⟨⟨fun d => (hm d).toLp _, w, fun d => (hm d).coeFn_toLp, hv⟩, (hm c).coeFn_toLp⟩
      refine ⟨e, ?_⟩
      filter_upwards [he, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
      rw [hz]
      simp only [hw, if_true, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, ← mul_assoc,
        ← Real.rpow_add (show 0 < z 3 from hzr.2), add_sub_cancel]
    refine ⟨fun d => Eventually.of_forall fun z => ⟨fun μ ν => ⟨?_, hspan _⟩, hspan _, hspan _⟩,
      fun c' d => ?_⟩
    · simp only [hw]
      split_ifs <;> simp
    · filter_upwards [ae_restrict_mem (𝒰.isOpen_region c').measurableSet] with z hz hzd
      have hzo : z ∈ 𝒰.overlap c' d := ⟨hz, hzd⟩
      by_cases hcd : c' = d
      · subst hcd
        have hev : 𝒰.change c' c' =ᶠ[𝓝 z] id := by
          filter_upwards [(𝒰.isOpen_region c').mem_nhds hz] with y hy using coords_param hy.1.1
        simp only [Atlas.jacobian, hev.eq_of_nhds, hev.fderiv_eq, fderiv_id, Atlas.carry,
          ContinuousLinearMap.id_apply, id_eq]
        simp [bundle, Pi.single_apply]
      · have hz0 : ∀ (k : Fin 𝒰.size) (y : Coord), (k = c → y ∈ tsupport b → False) →
            w k y = 0 := fun k y h => by
          simp only [hw]
          split_ifs with hk
          · simp [image_eq_zero_of_notMem_tsupport (h hk)]
          · rfl
        rw [hz0 c' z fun hk hh => hd d (fun hd' => hcd (hk.trans hd'.symm)) z hh hz.2 (hk ▸ hzd),
          hz0 d _ fun hk hh => hd c' (fun hc' => hcd (hc'.trans hk.symm)) _ hh
            (𝒰.change_mem_region hzo).2 (by subst hk; rw [𝒰.param_change hzo]; exact hz.1.2)]
        simp [Atlas.carry_zero]

/-- **The weight drops by one.**  On some manifold the linearisation `T` at some fields takes a form
`y^a dx⁰` in `y^λ H¹₀` to the value with component `a y^{a-1}` near a boundary point; that value is
in `y^{λ-1} L²` and, for `a ≤ λ + 1/2`, would not be in `y^λ L²`. -/
theorem exists_linearisation_power :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (F : Fields P) (𝒰 : Atlas P o) (c : Fin 𝒰.size) (U : Set Coord),
      IsOpen U ∧ (∃ z₀ ∈ U, z₀ 3 = 0) ∧ U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
      ∀ lam a : ℝ, lam - 1 / 2 < a →
        ∃ (T : EdgeSobolev 𝒰 lam →L[ℝ] EdgeLebesgue 𝒰 (lam - 1)) (f : EdgeSobolev 𝒰 lam),
          IsLinearisationOn g F T ∧
            ∀ᵐ z ∂volume.restrict (U ∩ {z : Coord | 0 < z 3}),
              f.rep c z = (((Pi.single 0 (z 3 ^ (a - lam)), fun μ =>
                Pi.single 0 ((if μ = 3 then a - lam else 0) * z 3 ^ (a - lam))) : OneJet ℝ), 0) ∧
              (unweight lam (z 3) (f.rep c z).1).1 = Pi.single 0 (z 3 ^ a) ∧
              z 3 ^ (lam - 1) * ((T f).rep c z).1 3 0 = a * z 3 ^ (a - 1) := by
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
    (I := 𝓡∂ 4) (M := Ball)
  obtain ⟨𝒰, c, b, z₀, hb, hbc, hs, hd, hz₀, U, hU, hUz, hUr, hU1⟩ := exists_atlas_boundary
  refine ⟨_, _, _, inferInstance, _, _, g, zeroFields ⊤, 𝒰, c, U, hU, ⟨z₀, hUz, hz₀⟩, hUr,
    fun lam a ha => ?_⟩
  obtain ⟨T, hT⟩ := exists_isLinearisationOn_ball g lam 𝒰
  obtain ⟨j, hm, hw, hj, -⟩ := exists_isWeightedForm_power 𝒰 lam c hb hbc hs hd
    (Submodule.subset_span (Gauge.mem_lieAlgebra_top (1 : ℝ)))
    (show -(1 / 2) < a - lam by linarith)
  have hp : ∀ c, MemLp (fun z => (j c z, (0 : OneJet ℝ))) 2 (volume.restrict (𝒰.region c)) :=
    fun c => memLp_prod_iff.2 ⟨hm c, MemLp.zero⟩
  obtain ⟨f, hf⟩ : ∃ f : EdgeSobolev 𝒰 lam,
      f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => (j c z, 0) :=
    ⟨⟨fun c => (hp c).toLp _, fun c z => (j c z, 0), fun c => (hp c).coeFn_toLp, hw,
      Atlas.IsWeightedForm.zero⟩, (hp c).coeFn_toLp⟩
  refine ⟨T, f, hT, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr hf,
    ae_restrict_of_ae_restrict_of_subset hUr (hT f c),
    ae_restrict_mem (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet]
    with z hz hzT hzU
  have hy : 0 < z 3 := hzU.2
  obtain ⟨hb1, hb0⟩ := hU1 z hzU.1
  have hrep := hz
  simp only [hj] at hrep
  rw [BoundaryPower.edgeJet_power (hb.differentiable (by simp)) _ _ _ hy, hb1, hb0] at hrep
  rw [hrep] at hzT ⊢
  refine ⟨?_, ?_, ?_⟩
  · refine Prod.ext (Prod.ext ?_ (funext fun μ => ?_)) rfl
    · funext ν
      rcases eq_or_ne ν 0 with rfl | hν <;> simp [*]
    · funext ν
      rcases eq_or_ne ν 0 with rfl | hν <;> simp [*, mul_comm]
  · funext ν
    rcases eq_or_ne ν 0 with rfl | hν
    · simp [unweight, ← Real.rpow_add hy]
    · simp [unweight, hν]
  · rw [hzT]
    simp [unweight, linearization, jetLinearization, starTwo, connectionIn_higgsIn_zeroFields]
    have e1 : z 3 ^ (lam - 1) * z 3 ^ (1 - lam) = 1 := by
      rw [← Real.rpow_add hy]; norm_num
    have e2 : z 3 ^ (lam - 1) * z 3 ^ (a - lam) = z 3 ^ (a - 1) := by
      rw [← Real.rpow_add hy]; ring_nf
    linear_combination (z 3 ^ (lam - 1) * z 3 ^ (a - lam) * a) * e1 + a * e2

/-- The star of `dx³ ∧ dx⁰` has a component along `dx¹ ∧ dx²`, whatever the metric. -/
theorem starTwo_apply_ne_zero {g : Matrix (Fin 4) (Fin 4) ℝ} (hg : g.PosDef)
    {η : Fin 4 → Fin 4 → ℝ}
    (hη : ∀ κ l, η κ l = (if κ = 3 ∧ l = 0 then 1 else 0) - if l = 3 ∧ κ = 0 then 1 else 0) :
    starTwo g η 1 2 ≠ 0 := by
  have hm : 0 < g⁻¹ 0 0 * g⁻¹ 3 3 - g⁻¹ 0 3 * g⁻¹ 3 0 := by
    have h := (hg.inv.submatrix (e := ![0, 3]) (by decide)).det_pos
    rw [Matrix.det_fin_two] at h
    exact h
  obtain rfl := funext₂ hη
  simp only [starTwo, Fin.sum_univ_four, leviCivita_eq]
  simp
  refine ⟨(Real.sqrt_pos.2 hg.det_pos).ne', fun h0 => hm.ne' ?_⟩
  linear_combination (-1 / 2) * h0

/-- **The second component enters.**  On some manifold the linearisation at some fields takes a pair
`(0, ϕ)` to a value that is not zero. -/
theorem exists_linearisation_second_ne_zero :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (F : Fields P) (𝒰 : Atlas P o) (T : EdgeSobolev 𝒰 0 →L[ℝ] EdgeLebesgue 𝒰 (0 - 1))
      (f : EdgeSobolev 𝒰 0), IsLinearisationOn g F T ∧
        (∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), (f.rep c z).1 = 0) ∧ T f ≠ 0 := by
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
    (I := 𝓡∂ 4) (M := Ball)
  obtain ⟨𝒰, c, b, z₀, hb, hbc, hs, hd, hz₀, U, hU, hUz, hUr, hU1⟩ := exists_atlas_boundary
  obtain ⟨T, hT⟩ := exists_isLinearisationOn_ball g 0 𝒰
  obtain ⟨j, hm, hw, hj, -⟩ := exists_isWeightedForm_power 𝒰 0 c hb hbc hs hd
    (Submodule.subset_span (Gauge.mem_lieAlgebra_top (1 : ℝ)))
    (show -(1 / 2) < (1 : ℝ) by norm_num)
  have hp : ∀ c, MemLp (fun z => ((0 : OneJet ℝ), j c z)) 2 (volume.restrict (𝒰.region c)) :=
    fun c => memLp_prod_iff.2 ⟨MemLp.zero, hm c⟩
  obtain ⟨f, hf⟩ : ∃ f : EdgeSobolev 𝒰 0, ∀ c,
      f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => (0, j c z) :=
    ⟨⟨fun c => (hp c).toLp _, fun c z => (0, j c z), fun c => (hp c).coeFn_toLp,
      Atlas.IsWeightedForm.zero, hw⟩, fun c => (hp c).coeFn_toLp⟩
  refine ⟨_, _, _, inferInstance, _, _, g, zeroFields ⊤, 𝒰, T, f, hT,
    fun c => (hf c).mono fun z hz => by rw [hz], fun hTf => ?_⟩
  have hS : IsOpen (U ∩ {z : Coord | 0 < z 3}) :=
    hU.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hfalse : ∀ᵐ z ∂volume.restrict (U ∩ {z : Coord | 0 < z 3}), False := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr (hf c),
      ae_restrict_of_ae_restrict_of_subset hUr (hT f c),
      ae_restrict_of_ae_restrict_of_subset hUr (Lp.coeFn_zero (Target ℝ) 2
        (volume.restrict (𝒰.region c))), ae_restrict_mem hS.measurableSet] with z hz hzT hz0 hzU
    have hy : 0 < z 3 := hzU.2
    obtain ⟨hb1, hb0⟩ := hU1 z hzU.1
    simp only [hj] at hz
    rw [BoundaryPower.edgeJet_power (hb.differentiable (by simp)) _ _ _ hy, hb1, hb0] at hz
    have h0 : (T f).rep c z = 0 := by
      rw [hTf]
      exact hz0
    rw [h0, hz] at hzT
    have h12 := congrArg (fun t : Target ℝ => t.1 1 2) hzT
    have hpos := posDef_gram g (𝒰.isOrientedChart c) (hUr hzU).1.1
    simp [unweight, linearization, jetLinearization, connectionIn_higgsIn_zeroFields] at h12
    refine starTwo_apply_ne_zero hpos (fun κ l => ?_) (h12.resolve_left hy.ne')
    have e : ∀ r : ℝ, z 3 ^ (-1 : ℝ) * (z 3 * r) = r := fun r => by
      rw [Real.rpow_neg_one, inv_mul_cancel_left₀ hy.ne']
    rw [e, e]
    by_cases hl : l = 0 <;> by_cases hκ : κ = 0 <;> simp [hl, hκ]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hUz)
  have hne : (U ∩ {z : Coord | 0 < z 3}).Nonempty := by
    refine ⟨z₀ + Pi.single 3 (r / 2), hball ?_, by simp [hz₀, hr]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
      Real.norm_of_nonneg (half_pos hr).le]
    exact half_lt_self hr
  exact (hS.measure_pos volume hne).ne' (by simpa [ae_iff] using hfalse)

/-! ### Two charts that differ by a dilation -/

/-- An atlas of the ball with a bump seen by two charts only, the second chart being the first
followed by the dilation by two. -/
theorem exists_atlas_dilated :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c d : Fin 𝒰.size) (b : Coord → ℝ) (z₀ : Coord),
      c ≠ d ∧ 𝒰.core d = 𝒰.core c ∧ (𝒰.chart d).source = (𝒰.chart c).source ∧
        (∀ x, coords (𝒰.chart d) x = (2 : ℝ) • coords (𝒰.chart c) x) ∧
        ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ 𝒰.region c ∧ b z₀ = 1 ∧
        ∀ k, k ≠ c → k ≠ d → ∀ z ∈ tsupport b, param (𝒰.chart c) z ∉ 𝒰.core k := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, hbd, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  obtain ⟨ψ, hψ, hψs, hψc⟩ := DilatedChart.exists_dilatedChart (h1 0) (two_pos (α := ℝ))
  refine ⟨{ size := n + 2
            chart := Fin.cons ψ φ
            triv := Fin.cons (i 0) i
            core := Fin.cons (O 0) O
            isOrientedChart := Fin.cases hψ h1
            source_subset := Fin.cases (hψs.subset.trans (h2 0)) h2
            isOpen_core := Fin.cases (h3 0) h3
            isCompact_closure_core := Fin.cases (h4 0) h4
            closure_core_subset := Fin.cases ((h5 0).trans hψs.superset) h5
            exists_mem_core := fun x => (h6 x).imp' Fin.succ fun _ h => by simpa using h },
    ((0 : Fin (n + 1)).succ : Fin (n + 2)), (0 : Fin (n + 2)), b, z₀, Fin.succ_ne_zero _, rfl,
    hψs, hψc, hb, hbc, hbs, hb₀, fun k hkc hkd z hz => ?_⟩
  obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hkd
  exact hbd k (fun h => hkc (congrArg Fin.succ h)) z hz

/-- The coordinate changes between two charts of which the second is the first followed by the
dilation by two. -/
theorem change_of_dilated {W : Type} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ)} {o : Manifold.Orientation (𝓡∂ 4) W}
    {𝒰 : Atlas P o} {c d : Fin 𝒰.size}
    (hc : ∀ x, coords (𝒰.chart d) x = (2 : ℝ) • coords (𝒰.chart c) x) :
    (∀ z ∈ domain (𝒰.chart c), 𝒰.change c d z = (2 : ℝ) • z) ∧
      ∀ z ∈ domain (𝒰.chart d), 𝒰.change d c z = (2 : ℝ)⁻¹ • z := by
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · show coords (𝒰.chart d) (param (𝒰.chart c) z) = _
    rw [hc, coords_param hz]
  · show coords (𝒰.chart c) (param (𝒰.chart d) z) = _
    refine ((congrArg (fun v : Coord => (2 : ℝ)⁻¹ • v)
      ((coords_param hz).symm.trans (hc _))).trans ?_).symm
    simp [smul_smul]

/-- In two charts that differ by a dilation there is a value that is, in each, `y^{-λ}` times one
scalar. -/
theorem exists_edgeLebesgue_dilated :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c d : Fin 𝒰.size) (b : Coord → ℝ)
      (z₀ : Coord),
      𝒰.core d = 𝒰.core c ∧ (𝒰.chart d).source = (𝒰.chart c).source ∧
        (∀ x, coords (𝒰.chart d) x = (2 : ℝ) • coords (𝒰.chart c) x) ∧
        Continuous b ∧ tsupport b ⊆ 𝒰.region c ∧ b z₀ ≠ 0 ∧
        ∀ lam : ℝ, ∃ e : EdgeLebesgue 𝒰 lam,
          (∀ᵐ z ∂volume.restrict (𝒰.region c), z 3 ^ lam * (e.rep c z).2.1 = b z) ∧
          ∀ᵐ z ∂volume.restrict (𝒰.region d),
            z 3 ^ lam * (e.rep d z).2.1 = b ((2 : ℝ)⁻¹ • z) := by
  classical
  obtain ⟨𝒰, c, d, b, z₀, hcd, hO, hsrc, hco, hb, hbc, hbs, hb₀, hav⟩ := exists_atlas_dilated
  obtain ⟨hchange, hchange'⟩ := change_of_dilated hco
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c, d, b, z₀, hO, hsrc, hco, hb.continuous, hbs,
    hb₀ ▸ one_ne_zero, fun lam => ?_⟩
  have hspan : ∀ r : ℝ, r ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
    fun r => Submodule.subset_span (Gauge.mem_lieAlgebra_top r)
  let β : Ball → ℝ := fun x => if x ∈ (𝒰.chart c).source then b (coords (𝒰.chart c) x) else 0
  let v : Fin 𝒰.size → Coord → ℝ := fun k z =>
    if k = c then b z else if k = d then b ((2 : ℝ)⁻¹ • z) else 0
  have hv : ∀ k, ∀ z ∈ 𝒰.region k, v k z = β (param (𝒰.chart k) z) := fun k z hz => by
    have hs : param (𝒰.chart k) z ∈ (𝒰.chart k).source := param_mem_source hz.1.1
    by_cases hk : k = c
    · subst hk
      simp only [v, β, if_true, if_pos hs, coords_param hz.1.1]
    by_cases hk' : k = d
    · subst hk'
      have h2 : coords (𝒰.chart c) (param (𝒰.chart k) z) = (2 : ℝ)⁻¹ • z := hchange' z hz.1.1
      simp only [v, β, if_true, if_neg hk, if_pos (hsrc ▸ hs : _ ∈ (𝒰.chart c).source), h2]
    simp only [v, β, if_neg hk, if_neg hk']
    split_ifs with hx
    · refine (image_eq_zero_of_notMem_tsupport fun ht => hav k hk hk' _ ht ?_).symm
      rw [param_coords hx]
      exact hz.1.2
    · rfl
  have hbd : ∀ {f : Coord → ℝ}, Continuous f → HasCompactSupport f →
      tsupport f ⊆ {z | 0 < z 3} → ∀ k, MemLp (fun z => z 3 ^ (-lam) • ((0, f z, 0) : Target ℝ)) 2
        (volume.restrict (𝒰.region k)) := fun {f} hf hfc hfs k => by
    have h := memLp_mul_rpow hf hfc hfs (-lam) (𝒰.region k)
    refine memLp_prod_iff.2 ⟨?_, memLp_prod_iff.2 ⟨?_, ?_⟩⟩
    · simp
    · simpa [mul_comm] using h
    · simp
  set w : Fin 𝒰.size → Coord → Target ℝ := fun k z => z 3 ^ (-lam) • ((0, v k z, 0) : Target ℝ)
    with hw
  have hm : ∀ k, MemLp (w k) 2 (volume.restrict (𝒰.region k)) := fun k => by
    simp only [hw, v]
    split_ifs
    · exact hbd hb.continuous hbc (fun z hz => (hbs hz).2) k
    · refine hbd (f := fun z => b ((2 : ℝ)⁻¹ • z)) (hb.continuous.comp (continuous_const_smul _))
        (hbc.comp_homeomorph (Homeomorph.smulOfNeZero ((2 : ℝ)⁻¹) (by norm_num)))
        (fun z hz => ?_) k
      have h := (hbs (tsupport_comp_subset_preimage b (f := fun z : Coord => (2 : ℝ)⁻¹ • z)
        (continuous_const_smul _) hz)).2
      simpa using h
    · simp only [smul_zero, Prod.smul_mk]
      exact MemLp.zero
  suffices hval : 𝒰.IsWeightedValue lam w by
    obtain ⟨e, he⟩ : ∃ e : EdgeLebesgue 𝒰 lam,
        ∀ k, e.rep k =ᵐ[volume.restrict (𝒰.region k)] w k :=
      ⟨⟨fun k => (hm k).toLp _, w, fun k => (hm k).coeFn_toLp, hval⟩,
        fun k => (hm k).coeFn_toLp⟩
    refine ⟨e, ?_, ?_⟩
    · filter_upwards [he c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
      simp [hz, hw, v, ← mul_assoc, ← Real.rpow_add (show 0 < z 3 from hzr.2)]
    · filter_upwards [he d, ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z hz hzr
      simp [hz, hw, v, hcd.symm, ← mul_assoc, ← Real.rpow_add (show 0 < z 3 from hzr.2)]
  refine ⟨fun k => Eventually.of_forall fun z =>
    ⟨fun μ ν => ⟨by simp [hw], hspan _⟩, hspan _, hspan _⟩, fun k l => ?_⟩
  filter_upwards [ae_restrict_mem (𝒰.isOpen_region k).measurableSet] with z hz hzl
  have hzo : z ∈ 𝒰.overlap k l := ⟨hz, hzl⟩
  have hz' := 𝒰.change_mem_region hzo
  refine ⟨fun μ ν => by simp [hw, Atlas.carry], ?_, by simp [hw, Atlas.carry]⟩
  have hcarry : ∀ X, 𝒰.carry k l z X = X := fun X => by simp [Atlas.carry, bundle]
  rw [hcarry]
  simp only [hw, Prod.smul_snd, Prod.smul_fst, hv k z hz, hv l _ hz', 𝒰.param_change hzo,
    smul_eq_mul, ← mul_assoc,
    ← Real.rpow_add (show 0 < z 3 from hz.2),
    ← Real.rpow_add (show 0 < 𝒰.change k l z 3 from hz'.2), add_neg_cancel, Real.rpow_zero]

/-- In two charts that differ by a dilation by two the coefficient at `(0, 3)` of one two-form is
quartered: two-forms change with two factors of the Jacobian. -/
theorem exists_edgeLebesgue_dilated_twoForm :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c d : Fin 𝒰.size) (b : Coord → ℝ)
      (z₀ : Coord),
      𝒰.core d = 𝒰.core c ∧ (𝒰.chart d).source = (𝒰.chart c).source ∧
        (∀ x, coords (𝒰.chart d) x = (2 : ℝ) • coords (𝒰.chart c) x) ∧
        Continuous b ∧ tsupport b ⊆ 𝒰.region c ∧ b z₀ ≠ 0 ∧
        ∀ lam : ℝ, ∃ e : EdgeLebesgue 𝒰 lam,
          (∀ᵐ z ∂volume.restrict (𝒰.region c), z 3 ^ lam * (e.rep c z).1 0 3 = b z) ∧
          ∀ᵐ z ∂volume.restrict (𝒰.region d),
            z 3 ^ lam * (e.rep d z).1 0 3 = 4⁻¹ * b ((2 : ℝ)⁻¹ • z) := by
  classical
  obtain ⟨𝒰, c, d, b, z₀, hcd, hO, hsrc, hco, hb, hbc, hbs, hb₀, hav⟩ := exists_atlas_dilated
  obtain ⟨hchange, hchange'⟩ := change_of_dilated hco
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c, d, b, z₀, hO, hsrc, hco, hb.continuous, hbs,
    hb₀ ▸ one_ne_zero, fun lam => ?_⟩
  let s : Fin 𝒰.size → ℝ := fun k => if k = d then 2 else 1
  let v : Fin 𝒰.size → Coord → ℝ := fun k z =>
    if k = c ∨ k = d then (s k)⁻¹ ^ 2 * b ((s k)⁻¹ • z) else 0
  have hs0 : ∀ k, s k ≠ 0 := fun k => by simp only [s]; split_ifs <;> norm_num
  have hcc : ∀ k, k = c ∨ k = d → ∀ x, coords (𝒰.chart k) x = s k • coords (𝒰.chart c) x := by
    rintro k (rfl | rfl) x
    · simp [s, hcd]
    · simp [s, hco]
  have hsrc' : ∀ k, k = c ∨ k = d → (𝒰.chart k).source = (𝒰.chart c).source := by
    rintro k (rfl | rfl)
    exacts [rfl, hsrc]
  have hback : ∀ k, k = c ∨ k = d → ∀ z ∈ domain (𝒰.chart k),
      param (𝒰.chart c) ((s k)⁻¹ • z) = param (𝒰.chart k) z := fun k hk z hz => by
    have h := hcc k hk (param (𝒰.chart k) z)
    rw [coords_param hz] at h
    conv_lhs => rw [h, inv_smul_smul₀ (hs0 k)]
    exact param_coords (hsrc' k hk ▸ param_mem_source hz)
  have hzero : ∀ k l z, z ∈ 𝒰.overlap k l → v k z ≠ 0 →
      (k = c ∨ k = d) ∧ (l = c ∨ l = d) := fun k l z hz h => by
    have hk : k = c ∨ k = d := by_contra fun hk => h (if_neg hk)
    refine ⟨hk, by_contra fun hl => ?_⟩
    rw [not_or] at hl
    have hb' : b ((s k)⁻¹ • z) ≠ 0 := fun h0 => h (by simp [v, if_pos hk, h0])
    refine hav l hl.1 hl.2 _ (subset_tsupport b hb') ?_
    rw [hback k hk z hz.1.1.1]
    exact hz.2
  let E₀ : Fin 4 → Fin 4 → ℝ := fun μ ν =>
    (if μ = 0 ∧ ν = 3 then 1 else 0) - (if μ = 3 ∧ ν = 0 then 1 else 0)
  let E : ℝ →L[ℝ] Target ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight ((E₀, 0, 0) : Target ℝ)
  let w : Fin 𝒰.size → Coord → Target ℝ := fun k z => E (v k z * z 3 ^ (-lam))
  have hm : ∀ k, MemLp (w k) 2 (volume.restrict (𝒰.region k)) := fun k => by
    refine E.comp_memLp' ?_
    by_cases hk : k = c ∨ k = d
    · simp only [v, if_pos hk, mul_assoc]
      refine (memLp_mul_rpow (f := fun z => b ((s k)⁻¹ • z))
        (hb.continuous.comp (continuous_const_smul _))
        (hbc.comp_homeomorph (Homeomorph.smulOfNeZero (s k)⁻¹ (inv_ne_zero (hs0 k))))
        (fun z hz => ?_) (-lam) _).const_mul _
      have h := (hbs (tsupport_comp_subset_preimage b (f := fun z : Coord => (s k)⁻¹ • z)
        (continuous_const_smul _) hz)).2
      have hpos : (0 : ℝ) < (s k)⁻¹ := by simp only [s]; split_ifs <;> norm_num
      simpa [hpos] using h
    · simp [v, hk]
  suffices hval : 𝒰.IsWeightedValue lam w by
    obtain ⟨e, he⟩ : ∃ e : EdgeLebesgue 𝒰 lam,
        ∀ k, e.rep k =ᵐ[volume.restrict (𝒰.region k)] w k :=
      ⟨⟨fun k => (hm k).toLp _, w, fun k => (hm k).coeFn_toLp, hval⟩,
        fun k => (hm k).coeFn_toLp⟩
    refine ⟨e, ?_, ?_⟩
    · filter_upwards [he c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
      simp only [hz, w, E, E₀, v, s, hcd]
      simp [mul_left_comm (z 3 ^ lam), ← Real.rpow_add (show 0 < z 3 from hzr.2)]
    · filter_upwards [he d, ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z hz hzr
      simp only [hz, w, E, E₀, v, s]
      norm_num [mul_left_comm (z 3 ^ lam), ← Real.rpow_add (show 0 < z 3 from hzr.2),
        show (0 : Fin 4) ≠ 3 by decide]
  have hspan : ∀ r : ℝ, r ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
    fun r => Submodule.subset_span (Gauge.mem_lieAlgebra_top r)
  refine ⟨fun k => Eventually.of_forall fun z => ⟨fun μ ν => ⟨(by simp [w, E, E₀, and_comm]; ring),
    hspan _⟩, hspan _, hspan _⟩, fun k l => ?_⟩
  filter_upwards [ae_restrict_mem (𝒰.isOpen_region k).measurableSet] with z hz hzl
  have hzo : z ∈ 𝒰.overlap k l := ⟨hz, hzl⟩
  have hz' := 𝒰.change_mem_region hzo
  refine ⟨fun μ ν => ?_, by simp [w, E, Atlas.carry], by simp [w, E, Atlas.carry]⟩
  have hcarry : ∀ X, 𝒰.carry k l z X = X := fun X => by simp [Atlas.carry, bundle]
  have hnum : ∀ y : ℝ, 0 < y → ∀ r e : ℝ, y ^ lam * (r * y ^ (-lam) * e) = r * e :=
    fun y hy r e => by
      rw [mul_left_comm, ← mul_assoc, mul_assoc r, ← Real.rpow_add hy]
      simp
  simp only [hcarry, w, E, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    Prod.smul_mk, Pi.smul_apply, smul_eq_mul, hnum _ hz.2, hnum _ hz'.2]
  by_cases hu : v k z = 0 ∧ v l (𝒰.change k l z) = 0
  · simp [hu.1, hu.2]
  obtain ⟨hk, hl⟩ : (k = c ∨ k = d) ∧ (l = c ∨ l = d) := by
    rw [not_and_or] at hu
    rcases hu with hu | hu
    · exact hzero k l z hzo hu
    · refine (hzero l k _ ⟨hz', ?_⟩ hu).symm
      rw [mem_preimage, 𝒰.param_change hzo]
      exact hz.1.2
  have he : ∀ᶠ y in 𝓝 z, 𝒰.change k l y = (s l * (s k)⁻¹) • y := by
    filter_upwards [(𝒰.isOpen_region k).mem_nhds hz] with y hy
    have h := hcc k hk (param (𝒰.chart k) y)
    rw [coords_param hy.1.1] at h
    show coords (𝒰.chart l) (param (𝒰.chart k) y) = _
    conv_rhs => rw [h, smul_smul, mul_assoc, inv_mul_cancel₀ (hs0 k), mul_one]
    exact hcc l hl _
  have hf : fderiv ℝ (fun y : Coord => (s l * (s k)⁻¹) • y) z =
      (s l * (s k)⁻¹) • ContinuousLinearMap.id ℝ Coord :=
    ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (s l * (s k)⁻¹)).fderiv
  simp [Atlas.jacobian, Filter.EventuallyEq.fderiv_eq he, hf, Pi.single_apply]
  rw [he.self_of_nhds]
  simp only [v, if_pos hk, if_pos hl, smul_smul, ← mul_assoc, inv_mul_cancel₀ (hs0 l), one_mul]
  field_simp [hs0 k, hs0 l]

/-- In two charts that differ by a dilation there is an element that is, in each, `y^{-λ}` times the
components of one form, which are halved in the dilated chart. -/
theorem exists_edgeSobolev_dilated :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c d : Fin 𝒰.size) (b : Coord → ℝ)
      (z₀ : Coord),
      𝒰.core d = 𝒰.core c ∧ (𝒰.chart d).source = (𝒰.chart c).source ∧
        (∀ x, coords (𝒰.chart d) x = (2 : ℝ) • coords (𝒰.chart c) x) ∧
        Continuous b ∧ tsupport b ⊆ 𝒰.region c ∧ b z₀ ≠ 0 ∧
        ∀ lam : ℝ, ∃ f : EdgeSobolev 𝒰 lam,
          (∀ᵐ z ∂volume.restrict (𝒰.region c),
            z 3 ^ lam • (f.rep c z).1.1 = Pi.single 0 (b z)) ∧
          ∀ᵐ z ∂volume.restrict (𝒰.region d),
            z 3 ^ lam • (f.rep d z).1.1 = Pi.single 0 (2⁻¹ * b ((2 : ℝ)⁻¹ • z)) := by
  classical
  obtain ⟨𝒰, c, d, b, z₀, hcd, hO, hsrc, hco, hb, hbc, hbs, hb₀, hav⟩ := exists_atlas_dilated
  obtain ⟨hchange, hchange'⟩ := change_of_dilated hco
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c, d, b, z₀, hO, hsrc, hco, hb.continuous, hbs,
    hb₀ ▸ one_ne_zero, fun lam => ?_⟩
  let u : Fin 𝒰.size → Coord → ℝ := fun k z =>
    if k = c then b z else if k = d then 2⁻¹ * b ((2 : ℝ)⁻¹ • z) else 0
  let U : Fin 𝒰.size → Coord → Fin 4 → ℝ := fun k z => Pi.single 0 (z 3 ^ (-lam) * u k z)
  have hcompact : ∀ k, ContDiff ℝ ∞ (u k) ∧ HasCompactSupport (u k) ∧
      tsupport (u k) ⊆ {z | 0 < z 3} := fun k => by
    simp only [u]
    split_ifs
    · exact ⟨hb, hbc, fun z hz => (hbs hz).2⟩
    · refine ⟨contDiff_const.mul (hb.comp (contDiff_const_smul _)),
        (hbc.comp_homeomorph (Homeomorph.smulOfNeZero ((2 : ℝ)⁻¹) (by norm_num))).mul_left,
        fun z hz => ?_⟩
      have h := (hbs (tsupport_comp_subset_preimage b (f := fun z : Coord => (2 : ℝ)⁻¹ • z)
        (continuous_const_smul _) (tsupport_mul_subset_right hz))).2
      simpa using h
    · exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩
  have hU : ∀ k, ContDiff ℝ ∞ (U k) ∧ HasCompactSupport (U k) := fun k => by
    obtain ⟨h1, h2, h3⟩ := hcompact k
    have hs : ContDiff ℝ ∞ fun z : Coord => z 3 ^ (-lam) * u k z := by
      refine contDiff_iff_contDiffAt.2 fun z => ?_
      by_cases hz : z ∈ tsupport (u k)
      · exact ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.rpow_const_of_ne (h3 hz).ne').mul
          h1.contDiffAt
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
        simp [hy]
    refine ⟨contDiff_pi.2 fun ν => ?_, ?_⟩
    · rcases eq_or_ne ν 0 with rfl | hν
      · simpa [U] using hs
      · simpa [U, hν] using contDiff_const
    · exact (h2.mul_left (f := fun z : Coord => z 3 ^ (-lam))).comp_left
        (g := fun r : ℝ => (Pi.single 0 r : Fin 4 → ℝ)) (by simp)
  have hmem : ∀ k z ν, U k z ν ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
    fun k z ν => Submodule.subset_span (Gauge.mem_lieAlgebra_top _)
  have hm : ∀ k, MemLp (fun z => (((jet (U k) z).1, z 3 • (jet (U k) z).2) : OneJet ℝ)) 2
      (volume.restrict (𝒰.region k)) := fun k => by
    obtain ⟨h1, h2⟩ := hU k
    have hd1 : ∀ μ ν, Continuous fun z => fderiv ℝ (fun v => U k v ν) z (Pi.single μ 1) :=
      fun μ ν => ((contDiff_pi.1 h1 ν).continuous_fderiv (by simp)).clm_apply continuous_const
    have hct : Continuous fun z : Coord => (((jet (U k) z).1, z 3 • (jet (U k) z).2) : OneJet ℝ) :=
      h1.continuous.prodMk ((continuous_apply 3).smul
        (continuous_pi fun μ => continuous_pi fun ν => hd1 μ ν))
    refine (hct.memLp_of_hasCompactSupport ?_).restrict _
    refine HasCompactSupport.intro h2 fun z hz => ?_
    have h0 : U k =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    refine Prod.ext h0.eq_of_nhds (funext₂ fun μ ν => ?_)
    have : (fun v => U k v ν) =ᶠ[𝓝 z] 0 := h0.mono fun v hv => by simp [hv]
    simp [jet, this.fderiv_eq]
  have hzero : ∀ k, ∀ z ∈ 𝒰.region k, u k z ≠ 0 → k = c ∨ k = d := fun k z _ h => by
    by_contra hk
    push Not at hk
    simp [u, hk.1, hk.2] at h
  have hzero' : ∀ k l, ∀ z ∈ 𝒰.overlap k l, u k z ≠ 0 → l = c ∨ l = d := fun k l z hz h => by
    by_contra hl
    push Not at hl
    rcases hzero k z hz.1 h with rfl | rfl
    · exact hav l hl.1 hl.2 z (subset_tsupport b (by simpa [u] using h)) hz.2
    · have hb' : b ((2 : ℝ)⁻¹ • z) ≠ 0 := by simpa [u, hcd.symm] using h
      refine hav l hl.1 hl.2 _ (subset_tsupport b hb') ?_
      rw [← hchange' z hz.1.1.1]
      show param (𝒰.chart c) (coords (𝒰.chart c) (param (𝒰.chart k) z)) ∈ _
      rw [param_coords (hsrc ▸ param_mem_source hz.1.1.1)]
      exact hz.2
  obtain ⟨f, hf⟩ := exists_rep_of_contDiffOn 𝒰 lam (u := U)
    (fun k => ((hU k).1.of_le (by exact_mod_cast le_top)).contDiffOn) hm hmem
    (fun k z _ μ ν => fderiv_apply_mem (fun v => hmem k v ν) z _) fun k l z hz μ => by
    have hz' := 𝒰.change_mem_region hz
    have hnum : ∀ (y : ℝ), 0 < y → ∀ s : ℝ, y ^ lam * (y ^ (-lam) * s) = s := fun y hy s => by
      rw [← mul_assoc, ← Real.rpow_add hy, add_neg_cancel, Real.rpow_zero, one_mul]
    have hcarry : ∀ X, 𝒰.carry k l z X = X := fun X => by simp [Atlas.carry, bundle]
    simp only [U, hcarry, smul_eq_mul,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      hnum _ hz.1.2, hnum _ hz'.2]
    by_cases hu : u k z = 0 ∧ u l (𝒰.change k l z) = 0
    · simp [hu.1, hu.2]
    have hkl : (k = c ∨ k = d) ∧ (l = c ∨ l = d) := by
      rw [not_and_or] at hu
      rcases hu with hu | hu
      · exact ⟨hzero k z hz.1 hu, hzero' k l z hz hu⟩
      · refine ⟨hzero' l k _ ⟨hz', ?_⟩ hu, hzero l _ hz' hu⟩
        rw [mem_preimage, 𝒰.param_change hz]
        exact hz.1.1.2
    have hn := (𝒰.isOpen_region k).mem_nhds hz.1
    have hid : ∀ k' : Fin 𝒰.size, k' = k → 𝒰.change k k' =ᶠ[𝓝 z] id := fun k' h => by
      subst h
      filter_upwards [hn] with y hy using coords_param hy.1.1
    have hf : ∀ r : ℝ, fderiv ℝ (fun y : Coord => r • y) z = r • ContinuousLinearMap.id ℝ Coord :=
      fun r => ((hasFDerivAt_id z).const_smul r).fderiv
    rcases hkl with ⟨rfl | rfl, rfl | rfl⟩
    · simp [Atlas.jacobian, (hid l rfl).fderiv_eq, (hid l rfl).eq_of_nhds, Pi.single_apply, eq_comm]
    · have he : 𝒰.change k l =ᶠ[𝓝 z] fun y => (2 : ℝ) • y := by
        filter_upwards [hn] with y hy using hchange y hy.1.1
      simp only [Atlas.jacobian, he.fderiv_eq, he.eq_of_nhds, hf,
        Pi.smul_apply, smul_apply, ContinuousLinearMap.id_apply, u, if_true,
        if_neg hcd.symm, smul_smul]
      norm_num [Pi.single_apply, eq_comm]
      split_ifs <;> ring
    · have he : 𝒰.change k l =ᶠ[𝓝 z] fun y => (2 : ℝ)⁻¹ • y := by
        filter_upwards [hn] with y hy using hchange' y hy.1.1
      simp only [Atlas.jacobian, he.fderiv_eq, he.eq_of_nhds, hf,
        Pi.smul_apply, smul_apply, ContinuousLinearMap.id_apply, u, if_true,
        if_neg hcd.symm]
      norm_num [Pi.single_apply, eq_comm]
    · simp [Atlas.jacobian, (hid l rfl).fderiv_eq, (hid l rfl).eq_of_nhds, Pi.single_apply, eq_comm]
  refine ⟨f, ?_, ?_⟩
  · filter_upwards [hf c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
    funext ν
    rcases eq_or_ne ν 0 with rfl | hν
    · simp [hz, jet, U, u, ← mul_assoc, ← Real.rpow_add (show 0 < z 3 from hzr.2)]
    · simp [hz, jet, U, hν]
  · filter_upwards [hf d, ae_restrict_mem (𝒰.isOpen_region d).measurableSet] with z hz hzr
    funext ν
    rcases eq_or_ne ν 0 with rfl | hν
    · simp [hz, jet, U, u, hcd.symm, ← mul_assoc, ← Real.rpow_add (show 0 < z 3 from hzr.2)]
    · simp [hz, jet, U, hν]

/-! ### The choice of trivialisation -/

/-- The product bundle on the closed four-ball with two trivialisations that differ by the constant
`g`. -/
def turnedBundle {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (g : 𝔸ˣ) :
    Gauge.MatrixBundle.{0} (𝓡∂ 4) Ball (⊤ : Submonoid 𝔸) where
  ι := Bool
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨true, trivial⟩
  transition i j _ := ↑((if i then 1 else g)⁻¹ * (if j then 1 else g))
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := trivial
  transition_self i _ _ := by rw [inv_mul_cancel, Units.val_one]
  transition_mul i j k _ _ := by rw [← Units.val_mul, mul_assoc, mul_inv_cancel_left]

/-- In two trivialisations that differ by the constant `g` a value has the components `b X` and
`b g⁻¹ X g`. -/
theorem exists_edgeLebesgue_turned {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (g : 𝔸ˣ)
    (X : 𝔸) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid 𝔸))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c d : Fin 𝒰.size) (b : Coord → ℝ)
      (e : EdgeLebesgue 𝒰 0),
      𝒰.chart d = 𝒰.chart c ∧ 𝒰.core d = 𝒰.core c ∧
        (∀ x, P.transition (𝒰.triv c) (𝒰.triv d) x = g) ∧
        Continuous b ∧ tsupport b ⊆ 𝒰.region c ∧ (∃ z, b z ≠ 0) ∧
        (∀ᵐ z ∂volume.restrict (𝒰.region c), (e.rep c z).2.1 = b z • X) ∧
        ∀ᵐ z ∂volume.restrict (𝒰.region d), (e.rep d z).2.1 = b z • (↑g⁻¹ * X * g) := by
  classical
  have := nonempty_ball
  obtain ⟨n, φ, -, O, h1, -, h3, h4, h5, h6, b, hb, hbc, hbs, hbd, z₀, hb₀⟩ :=
    exists_chartCover_bump (turnedBundle g) (Manifold.ClosedBall.orientation 4)
  let t : Fin (n + 2) → Bool := Fin.cons true fun _ => false
  set 𝒰 : Atlas (turnedBundle g) (Manifold.ClosedBall.orientation 4) :=
    { size := n + 2
      chart := Fin.cons (φ 0) φ
      triv := t
      core := Fin.cons (O 0) O
      isOrientedChart := Fin.cases (h1 0) h1
      source_subset := fun _ => subset_univ _
      isOpen_core := Fin.cases (h3 0) h3
      isCompact_closure_core := Fin.cases (h4 0) h4
      closure_core_subset := Fin.cases (h5 0) h5
      exists_mem_core := fun x => (h6 x).imp' Fin.succ fun _ h => by simpa using h }
  let u : Fin (n + 2) → 𝔸ˣ := fun k => if t k then 1 else g
  let Y : Fin (n + 2) → 𝔸 := fun k => ↑(u k)⁻¹ * X * u k
  let s : Fin (n + 2) → Prop := fun k => k = 0 ∨ k = 1
  have hs : ∀ k, s k → 𝒰.chart k = φ 0 ∧ 𝒰.core k = O 0 := by
    rintro k (rfl | rfl) <;> exact ⟨rfl, rfl⟩
  have hs' : ∀ k, ¬ s k → ∃ l, l ≠ 0 ∧ 𝒰.core k = O l := fun k hk => by
    obtain ⟨h0, h1⟩ := not_or.1 hk
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 h0
    exact ⟨l, fun hl => h1 (hl ▸ rfl), rfl⟩
  let v : Fin (n + 2) → Coord → Target 𝔸 := fun k z => (0, (if s k then b z else 0) • Y k, 0)
  have hm : ∀ k, MemLp (v k) 2 (volume.restrict (𝒰.region k)) := fun k => by
    by_cases hk : s k
    · have hv : v k = (fun r : ℝ => ((0, r • Y k, 0) : Target 𝔸)) ∘ b :=
        funext fun z => by simp only [v, if_pos hk, Function.comp_apply]
      have hc : Continuous fun r : ℝ => ((0, r • Y k, 0) : Target 𝔸) := by fun_prop
      rw [hv]
      exact ((hc.comp hb.continuous).memLp_of_hasCompactSupport
        (hbc.comp_left (by simp))).restrict _
    · have hv : v k = 0 := funext fun z => by simp [v, if_neg hk]
      rw [hv]
      exact MemLp.zero
  have hcarry : ∀ c d z (r : ℝ), 𝒰.carry c d z (r • Y d) = r • Y c := fun c d z r => by
    rw [Atlas.carry_smul]
    refine congrArg (r • ·) ?_
    show ↑((u c)⁻¹ * u d) * (↑(u d)⁻¹ * X * u d) * ↑((u d)⁻¹ * u c) = ↑(u c)⁻¹ * X * u c
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left]
  have hscal : ∀ c d, ∀ z ∈ 𝒰.region c, param (𝒰.chart c) z ∈ 𝒰.core d →
      (if s c then b z else 0) = if s d then b (𝒰.change c d z) else 0 := fun c d z hz hzd => by
    by_cases hc : s c <;> by_cases hd : s d
    · rw [if_pos hc, if_pos hd, Atlas.change, (hs d hd).1, ← (hs c hc).1, coords_param hz.1.1]
    · obtain ⟨l, hl, hO⟩ := hs' d hd
      rw [if_pos hc, if_neg hd]
      exact image_eq_zero_of_notMem_tsupport fun ht => hbd l hl z ht
        (hO ▸ (hs c hc).1 ▸ hzd)
    · obtain ⟨l, hl, hO⟩ := hs' c hc
      rw [if_neg hc, if_pos hd]
      refine (image_eq_zero_of_notMem_tsupport fun ht => hbd l hl _ ht ?_).symm
      rw [Atlas.change, (hs d hd).1, param_coords (h5 0 (subset_closure ((hs d hd).2 ▸ hzd)))]
      exact hO ▸ hz.1.2
    · rw [if_neg hc, if_neg hd]
  refine ⟨Ball, inferInstance, inferInstance, inferInstance, turnedBundle g, _, 𝒰, 0, 1, b,
    ⟨fun c => (hm c).toLp _, v, fun c => (hm c).coeFn_toLp,
      fun c => Eventually.of_forall fun z => ?_, fun c d => ?_⟩,
    rfl, rfl, fun x => ?_, hb.continuous, hbs, ⟨z₀, hb₀ ▸ one_ne_zero⟩, ?_, ?_⟩
  · exact ⟨fun μ ν => ⟨by simp [v], zero_mem _⟩,
      Submodule.subset_span (Gauge.mem_lieAlgebra_top _), zero_mem _⟩
  · filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzd
    simp only [Real.rpow_zero, one_smul, v, hcarry, hscal c d z hz hzd, Atlas.carry_zero,
      Pi.zero_apply, smul_zero, Finset.sum_const_zero, implies_true, and_self]
  · show ((1⁻¹ * g : 𝔸ˣ) : 𝔸) = g
    simp
  · refine (hm 0).coeFn_toLp.mono fun z hz => (congrArg (fun w : Target 𝔸 => w.2.1) hz).trans ?_
    simp [v, s, Y, u, t]
  · refine (hm 1).coeFn_toLp.mono fun z hz => (congrArg (fun w : Target 𝔸 => w.2.1) hz).trans ?_
    simp [v, s, Y, u, t]

/-! ### The choice of atlas -/

omit [CompleteSpace 𝔸] in
/-- Values over some of the charts of an atlas whose cores cover determine and give a value over
the atlas. -/
theorem exists_equiv_edgeLebesgue_restrict [FiniteDimensional ℝ 𝔸] {𝒰 𝒵 : Atlas P o}
    (σ : Fin 𝒰.size → Fin 𝒵.size) (hσ : ∀ i, 𝒵.chart (σ i) = 𝒰.chart i ∧
      𝒵.triv (σ i) = 𝒰.triv i ∧ 𝒵.core (σ i) = 𝒰.core i) (lam : ℝ) :
    ∃ e : EdgeLebesgue 𝒵 lam ≃L[ℝ] EdgeLebesgue 𝒰 lam, ∀ h i, (e h).rep i = h.rep (σ i) := by
  obtain ⟨n, ch, tr, co, p1, p2, p3, p4, p5, p6⟩ := 𝒰
  dsimp only at σ hσ ⊢
  obtain rfl : ch = fun i => 𝒵.chart (σ i) := funext fun i => (hσ i).1.symm
  obtain rfl : tr = fun i => 𝒵.triv (σ i) := funext fun i => (hσ i).2.1.symm
  obtain rfl : co = fun i => 𝒵.core (σ i) := funext fun i => (hσ i).2.2.symm
  have hbij := EdgeLebesgue.restrictCLM_bijective (𝒰 := 𝒵) lam σ p6
  exact ⟨ContinuousLinearEquiv.ofBijective (EdgeLebesgue.restrictCLM (𝒰 := 𝒵) lam σ p6)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), fun h i => rfl⟩

/-- Elements over some of the charts of an atlas whose cores cover determine and give an element
over the atlas. -/
theorem exists_equiv_edgeSobolev_restrict [T2Space W] [CompactSpace W] [FiniteDimensional ℝ 𝔸]
    {𝒰 𝒵 : Atlas P o} (σ : Fin 𝒰.size → Fin 𝒵.size) (hσ : ∀ i, 𝒵.chart (σ i) = 𝒰.chart i ∧
      𝒵.triv (σ i) = 𝒰.triv i ∧ 𝒵.core (σ i) = 𝒰.core i) (lam : ℝ) :
    ∃ e : EdgeSobolev 𝒵 lam ≃L[ℝ] EdgeSobolev 𝒰 lam, ∀ h i, (e h).rep i = h.rep (σ i) := by
  obtain ⟨n, ch, tr, co, p1, p2, p3, p4, p5, p6⟩ := 𝒰
  dsimp only at σ hσ ⊢
  obtain rfl : ch = fun i => 𝒵.chart (σ i) := funext fun i => (hσ i).1.symm
  obtain rfl : tr = fun i => 𝒵.triv (σ i) := funext fun i => (hσ i).2.1.symm
  obtain rfl : co = fun i => 𝒵.core (σ i) := funext fun i => (hσ i).2.2.symm
  have hbij := EdgeSobolev.restrictCLM_bijective (𝒰 := 𝒵) lam σ p6
  exact ⟨ContinuousLinearEquiv.ofBijective (EdgeSobolev.restrictCLM (𝒰 := 𝒵) lam σ p6)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), fun h i => rfl⟩

/-- **Independence of the atlas.**  The spaces `y^λ H¹₀` of two atlases are equivalent: there is an
element over the union of the atlases that restricts to `f` and to its image. -/
theorem exists_equiv_of_atlas [T2Space W] [CompactSpace W] [FiniteDimensional ℝ 𝔸]
    (𝒰 𝒱 : Atlas P o) (lam : ℝ) :
    ∃ (𝒵 : Atlas P o) (σ : Fin 𝒰.size → Fin 𝒵.size) (τ : Fin 𝒱.size → Fin 𝒵.size)
      (e : EdgeSobolev 𝒰 lam ≃L[ℝ] EdgeSobolev 𝒱 lam),
      (∀ i, 𝒵.chart (σ i) = 𝒰.chart i ∧ 𝒵.triv (σ i) = 𝒰.triv i ∧
        𝒵.core (σ i) = 𝒰.core i) ∧
      (∀ j, 𝒵.chart (τ j) = 𝒱.chart j ∧ 𝒵.triv (τ j) = 𝒱.triv j ∧
        𝒵.core (τ j) = 𝒱.core j) ∧
      ∀ f, ∃ h : EdgeSobolev 𝒵 lam,
        (∀ i, h.rep (σ i) = f.rep i) ∧ ∀ j, h.rep (τ j) = (e f).rep j := by
  have hl : ∀ i, (𝒰.merge 𝒱).chart (Fin.castAdd 𝒱.size i) = 𝒰.chart i ∧
      (𝒰.merge 𝒱).triv (Fin.castAdd 𝒱.size i) = 𝒰.triv i ∧
      (𝒰.merge 𝒱).core (Fin.castAdd 𝒱.size i) = 𝒰.core i := fun i => by simp [Atlas.merge]
  have hr : ∀ j, (𝒰.merge 𝒱).chart (Fin.natAdd 𝒰.size j) = 𝒱.chart j ∧
      (𝒰.merge 𝒱).triv (Fin.natAdd 𝒰.size j) = 𝒱.triv j ∧
      (𝒰.merge 𝒱).core (Fin.natAdd 𝒰.size j) = 𝒱.core j := fun j => by simp [Atlas.merge]
  obtain ⟨a, ha⟩ := exists_equiv_edgeSobolev_restrict (𝒰 := 𝒰) (𝒵 := 𝒰.merge 𝒱) _ hl lam
  obtain ⟨b, hb⟩ := exists_equiv_edgeSobolev_restrict (𝒰 := 𝒱) (𝒵 := 𝒰.merge 𝒱) _ hr lam
  exact ⟨𝒰.merge 𝒱, _, _, a.symm.trans b, hl, hr, fun f => ⟨a.symm f,
    fun i => by rw [← ha (a.symm f) i, a.apply_symm_apply], fun j => (hb (a.symm f) j).symm⟩⟩

omit [CompleteSpace 𝔸] in
/-- **Independence of the atlas.**  The spaces `y^λ L²` of two atlases are equivalent in the same
way. -/
theorem exists_equiv_edgeLebesgue_of_atlas [FiniteDimensional ℝ 𝔸] (𝒰 𝒱 : Atlas P o) (lam : ℝ) :
    ∃ (𝒵 : Atlas P o) (σ : Fin 𝒰.size → Fin 𝒵.size) (τ : Fin 𝒱.size → Fin 𝒵.size)
      (e : EdgeLebesgue 𝒰 lam ≃L[ℝ] EdgeLebesgue 𝒱 lam),
      (∀ i, 𝒵.chart (σ i) = 𝒰.chart i ∧ 𝒵.triv (σ i) = 𝒰.triv i ∧
        𝒵.core (σ i) = 𝒰.core i) ∧
      (∀ j, 𝒵.chart (τ j) = 𝒱.chart j ∧ 𝒵.triv (τ j) = 𝒱.triv j ∧
        𝒵.core (τ j) = 𝒱.core j) ∧
      ∀ f, ∃ h : EdgeLebesgue 𝒵 lam,
        (∀ i, h.rep (σ i) = f.rep i) ∧ ∀ j, h.rep (τ j) = (e f).rep j := by
  have hl : ∀ i, (𝒰.merge 𝒱).chart (Fin.castAdd 𝒱.size i) = 𝒰.chart i ∧
      (𝒰.merge 𝒱).triv (Fin.castAdd 𝒱.size i) = 𝒰.triv i ∧
      (𝒰.merge 𝒱).core (Fin.castAdd 𝒱.size i) = 𝒰.core i := fun i => by simp [Atlas.merge]
  have hr : ∀ j, (𝒰.merge 𝒱).chart (Fin.natAdd 𝒰.size j) = 𝒱.chart j ∧
      (𝒰.merge 𝒱).triv (Fin.natAdd 𝒰.size j) = 𝒱.triv j ∧
      (𝒰.merge 𝒱).core (Fin.natAdd 𝒰.size j) = 𝒱.core j := fun j => by simp [Atlas.merge]
  obtain ⟨a, ha⟩ := exists_equiv_edgeLebesgue_restrict (𝒰 := 𝒰) (𝒵 := 𝒰.merge 𝒱) _ hl lam
  obtain ⟨b, hb⟩ := exists_equiv_edgeLebesgue_restrict (𝒰 := 𝒱) (𝒵 := 𝒰.merge 𝒱) _ hr lam
  exact ⟨𝒰.merge 𝒱, _, _, a.symm.trans b, hl, hr, fun f => ⟨a.symm f,
    fun i => by rw [← ha (a.symm f) i, a.apply_symm_apply], fun j => (hb (a.symm f) j).symm⟩⟩

/-- On some manifold there is a bump whose weighted edge jet is an element. -/
theorem exists_edge_jet_element :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c : Fin 𝒰.size) (b : Coord → ℝ)
      (f : EdgeSobolev 𝒰 0),
      ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ 𝒰.region c ∧ (∃ z, b z ≠ 0) ∧
        f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z =>
          (((jet (fun v => Pi.single 0 (b v)) z).1, z 3 • (jet (fun v => Pi.single 0 (b v)) z).2),
            ((jet (fun v => Pi.single 0 (b v)) z).1,
              z 3 • (jet (fun v => Pi.single 0 (b v)) z).2)) := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, hbd, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  set 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4) :=
    ⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩
  have hu : ContDiff ℝ ∞ fun v => (Pi.single 0 (b v) : Fin 4 → ℝ) :=
    contDiff_pi.2 fun ν => by
      rcases eq_or_ne ν 0 with rfl | hν
      · simpa using hb
      · simpa [hν] using contDiff_const
  have hus : (tsupport fun v => (Pi.single 0 (b v) : Fin 4 → ℝ)) ⊆ tsupport b :=
    tsupport_comp_subset (g := fun r : ℝ => (Pi.single 0 r : Fin 4 → ℝ)) (by simp) b
  obtain ⟨f, hf⟩ := exists_rep_single 𝒰 0 0 hu
    (hbc.comp_left (g := fun r : ℝ => (Pi.single 0 r : Fin 4 → ℝ)) (by simp)) (hus.trans hbs)
    (fun d hd z hz => hbd d hd z (hus hz))
    fun z ν => Submodule.subset_span (Gauge.mem_lieAlgebra_top _)
  exact ⟨_, _, _, inferInstance, _, _, 𝒰, 0, b, f, hb, hbc, hbs,
    ⟨z₀, hb₀ ▸ one_ne_zero⟩, hf⟩

/-- On some manifold a continuous two-form that is not skew is the value of no element. -/
theorem exists_not_rep :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c : Fin 𝒰.size)
      (v : Coord → Target ℝ),
      Continuous v ∧ HasCompactSupport v ∧ tsupport v ⊆ 𝒰.region c ∧
        (∀ d, d ≠ c → ∀ z ∈ tsupport v, param (𝒰.chart c) z ∉ 𝒰.core d) ∧
        ∀ e : EdgeLebesgue 𝒰 (-1), ¬ e.rep c =ᵐ[volume.restrict (𝒰.region c)] v := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, hbd, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  set 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4) :=
    ⟨n + 1, φ, i, O, h1, h2, h3, h4, h5, h6⟩
  have hsub := tsupport_comp_subset (g := fun r : ℝ => ((fun _ _ => r, 0, 0) : Target ℝ)) rfl b
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, 0, fun z => (fun _ _ => b z, 0, 0),
    (continuous_pi fun _ => continuous_pi fun _ => hb.continuous).prodMk continuous_const,
    hbc.comp_left (g := fun r : ℝ => ((fun _ _ => r, 0, 0) : Target ℝ)) rfl, hsub.trans hbs,
    fun d hd z hz => hbd d hd z (hsub hz), fun e he => ?_⟩
  have hz : ∀ᵐ z ∂volume.restrict (𝒰.region 0), b z = 0 := by
    filter_upwards [he, rep_mem_equationValues 𝒰 (-1) e 0] with z hz hz'
    simpa [hz] using hz'.2 0
  have heq := Measure.eqOn_of_ae_eq hz hb.continuous.continuousOn continuousOn_const
    (by rw [(𝒰.isOpen_region 0).interior_eq]; exact subset_closure)
    (hbs (subset_tsupport b (by rw [Function.mem_support, hb₀]; exact one_ne_zero)))
  simp [hb₀] at heq

/-- On some manifold with two copies of a chart a bump in one copy and zero in the other is no
element: the components are related on overlaps. -/
theorem exists_not_rep_copy :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c d : Fin 𝒰.size) (b : Coord → ℝ),
      c ≠ d ∧ ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ⊆ 𝒰.region c ∧
        ∀ f : EdgeSobolev 𝒰 0, ¬ (f.rep d =ᵐ[volume.restrict (𝒰.region d)] 0 ∧
          f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z =>
            (((jet (fun v => Pi.single 0 (b v)) z).1,
              z 3 • (jet (fun v => Pi.single 0 (b v)) z).2),
              ((jet (fun v => Pi.single 0 (b v)) z).1,
                z 3 • (jet (fun v => Pi.single 0 (b v)) z).2))) := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, -, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  set 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4) :=
    { size := n + 2
      chart := Fin.cons (φ 0) φ
      triv := Fin.cons (i 0) i
      core := Fin.cons (O 0) O
      isOrientedChart := Fin.cases (h1 0) h1
      source_subset := Fin.cases (h2 0) h2
      isOpen_core := Fin.cases (h3 0) h3
      isCompact_closure_core := Fin.cases (h4 0) h4
      closure_core_subset := Fin.cases (h5 0) h5
      exists_mem_core := fun x => (h6 x).imp' Fin.succ fun _ h => by simpa using h }
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, (0 : Fin (n + 2)), ((0 : Fin (n + 1)).succ : Fin (n + 2)),
    b, (Fin.succ_ne_zero _).symm, hb, hbc, hbs, fun f ⟨hd, hc⟩ => ?_⟩
  have hR : 𝒰.region ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 𝒰.region (0 : Fin (n + 2)) := rfl
  rw [hR] at hd
  have hz : ∀ᵐ z ∂volume.restrict (𝒰.region (0 : Fin (n + 2))), b z = 0 := by
    filter_upwards [rep_eq_of_copy 𝒰 0 (c := (0 : Fin (n + 2)))
      (d := ((0 : Fin (n + 1)).succ : Fin (n + 2))) rfl rfl rfl f, hd, hc] with z hz hz1 hz2
    have h := congrFun hz.1 0
    rw [hz1, hz2] at h
    simpa [jet] using h
  have heq := Measure.eqOn_of_ae_eq hz hb.continuous.continuousOn continuousOn_const
    (by rw [(𝒰.isOpen_region _).interior_eq]; exact subset_closure)
    (hbs (subset_tsupport b (by rw [Function.mem_support, hb₀]; exact one_ne_zero)))
  simp [hb₀] at heq

/-- On some manifold with two copies of a chart a bump in one copy and zero in the other is no
value: the values are related on overlaps. -/
theorem exists_not_value_copy :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o) (c d : Fin 𝒰.size) (b : Coord → ℝ),
      c ≠ d ∧ Continuous b ∧ HasCompactSupport b ∧ tsupport b ⊆ 𝒰.region c ∧
        ∀ e : EdgeLebesgue 𝒰 (-1), ¬ (e.rep d =ᵐ[volume.restrict (𝒰.region d)] 0 ∧
          e.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => ((0, b z, 0) : Target ℝ)) := by
  have := nonempty_ball
  obtain ⟨n, φ, i, O, h1, h2, h3, h4, h5, h6, b, hb, hbc, hbs, -, z₀, hb₀⟩ :=
    exists_chartCover_bump (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)
  set 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4) :=
    { size := n + 2
      chart := Fin.cons (φ 0) φ
      triv := Fin.cons (i 0) i
      core := Fin.cons (O 0) O
      isOrientedChart := Fin.cases (h1 0) h1
      source_subset := Fin.cases (h2 0) h2
      isOpen_core := Fin.cases (h3 0) h3
      isCompact_closure_core := Fin.cases (h4 0) h4
      closure_core_subset := Fin.cases (h5 0) h5
      exists_mem_core := fun x => (h6 x).imp' Fin.succ fun _ h => by simpa using h }
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, (0 : Fin (n + 2)), ((0 : Fin (n + 1)).succ : Fin (n + 2)),
    b, (Fin.succ_ne_zero _).symm, hb.continuous, hbc, hbs, fun e ⟨hd, hc⟩ => ?_⟩
  have hR : 𝒰.region ((0 : Fin (n + 1)).succ : Fin (n + 2)) = 𝒰.region (0 : Fin (n + 2)) := rfl
  rw [hR] at hd
  have hz : ∀ᵐ z ∂volume.restrict (𝒰.region (0 : Fin (n + 2))), b z = 0 := by
    filter_upwards [rep_value_eq_of_copy 𝒰 (-1) (c := (0 : Fin (n + 2)))
      (d := ((0 : Fin (n + 1)).succ : Fin (n + 2))) rfl rfl rfl e, hd, hc] with z hz hz1 hz2
    rw [hz1, hz2] at hz
    exact congrArg (fun t : Target ℝ => t.2.1) hz
  have heq := Measure.eqOn_of_ae_eq hz hb.continuous.continuousOn continuousOn_const
    (by rw [(𝒰.isOpen_region _).interior_eq]; exact subset_closure)
    (hbs (subset_tsupport b (by rw [Function.mem_support, hb₀]; exact one_ne_zero)))
  simp [hb₀] at heq

/-- On some manifold the zero operator is no linearisation. -/
theorem exists_not_isLinearisationOn_zero :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (F : Fields P) (𝒰 : Atlas P o),
      ¬ IsLinearisationOn g F (0 : EdgeSobolev 𝒰 0 →L[ℝ] EdgeLebesgue 𝒰 (0 - 1)) := by
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
    (I := 𝓡∂ 4) (M := Ball)
  obtain ⟨𝒰, -, -, h⟩ := exists_ne_zero_ball g
  exact ⟨_, _, _, inferInstance, _, _, g, _, 𝒰, h⟩

end KapustinWitten.EdgeSobolevSanity

end
