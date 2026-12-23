/-
Powers of the normal coordinate near a boundary point, for the tests of the weighted spaces.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.StatementNotions.NahmPole.PowerIntegral
import Canon.Lemmas.Gauge.NahmPole.ChartCover
import Canon.Lemmas.Gauge.NahmPole.Overlap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Powers of `y` times a bump at a boundary point

A compact manifold has a cover in which a bump at a given boundary point is seen by one chart
only, and the edge jet of `y ^ q` times it is square integrable for `-1/2 < q`.

## Main results

* `KapustinWitten.BoundaryPower.exists_chartCover_boundary`: that cover.
* `KapustinWitten.BoundaryPower.memLp_edgeJet`: that integrability.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten.BoundaryPower

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A cover of a compact manifold by cores of oriented charts in which some bump, equal to one
near a given boundary point, is seen where `0 < y` by the first core only. -/
theorem exists_chartCover_boundary [T2Space W] [CompactSpace W]
    (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (o : Manifold.Orientation (𝓡∂ 4) W) {x : W}
    (hx : x ∈ (𝓡∂ 4).boundary W) :
    ∃ (n : ℕ) (chart : Fin (n + 1) → OpenPartialHomeomorph W (EuclideanHalfSpace 4))
      (triv : Fin (n + 1) → P.ι) (core : Fin (n + 1) → Set W),
      (∀ c, IsOrientedChart o (chart c)) ∧ (∀ c, (chart c).source ⊆ P.baseSet (triv c)) ∧
      (∀ c, IsOpen (core c)) ∧ (∀ c, IsCompact (closure (core c))) ∧
      (∀ c, closure (core c) ⊆ (chart c).source) ∧ (∀ x, ∃ c, x ∈ core c) ∧
      ∃ (b : Coord → ℝ) (z₀ : Coord), ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
        tsupport b ∩ {z | 0 < z 3} ⊆
          domain (chart 0) ∩ param (chart 0) ⁻¹' core 0 ∩ {z | 0 < z 3} ∧
        (∀ c, c ≠ 0 → ∀ z ∈ tsupport b, 0 < z 3 → param (chart 0) z ∉ core c) ∧
        z₀ ∈ domain (chart 0) ∧ param (chart 0) z₀ = x ∧ z₀ 3 = 0 ∧ b =ᶠ[𝓝 z₀] 1 := by
  choose φ i hφ hi O hO hxO hOc hOφ using fun y : W => exists_isOrientedChart_core P o y
  have hxs : x ∈ (φ x).source := hOφ x (subset_closure (hxO x))
  have hz₀ : coords (φ x) x ∈ domain (φ x) := coords_mem_domain hxs
  set z₀ := coords (φ x) x
  have hp : param (φ x) z₀ = x := param_coords hxs
  have h3 : z₀ 3 = 0 := by
    refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hz₀)
    have hi := (param_mem_interior_iff (hφ x).1 hz₀).2 h
    rw [hp] at hi
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hi hx
  obtain ⟨D, hD, hDeq⟩ := exists_isOpen_domain_eq (φ x)
  obtain ⟨V, hV, hzV, hVN⟩ := mem_nhdsWithin.1
    (((contMDiffOn_param (hφ x).1).continuousOn z₀ hz₀).preimage_mem_nhdsWithin
      ((hO x).mem_nhds (hp.symm ▸ hxO x)))
  have hz₀D : z₀ ∈ D := (hDeq ▸ hz₀ : _).1
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hV.inter hD).mem_nhds ⟨hzV, hz₀D⟩)
  let f : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hsup : tsupport f ⊆ V ∩ D := fun z hz => hball (by
    rw [f.tsupport_eq] at hz
    exact Metric.closedBall_subset_ball (half_lt_self hr) hz)
  have hdom : tsupport f ∩ {z | 0 ≤ z 3} ⊆ domain (φ x) ∩ param (φ x) ⁻¹' O x := fun z hz => by
    have hd : z ∈ domain (φ x) := by
      rw [hDeq]
      exact ⟨(hsup hz.1).2, hz.2⟩
    exact ⟨hd, hVN ⟨(hsup hz.1).1, hd⟩⟩
  have hL : IsCompact (param (φ x) '' (tsupport f ∩ {z | 0 ≤ z 3})) :=
    ((show IsCompact (tsupport f) from f.hasCompactSupport).inter_right
      (isClosed_le continuous_const (continuous_apply 3))).image_of_continuousOn
        ((contMDiffOn_param (hφ x).1).continuousOn.mono fun z hz => (hdom hz).1)
  set L := param (φ x) '' (tsupport f ∩ {z | 0 ≤ z 3}) with hLdef
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    fun y _ => mem_iUnion.2 ⟨y, hxO y⟩
  let e := t.equivFin.symm
  refine ⟨t.card, Fin.cons (φ x) fun k => φ (e k), Fin.cons (i x) fun k => i (e k),
    Fin.cons (O x) fun k => O (e k) \ L, Fin.cases (hφ x) fun k => hφ _,
    Fin.cases (hi x) fun k => hi _, Fin.cases (hO x) fun k => (hO _).sdiff hL.isClosed,
    Fin.cases (hOc x) fun k => (hOc _).of_isClosed_subset isClosed_closure
      (closure_mono sdiff_subset),
    Fin.cases (hOφ x) fun k => (closure_mono sdiff_subset).trans (hOφ _), fun y => ?_,
    f, z₀, f.contDiff, f.hasCompactSupport, fun z hz => ⟨hdom ⟨hz.1, le_of_lt (show 0 < z 3 from hz.2)⟩, hz.2⟩,
    fun c hc z hz hzp => ?_, hz₀, hp, h3, f.eventuallyEq_one⟩
  · by_cases hy : y ∈ L
    · obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨0, (hdom hz).2⟩
    · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (ht (mem_univ y))
      exact ⟨(t.equivFin ⟨v, hv⟩).succ, by simpa [e] using And.intro hyv hy⟩
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hc
    exact fun h => h.2 ⟨z, ⟨hz, hzp.le⟩, rfl⟩

/-- The edge jet of the form `y ^ q b X` in one direction. -/
theorem edgeJet_power {b : Coord → ℝ} (hb : Differentiable ℝ b) (q : ℝ) (X : 𝔸) (ν₀ : Fin 4)
    {z : Coord} (hz : 0 < z 3) :
    (((jet (fun v => Pi.single ν₀ ((v 3 ^ q * b v) • X)) z).1,
        z 3 • (jet (fun v => Pi.single ν₀ ((v 3 ^ q * b v) • X)) z).2) : OneJet 𝔸) =
      z 3 ^ q • (Pi.single ν₀ (b z • X), fun μ => Pi.single ν₀
        ((z 3 * fderiv ℝ b z (Pi.single μ 1) + (if μ = 3 then q else 0) * b z) • X)) := by
  refine Prod.ext ?_ (funext₂ fun μ ν => ?_)
  · funext ν
    rcases eq_or_ne ν ν₀ with rfl | hν
    · simp [jet, smul_smul]
    · simp [jet, hν]
  · rcases eq_or_ne ν ν₀ with rfl | hν
    · have h3 : HasFDerivAt (fun v : Coord => v 3 ^ q)
          ((q * z 3 ^ (q - 1)) • (ContinuousLinearMap.proj 3 : Coord →L[ℝ] ℝ)) z :=
        (hasFDerivAt_apply (3 : Fin 4) z).rpow_const (Or.inl hz.ne')
      have h := ((h3.mul (hb z).hasFDerivAt).smul_const X).fderiv
      simp only [jet, Prod.smul_snd, Pi.smul_apply, Pi.single_eq_same]
      rw [show (fun v : Coord => (v 3 ^ q * b v) • X) =
        fun v => (((fun v : Coord => v 3 ^ q) * b) v) • X from rfl, h]
      have hq : z 3 ^ q = z 3 ^ (q - 1) * z 3 := by
        rw [← Real.rpow_add_one hz.ne', sub_add_cancel]
      rcases eq_or_ne μ 3 with rfl | hμ
      · simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, if_true, smul_smul, hq]
        congr 1
        ring
      · simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, Pi.single_eq_of_ne hμ.symm, smul_eq_mul, if_neg hμ,
          smul_smul, hq]
        congr 1
        ring
    · simp [jet, hν]

/-- For `-1/2 < q` the edge jet of `y ^ q b X` is square integrable. -/
theorem memLp_edgeJet {b : Coord → ℝ} (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (X : 𝔸)
    (ν₀ : Fin 4) {q : ℝ} (hq : -(1 / 2) < q) {S : Set Coord} (hS : MeasurableSet S)
    (hpos : S ⊆ {z | 0 < z 3}) :
    MemLp (fun z => (((jet (fun v => Pi.single ν₀ ((v 3 ^ q * b v) • X)) z).1,
      z 3 • (jet (fun v => Pi.single ν₀ ((v 3 ^ q * b v) • X)) z).2) : OneJet 𝔸)) 2
      (volume.restrict S) := by
  have hd : ∀ μ, Continuous fun z => fderiv ℝ b z (Pi.single μ 1) := fun μ =>
    (hb.continuous_fderiv (by simp)).clm_apply continuous_const
  let F : Coord → OneJet 𝔸 := fun z => (Pi.single ν₀ (b z • X), fun μ => Pi.single ν₀
    ((z 3 * fderiv ℝ b z (Pi.single μ 1) + (if μ = 3 then q else 0) * b z) • X))
  have hF : Continuous F := ((continuous_single ν₀).comp (hb.continuous.smul continuous_const))
    |>.prodMk (continuous_pi fun μ => (continuous_single ν₀).comp
      ((((continuous_apply 3).mul (hd μ)).add (continuous_const.mul hb.continuous)).smul
        continuous_const))
  have hFc : HasCompactSupport F := HasCompactSupport.intro hbc fun z hz => by
    have h0 : b =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
    refine Prod.ext ?_ (funext fun μ => ?_) <;> simp [F, h0.eq_of_nhds, h0.fderiv_eq]
  refine (memLp_rpow_smul hF hFc hS hpos hq).ae_eq ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  exact (edgeJet_power (hb.differentiable (by simp)) q X ν₀ (hpos hz)).symm

end KapustinWitten.BoundaryPower

end
