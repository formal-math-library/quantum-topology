/-
Tests for polyhomogeneous fields.
-/
import Canon.Gauge.NahmPole.EdgeSobolev.Sanity
import Canon.Gauge.NahmPole.Polyhomogeneous.Sanity
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Gauge.NahmPole.PolyhomogeneousFields.Witnesses.BallFields
import Canon.Gauge.NahmPole.PolyhomogeneousFields.Witnesses.ChartFields
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Assembly
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Composition
import Canon.Lemmas.StatementNotions.NahmPole.Polyhomogeneous.Taylor
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic

/-!
# Tests for polyhomogeneous fields

* the core with its boundary part is relatively open in `y ≥ 0` and contains boundary points, so
  the conditions are not empty;
* for a pair that is continuous in the interior a representative means the pair itself, and a
  change on a null set, such as a single point, changes nothing;
* `y^r` times components smooth up to `y = 0` are polyhomogeneous, so a pole `y⁻¹` is allowed;
* on the closed ball fields smooth up to the boundary are polyhomogeneous in every chart; fields
  with a connection, or with a one-form, of size `exp (1 / (1 - ‖x‖²))` are not, and neither is a
  pair of size `exp (1 / y)`;
* conormal is not enough: fields and pairs of order zero with the component `1 / log y` near a
  boundary point are none, also when only the normal component of the one-form is of that kind;
* fields whose component in a chart is `y⁻¹` near a boundary point are polyhomogeneous.
-/

noncomputable section

namespace KapustinWitten.PolyhomogeneousFieldsSanity

open Set Filter MeasureTheory BallModel
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interior part of the core with its boundary part is the region. -/
theorem coreDomain_inter_upperPart (𝒰 : Atlas P o) (c : Fin 𝒰.size) :
    𝒰.coreDomain c ∩ {z | 0 < z 3} = 𝒰.region c :=
  rfl

/-- The core with its boundary part is open in `y ≥ 0`. -/
theorem exists_isOpen_coreDomain_eq (𝒰 : Atlas P o) (c : Fin 𝒰.size) :
    ∃ O, IsOpen O ∧ 𝒰.coreDomain c = O ∩ closedUpperPart := by
  obtain ⟨D, hD, hDeq⟩ := exists_isOpen_domain_eq (𝒰.chart c)
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1
    (contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn (𝒰.core c) (𝒰.isOpen_core c)
  refine ⟨V ∩ D, hV.inter hD, ?_⟩
  rw [Atlas.coreDomain, inter_comm, hVeq, hDeq, inter_assoc]
  rfl

/-- Every boundary point lies in the boundary part of some core. -/
theorem exists_boundary_mem (𝒰 : Atlas P o) {x : W} (hx : x ∈ (𝓡∂ 4).boundary W) :
    ∃ c, ∃ z₀ ∈ 𝒰.coreDomain c, z₀ 3 = 0 ∧ param (𝒰.chart c) z₀ = x := by
  obtain ⟨c, hc⟩ := 𝒰.exists_mem_core x
  have hs : x ∈ (𝒰.chart c).source := 𝒰.closure_core_subset c (subset_closure hc)
  have hd := coords_mem_domain hs
  have hp := param_coords hs
  refine ⟨c, _, ⟨hd, show param (𝒰.chart c) (coords (𝒰.chart c) x) ∈ 𝒰.core c by rwa [hp]⟩, ?_, hp⟩
  refine le_antisymm (not_lt.1 fun h => ?_) (nonneg_of_mem_domain hd)
  have hi := (param_mem_interior_iff (𝒰.isOrientedChart c).1 hd).2 h
  rw [hp] at hi
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 hi hx

/-- Polyhomogeneity only sees the values for `y > 0`. -/
theorem isPolyhomogeneousOn_congr {S : Set Coord} {f g : Coord → E}
    (h : EqOn f g (S ∩ {z | 0 < z 3})) (hf : IsPolyhomogeneousOn S f) :
    IsPolyhomogeneousOn S g := by
  obtain ⟨⟨U, hU, hS⟩, hfs, I, c, hfin, hc, hexp⟩ := hf
  have heq : S ∩ {z | 0 < z 3} = U ∩ {z | 0 < z 3} := by
    subst hS
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, le_of_lt (show 0 < z 3 from hz.2)⟩, hz.2⟩⟩
  refine ⟨⟨U, hU, hS⟩, hfs.congr fun z hz => (h hz).symm, I, c, hfin, hc, fun M l z₀ hz₀ h0 => ?_⟩
  obtain ⟨C, hC⟩ := hexp M l z₀ hz₀ h0
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with z hz hzS
  have hopen : IsOpen (U ∩ {z : Coord | 0 < z 3}) :=
    hU.inter (isOpen_lt continuous_const (continuous_apply 3))
  rw [← conormalDeriv_congr hopen (fun w hw => ?_) l (heq ▸ hzS : z ∈ U ∩ {z : Coord | 0 < z 3})]
  · exact hz
  · rw [← heq] at hw
    simp [h hw]

/-- A change on a null set changes nothing. -/
theorem isPolyhomogeneousIn_congr_ae (𝒰 : Atlas P o) (c : Fin 𝒰.size)
    {ψ ψ' : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (h : ψ =ᵐ[volume.restrict (𝒰.region c)] ψ')
    (hψ : 𝒰.IsPolyhomogeneousIn c ψ) : 𝒰.IsPolyhomogeneousIn c ψ' := by
  obtain ⟨f, hf, hp⟩ := hψ
  exact ⟨f, h.symm.trans hf, hp⟩

/-- **For a pair continuous in the interior the representative is the pair.** -/
theorem isPolyhomogeneousIn_iff_of_continuousOn (𝒰 : Atlas P o) (c : Fin 𝒰.size)
    {ψ : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)} (hψ : ContinuousOn ψ (𝒰.region c)) :
    𝒰.IsPolyhomogeneousIn c ψ ↔ IsPolyhomogeneousOn (𝒰.coreDomain c) ψ := by
  refine ⟨fun ⟨f, hf, hp⟩ => ?_, fun h => ⟨ψ, EventuallyEq.rfl, h⟩⟩
  exact isPolyhomogeneousOn_congr
    (Measure.eqOn_open_of_ae_eq hf (𝒰.isOpen_region c) hψ hp.2.1.continuousOn).symm hp

/-- `y^r` times a function smooth up to `y = 0` is polyhomogeneous. -/
theorem isPolyhomogeneousOn_rpow_smul [FiniteDimensional ℝ E] {O : Set Coord} (hO : IsOpen O)
    {f : Coord → E} (hf : ContDiffOn ℝ ∞ f (O ∩ closedUpperPart)) (r : ℝ) :
    IsPolyhomogeneousOn (O ∩ closedUpperPart) fun z => z 3 ^ r • f z := by
  set O' := O ∩ tangentialProj ⁻¹' boundaryPart O with hO'
  have hO'o : IsOpen O' := hO.inter ((isOpen_boundaryPart hO).preimage tangentialProj.continuous)
  have hbase : ∀ z ∈ O', (Fin.snoc (Fin.init z) 0 : Coord) ∈ O' := fun z hz =>
    ⟨hz.2, by simpa [boundaryPart, tangentialProj_apply, Fin.init_snoc] using hz.2⟩
  have hbox : ∀ {U Y}, 0 < Y → boundaryBox U Y ⊆ O → boundaryBox U Y ⊆ O' := fun hY h z hz =>
    ⟨h hz, subset_boundaryPart hY h hz.1⟩
  have hbp : boundaryPart O ⊆ boundaryPart O' := fun x hx =>
    ⟨hx, by simpa [boundaryPart, tangentialProj_apply, Fin.init_snoc] using hx⟩
  have hsm : ∀ L : E →L[ℝ] ℝ, ∀ M : ℝ, HasExpansionTo O M fun z => (L (f z) : ℂ) := by
    intro L M
    set F : Coord → ℂ := fun z => (L (f z) : ℂ)
    have hF : ContDiffOn ℝ ∞ F (O' ∩ closedUpperPart) :=
      ((Complex.ofRealCLM.comp L).contDiff.comp_contDiffOn hf).mono
        (inter_subset_inter_left _ inter_subset_left)
    obtain ⟨N, hN⟩ := exists_nat_ge M
    set T : Coord → ℂ := ∑ k ∈ Finset.range N, complexTerm (k : ℂ) 0 (normalCoeff O' k F) with hT
    refine ⟨T, sum_mem fun k _ => complexTerm_mem _ _
      ((contDiffOn_normalCoeff hO'o hF).mono hbp), fun U Y hU hY hUO => ?_⟩
    refine ((((isFlatToOrder_sub_normalTaylor hO'o hbase (N := N) hF).isConormal hO'o).mono hN
      ).mono_set (hbox hY hUO)).congr (isOpen_boundaryBox hU Y) fun z hz => ?_
    have hy : (0 : ℝ) < z 3 := hz.2
    simp only [F, T, normalTaylor, Finset.sum_apply]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp [complexTerm, Complex.real_smul, Complex.exp_nat_mul, ← Complex.ofReal_exp,
      Real.exp_log hy]
  refine isPolyhomogeneousOn_of_hasExpansionTo hO (fun z hz => ?_) fun L M => ?_
  · exact (((Real.contDiffAt_rpow_const_of_ne (show z 3 ≠ 0 from hz.2.ne')).comp z
      (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt).smul
        (contDiffAt_of_contDiffOn_closedUpperPart hO hf hz)).contDiffWithinAt
  · set p : Coord → ℂ := complexTerm (r : ℂ) 0 fun _ => 1
    have hp : p ∈ termSubmodule (boundaryPart O) := complexTerm_mem _ _ contDiffOn_const
    have hpe : ∀ z : Coord, 0 < z 3 → p z = ((z 3 ^ r : ℝ) : ℂ) := fun z hz => by
      simp [p, complexTerm, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.rpow_def_of_pos hz,
        mul_comm]
    have hpr : IsConormalNear O r p := fun U Y hU _ _ =>
      ((isConormal_rpow (isOpen_boundaryBox hU Y) r).clm (isOpen_boundaryBox hU Y)
        Complex.ofRealCLM).congr (isOpen_boundaryBox hU Y) fun z hz => (hpe z hz.2).symm
    refine (((HasExpansionTo.mul hO (fun N => HasExpansionTo.of_mem hp) hpr (hsm L (M - r))).mono
      (le_of_eq (sub_add_cancel M r).symm))).congr fun z hz => ?_
    simp [hpe z hz.2]

/-- Fields whose components are `y^r` times functions smooth up to `y = 0` are polyhomogeneous;
`r = -1` is the pole. -/
theorem fields_isPolyhomogeneousIn_of_rpow [FiniteDimensional ℝ 𝔸] (F : Fields P) (𝒰 : Atlas P o)
    (c : Fin 𝒰.size) (r s : ℝ) {A Φ : Coord → Fin 4 → 𝔸}
    (hA : ContDiffOn ℝ ∞ A (𝒰.coreDomain c)) (hΦ : ContDiffOn ℝ ∞ Φ (𝒰.coreDomain c))
    (hFA : ∀ z ∈ 𝒰.region c, F.connectionIn (𝒰.chart c) (𝒰.triv c) z = z 3 ^ r • A z)
    (hFΦ : ∀ z ∈ 𝒰.region c, F.higgsIn (𝒰.chart c) (𝒰.triv c) z = z 3 ^ s • Φ z) :
    F.IsPolyhomogeneousIn 𝒰 c := by
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_coreDomain_eq 𝒰 c
  rw [hOeq] at hA hΦ
  constructor
  · refine isPolyhomogeneousOn_congr (fun z hz => (hFA z hz).symm) ?_
    rw [hOeq]
    exact isPolyhomogeneousOn_rpow_smul hO hA r
  · refine isPolyhomogeneousOn_congr (fun z hz => (hFΦ z hz).symm) ?_
    rw [hOeq]
    exact isPolyhomogeneousOn_rpow_smul hO hΦ s

/-- A pair `y^r (dx⁰, 0)`, the pole for `r = -1`, is polyhomogeneous in every chart. -/
theorem isPolyhomogeneousIn_rpow [FiniteDimensional ℝ 𝔸] (𝒰 : Atlas P o) (c : Fin 𝒰.size)
    (r : ℝ) (v : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    𝒰.IsPolyhomogeneousIn c fun z => z 3 ^ r • v := by
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_coreDomain_eq 𝒰 c
  refine ⟨_, EventuallyEq.rfl, ?_⟩
  rw [hOeq]
  exact isPolyhomogeneousOn_rpow_smul hO contDiffOn_const r

/-- Zero is polyhomogeneous. -/
theorem isPolyhomogeneousOn_zero [FiniteDimensional ℝ E] (𝒰 : Atlas P o) (c : Fin 𝒰.size)
    {f : Coord → E} (hf : ∀ z ∈ 𝒰.region c, f z = 0) :
    IsPolyhomogeneousOn (𝒰.coreDomain c) f := by
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_coreDomain_eq 𝒰 c
  refine isPolyhomogeneousOn_congr (f := fun z => z 3 ^ (0 : ℝ) • (0 : E)) (fun z hz => ?_) ?_
  · show z 3 ^ (0 : ℝ) • (0 : E) = f z
    rw [hf z hz, smul_zero]
  · rw [hOeq]
    exact isPolyhomogeneousOn_rpow_smul hO contDiffOn_const 0

/-- A function outgrowing every power of `y` on a normal segment is not polyhomogeneous. -/
theorem not_isPolyhomogeneousOn_of_growth {S : Set Coord} {f : Coord → E} {z₀ : Coord}
    (hz₀ : z₀ ∈ S) (h0 : z₀ 3 = 0)
    (hL : ∀ᶠ s in 𝓝[>] (0 : ℝ), z₀ + s • (Pi.single 3 1 : Coord) ∈ S)
    (hf : ∀ k : ℝ, Tendsto (fun s => ‖f (z₀ + s • (Pi.single 3 1 : Coord))‖ * s ^ k)
      (𝓝[>] 0) atTop) :
    ¬ IsPolyhomogeneousOn S f := fun hp => by
  obtain ⟨M, hM⟩ := PolyhomogeneousSanity.exists_order hp
  obtain ⟨C, hC⟩ := hM [] z₀ hz₀ h0
  have hpath : Tendsto (fun s : ℝ => z₀ + s • (Pi.single 3 1 : Coord)) (𝓝[>] 0)
      (𝓝[S ∩ {z | 0 < z 3}] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 z₀ (by simp)).mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [hL, self_mem_nhdsWithin] with s hs (hs0 : 0 < s)
    exact ⟨hs, show (0 : ℝ) < _ by simpa [h0] using hs0⟩
  obtain ⟨s, h1, h2, (h3 : 0 < s)⟩ := ((hpath.eventually hC).and
    (((hf (-M)).eventually_gt_atTop C).and self_mem_nhdsWithin)).exists
  simp only [conormalDeriv] at h1
  rw [show (z₀ + s • (Pi.single 3 1 : Coord)) 3 = s by simp [h0]] at h1
  rw [Real.rpow_neg h3.le, ← div_eq_mul_inv, lt_div_iff₀ (Real.rpow_pos_of_pos h3 _)] at h2
  linarith

/-- A positive multiple of `exp (1 / (C s))` outgrows every power. -/
theorem tendsto_exp_mul_rpow {C : ℝ} (hC : 0 < C) {b : ℝ} (hb : 0 < b) (k : ℝ) :
    Tendsto (fun s : ℝ => b * Real.exp (C * s)⁻¹ * s ^ k) (𝓝[>] 0) atTop := by
  refine ((((tendsto_exp_mul_div_rpow_atTop k C⁻¹ (inv_pos.2 hC)).comp
    tendsto_inv_nhdsGT_zero).const_mul_atTop hb)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simp only [Function.comp_apply, Real.inv_rpow hs.le, div_inv_eq_mul, mul_inv]
  ring

/-- A point of the boundary of the ball. -/
theorem exists_boundary_ball : ∃ x : Ball, x ∈ (𝓡∂ 4).boundary Ball :=
  ⟨Manifold.ClosedBall.mk (EuclideanSpace.single 0 1) (by simp), by
    rw [Manifold.ClosedBall.boundary_eq]
    exact show ‖EuclideanSpace.single (0 : Fin 4) (1 : ℝ)‖ = 1 by simp⟩

/-- The ball has an atlas, and each of its atlases has a chart reaching the boundary. -/
theorem nonempty_atlas_and_boundary :
    Nonempty (Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)) ∧
      ∀ 𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4),
        ∃ c, ∃ z₀ ∈ 𝒰.coreDomain c, z₀ 3 = 0 := by
  refine ⟨EdgeSobolevSanity.nonempty_atlas_ball, fun 𝒰 => ?_⟩
  obtain ⟨x, hx⟩ := exists_boundary_ball
  obtain ⟨c, z₀, hz₀, h0, -⟩ := exists_boundary_mem 𝒰 hx
  exact ⟨c, z₀, hz₀, h0⟩

/-- **Example: fields smooth up to the boundary** of the ball, here `x¹ dx⁰` and `x² dx⁰`, are
polyhomogeneous in every chart. -/
theorem ambientFields_isPolyhomogeneousIn
    (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
    (c : Fin 𝒰.size) :
    (ambientFields (fun x => x 1) (fun x => x 2) (by fun_prop) (by fun_prop)).IsPolyhomogeneousIn
      𝒰 c := by
  have hφ := (𝒰.isOrientedChart c).1
  have hv : ∀ k : Fin 4, ContDiffOn ℝ ∞
      (fun z μ => (param (𝒰.chart c) z).val k * ambientDeriv (𝒰.chart c) z μ 0)
      (𝒰.coreDomain c) := fun k => contDiffOn_pi.2 fun μ =>
    (((contDiffOn_pi.1 (contDiffOn_ambient hφ) k)).mul
      (contDiffOn_pi.1 (contDiffOn_ambientDeriv hφ 0) μ)).mono inter_subset_left
  refine fields_isPolyhomogeneousIn_of_rpow _ 𝒰 c 0 0 (hv 1) (hv 2) (fun z hz => ?_) fun z hz => ?_
  · exact (connectionIn_ambientFields hφ hz.1.1 hz.2).trans (by rw [Real.rpow_zero, one_smul])
  · exact (higgsIn_ambientFields hφ hz.1.1 hz.2).trans (by rw [Real.rpow_zero, one_smul])

/-- `exp (1 / (1 - ‖x‖²))`. -/
def blowUp (x : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.exp (1 - ‖x‖ ^ 2)⁻¹

/-- It is smooth on the open ball. -/
theorem contDiffOn_blowUp : ContDiffOn ℝ ∞ blowUp (Metric.ball 0 1) :=
  ((contDiffOn_const.sub (contDiff_norm_sq ℝ).contDiffOn).inv fun x hx => by
    have : ‖x‖ < 1 := by simpa using hx
    nlinarith [norm_nonneg x]).exp

/-- A one-form `exp (1 / (1 - ‖x‖²)) dx⁰` is not polyhomogeneous in a chart at the boundary. -/
theorem not_isPolyhomogeneousOn_blowUp
    (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)) {c : Fin 𝒰.size}
    {z₀ : Coord} (hz₀ : z₀ ∈ 𝒰.coreDomain c) (h0 : z₀ 3 = 0) :
    ¬ IsPolyhomogeneousOn (𝒰.coreDomain c)
      (fun z μ => blowUp (param (𝒰.chart c) z).val * ambientDeriv (𝒰.chart c) z μ 0) := by
  have hφ := (𝒰.isOrientedChart c).1
  obtain ⟨C, hC, hle⟩ := exists_one_sub_normSq_le hφ hz₀.1 h0
  obtain ⟨μ, hμ⟩ : ∃ μ, ambientDeriv (𝒰.chart c) z₀ μ 0 ≠ 0 := by
    by_contra h
    exact det_ambientDeriv_ne_zero (𝒰.isOrientedChart c) hz₀.1
      (Matrix.det_eq_zero_of_column_eq_zero 0 fun μ => not_not.1 (not_exists.1 h μ))
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_coreDomain_eq 𝒰 c
  have hlim : Tendsto (fun s : ℝ => z₀ + s • (Pi.single 3 1 : Coord)) (𝓝[>] 0) (𝓝 z₀) :=
    (Continuous.tendsto' (by fun_prop) 0 z₀ (by simp)).mono_left nhdsWithin_le_nhds
  have hL : ∀ᶠ s in 𝓝[>] (0 : ℝ), z₀ + s • (Pi.single 3 1 : Coord) ∈ 𝒰.coreDomain c := by
    filter_upwards [hlim.eventually (hO.mem_nhds (hOeq ▸ hz₀ : _).1), self_mem_nhdsWithin]
      with s hs (hs0 : 0 < s)
    rw [hOeq]
    exact ⟨hs, show (0 : ℝ) ≤ _ by simpa [h0] using hs0.le⟩
  have hJ := ((contDiffOn_pi.1 (contDiffOn_ambientDeriv hφ 0) μ).continuousOn.abs z₀ hz₀.1).tendsto
  have hJ' : ∀ᶠ s in 𝓝[>] (0 : ℝ), |ambientDeriv (𝒰.chart c) z₀ μ 0| / 2 ≤
      |ambientDeriv (𝒰.chart c) (z₀ + s • (Pi.single 3 1 : Coord)) μ 0| :=
    (hJ.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hL.mono fun s hs => hs.1⟩)).eventually
      (eventually_ge_nhds (half_lt_self (abs_pos.2 hμ)))
  refine not_isPolyhomogeneousOn_of_growth hz₀ h0 hL fun k => ?_
  refine tendsto_atTop_mono' _ ?_ (tendsto_exp_mul_rpow hC (half_pos (abs_pos.2 hμ)) k)
  filter_upwards [hJ', hle, self_mem_nhdsWithin] with s hs ⟨hsD, hsC⟩ (hs0 : 0 < s)
  set z := z₀ + s • (Pi.single 3 1 : Coord) with hz
  have hpos : 0 < 1 - ‖(param (𝒰.chart c) z).val‖ ^ 2 := by
    have h3 : 0 < z 3 := by simpa [hz, h0] using hs0
    have hi := (param_mem_interior_iff hφ hsD).2 h3
    rw [Manifold.ClosedBall.interior_eq] at hi
    nlinarith [norm_nonneg (param (𝒰.chart c) z).val,
      (show ‖(param (𝒰.chart c) z).val‖ < 1 from hi)]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (norm_le_pi_norm _ μ)) (Real.rpow_nonneg hs0.le k)
  rw [Real.norm_eq_abs, abs_mul, blowUp, Real.abs_exp, mul_comm]
  exact mul_le_mul (Real.exp_le_exp.2 (inv_anti₀ hpos hsC)) hs (by positivity) (by positivity)

/-- Single values do not matter: on some manifold a pair that is not zero at one point of the
interior, and zero elsewhere, is polyhomogeneous. -/
theorem exists_isPolyhomogeneousIn_single_point :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas Q o) (c : Fin 𝒰.size)
      (ψ : Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)) (z₁ : Coord), z₁ ∈ 𝒰.region c ∧ ψ z₁ ≠ 0 ∧
        (∀ z, z ≠ z₁ → ψ z = 0) ∧ 𝒰.IsPolyhomogeneousIn c ψ := by
  obtain ⟨𝒰, c, z₁, hz₁⟩ := exists_atlas_interiorPoint
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c,
    Pi.single z₁ ((Pi.single 0 1, 0) : (Fin 4 → ℝ) × (Fin 4 → ℝ)), z₁, hz₁, ?_,
    fun z hz => Pi.single_eq_of_ne hz _, ?_⟩
  · rw [Pi.single_eq_same]
    exact fun h => by simpa using congrFun (congrArg Prod.fst h) 0
  · refine isPolyhomogeneousIn_congr_ae 𝒰 c (ψ := fun z => z 3 ^ (0 : ℝ) • 0) ?_
      (isPolyhomogeneousIn_rpow 𝒰 c 0 0)
    filter_upwards [ae_restrict_of_ae (volume.ae_ne z₁)] with z hz
    rw [Pi.single_eq_of_ne hz, smul_zero]

/-- **Fields with a connection blowing up faster than powers are not polyhomogeneous**, although
the one-form is. -/
theorem exists_not_isPolyhomogeneousIn_connection :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields Q) (𝒰 : Atlas Q o) (c : Fin 𝒰.size),
      IsPolyhomogeneousOn (𝒰.coreDomain c) (F.higgsIn (𝒰.chart c) (𝒰.triv c)) ∧
        ¬ F.IsPolyhomogeneousIn 𝒰 c := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  refine ⟨_, _, _, inferInstance, _, _,
    ambientFields blowUp (fun _ => 0) contDiffOn_blowUp contDiffOn_const, 𝒰, c, ?_,
    fun h => not_isPolyhomogeneousOn_blowUp 𝒰 hz₀ h0 (isPolyhomogeneousOn_congr
      (fun z hz => connectionIn_ambientFields (𝒰.isOrientedChart c).1 hz.1.1 hz.2) h.1)⟩
  exact isPolyhomogeneousOn_zero 𝒰 c fun z hz =>
    (higgsIn_ambientFields (𝒰.isOrientedChart c).1 hz.1.1 hz.2).trans (funext fun μ => by simp)

/-- **Nor are fields with such a one-form**, although the connection is. -/
theorem exists_not_isPolyhomogeneousIn_higgs :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields Q) (𝒰 : Atlas Q o) (c : Fin 𝒰.size),
      IsPolyhomogeneousOn (𝒰.coreDomain c) (F.connectionIn (𝒰.chart c) (𝒰.triv c)) ∧
        ¬ F.IsPolyhomogeneousIn 𝒰 c := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  refine ⟨_, _, _, inferInstance, _, _,
    ambientFields (fun _ => 0) blowUp contDiffOn_const contDiffOn_blowUp, 𝒰, c, ?_,
    fun h => not_isPolyhomogeneousOn_blowUp 𝒰 hz₀ h0 (isPolyhomogeneousOn_congr
      (fun z hz => higgsIn_ambientFields (𝒰.isOrientedChart c).1 hz.1.1 hz.2) h.2)⟩
  exact isPolyhomogeneousOn_zero 𝒰 c fun z hz =>
    (connectionIn_ambientFields (𝒰.isOrientedChart c).1 hz.1.1 hz.2).trans
      (funext fun μ => by simp)

/-- **A pair of size `exp (1 / y)`, smooth in the interior, is not polyhomogeneous.** -/
theorem exists_not_isPolyhomogeneousIn_exp :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas Q o) (c : Fin 𝒰.size)
      (ψ : Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      ContDiffOn ℝ ∞ ψ (𝒰.region c) ∧ ¬ 𝒰.IsPolyhomogeneousIn c ψ := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c,
    fun z => Real.exp (z 3)⁻¹ • ((Pi.single 0 1, 0) : (Fin 4 → ℝ) × (Fin 4 → ℝ)),
    (((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => ne_of_gt hz.2).exp).smul
      contDiffOn_const, fun h => ?_⟩
  have hc : ContinuousOn (fun z : Coord => Real.exp (z 3)⁻¹ •
      ((Pi.single 0 1, 0) : (Fin 4 → ℝ) × (Fin 4 → ℝ))) (𝒰.region c) :=
    ((continuous_apply (3 : Fin 4)).continuousOn.inv₀ fun z hz => ne_of_gt hz.2).rexp.smul
      continuousOn_const
  replace h := (isPolyhomogeneousIn_iff_of_continuousOn 𝒰 c hc).1 h
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_coreDomain_eq 𝒰 c
  have hlim : Tendsto (fun s : ℝ => z₀ + s • (Pi.single 3 1 : Coord)) (𝓝[>] 0) (𝓝 z₀) :=
    (Continuous.tendsto' (by fun_prop) 0 z₀ (by simp)).mono_left nhdsWithin_le_nhds
  refine not_isPolyhomogeneousOn_of_growth hz₀ h0 ?_ (fun k => ?_) h
  · filter_upwards [hlim.eventually (hO.mem_nhds (hOeq ▸ hz₀ : _).1), self_mem_nhdsWithin]
      with s hs (hs0 : 0 < s)
    rw [hOeq]
    exact ⟨hs, show (0 : ℝ) ≤ _ by simpa [h0] using hs0.le⟩
  · refine tendsto_atTop_mono' _ ?_ (tendsto_exp_mul_rpow one_pos one_pos k)
    filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hs0.le k)
    refine le_trans (le_of_eq ?_) ((norm_le_pi_norm _ (0 : Fin 4)).trans (norm_fst_le _))
    simp [h0]

/-! ### Conormal is not enough -/

/-- The point over `z₀` at the height of `z`. -/
def axisPoint (z₀ z : Coord) : Coord := z₀ + z 3 • (Pi.single 3 1 : Coord)

/-- Conormal derivatives of a function pulled back to the normal line. -/
theorem conormalDeriv_comp_axisPoint {z₀ : Coord} (h0 : z₀ 3 = 0) {O : Set Coord} (hO : IsOpen O)
    {h : Coord → E} (hh : ∀ w ∈ O, ContDiffAt ℝ ∞ h w) (l : List (Fin 4)) :
    EqOn (conormalDeriv l fun z => h (axisPoint z₀ z))
      (fun z => if ∀ μ ∈ l, μ = 3 then conormalDeriv l h (axisPoint z₀ z) else 0)
      (axisPoint z₀ ⁻¹' O) := by
  have hO' : IsOpen (axisPoint z₀ ⁻¹' O) :=
    hO.preimage (continuous_const.add ((continuous_apply 3).smul continuous_const))
  induction l with
  | nil => exact fun z _ => by simp [conormalDeriv]
  | cons μ l ih =>
    intro z hz
    have hA : HasFDerivAt (axisPoint z₀)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight
          (Pi.single 3 1 : Coord)) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).smulRight
          (Pi.single 3 1 : Coord)).hasFDerivAt.const_add z₀
    simp only [conormalDeriv]
    rw [(ih.eventuallyEq_of_mem (hO'.mem_nhds hz)).fderiv_eq]
    by_cases hl : ∀ ν ∈ l, ν = 3
    · simp only [if_pos hl]
      rw [show (fun w => conormalDeriv l h (axisPoint z₀ w)) = conormalDeriv l h ∘ axisPoint z₀ from
        rfl, fderiv_comp z ((contDiffAt_conormalDeriv (hh _ hz) l).differentiableAt (by simp)) hA.differentiableAt,
        hA.fderiv]
      by_cases hμ : μ = 3
      · subst hμ
        rw [if_pos fun ν hν => (List.mem_cons.1 hν).elim id (hl ν)]
        simp [axisPoint, h0]
      · simp [hμ]
    · simp [hl]

/-- **Near a boundary point `1 / log y` is not polyhomogeneous**, as a component of any function. -/
theorem not_isPolyhomogeneousOn_of_eq_inv_log {S : Set Coord} {f : Coord → E} {z₀ : Coord}
    (hz₀ : z₀ ∈ S) (h0 : z₀ 3 = 0) (L : E →L[ℝ] ℝ)
    (hf : ∀ᶠ z in 𝓝[S ∩ {z | 0 < z 3}] z₀, L (f z) = (Real.log (z 3))⁻¹) :
    ¬ IsPolyhomogeneousOn S f := by
  classical
  rintro ⟨⟨U, hU, rfl⟩, hfs, I, c, hfin, hc, hexp⟩
  obtain ⟨V, hV, hzV, hVf⟩ := mem_nhdsWithin.1 hf
  set base : Coord → Coord := fun w => Fin.snoc (Fin.init w) 0
  have hbase : Continuous base := by
    refine continuous_pi fun k => ?_
    induction k using Fin.lastCases with
    | last => exact continuous_const.congr fun x => (Fin.snoc_last (α := fun _ : Fin 4 => ℝ) 0 (Fin.init x)).symm
    | cast a => simpa [base, Fin.init] using continuous_apply _
  have hb0 : base z₀ = z₀ := by
    show Fin.snoc (Fin.init z₀) 0 = z₀
    rw [← h0]
    exact Fin.snoc_init_self z₀
  set O : Set Coord := V ∩ U ∩ base ⁻¹' U ∩ {z | 0 < z 3} with hOdef
  have hO : IsOpen O := ((hV.inter hU).inter (hU.preimage hbase)).inter
    (isOpen_lt continuous_const (continuous_apply 3))
  have hT : ∀ z, axisPoint z₀ z 3 = z 3 := fun z => by simp [axisPoint, h0]
  have hTi : ∀ z, Fin.init (axisPoint z₀ z) = Fin.init z₀ := fun z => funext fun a => by
    simp [Fin.init, axisPoint, Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from
      (Fin.castSucc_lt_last a).ne)]
  refine PolyhomogeneousSanity.not_isPolyhomogeneousOn_inv_log
    ⟨⟨{z | z 3 < 1}, isOpen_lt (continuous_apply 3) continuous_const, rfl⟩, fun z hz => ?_, I,
      fun q _ => (L (c q (Fin.init z₀)).1, L (c q (Fin.init z₀)).2), hfin,
      fun q _ => contDiffOn_const, fun M l z₁ _ h1 => ?_⟩
  · exact (((Real.contDiffAt_log.2 (ne_of_gt hz.2)).inv
      (Real.log_neg hz.2 hz.1.1).ne).comp z (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
        ).contDiffWithinAt
  obtain ⟨C, hC⟩ := hexp M l z₀ hz₀ h0
  set R : Coord → E := fun w =>
    f w - ∑ᶠ q ∈ {q ∈ I | q.1.re ≤ M}, expansionTerm q (c q) w
  have hR : ∀ w ∈ O, ContDiffAt ℝ ∞ R w := fun w hw => by
    have hpos : 0 < w 3 := hw.2
    have hbU : base w ∈ U ∩ {z | 0 ≤ z 3} := ⟨hw.1.2, le_of_eq (by
      show 0 = (Fin.snoc (Fin.init w) 0 : Coord) (Fin.last 3)
      rw [Fin.snoc_last])⟩
    refine ((hfs w ⟨⟨hw.1.1.2, hpos.le⟩, hpos⟩).contDiffAt ?_).sub ?_
    · exact mem_of_superset (hO.mem_nhds hw) fun v hv => ⟨⟨hv.1.1.2, le_of_lt (show 0 < v 3 from hv.2)⟩, hv.2⟩
    simp only [finsum_mem_eq_finite_toFinset_sum _ (hfin M)]
    refine ContDiffAt.sum fun q hq => ?_
    have hq' := hc q ((hfin M).mem_toFinset.1 hq).1
    have hXo : IsOpen {x : Fin 3 → ℝ | (Fin.snoc x 0 : Coord) ∈ U ∩ {z | 0 ≤ z 3}} := by
      have he : ∀ x : Fin 3 → ℝ, (Fin.snoc x 0 : Coord) 3 = 0 := fun x =>
        Fin.snoc_last (α := fun _ : Fin 4 => ℝ) 0 x
      simp only [mem_inter_iff, mem_ofPred_eq, he, le_refl, and_true]
      exact hU.preimage (by
        refine continuous_pi fun k => ?_
        induction k using Fin.lastCases with
        | last => exact continuous_const.congr fun x => (Fin.snoc_last (α := fun _ : Fin 4 => ℝ) 0 x).symm
        | cast a => simpa using continuous_apply a)
    have hx : ContDiffAt ℝ ∞ (c q) (Fin.init w) := hq'.contDiffAt (hXo.mem_nhds hbU)
    have hi : ContDiffAt ℝ ∞ (fun v : Coord => Fin.init v) w :=
      (contDiff_pi.2 fun a => contDiff_apply ℝ ℝ _).contDiffAt
    have hlog : ContDiffAt ℝ ∞ (fun v : Coord => Real.log (v 3)) w :=
      (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.log hpos.ne'
    exact ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.rpow_const_of_ne hpos.ne').mul
      (hlog.pow _)).smul ((((contDiffAt_const.mul hlog).cos).smul (hx.comp w hi).fst).sub
        (((contDiffAt_const.mul hlog).sin).smul (hx.comp w hi).snd)))
  have hsrc : ∀ᶠ z in 𝓝[PolyhomogeneousSanity.strip ∩ {z | 0 < z 3}] z₁,
      z ∈ axisPoint z₀ ⁻¹' O ∧ ‖conormalDeriv l R (axisPoint z₀ z)‖ ≤ C * z 3 ^ M := by
    have hpos : ∀ᶠ z in 𝓝[PolyhomogeneousSanity.strip ∩ {z | 0 < z 3}] z₁, 0 < z 3 :=
      eventually_nhdsWithin_of_forall fun z hz => hz.2
    have hlim : Tendsto (axisPoint z₀) (𝓝[PolyhomogeneousSanity.strip ∩ {z | 0 < z 3}] z₁)
        (𝓝 z₀) :=
      ((continuous_const.add ((continuous_apply 3).smul continuous_const)).tendsto' z₁ z₀
        (by simp [h1])).mono_left nhdsWithin_le_nhds
    have hVU : ∀ᶠ z in 𝓝[PolyhomogeneousSanity.strip ∩ {z | 0 < z 3}] z₁,
        axisPoint z₀ z ∈ V ∩ U ∩ base ⁻¹' U :=
      hlim.eventually (((hV.inter hU).inter (hU.preimage hbase)).mem_nhds
        ⟨⟨hzV, hz₀.1⟩, show base z₀ ∈ U by rw [hb0]; exact hz₀.1⟩)
    have hmem := hVU.and hpos
    have htend : Tendsto (axisPoint z₀) (𝓝[PolyhomogeneousSanity.strip ∩ {z | 0 < z 3}] z₁)
        (𝓝[(U ∩ {z | 0 ≤ z 3}) ∩ {z | 0 < z 3}] z₀) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, hmem.mono fun z hz => ⟨⟨hz.1.1.2, by
        show 0 ≤ axisPoint z₀ z 3; rw [hT]; exact hz.2.le⟩, by
        show 0 < axisPoint z₀ z 3; rw [hT]; exact hz.2⟩⟩
    filter_upwards [hmem, htend.eventually hC] with z hz hzC
    exact ⟨⟨hz.1, by show 0 < axisPoint z₀ z 3; rw [hT]; exact hz.2⟩, by
      simpa only [hT] using hzC⟩
  refine ⟨max (‖L‖ * C) 0, ?_⟩
  filter_upwards [hsrc, self_mem_nhdsWithin] with z ⟨hzO, hzC⟩ hzs
  have hpz : 0 < z 3 := hzs.2
  have hO' : IsOpen (axisPoint z₀ ⁻¹' O) :=
    hO.preimage (continuous_const.add ((continuous_apply 3).smul continuous_const))
  have heq : EqOn (fun w => (Real.log (w 3))⁻¹ - ∑ᶠ q ∈ {q ∈ I | q.1.re ≤ M},
      expansionTerm q (fun _ => (L (c q (Fin.init z₀)).1, L (c q (Fin.init z₀)).2)) w)
      (fun w => L (R (axisPoint z₀ w))) (axisPoint z₀ ⁻¹' O) := by
    intro w hw
    have hLf : L (f (axisPoint z₀ w)) = (Real.log (w 3))⁻¹ :=
      (hVf ⟨hw.1.1.1, ⟨⟨hw.1.1.2, le_of_lt (show 0 < axisPoint z₀ w 3 from hw.2)⟩, hw.2⟩⟩).trans
        (by rw [hT])
    simp only [R, map_sub, hLf, finsum_mem_eq_finite_toFinset_sum _ (hfin M), map_sum]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [expansionTerm, hT, hTi]
  refine le_of_eq_of_le (congrArg norm ((conormalDeriv_congr hO' heq l hzO).trans
    (conormalDeriv_comp_axisPoint h0 hO (h := fun v => L (R v))
      (fun w hw => L.contDiff.contDiffAt.comp w (hR w hw)) l hzO))) ?_
  dsimp only
  split_ifs
  · rw [conormalDeriv_clm hO hR L l hzO]
    calc ‖L (conormalDeriv l R (axisPoint z₀ z))‖ ≤ ‖L‖ * (C * z 3 ^ M) :=
          (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hzC (norm_nonneg _))
      _ ≤ max (‖L‖ * C) 0 * z 3 ^ M := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpz.le _)
  · rw [norm_zero]
    exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hpz.le _)

/-- `1 / log y` is conormal of order zero below the height one half. -/
theorem isConormal_inv_log :
    IsConormal 0 {z : Coord | z 3 < 1 / 2} fun z => (Real.log (z 3))⁻¹ := by
  have hW : IsOpen {z : Coord | z 3 < 1 / 2} := isOpen_lt (continuous_apply 3) continuous_const
  suffices h : ∀ n j, IsConormalUpTo n 0 {z : Coord | z 3 < 1 / 2}
      fun z => PolyhomogeneousSanity.logInvDeriv j (z 3) from fun n =>
    (h n 0).congr hW fun z _ => by simp [PolyhomogeneousSanity.logInvDeriv]
  have hsm : ∀ j, ∀ z ∈ {z : Coord | z 3 < 1 / 2} ∩ upperPart,
      ContDiffAt ℝ ∞ (fun w : Coord => PolyhomogeneousSanity.logInvDeriv j (w 3)) z := fun j z hz => by
    have hl : Real.log (z 3) ≠ 0 := (Real.log_neg hz.2 (lt_trans hz.1 (by norm_num))).ne
    simp only [PolyhomogeneousSanity.logInvDeriv]
    exact contDiffAt_const.mul
      ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.log (ne_of_gt hz.2)).inv hl).pow _)
  intro n
  induction n with
  | zero =>
    refine fun j => ⟨hsm j, fun l hl K _ hKW => ⟨j.factorial * (Real.log 2)⁻¹ ^ (j + 1),
      fun z hz => ?_⟩⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    have hy : 0 < z 3 := hz.2
    have hlt : z 3 < 1 / 2 := hKW hz.1
    have hle : Real.log 2 ≤ |Real.log (z 3)| := by
      rw [abs_of_neg (Real.log_neg hy (hlt.trans (by norm_num))), ← Real.log_inv]
      exact Real.log_le_log (by norm_num) (by
        rw [le_inv_comm₀ (by norm_num) hy]; norm_num; linarith)
    simp only [conormalDeriv, Real.rpow_zero, mul_one, PolyhomogeneousSanity.logInvDeriv,
      Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast, abs_inv]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ (Real.log_pos one_lt_two) hle) _) (by positivity)
  | succ n ih =>
    intro j
    refine isConormalUpTo_succ.2 ⟨(ih j).of_le (Nat.zero_le _), fun μ => ?_⟩
    have hd : ∀ z ∈ {z : Coord | z 3 < 1 / 2} ∩ upperPart,
        fderiv ℝ (fun w : Coord => PolyhomogeneousSanity.logInvDeriv j (w 3)) z =
          (PolyhomogeneousSanity.logInvDeriv (j + 1) (z 3) / z 3) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3 := fun z hz =>
      (HasDerivAt.comp_hasFDerivAt (h₂ := PolyhomogeneousSanity.logInvDeriv j) z
        (PolyhomogeneousSanity.hasDerivAt_logInvDeriv j hz.2 (lt_trans hz.1 (by norm_num)))
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 z)).fderiv
    by_cases hμ : μ = 3
    · subst hμ
      refine (ih (j + 1)).congr hW fun z hz => ?_
      simp [conormalDeriv, hd z hz, mul_div_cancel₀ _ (ne_of_gt (show 0 < z 3 from hz.2))]
    · refine IsConormalUpTo.zero.congr hW fun z hz => ?_
      simp [conormalDeriv, hμ, hd z hz, Ne.symm hμ]

/-- At a boundary point of a chart, a bump below the height one half inside the core with its
boundary part, equal to one near the point. -/
theorem exists_bump
    (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)) {c : Fin 𝒰.size}
    {z₀ : Coord} (hz₀ : z₀ ∈ 𝒰.coreDomain c) (h0 : z₀ 3 = 0) :
    ∃ b : Coord → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
      tsupport b ⊆ {z | z 3 < 1 / 2} ∧
      tsupport b ∩ {z | 0 ≤ z 3} ⊆ domain (𝒰.chart c) ∧ b =ᶠ[𝓝 z₀] 1 := by
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_coreDomain_eq 𝒰 c
  have hH : IsOpen {z : Coord | z 3 < 1 / 2} := isOpen_lt (continuous_apply 3) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hO.inter hH).mem_nhds
    ⟨(hOeq ▸ hz₀ : _).1, show z₀ 3 < 1 / 2 by rw [h0]; norm_num⟩)
  let b : ContDiffBump z₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hsub : tsupport b ⊆ O ∩ {z : Coord | z 3 < 1 / 2} := fun z hz => hball (by
    rw [b.tsupport_eq] at hz
    exact Metric.closedBall_subset_ball (half_lt_self hr) hz)
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun z hz => (hsub hz).2, fun z hz => ?_,
    b.eventuallyEq_one⟩
  have h : z ∈ O ∩ closedUpperPart := ⟨(hsub hz.1).1, hz.2⟩
  rw [← hOeq] at h
  exact h.1

/-- `b / log y` for a bump below the height one half is smooth for `y > 0`. -/
theorem contDiffOn_bump_mul_inv_log {b : Coord → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbH : tsupport b ⊆ {z | z 3 < 1 / 2}) :
    ContDiffOn ℝ ∞ (fun z => b z * (Real.log (z 3))⁻¹) {z | 0 < z 3} := fun z hz => by
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases h : z ∈ tsupport b
  · exact hb.contDiffAt.mul ((((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.log
      (ne_of_gt (show 0 < z 3 from hz))).inv (Real.log_neg hz (lt_trans (hbH h) (by norm_num))).ne))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with w hw
    rw [hw, Pi.zero_apply, zero_mul]

/-- A component `b / log y`, for a bump `b`, has all conormal derivatives bounded near a boundary
point of the chart. -/
theorem exists_bound_bump_mul_inv_log
    (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)) (c : Fin 𝒰.size)
    {b : Coord → ℝ} (hb : ContDiff ℝ ∞ b) (L : ℝ →L[ℝ] E) {f : Coord → E}
    (hf : ∀ z ∈ 𝒰.region c, f z = L (b z * (Real.log (z 3))⁻¹))
    (l : List (Fin 4)) (z₁ : Coord) (hz₁ : z₁ ∈ 𝒰.coreDomain c) (h1 : z₁ 3 = 0) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝[𝒰.region c] z₁, ‖conormalDeriv l f z‖ ≤ C := by
  have hH : IsOpen {z : Coord | z 3 < 1 / 2} := isOpen_lt (continuous_apply 3) continuous_const
  obtain ⟨O, hO, hOeq⟩ := exists_isOpen_coreDomain_eq 𝒰 c
  have hcon : IsConormal 0 ({z : Coord | z 3 < 1 / 2} ∩ O) f := by
    refine ((((isConormal_of_contDiffOn (hH.inter hO) hb.contDiffOn).smul (hH.inter hO)
      (isConormal_inv_log.mono_set inter_subset_left)).clm (hH.inter hO) L).mono
        (add_zero (0 : ℝ)).ge).congr (hH.inter hO) fun z hz => ?_
    have h : z ∈ 𝒰.region c := by
      have h' : z ∈ O ∩ closedUpperPart := ⟨hz.1.2, le_of_lt (show 0 < z 3 from hz.2)⟩
      rw [← hOeq] at h'
      exact ⟨h', hz.2⟩
    rw [hf z h, smul_eq_mul]
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((hH.inter hO).mem_nhds
    ⟨show z₁ 3 < 1 / 2 by rw [h1]; norm_num, (hOeq ▸ hz₁ : _).1⟩)
  obtain ⟨C, hC⟩ := (hcon l.length).2 l le_rfl _ (isCompact_closedBall z₁ r) hsub
  refine ⟨C, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds z₁ hr), self_mem_nhdsWithin]
    with z hz hzR
  exact (hC z ⟨hz, hzR.2⟩).trans_eq (by rw [Real.rpow_zero, mul_one])

/-- **Conormal fields that are not polyhomogeneous**: on some manifold the connection has all
conormal derivatives bounded near the boundary and the one-form is polyhomogeneous, yet the fields
are not polyhomogeneous, their first component being `1 / log y` near a boundary point. -/
theorem exists_conormal_not_isPolyhomogeneousIn :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields Q) (𝒰 : Atlas Q o) (c : Fin 𝒰.size),
      ContDiffOn ℝ ∞ (F.connectionIn (𝒰.chart c) (𝒰.triv c)) (𝒰.region c) ∧
      (∀ l : List (Fin 4), ∀ z₁ ∈ 𝒰.coreDomain c, z₁ 3 = 0 → ∃ C : ℝ, ∀ᶠ z in 𝓝[𝒰.region c] z₁,
        ‖conormalDeriv l (F.connectionIn (𝒰.chart c) (𝒰.triv c)) z‖ ≤ C) ∧
      IsPolyhomogeneousOn (𝒰.coreDomain c) (F.higgsIn (𝒰.chart c) (𝒰.triv c)) ∧
        ¬ F.IsPolyhomogeneousIn 𝒰 c := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  obtain ⟨b, hb, hbc, hbH, hbD, hb1⟩ := exists_bump 𝒰 hz₀ h0
  have hgs : tsupport (fun z => b z * (Real.log (z 3))⁻¹) ∩ {z : Coord | 0 ≤ z 3} ⊆
      domain (𝒰.chart c) := (inter_subset_inter_left _ (tsupport_mul_subset_left)).trans hbD
  let F := chartFields (𝒰.chart c) (𝒰.isOrientedChart c).1 (0 : Fin 4) 0
    (contDiffOn_bump_mul_inv_log hb hbH) hbc.mul_right hgs
    (g' := fun _ => (0 : ℝ)) contDiffOn_const HasCompactSupport.zero (by simp)
  let L : ℝ →L[ℝ] Fin 4 → ℝ := ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0
  have hA : ∀ z ∈ 𝒰.region c, F.connectionIn (𝒰.chart c) (𝒰.triv c) z =
      L (b z * (Real.log (z 3))⁻¹) := fun z hz => connectionIn_chartFields hz.1.1 hz.2
  refine ⟨_, _, _, inferInstance, _, _, F, 𝒰, c, ?_,
    exists_bound_bump_mul_inv_log 𝒰 c hb L hA, ?_, fun h => ?_⟩
  · exact (L.contDiff.comp_contDiffOn ((contDiffOn_bump_mul_inv_log hb hbH).mono
      fun z hz => hz.2)).congr hA
  · exact isPolyhomogeneousOn_zero 𝒰 c fun z hz =>
      (higgsIn_chartFields hz.1.1 hz.2).trans (Pi.single_zero _)
  · refine not_isPolyhomogeneousOn_of_eq_inv_log hz₀ h0
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) ?_ h.1
    filter_upwards [nhdsWithin_le_nhds hb1, self_mem_nhdsWithin] with z hz hzS
    show F.connectionIn (𝒰.chart c) (𝒰.triv c) z 0 = _
    rw [hA z hzS]
    simp [L, hz]

/-- **A normal component alone spoils polyhomogeneity**: on some manifold the connection and the
tangential components of the one-form are polyhomogeneous, and the normal component of the
one-form is `1 / log y` near a boundary point, so the fields are not. -/
theorem exists_normal_not_isPolyhomogeneousIn :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields Q) (𝒰 : Atlas Q o) (c : Fin 𝒰.size),
      IsPolyhomogeneousOn (𝒰.coreDomain c) (F.connectionIn (𝒰.chart c) (𝒰.triv c)) ∧
      IsPolyhomogeneousOn (𝒰.coreDomain c)
        (fun z (a : Fin 3) => F.higgsIn (𝒰.chart c) (𝒰.triv c) z a.castSucc) ∧
        ¬ F.IsPolyhomogeneousIn 𝒰 c := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  obtain ⟨b, hb, hbc, hbH, hbD, hb1⟩ := exists_bump 𝒰 hz₀ h0
  have hgs : tsupport (fun z => b z * (Real.log (z 3))⁻¹) ∩ {z : Coord | 0 ≤ z 3} ⊆
      domain (𝒰.chart c) := (inter_subset_inter_left _ (tsupport_mul_subset_left)).trans hbD
  let F := chartFields (𝒰.chart c) (𝒰.isOrientedChart c).1 (0 : Fin 4) 3
    (g := fun _ => (0 : ℝ)) contDiffOn_const HasCompactSupport.zero (by simp)
    (contDiffOn_bump_mul_inv_log hb hbH) hbc.mul_right hgs
  have hΦ : ∀ z ∈ 𝒰.region c, F.higgsIn (𝒰.chart c) (𝒰.triv c) z =
      Pi.single 3 (b z * (Real.log (z 3))⁻¹) := fun z hz => higgsIn_chartFields hz.1.1 hz.2
  refine ⟨_, _, _, inferInstance, _, _, F, 𝒰, c, ?_, ?_, fun h => ?_⟩
  · exact isPolyhomogeneousOn_zero 𝒰 c fun z hz =>
      (connectionIn_chartFields hz.1.1 hz.2).trans (Pi.single_zero _)
  · exact isPolyhomogeneousOn_zero 𝒰 c fun z hz => funext fun a => by
      rw [hΦ z hz, Pi.single_eq_of_ne
        (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne)]
      rfl
  · refine not_isPolyhomogeneousOn_of_eq_inv_log hz₀ h0
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) ?_ h.2
    filter_upwards [nhdsWithin_le_nhds hb1, self_mem_nhdsWithin] with z hz hzS
    show F.higgsIn (𝒰.chart c) (𝒰.triv c) z 3 = _
    rw [hΦ z hzS, Pi.single_eq_same, hz, Pi.one_apply, one_mul]

/-- **So does a normal component of the connection**: on some manifold its tangential components and
the one-form are polyhomogeneous, and its normal component is `1 / log y` near a boundary point. -/
theorem exists_normal_connection_not_isPolyhomogeneousIn :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields Q) (𝒰 : Atlas Q o) (c : Fin 𝒰.size),
      IsPolyhomogeneousOn (𝒰.coreDomain c)
        (fun z (a : Fin 3) => F.connectionIn (𝒰.chart c) (𝒰.triv c) z a.castSucc) ∧
      IsPolyhomogeneousOn (𝒰.coreDomain c) (F.higgsIn (𝒰.chart c) (𝒰.triv c)) ∧
        ¬ F.IsPolyhomogeneousIn 𝒰 c := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  obtain ⟨b, hb, hbc, hbH, hbD, hb1⟩ := exists_bump 𝒰 hz₀ h0
  let F := chartFields (𝒰.chart c) (𝒰.isOrientedChart c).1 (3 : Fin 4) 0
    (contDiffOn_bump_mul_inv_log hb hbH) hbc.mul_right
    ((inter_subset_inter_left _ (tsupport_mul_subset_left)).trans hbD)
    (g' := fun _ => (0 : ℝ)) contDiffOn_const HasCompactSupport.zero (by simp)
  have hA : ∀ z ∈ 𝒰.region c, F.connectionIn (𝒰.chart c) (𝒰.triv c) z =
      Pi.single 3 (b z * (Real.log (z 3))⁻¹) := fun z hz => connectionIn_chartFields hz.1.1 hz.2
  refine ⟨_, _, _, inferInstance, _, _, F, 𝒰, c, ?_, ?_, fun h => ?_⟩
  · refine isPolyhomogeneousOn_zero 𝒰 c fun z hz => funext fun a => ?_
    rw [hA z hz]
    exact Pi.single_eq_of_ne (show a.castSucc ≠ (3 : Fin 4) from (Fin.castSucc_lt_last a).ne) _
  · exact isPolyhomogeneousOn_zero 𝒰 c fun z hz =>
      (higgsIn_chartFields hz.1.1 hz.2).trans (Pi.single_zero _)
  · refine not_isPolyhomogeneousOn_of_eq_inv_log hz₀ h0
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) ?_ h.1
    filter_upwards [nhdsWithin_le_nhds hb1, self_mem_nhdsWithin] with z hz hzS
    exact (congrFun (hA z hzS) 3).trans (by rw [Pi.single_eq_same, hz, Pi.one_apply, one_mul])

/-- **A conormal pair that is not polyhomogeneous**: smooth in the interior, with all conormal
derivatives bounded near the boundary, and with a component `1 / log y` near a boundary point. -/
theorem exists_conormal_not_isPolyhomogeneousIn_pair :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas Q o) (c : Fin 𝒰.size)
      (ψ : Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      ContDiffOn ℝ ∞ ψ (𝒰.region c) ∧
      (∀ l : List (Fin 4), ∀ z₁ ∈ 𝒰.coreDomain c, z₁ 3 = 0 → ∃ C : ℝ, ∀ᶠ z in 𝓝[𝒰.region c] z₁,
        ‖conormalDeriv l ψ z‖ ≤ C) ∧
        ¬ 𝒰.IsPolyhomogeneousIn c ψ := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  obtain ⟨b, hb, -, hbH, -, hb1⟩ := exists_bump 𝒰 hz₀ h0
  let L : ℝ →L[ℝ] (Fin 4 → ℝ) × (Fin 4 → ℝ) :=
    (ContinuousLinearMap.inl ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 0)
  have hs : ContDiffOn ℝ ∞ (fun z => L (b z * (Real.log (z 3))⁻¹)) (𝒰.region c) :=
    L.contDiff.comp_contDiffOn ((contDiffOn_bump_mul_inv_log hb hbH).mono fun z hz => hz.2)
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, c, fun z => L (b z * (Real.log (z 3))⁻¹), hs,
    exists_bound_bump_mul_inv_log 𝒰 c hb L fun _ _ => rfl, fun h => ?_⟩
  refine not_isPolyhomogeneousOn_of_eq_inv_log hz₀ h0
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
      (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) ?_
    ((isPolyhomogeneousIn_iff_of_continuousOn 𝒰 c hs.continuousOn).1 h)
  filter_upwards [nhdsWithin_le_nhds hb1] with z hz
  simp [L, hz]

/-- **A pole in one chart is allowed**: on some manifold there are polyhomogeneous fields whose
one-form is `y⁻¹ dx⁰` near a boundary point. -/
theorem exists_isPolyhomogeneousIn_pole :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (F : Fields Q) (𝒰 : Atlas Q o) (c : Fin 𝒰.size),
      ∃ z₀ ∈ 𝒰.coreDomain c, z₀ 3 = 0 ∧
        (∀ᶠ z in 𝓝[𝒰.region c] z₀,
          F.higgsIn (𝒰.chart c) (𝒰.triv c) z = Pi.single 0 (z 3)⁻¹) ∧
        F.IsPolyhomogeneousIn 𝒰 c := by
  obtain ⟨𝒰⟩ := nonempty_atlas_and_boundary.1
  obtain ⟨c, z₀, hz₀, h0⟩ := nonempty_atlas_and_boundary.2 𝒰
  obtain ⟨b, hb, hbc, -, hbD, hb1⟩ := exists_bump 𝒰 hz₀ h0
  have hg : ContDiffOn ℝ ∞ (fun z => b z * (z 3)⁻¹) {z | 0 < z 3} :=
    hb.contDiffOn.mul ((contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn.inv fun z hz => ne_of_gt hz)
  have hgs : tsupport (fun z => b z * (z 3)⁻¹) ∩ {z : Coord | 0 ≤ z 3} ⊆
      domain (𝒰.chart c) := (inter_subset_inter_left _ (tsupport_mul_subset_left)).trans hbD
  let F := chartFields (𝒰.chart c) (𝒰.isOrientedChart c).1 (0 : Fin 4) 0
    (g := fun _ => (0 : ℝ)) contDiffOn_const HasCompactSupport.zero (by simp)
    hg hbc.mul_right hgs
  have hΦ : ∀ z ∈ 𝒰.region c, F.higgsIn (𝒰.chart c) (𝒰.triv c) z =
      Pi.single 0 (b z * (z 3)⁻¹) := fun z hz => higgsIn_chartFields hz.1.1 hz.2
  refine ⟨_, _, _, inferInstance, _, _, F, 𝒰, c, z₀, hz₀, h0, ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hb1, self_mem_nhdsWithin] with z hz hzR
    rw [hΦ z hzR, hz, Pi.one_apply, one_mul]
  · refine fields_isPolyhomogeneousIn_of_rpow F 𝒰 c 0 (-1) (A := fun _ => 0)
      (Φ := fun z => b z • (Pi.single 0 1 : Fin 4 → ℝ)) contDiffOn_const
      (hb.contDiffOn.smul contDiffOn_const) (fun z hz => ?_) fun z hz => ?_
    · rw [smul_zero]
      exact (connectionIn_chartFields hz.1.1 hz.2).trans (Pi.single_zero _)
    · rw [hΦ z hz, Real.rpow_neg_one]
      funext k
      by_cases hk : k = 0
      · subst hk; simp [mul_comm]
      · simp [Pi.single_eq_of_ne hk]

end KapustinWitten.PolyhomogeneousFieldsSanity

end
