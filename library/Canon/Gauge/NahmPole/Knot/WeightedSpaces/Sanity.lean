/-
Tests of the doubly weighted spaces along a knot.
-/
import Canon.Gauge.NahmPole.Knot.WeightedSpaces
import Canon.Gauge.NahmPole.EdgeSobolev.Sanity
import Canon.Gauge.NahmPole.Knot.WeightedSpaces.Witnesses.BallKnot
import Canon.Lemmas.FurtherTheory.NahmPole.IteratedOperator
import Canon.Lemmas.FurtherTheory.NahmPole.KnotAtlas
import Canon.Lemmas.FurtherTheory.NahmPole.KnotDistance
import Canon.Lemmas.FurtherTheory.NahmPole.StraightChart
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Conjugation
import Canon.Lemmas.StatementNotions.NahmPole.RadialIntegral

/-!
# Tests for the weighted spaces along a knot

* `exists_isKnotDistance_ballCircle`, `not_isKnotDistance_const`: the circle in the boundary of
  the ball has a distance, and no constant is one.
* `eq_of_rep`, `eq_of_rep_value`, `IsIteratedLinearisationOn.unique`: elements and the
  linearisation are determined.
* `exists_rep_of_distance`, `exists_rep_value_of_distance`: all distances to the link give the
  same spaces.
* `exists_equiv_edgeSobolev`, `exists_equiv_edgeLebesgue`, `exists_isIteratedLinearisationOn_iff`:
  with equal weights these are the edge spaces and the same linearisation.
* `exists_equiv_logWeight`, `completeSpace`: in general they are `exp f` times edge spaces, `f` a
  smooth substitute of `(μ - ν) log R`, and complete.
* `exists_iteratedEdgeLebesgue_radial_iff`, `exists_iteratedEdgeSobolev_radial_iff`: at a point of
  the knot, for every distance, `R^a s^ν` is in the spaces exactly for `μ - 3/2 < a`.
* `exists_iteratedEdgeLebesgue_normal_iff`, `exists_iteratedEdgeSobolev_normal_iff`: off the knot
  `y^a` is in the spaces exactly for `ν - 1/2 < a`, whatever `μ` is.
* `exists_isIteratedLinearisationOn_of_nahmPole`: at a Nahm pole it exists for all weights.
* `exists_isIteratedLinearisationOn_ball`, `exists_isIteratedLinearisationOn_power`,
  `exists_not_isIteratedLinearisationOn_zero`: along the circle it exists for every pair of
  weights, takes `y^a` to `a y^{a-1}`, and is not zero.
* `exists_constant_weight`: for the empty link and `R = 2` they are the edge spaces with weight
  `ν`, the norms multiplied by `2 ^ (ν - μ)`.
-/

noncomputable section

namespace KapustinWitten.WeightedSpacesSanity

open Set MeasureTheory Filter KapustinWitten KapustinWitten.BallModel
open scoped Manifold ContDiff Bundle Topology ENNReal

set_option maxSynthPendingDepth 3

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {𝒰 : Atlas P o} {k : ℕ} {K : Fin k → Set W} {ρ ρ' : W → ℝ} {hρ : IsKnotDistance K ρ}
  {hρ' : IsKnotDistance K ρ'} {mu nu : ℝ}

/-! ### Powers of a distance -/

theorem radialPower_self (c : Fin 𝒰.size) (z : Coord) :
    𝒰.radialPower ρ (nu - nu) c z = 1 := by
  simp [Atlas.radialPower]

theorem pos_of_mem_region (hρ : IsKnotDistance K ρ) {c : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.region c) : 0 < ρ (param (𝒰.chart c) z) :=
  hρ.pos_of_mem_interior ((param_mem_interior_iff (𝒰.isOrientedChart c).1 hz.1.1).2 hz.2)

theorem radialPower_mul_neg (hρ : IsKnotDistance K ρ) (a : ℝ) {c : Fin 𝒰.size} {z : Coord}
    (hz : z ∈ 𝒰.region c) : 𝒰.radialPower ρ a c z * 𝒰.radialPower ρ (-a) c z = 1 := by
  rw [Atlas.radialPower, Atlas.radialPower, ← Real.rpow_add (pos_of_mem_region hρ hz),
    add_neg_cancel, Real.rpow_zero]

theorem continuousOn_radialPower (hρ : IsKnotDistance K ρ) (a : ℝ) (c : Fin 𝒰.size) :
    ContinuousOn (𝒰.radialPower ρ a c) (𝒰.region c) :=
  (hρ.1.comp_continuousOn ((contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn.mono
    fun _ hz => hz.1.1)).rpow_const fun _ hz => Or.inl (pos_of_mem_region hρ hz).ne'

theorem rpow_le_max {r lo hi : ℝ} (h0 : 0 < lo) (h : lo ≤ r) (h' : r ≤ hi) (p : ℝ) :
    r ^ p ≤ max (lo ^ p) (hi ^ p) := by
  rcases le_total 0 p with hp | hp
  · exact le_max_of_le_right (Real.rpow_le_rpow (h0.le.trans h) h' hp)
  · exact le_max_of_le_left (Real.rpow_le_rpow_of_nonpos h0 h hp)

theorem rpow_le_mul_rpow {r s lo hi : ℝ} (h0 : 0 < lo) (hs : 0 < s) (h : lo * s ≤ r)
    (h' : r ≤ hi * s) (p : ℝ) : r ^ p ≤ max (lo ^ p) (hi ^ p) * s ^ p := by
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hs p),
    ← Real.div_rpow ((mul_nonneg h0.le hs.le).trans h) hs.le]
  exact rpow_le_max h0 ((le_div_iff₀ hs).2 h) ((div_le_iff₀ hs).2 h') p

/-! ### Elements, their determination and independence of the distance -/

/-- A weighted form whose product with `R^{ν-μ}` is square integrable is an element. -/
theorem exists_element [CompleteSpace 𝔸] (hρ : IsKnotDistance K ρ)
    {j : Fin 𝒰.size → Coord → OneJet 𝔸 × OneJet 𝔸}
    (hm : ∀ c, MemLp (fun z => 𝒰.radialPower ρ (-(mu - nu)) c z • j c z) 2
      (volume.restrict (𝒰.region c)))
    (h1 : 𝒰.IsWeightedForm nu fun c z => (j c z).1)
    (h2 : 𝒰.IsWeightedForm nu fun c z => (j c z).2) :
    ∃ f : IteratedEdgeSobolev 𝒰 hρ mu nu,
      ∀ c, f.rep c =ᵐ[volume.restrict (𝒰.region c)] j c := by
  have key : ∀ c, ∀ z ∈ 𝒰.region c,
      𝒰.radialPower ρ (mu - nu) c z • 𝒰.radialPower ρ (-(mu - nu)) c z • j c z = j c z :=
    fun c z hz => by rw [smul_smul, radialPower_mul_neg hρ _ hz, one_smul]
  refine ⟨⟨fun c => (hm c).toLp _, _, fun c => (hm c).coeFn_toLp, h1.congr fun c => ?_,
    h2.congr fun c => ?_⟩, fun c => ?_⟩
  · filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
    exact (congrArg Prod.fst (key c z hz)).symm
  · filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
    exact (congrArg Prod.snd (key c z hz)).symm
  · filter_upwards [(hm c).coeFn_toLp, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
      with z hz hzr
    show 𝒰.radialPower ρ (mu - nu) c z • (hm c).toLp _ z = j c z
    rw [hz, key c z hzr]

/-- A weighted value whose product with `R^{ν-μ}` is square integrable is an element. -/
theorem exists_element_value (hρ : IsKnotDistance K ρ) {v : Fin 𝒰.size → Coord → Target 𝔸}
    (hm : ∀ c, MemLp (fun z => 𝒰.radialPower ρ (-(mu - nu)) c z • v c z) 2
      (volume.restrict (𝒰.region c)))
    (h : 𝒰.IsWeightedValue nu v) :
    ∃ e : IteratedEdgeLebesgue 𝒰 hρ mu nu,
      ∀ c, e.rep c =ᵐ[volume.restrict (𝒰.region c)] v c := by
  have key : ∀ c, ∀ z ∈ 𝒰.region c,
      𝒰.radialPower ρ (mu - nu) c z • 𝒰.radialPower ρ (-(mu - nu)) c z • v c z = v c z :=
    fun c z hz => by rw [smul_smul, radialPower_mul_neg hρ _ hz, one_smul]
  refine ⟨⟨fun c => (hm c).toLp _, _, fun c => (hm c).coeFn_toLp, h.congr fun c => ?_⟩,
    fun c => ?_⟩
  · filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
    exact (key c z hz).symm
  · filter_upwards [(hm c).coeFn_toLp, ae_restrict_mem (𝒰.isOpen_region c).measurableSet]
      with z hz hzr
    show 𝒰.radialPower ρ (mu - nu) c z • (hm c).toLp _ z = v c z
    rw [hz, key c z hzr]

/-- An element is determined by its jets. -/
theorem eq_of_rep [CompleteSpace 𝔸] {f f' : IteratedEdgeSobolev 𝒰 hρ mu nu}
    (h : ∀ c, f.rep c =ᵐ[volume.restrict (𝒰.region c)] f'.rep c) : f = f' := by
  refine Subtype.ext (funext fun c => Lp.ext ?_)
  filter_upwards [h c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
  exact smul_right_injective _ (Real.rpow_pos_of_pos (pos_of_mem_region hρ hzr) _).ne' hz

/-- A value is determined by its components. -/
theorem eq_of_rep_value {f f' : IteratedEdgeLebesgue 𝒰 hρ mu nu}
    (h : ∀ c, f.rep c =ᵐ[volume.restrict (𝒰.region c)] f'.rep c) : f = f' := by
  refine Subtype.ext (funext fun c => Lp.ext ?_)
  filter_upwards [h c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
  exact smul_right_injective _ (Real.rpow_pos_of_pos (pos_of_mem_region hρ hzr) _).ne' hz

theorem IsIteratedLinearisationOn.unique [CompleteSpace 𝔸]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P}
    {T T' : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)}
    (h : IsIteratedLinearisationOn g F T) (h' : IsIteratedLinearisationOn g F T') : T = T' :=
  ContinuousLinearMap.ext fun f => eq_of_rep_value fun c => by
    filter_upwards [h f c, h' f c] with z hz hz'
    exact hz.trans hz'.symm

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Two distances to a link in a compact manifold are comparable. -/
theorem exists_comparable [CompactSpace W] (hρ : IsKnotDistance K ρ) (hρ' : IsKnotDistance K ρ') :
    ∃ L : ℝ, 0 < L ∧ ∀ x, ρ x ≤ L * ρ' x ∧ ρ' x ≤ L * ρ x := by
  obtain ⟨L, hL, h⟩ := isCompact_univ.induction_on
    (p := fun S : Set W => ∃ L : ℝ, 0 < L ∧ ∀ x ∈ S, ρ x ≤ L * ρ' x ∧ ρ' x ≤ L * ρ x)
    ⟨1, one_pos, fun x hx => hx.elim⟩
    (fun s t hst ⟨L, hL, h⟩ => ⟨L, hL, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨L, hL, h⟩ ⟨L', hL', h'⟩ => ⟨L + L', by positivity, fun x hx => by
      have a := hρ.2.1 x
      have a' := hρ'.2.1 x
      rcases hx with hx | hx
      · have b := h x hx
        constructor <;> nlinarith
      · have b := h' x hx
        constructor <;> nlinarith⟩)
    fun x _ => by
      obtain ⟨L, hL, h⟩ := hρ.eventually_comparable hρ' x
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, L, hL, fun y hy => hy⟩
  exact ⟨L, hL, fun x => h x (mem_univ x)⟩

theorem rescale_memLp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hρ : IsKnotDistance K ρ) (hρ' : IsKnotDistance K ρ') (a : ℝ) (c : Fin 𝒰.size) {v : Coord → V}
    (hv : MemLp v 2 (volume.restrict (𝒰.region c))) :
    MemLp (fun z => 𝒰.radialPower ρ' (-a) c z • 𝒰.radialPower ρ a c z • v z) 2
      (volume.restrict (𝒰.region c)) := by
  have := EdgeSobolevSanity.compactSpace_of_atlas 𝒰
  obtain ⟨L, hL, hC⟩ := exists_comparable hρ hρ'
  have hm : MeasurableSet (𝒰.region c) := (𝒰.isOpen_region c).measurableSet
  refine (hv.norm.const_mul (max (L⁻¹ ^ a) (L ^ a))).mono
    (((continuousOn_radialPower hρ' _ c).aestronglyMeasurable hm).smul
      (((continuousOn_radialPower hρ _ c).aestronglyMeasurable hm).smul hv.aestronglyMeasurable))
    ?_
  filter_upwards [ae_restrict_mem hm] with z hz
  obtain ⟨h1, h2⟩ := hC (param (𝒰.chart c) z)
  have hr' := pos_of_mem_region hρ' hz
  have hr := pos_of_mem_region hρ hz
  have hle := rpow_le_mul_rpow (inv_pos.2 hL) hr' ((inv_mul_le_iff₀ hL).2 h2) h1 a
  have hk : 𝒰.radialPower ρ' (-a) c z * 𝒰.radialPower ρ a c z ≤ max (L⁻¹ ^ a) (L ^ a) := by
    rw [Atlas.radialPower, Atlas.radialPower, Real.rpow_neg hr'.le,
      inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr' a), mul_comm]
    exact hle
  rw [smul_smul, norm_smul, Atlas.radialPower, Atlas.radialPower,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hr'.le _) (Real.rpow_nonneg hr.le _)),
    norm_mul, norm_norm, Real.norm_of_nonneg (le_max_of_le_right (Real.rpow_nonneg hL.le a))]
  exact mul_le_mul_of_nonneg_right hk (norm_nonneg _)

/-- **Independence of the distance**: all distances to the link give the same values. -/
theorem exists_rep_value_of_distance (hρ' : IsKnotDistance K ρ')
    (f : IteratedEdgeLebesgue 𝒰 hρ mu nu) :
    ∃ f' : IteratedEdgeLebesgue 𝒰 hρ' mu nu,
      ∀ c, f'.rep c =ᵐ[volume.restrict (𝒰.region c)] f.rep c := by
  obtain ⟨v, hv, h⟩ := f.2
  exact exists_element_value hρ' (fun c => rescale_memLp hρ hρ' _ c (Lp.memLp (f.1 c)))
    (h.congr fun c => (hv c).mono fun z hz => congrArg (𝒰.radialPower ρ (mu - nu) c z • ·) hz.symm)

/-- **Independence of the distance**: all distances to the link give the same Sobolev space. -/
theorem exists_rep_of_distance [CompleteSpace 𝔸] (hρ' : IsKnotDistance K ρ')
    (f : IteratedEdgeSobolev 𝒰 hρ mu nu) :
    ∃ f' : IteratedEdgeSobolev 𝒰 hρ' mu nu,
      ∀ c, f'.rep c =ᵐ[volume.restrict (𝒰.region c)] f.rep c := by
  obtain ⟨v, hv, h1, h2⟩ := f.2
  exact exists_element hρ' (j := f.rep) (fun c => rescale_memLp hρ hρ' _ c (Lp.memLp (f.1 c)))
    (h1.congr fun c => (hv c).mono fun z hz => by simp [IteratedEdgeSobolev.rep, hz])
    (h2.congr fun c => (hv c).mono fun z hz => by simp [IteratedEdgeSobolev.rep, hz])

/-- **The source's fields away from the knot.**  At fields with a Nahm pole, where the operator has
terms in `1/y`, the linearisation exists and is unique for every distance and pair of weights. -/
theorem exists_isIteratedLinearisationOn_of_nahmPole [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
    [T2Space W]
    {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)} {F : Fields P} {t : Fin 3 → 𝔸}
    (hpole : IsNahmPole g o t F)
    (hlie : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (Gauge.lieAlgebra G),
        X * Y - Y * X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    (𝒰 : Atlas P o) (hρ : IsKnotDistance K ρ) (mu nu : ℝ) :
    ∃! T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1),
      IsIteratedLinearisationOn g F T := by
  have := EdgeSobolevSanity.compactSpace_of_atlas 𝒰
  obtain ⟨T, hT⟩ := exists_isIteratedLinearisationOn
    (isEdgeElliptic_of_isNahmPole hlie hpole) hlie 𝒰 hρ mu nu
  exact ⟨T, hT, fun T' hT' => IsIteratedLinearisationOn.unique hT' hT⟩

/-! ### Equal weights -/

section Equal

variable (hρ : IsKnotDistance K ρ) (nu)

/-- With equal weights the space of values is the edge space. -/
theorem exists_equiv_edgeLebesgue (𝒰 : Atlas P o) :
    ∃ e : IteratedEdgeLebesgue 𝒰 hρ nu nu ≃L[ℝ] EdgeLebesgue 𝒰 nu,
      ∀ f c z, (e f).rep c z = f.rep c z := by
  have h : iteratedEdgeLebesgueSubmodule 𝒰 ρ nu nu = edgeLebesgueSubmodule 𝒰 nu := by
    ext F
    constructor
    · rintro ⟨v, e, h⟩
      exact ⟨v, e, by simpa only [radialPower_self, one_smul] using h⟩
    · rintro ⟨v, e, h⟩
      exact ⟨v, e, by simpa only [radialPower_self, one_smul] using h⟩
  refine ⟨ContinuousLinearEquiv.ofEq _ _ h, fun f c z => ?_⟩
  simp only [IteratedEdgeLebesgue.rep, radialPower_self, one_smul]
  rfl

variable [CompleteSpace 𝔸]

/-- With equal weights the Sobolev space is the edge space. -/
theorem exists_equiv_edgeSobolev (𝒰 : Atlas P o) :
    ∃ e : IteratedEdgeSobolev 𝒰 hρ nu nu ≃L[ℝ] EdgeSobolev 𝒰 nu,
      ∀ f c z, (e f).rep c z = f.rep c z := by
  have h : iteratedEdgeSobolevSubmodule 𝒰 hρ nu nu = edgeSobolevSubmodule 𝒰 nu := by
    ext F
    constructor
    · rintro ⟨v, e, h1, h2⟩
      exact ⟨v, e, by simpa only [radialPower_self, one_smul] using h1,
        by simpa only [radialPower_self, one_smul] using h2⟩
    · rintro ⟨v, e, h1, h2⟩
      exact ⟨v, e, by simpa only [radialPower_self, one_smul] using h1,
        by simpa only [radialPower_self, one_smul] using h2⟩
  refine ⟨ContinuousLinearEquiv.ofEq _ _ h, fun f c z => ?_⟩
  simp only [IteratedEdgeSobolev.rep, radialPower_self, one_smul]
  rfl

/-- With equal weights the linearisation is that between the edge spaces. -/
theorem exists_isIteratedLinearisationOn_iff (𝒰 : Atlas P o) :
    ∃ (e : IteratedEdgeSobolev 𝒰 hρ nu nu ≃L[ℝ] EdgeSobolev 𝒰 nu)
      (e' : IteratedEdgeLebesgue 𝒰 hρ (nu - 1) (nu - 1) ≃L[ℝ] EdgeLebesgue 𝒰 (nu - 1)),
      (∀ f c z, (e f).rep c z = f.rep c z) ∧ (∀ f c z, (e' f).rep c z = f.rep c z) ∧
      ∀ (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
          (fun x : W => TangentSpace (𝓡∂ 4) x)) (F : Fields P)
        (T : EdgeSobolev 𝒰 nu →L[ℝ] EdgeLebesgue 𝒰 (nu - 1)),
        IsIteratedLinearisationOn g F
            (e'.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)) ↔
          IsLinearisationOn g F T := by
  obtain ⟨e, he⟩ := exists_equiv_edgeSobolev nu hρ 𝒰
  obtain ⟨e', he'⟩ := exists_equiv_edgeLebesgue (nu - 1) hρ 𝒰
  refine ⟨e, e', he, he', fun g F T => ?_⟩
  have hv : ∀ v c z, (e'.symm v).rep c z = v.rep c z := fun v c z => by
    rw [← he', e'.apply_symm_apply]
  constructor
  · intro h f c
    filter_upwards [h (e.symm f) c] with z hz
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hv,
      e.apply_symm_apply] at hz
    rwa [← he (e.symm f), e.apply_symm_apply] at hz
  · intro h f c
    filter_upwards [h (e f) c] with z hz
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hv]
    rwa [← he]

end Equal

/-- **The spaces are `exp f` times edge spaces**, for a function `f` smooth inside within a bounded
distance of `(μ - ν) log R`. -/
theorem exists_equiv_logWeight [CompleteSpace 𝔸] [T2Space W] (hρ : IsKnotDistance K ρ)
    (𝒰 : Atlas P o) (mu nu : ℝ) :
    ∃ f : W → ℝ, IsLogWeight ρ (mu - nu) f ∧
      ∃ e : IteratedEdgeSobolev 𝒰 hρ mu nu ≃L[ℝ] EdgeSobolev 𝒰 nu, ∀ u c,
        ∀ᵐ z ∂volume.restrict (𝒰.region c),
          (e u).rep c z |>.1.1 = Real.exp (-f (param (𝒰.chart c) z)) • (u.rep c z).1.1 := by
  have := EdgeSobolevSanity.compactSpace_of_atlas 𝒰
  obtain ⟨f, hf⟩ := exists_isLogWeight hρ (mu - nu)
  obtain ⟨e, he⟩ := exists_equiv_iteratedSobolev hρ hf 𝒰
  refine ⟨f, hf, e, fun u c => (he u c).mono fun z hz => ?_⟩
  rw [hz]
  rfl

/-- The doubly weighted Sobolev space is a Banach space. -/
theorem completeSpace [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [T2Space W] :
    CompleteSpace (IteratedEdgeSobolev 𝒰 hρ mu nu) := by
  obtain ⟨-, -, e, -⟩ := exists_equiv_logWeight hρ 𝒰 mu nu
  have := EdgeSobolevSanity.completeSpace 𝒰 nu
  exact (completeSpace_congr (e := e.toLinearEquiv.toEquiv) e.isUniformEmbedding).2 inferInstance

/-! ### The circle in the boundary of the ball -/

theorem iUnion_ballCircle : (⋃ j, (![ballCircle] : Fin 1 → Set Ball) j) = ballCircle := by
  simp [iUnion_const]

/-- The circle in the boundary of the ball has a distance. -/
theorem exists_isKnotDistance_ballCircle : ∃ ρ, IsKnotDistance ![ballCircle] ρ :=
  exists_isKnotDistance isBoundaryLink_ballCircle

/-- **A non-example**: no constant is a distance to the circle, so none is a datum of the spaces
along it. -/
theorem not_isKnotDistance_const (r : ℝ) : ¬ IsKnotDistance ![ballCircle] fun _ => r := fun h => by
  obtain ⟨hc, hn⟩ := KnotCircles.isCompact_circle (one_pos (α := ℝ))
  obtain ⟨q, hq⟩ := hn.nonempty
  have hx : inversionChart.symm q ∈ ⋃ j, (![ballCircle] : Fin 1 → Set Ball) j := by
    rw [iUnion_ballCircle]
    exact ⟨q, hq, rfl⟩
  have h0 := (h.2.2.1 _).2 hx
  have hint : Manifold.ClosedBall.mk (0 : EuclideanSpace ℝ (Fin 4)) (by simp) ∈
      interiorOpens Ball := by
    show _ ∈ (𝓡∂ 4).interior Ball
    rw [← ModelWithCorners.compl_boundary, Manifold.ClosedBall.boundary_eq]
    simp
  exact (h.pos_of_mem_interior hint).ne' h0

variable {ρ₁ : Ball → ℝ}

/-- At a point of the circle there are an atlas and a bump seen by one straightening chart only,
on whose support a distance is comparable to the distance to the axis. -/
theorem exists_atlas_knot (hρ : IsKnotDistance ![ballCircle] ρ₁) :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (b : Coord → ℝ) (z₀ : Coord) (U : Set Coord) (m M : ℝ),
      (ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
        ∀ d, d ≠ c → ∀ z ∈ tsupport b, 0 < z 3 → param (𝒰.chart c) z ∉ 𝒰.core d) ∧
      IsStraightAlong (𝒰.chart c) ballCircle ∧ param (𝒰.chart c) z₀ ∈ ballCircle ∧
      (z₀ ∈ domain (𝒰.chart c) ∧ Fin.tail z₀ = 0) ∧
      (IsOpen U ∧ z₀ ∈ U ∧ U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
        ∀ z ∈ U, z ∈ tsupport b ∧ b z = 1) ∧
      0 < m ∧ 0 < M ∧ ∀ z ∈ tsupport b, 0 < z 3 →
        m * AxisPower.axisDistance z ≤ ρ₁ (param (𝒰.chart c) z) ∧
          ρ₁ (param (𝒰.chart c) z) ≤ M * AxisPower.axisDistance z := by
  obtain ⟨hc, hn⟩ := KnotCircles.isCompact_circle (one_pos (α := ℝ))
  obtain ⟨q, hq⟩ := hn.nonempty
  set x := inversionChart.symm q
  have hx : x ∈ ballCircle := ⟨q, hq, rfl⟩
  obtain ⟨σ, s, hs, hsrc⟩ := exists_arcChart hx
  obtain ⟨χ, hχ, hxχ, -, hstr⟩ := exists_isOrientedChart_isStraightAlong
    (Manifold.ClosedBall.orientation 4) (arcChart_mem_maximalAtlas σ s)
    (isStraightAlong_arcChart σ s hs) hsrc
  obtain ⟨m, M, hm, hM, hev⟩ := hρ.eventually_bounds hχ.1
    (by rwa [iUnion_ballCircle]) (by rwa [iUnion_ballCircle]) hxχ
  obtain ⟨𝒰, c, b, U, hc', hb, hbc, hV, hs', hd, hU, hUz, hUr, hU1⟩ :=
    exists_atlas_bump (P := bundle (⊤ : Submonoid ℝ)) hχ (i := PUnit.unit) (subset_univ _) hxχ hev
  subst hc'
  refine ⟨𝒰, c, b, coords (𝒰.chart c) x, U, m, 2 * M, ⟨hb, hbc, hs', hd⟩, hstr, ?_,
    ⟨coords_mem_domain hxχ, ?_⟩,
    ⟨hU, hUz, hUr, fun z hz => ⟨(hU1 z hz).1, (hU1 z hz).2.1⟩⟩, hm, by linarith,
    fun z hz hy => ?_⟩
  · rwa [param_coords hxχ]
  · obtain ⟨h1, h2, h3⟩ := (hstr x hxχ).1 hx
    funext i
    fin_cases i <;> simp [Fin.tail, h1, h2, h3]
  · obtain ⟨hzd, hzV⟩ := hV ⟨hz, hy.le⟩
    obtain ⟨h1, h2⟩ := hzV
    rw [coords_param hzd] at h1 h2
    obtain ⟨a1, a2⟩ := axisDist_le_norm_tail z
    unfold AxisPower.axisDistance
    constructor
    · exact (mul_le_mul_of_nonneg_left a2 hm.le).trans h1
    · calc ρ₁ (param (𝒰.chart c) z) ≤ M * axisDist z := h2
        _ ≤ M * (2 * ‖Fin.tail z‖) := mul_le_mul_of_nonneg_left a1 hM.le
        _ = 2 * M * ‖Fin.tail z‖ := by ring

/-- At a boundary point off the circle there are an atlas and a bump seen by one chart only, on
whose support a distance is bounded above and below. -/
theorem exists_atlas_off_knot (hρ : IsKnotDistance ![ballCircle] ρ₁) :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (b : Coord → ℝ) (z₁ : Coord) (U : Set Coord) (lo hi : ℝ),
      (ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ tsupport b ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
        ∀ d, d ≠ c → ∀ z ∈ tsupport b, 0 < z 3 → param (𝒰.chart c) z ∉ 𝒰.core d) ∧
      param (𝒰.chart c) z₁ ∉ ballCircle ∧ z₁ 3 = 0 ∧
      (IsOpen U ∧ z₁ ∈ U ∧ U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
        ∀ z ∈ U, z ∈ tsupport b ∧ b z = 1 ∧ fderiv ℝ b z = 0) ∧
      0 < lo ∧ ∀ z ∈ tsupport b, 0 < z 3 →
        lo ≤ ρ₁ (param (𝒰.chart c) z) ∧ ρ₁ (param (𝒰.chart c) z) ≤ hi := by
  obtain ⟨𝒰₀, c₀, -, z₀, -, -, -, -, hstr, -, ⟨hz₀, ht⟩, -, -, -, -⟩ := exists_atlas_knot hρ
  set χ := 𝒰₀.chart c₀
  have hχ := 𝒰₀.isOrientedChart c₀
  obtain ⟨D, hD, hDeq⟩ := exists_isOpen_domain_eq χ
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hD.mem_nhds (hDeq ▸ hz₀ : _).1)
  have h3 : z₀ 3 = 0 := congrFun ht 2
  set z₁ : Coord := z₀ + Pi.single 1 (r / 2) with hz₁
  have h13 : z₁ 3 = 0 := by simp [hz₁, h3]
  have hz₁d : z₁ ∈ domain χ := by
    rw [hDeq]
    refine ⟨hball ?_, h13.ge⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
      Real.norm_of_nonneg (by linarith)]
    linarith
  have hx : param χ z₁ ∈ χ.source := param_mem_source hz₁d
  have hoff : param χ z₁ ∉ ballCircle := fun h => by
    have h1 := ((hstr _ hx).1 h).1
    rw [coords_param hz₁d] at h1
    have : z₀ 1 = 0 := congrFun ht 0
    simp [hz₁, this] at h1
    linarith
  have hpos : 0 < ρ₁ (param χ z₁) := (hρ.2.1 _).lt_of_ne fun h => hoff
    (by simpa [iUnion_ballCircle] using (hρ.2.2.1 _).1 h.symm)
  set x' := param χ z₁
  obtain ⟨𝒰, c, b, U, hc', hb, hbc, hV, hs', hd, hU, hUz, hUr, hU1⟩ :=
    exists_atlas_bump (P := bundle (⊤ : Submonoid ℝ)) hχ (i := PUnit.unit) (subset_univ _) hx
      (hρ.1.continuousAt.preimage_mem_nhds
        (Ioo_mem_nhds (show ρ₁ x' / 2 < ρ₁ x' by linarith) (show ρ₁ x' < 2 * ρ₁ x' by linarith)))
  refine ⟨𝒰, c, b, z₁, U, ρ₁ x' / 2, 2 * ρ₁ x', ⟨hb, hbc, hs', hd⟩, ?_, h13,
    ⟨hU, ?_, hUr, hU1⟩, by linarith, fun z hz hy => ?_⟩
  · rw [hc']
    exact hoff
  · rwa [coords_param hz₁d] at hUz
  · rw [hc']
    obtain ⟨-, h1, h2⟩ := hV ⟨hz, hy.le⟩
    exact ⟨h1.le, h2.le⟩

/-- A translate of a half box about a point of the axis lies in a ball about that point. -/
theorem halfBox_subset_ball {z₀ : Coord} (ht : Fin.tail z₀ = 0) {r : ℝ} (hr : 0 < r) :
    AxisPower.halfBox (z₀ 0) r ⊆ Metric.ball z₀ r ∩ {z | 0 < z 3} := by
  rintro z ⟨⟨h0, h0'⟩, h1, h2⟩
  refine ⟨?_, h2⟩
  rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]
  intro i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨n, rfl⟩
  · rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith, by linarith⟩
  · rw [Pi.sub_apply, show z₀ n.succ = 0 from congrFun ht n, sub_zero]
    exact lt_of_le_of_lt (norm_le_pi_norm (Fin.tail z : Fin 3 → ℝ) n) h1

/-- Where a function bounds `R^p` from above near a point of the axis and is square integrable,
`-3/2 < p`. -/
theorem neg_three_half_lt {𝒰 : Atlas (bundle (⊤ : Submonoid ℝ))
      (Manifold.ClosedBall.orientation 4)} {c : Fin 𝒰.size} {z₀ : Coord} {U : Set Coord}
    (ht : Fin.tail z₀ = 0) (hU : IsOpen U) (hUz : z₀ ∈ U)
    (hUr : U ∩ {z | 0 < z 3} ⊆ 𝒰.region c) {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hb : ∀ z ∈ U, 0 < z 3 → m * AxisPower.axisDistance z ≤ ρ₁ (param (𝒰.chart c) z) ∧
      ρ₁ (param (𝒰.chart c) z) ≤ M * AxisPower.axisDistance z)
    {p A : ℝ} {g : Coord → ℝ} (hg : MemLp g 2 (volume.restrict (𝒰.region c)))
    (h : ∀ᵐ z ∂volume.restrict (U ∩ {z | 0 < z 3}), 𝒰.radialPower ρ₁ p c z ≤ A * ‖g z‖) :
    -(3 / 2) < p := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hUz)
  have hsub : AxisPower.halfBox (z₀ 0) r ⊆ U ∩ {z | 0 < z 3} := fun z hz =>
    ⟨hball (halfBox_subset_ball ht hr hz).1, (halfBox_subset_ball ht hr hz).2⟩
  refine (AxisPower.memLp_axisDistance_iff (z₀ 0) hr p).1 ?_
  refine ((hg.norm.const_mul (max (M⁻¹ ^ p) (m⁻¹ ^ p) * A)).mono_measure
    (Measure.restrict_mono (hsub.trans hUr) le_rfl)).mono
    (AxisPower.continuous_axisDistance.measurable.pow_const p).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h,
    ae_restrict_mem (AxisPower.measurableSet_halfBox (z₀ 0) r)] with z hz hzb
  obtain ⟨hzU, hy⟩ := hsub hzb
  obtain ⟨h1, h2⟩ := hb z hzU hy
  have ha := AxisPower.axisDistance_pos hy
  have hle := rpow_le_mul_rpow (inv_pos.2 hM) ((mul_pos hm ha).trans_le h1)
    ((inv_mul_le_iff₀ hM).2 h2) (by rw [← div_eq_inv_mul, le_div_iff₀ hm, mul_comm]; exact h1) p
  have hk : 0 ≤ max (M⁻¹ ^ p) (m⁻¹ ^ p) :=
    le_max_of_le_left (Real.rpow_nonneg (inv_pos.2 hM).le p)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg ha.le p), norm_mul, norm_norm]
  calc AxisPower.axisDistance z ^ p
      ≤ max (M⁻¹ ^ p) (m⁻¹ ^ p) * (A * ‖g z‖) := hle.trans (mul_le_mul_of_nonneg_left hz hk)
    _ = max (M⁻¹ ^ p) (m⁻¹ ^ p) * A * ‖g z‖ := by ring
    _ ≤ ‖max (M⁻¹ ^ p) (m⁻¹ ^ p) * A‖ * ‖g z‖ :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)

/-- A function bounded by `R^p` times a bump at a point of the axis is square integrable for
`-3/2 < p`. -/
theorem memLp_of_le_radialPower {𝒰 : Atlas (bundle (⊤ : Submonoid ℝ))
      (Manifold.ClosedBall.orientation 4)} {c : Fin 𝒰.size} {z₀ : Coord}
    (ht : Fin.tail z₀ = 0) {b : Coord → ℝ} (hbc : HasCompactSupport b) {m M : ℝ} (hm : 0 < m)
    (hb : ∀ z ∈ tsupport b, 0 < z 3 → m * AxisPower.axisDistance z ≤ ρ₁ (param (𝒰.chart c) z) ∧
      ρ₁ (param (𝒰.chart c) z) ≤ M * AxisPower.axisDistance z)
    {p A : ℝ} (hp : -(3 / 2) < p) {V : Type*} [NormedAddCommGroup V] {g : Coord → V}
    (hg : AEStronglyMeasurable g (volume.restrict (𝒰.region c)))
    (h : ∀ z ∈ 𝒰.region c, ‖g z‖ ≤ A * 𝒰.radialPower ρ₁ p c z ∧ (z ∉ tsupport b → g z = 0)) :
    MemLp g 2 (volume.restrict (𝒰.region c)) := by
  obtain ⟨r, hr, hrs⟩ := (hbc.isBounded : Bornology.IsBounded (tsupport b)).subset_ball_lt 0 z₀
  have hset := AxisPower.measurableSet_halfBox (z₀ 0) r
  have hbig := ((memLp_indicator_iff_restrict hset).2
    (((AxisPower.memLp_axisDistance_iff (z₀ 0) hr p).2 hp).const_mul
      (max A 0 * max (m ^ p) (M ^ p)))).restrict (𝒰.region c)
  refine hbig.mono hg ?_
  filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
  obtain ⟨h1, h2⟩ := h z hz
  by_cases hzs : z ∈ tsupport b
  · have hy : 0 < z 3 := hz.2
    have hzb : z ∈ AxisPower.halfBox (z₀ 0) r := by
      have hn := hrs hzs
      rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr] at hn
      have h0 := abs_lt.1 (hn 0)
      simp only [Pi.sub_apply] at h0
      refine ⟨⟨by linarith, by linarith⟩, (pi_norm_lt_iff hr).2 fun n => ?_, hy⟩
      have := hn n.succ
      rwa [Pi.sub_apply, show z₀ n.succ = 0 from congrFun ht n, sub_zero] at this
    obtain ⟨b1, b2⟩ := hb z hzs hy
    have ha := AxisPower.axisDistance_pos hy
    have hle := rpow_le_mul_rpow hm ha b1 b2 p
    have hr0 : 0 ≤ ρ₁ (param (𝒰.chart c) z) := (mul_pos hm ha).le.trans b1
    rw [indicator_of_mem hzb]
    calc ‖g z‖ ≤ max A 0 * 𝒰.radialPower ρ₁ p c z :=
          h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0 p))
      _ ≤ max A 0 * (max (m ^ p) (M ^ p) * AxisPower.axisDistance z ^ p) :=
          mul_le_mul_of_nonneg_left hle (le_max_right _ _)
      _ = max A 0 * max (m ^ p) (M ^ p) * AxisPower.axisDistance z ^ p := by ring
      _ ≤ _ := le_abs_self _
  · rw [h2 hzs, norm_zero]
    exact norm_nonneg _

/-- A scalar seen by one chart only is a value when `R^{ν-μ}` times it is square integrable. -/
theorem exists_value_single {k : ℕ} {K : Fin k → Set Ball} {R : Ball → ℝ}
    (hR : IsKnotDistance K R) {𝒰 : Atlas (bundle (⊤ : Submonoid ℝ))
      (Manifold.ClosedBall.orientation 4)} (c : Fin 𝒰.size) (h : Coord → ℝ)
    (hd : ∀ d, d ≠ c → ∀ z, h z ≠ 0 → 0 < z 3 → param (𝒰.chart c) z ∉ 𝒰.core d)
    (mu nu : ℝ)
    (hm : MemLp (fun z => 𝒰.radialPower R (-(mu - nu)) c z * h z) 2
      (volume.restrict (𝒰.region c))) :
    ∃ e : IteratedEdgeLebesgue 𝒰 hR mu nu,
      ∀ᵐ z ∂volume.restrict (𝒰.region c), (e.rep c z).2.1 = h z := by
  classical
  set u : Fin 𝒰.size → Coord → Target ℝ := fun d z => if d = c then (0, h z, 0) else 0 with hu
  have hm' : ∀ d, MemLp (fun z => 𝒰.radialPower R (-(mu - nu)) d z • u d z) 2
      (volume.restrict (𝒰.region d)) := fun d => by
    simp only [hu]
    split_ifs with hdc
    · subst hdc
      simp only [Prod.smul_mk, smul_zero, smul_eq_mul]
      exact memLp_prod_iff.2 ⟨MemLp.zero, memLp_prod_iff.2 ⟨hm, by simp⟩⟩
    · simp only [smul_zero]
      exact MemLp.zero
  have hspan : ∀ r : ℝ, r ∈ Submodule.span ℝ (Gauge.lieAlgebra (⊤ : Submonoid ℝ)) :=
    fun r => Submodule.subset_span (Gauge.mem_lieAlgebra_top r)
  suffices hv : 𝒰.IsWeightedValue nu u by
    obtain ⟨e, he⟩ := exists_element_value hR hm' hv
    refine ⟨e, (he c).mono fun z hz => ?_⟩
    rw [hz]
    simp [hu]
  refine ⟨fun d => ?_, fun k l => ?_⟩
  · refine Eventually.of_forall fun z => ⟨fun μ ν => ⟨?_, hspan _⟩, hspan _, hspan _⟩
    simp only [hu]
    split_ifs <;> simp
  · filter_upwards [ae_restrict_mem (𝒰.isOpen_region k).measurableSet] with z hz hzl
    have hzo : z ∈ 𝒰.overlap k l := ⟨hz, hzl⟩
    have hz' := 𝒰.change_mem_region hzo
    by_cases hkl : k = l
    · subst hkl
      have hev : 𝒰.change k k =ᶠ[𝓝 z] id := by
        filter_upwards [(𝒰.isOpen_region k).mem_nhds hz] with y hy using coords_param hy.1.1
      rw [hev.eq_of_nhds]
      have hj : ∀ μ ν, 𝒰.jacobian k k z μ ν = (Pi.single μ 1 : Coord) ν := fun μ ν => by
        simp [Atlas.jacobian, hev.fderiv_eq]
      simp only [hj, id_eq]
      simp [Atlas.carry, bundle, Pi.single_apply]
    · have hz0 : ∀ (m : Fin 𝒰.size) (y : Coord), (m = c → h y ≠ 0 → False) → u m y = 0 := by
        intro m y hy
        simp only [hu]
        split_ifs with hm
        · have h0 : h y = 0 := by_contra (hy hm)
          simp [h0]
        · rfl
      rw [hz0 k z fun hk hh => hd l (fun hl => hkl (hk.trans hl.symm)) z hh hz.2 (hk ▸ hzl),
        hz0 l _ fun hk hh => hd k (fun hk' => hkl (hk'.trans hk.symm)) _ hh hz'.2
          (by subst hk; rw [𝒰.param_change hzo]; exact hz.1.2)]
      simp [Atlas.carry_zero]

/-- **The marginal power of the distance.**  At a point of the circle, for every distance `R` to
it, the scalar value `R^a s^ν` is in `R^μ s^ν L²` exactly for `μ - 3/2 < a`. -/
theorem iteratedEdgeLebesgue_radial_iff_ball (hρ : IsKnotDistance ![ballCircle] ρ₁) :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (b : Coord → ℝ) (z₀ : Coord),
      IsStraightAlong (𝒰.chart c) ballCircle ∧ z₀ ∈ domain (𝒰.chart c) ∧
      param (𝒰.chart c) z₀ ∈ ballCircle ∧ b =ᶠ[𝓝 z₀] 1 ∧
      (∀ᶠ z in 𝓝 z₀, 0 < z 3 → z ∈ 𝒰.region c) ∧
      ∀ mu nu a : ℝ,
        (∃ e : IteratedEdgeLebesgue 𝒰 hρ mu nu, ∀ᵐ z ∂volume.restrict (𝒰.region c),
          z 3 ^ nu * (e.rep c z).2.1 =
            ρ₁ (param (𝒰.chart c) z) ^ a * (z 3 / ρ₁ (param (𝒰.chart c) z)) ^ nu * b z) ↔
        mu - 3 / 2 < a := by
  obtain ⟨𝒰, c, b, z₀, U, m, M, ⟨hb, hbc, hs, hd⟩, hstr, hzK, ⟨hzd, ht⟩, ⟨hU, hUz, hUr, hU1⟩,
    hm, hM, hbd⟩ := exists_atlas_knot hρ
  refine ⟨𝒰, c, b, z₀, hstr, hzd, hzK, eventually_of_mem (hU.mem_nhds hUz) fun z hz => (hU1 z hz).2,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz hy => hUr ⟨hz, hy⟩, fun mu nu a => ?_⟩
  have hS : MeasurableSet (U ∩ {z : Coord | 0 < z 3}) :=
    (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet
  constructor
  · rintro ⟨e, he⟩
    have := neg_three_half_lt ht hU hUz hUr hm hM (fun z hz hy => hbd z (hU1 z hz).1 hy)
      (p := a - mu) (A := 1) (memLp_prod_iff.1 (memLp_prod_iff.1 (Lp.memLp (e.1 c))).2).1 ?_
    · linarith
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr he, ae_restrict_mem hS] with z hz hzU
    have hr := pos_of_mem_region hρ (hUr hzU)
    have hy : 0 < z 3 := hzU.2
    rw [(hU1 z hzU.1).2, mul_one, Real.div_rpow hy.le hr.le,
      show (e.rep c z).2.1 = ρ₁ (param (𝒰.chart c) z) ^ (mu - nu) * (e.1 c z).2.1 from rfl,
      Real.rpow_sub hr] at hz
    have h1 := Real.rpow_pos_of_pos hr nu
    have h2 := Real.rpow_pos_of_pos hr mu
    have h3 := Real.rpow_pos_of_pos hy nu
    refine le_of_eq_of_le ?_ ((le_abs_self _).trans_eq (one_mul _).symm)
    field_simp at hz
    rw [Atlas.radialPower, Real.rpow_sub hr, div_eq_iff h2.ne']
    linarith
  · intro ha
    refine (exists_value_single hρ c
      (fun z => ρ₁ (param (𝒰.chart c) z) ^ (a - nu) * b z)
      (fun d hdc z hz hy => hd d hdc z (subset_tsupport b (right_ne_zero_of_mul hz)) hy) mu nu
      ?_).imp fun e he => ?_
    · obtain ⟨B, hB⟩ := hb.continuous.bounded_above_of_compact_support hbc
      refine memLp_of_le_radialPower ht hbc hm hbd (p := a - mu) (A := B) (by linarith)
        (((continuousOn_radialPower hρ _ c).mul ((continuousOn_radialPower hρ (a - nu) c).mul
          hb.continuous.continuousOn)).aestronglyMeasurable (𝒰.isOpen_region c).measurableSet)
        fun z hz => ⟨?_, fun hzs => by simp [image_eq_zero_of_notMem_tsupport hzs]⟩
      have hr := pos_of_mem_region hρ hz
      rw [Atlas.radialPower, Atlas.radialPower, ← mul_assoc, ← Real.rpow_add hr,
        show -(mu - nu) + (a - nu) = a - mu by ring, norm_mul,
        Real.norm_of_nonneg (Real.rpow_nonneg hr.le _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB z) (Real.rpow_nonneg hr.le _)
    · filter_upwards [he, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
      have hr := pos_of_mem_region hρ hzr
      rw [hz, Real.div_rpow (show 0 ≤ z 3 from hzr.2.le) hr.le, Real.rpow_sub hr]
      field_simp

/-- **The marginal power of the distance**, on some manifold with a knot. -/
theorem exists_iteratedEdgeLebesgue_radial_iff :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (K : Fin 1 → Set W) (ρ₁ : W → ℝ)
      (hρ : IsKnotDistance K ρ₁) (𝒰 : Atlas P o) (c : Fin 𝒰.size) (b : Coord → ℝ) (z₀ : Coord),
      IsBoundaryLink K ∧
      IsStraightAlong (𝒰.chart c) (⋃ j, K j) ∧ z₀ ∈ domain (𝒰.chart c) ∧
      param (𝒰.chart c) z₀ ∈ (⋃ j, K j) ∧ b =ᶠ[𝓝 z₀] 1 ∧
      (∀ᶠ z in 𝓝 z₀, 0 < z 3 → z ∈ 𝒰.region c) ∧
      ∀ mu nu a : ℝ,
        (∃ e : IteratedEdgeLebesgue 𝒰 hρ mu nu, ∀ᵐ z ∂volume.restrict (𝒰.region c),
          z 3 ^ nu * (e.rep c z).2.1 =
            ρ₁ (param (𝒰.chart c) z) ^ a * (z 3 / ρ₁ (param (𝒰.chart c) z)) ^ nu * b z) ↔
        mu - 3 / 2 < a := by
  obtain ⟨ρ₁, hρ⟩ := exists_isKnotDistance_ballCircle
  obtain ⟨𝒰, c, b, z₀, h⟩ := iteratedEdgeLebesgue_radial_iff_ball hρ
  refine ⟨_, _, _, inferInstance, _, _, _, ρ₁, hρ, 𝒰, c, b, z₀, isBoundaryLink_ballCircle, ?_⟩
  simpa only [iUnion_ballCircle] using h

/-- **The marginal power of the distance for the Sobolev space.**  At a point of the circle a form
at least a multiple of `R^a s^ν dx⁰` is in `R^μ s^ν H¹` exactly for `μ - 3/2 < a`. -/
theorem exists_iteratedEdgeSobolev_radial_iff (hρ : IsKnotDistance ![ballCircle] ρ₁) :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (z₀ : Coord) (U : Set Coord),
      param (𝒰.chart c) z₀ ∈ ballCircle ∧ IsOpen U ∧ z₀ ∈ U ∧
      U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧ ∀ mu nu a : ℝ,
        (∃ f : IteratedEdgeSobolev 𝒰 hρ mu nu, ∃ δ : ℝ, 0 < δ ∧
          ∀ᵐ z ∂volume.restrict (U ∩ {z | 0 < z 3}),
            δ * (ρ₁ (param (𝒰.chart c) z) ^ a * (z 3 / ρ₁ (param (𝒰.chart c) z)) ^ nu) ≤
              (unweight nu (z 3) (f.rep c z).1).1 0) ↔
        mu - 3 / 2 < a := by
  obtain ⟨𝒰, c, b, z₀, U, m, M, ⟨hb, hbc, hs, hd⟩, -, hzK, ⟨-, ht⟩, ⟨hU, hUz, hUr, hU1⟩, hm, hM,
    hbd⟩ := exists_atlas_knot hρ
  refine ⟨𝒰, c, z₀, U, hzK, hU, hUz, hUr, fun mu nu a => ?_⟩
  have hS : MeasurableSet (U ∩ {z : Coord | 0 < z 3}) :=
    (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet
  constructor
  · rintro ⟨f, δ, hδ, hf⟩
    have hg := memLp_pi_iff.1 (memLp_prod_iff.1 (memLp_prod_iff.1 (Lp.memLp (f.1 c))).1).1 0
    have := neg_three_half_lt ht hU hUz hUr hm hM (fun z hz hy => hbd z (hU1 z hz).1 hy)
      (p := a - mu) (A := δ⁻¹) hg ?_
    · linarith
    filter_upwards [hf, ae_restrict_mem hS] with z hz hzU
    have hr := pos_of_mem_region hρ (hUr hzU)
    have hy : 0 < z 3 := hzU.2
    have e : (unweight nu (z 3) (f.rep c z).1).1 0 =
        z 3 ^ nu * (ρ₁ (param (𝒰.chart c) z) ^ (mu - nu) * (f.1 c z).1.1 0) := rfl
    rw [e, Real.div_rpow hy.le hr.le, Real.rpow_sub hr] at hz
    have h1 := Real.rpow_pos_of_pos hr nu
    have h2 := Real.rpow_pos_of_pos hr mu
    have h3 := Real.rpow_pos_of_pos hy nu
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.2 hδ).le)
    rw [Atlas.radialPower, Real.rpow_sub hr, div_le_iff₀ h2, mul_assoc, le_inv_mul_iff₀ hδ]
    refine le_of_mul_le_mul_left (a := z 3 ^ nu / ρ₁ (param (𝒰.chart c) z) ^ nu) ?_ (div_pos h3 h1)
    calc z 3 ^ nu / ρ₁ (param (𝒰.chart c) z) ^ nu * (δ * ρ₁ (param (𝒰.chart c) z) ^ a) = _ := by
          ring
      _ ≤ _ := hz
      _ = _ := by field_simp
  · intro ha
    have := EdgeSobolevSanity.compactSpace_of_atlas 𝒰
    obtain ⟨lf, hlf⟩ := exists_isLogWeight hρ (a - nu)
    obtain ⟨N, hN⟩ := exists_bound_conjugation hρ hlf 𝒰 c
    obtain ⟨j, hmj, hw, hj, hj0⟩ := EdgeSobolevSanity.exists_isWeightedForm_power (lam := nu) 𝒰 c
      hb hbc hs hd (Submodule.subset_span (Gauge.mem_lieAlgebra_top (1 : ℝ)))
      (show -(1 / 2) < (0 : ℝ) by norm_num)
    obtain ⟨hw', -⟩ := hw.exp_smul
      (fun d χ p q r κ l => Atlas.integrableOn_pairing d (hmj d) p q r κ l) hlf.isInteriorSmooth
    set θ := fun (d : Fin 𝒰.size) (z : Coord) μ => z 3 * chartGrad (𝒰.chart d) lf z μ with hθ
    set j' := fun (d : Fin 𝒰.size) (z : Coord) =>
      Real.exp (lf (param (𝒰.chart d) z)) • shiftJet (θ d z) (j d z)
    let F : Coord → OneJet ℝ := fun z => (Pi.single 0 (b z • (1 : ℝ)),
      fun μ => Pi.single 0 ((z 3 * fderiv ℝ b z (Pi.single μ 1)) • (1 : ℝ)))
    have hFc : Continuous F := ((continuous_single 0).comp (hb.continuous.smul continuous_const))
      |>.prodMk (continuous_pi fun μ => (continuous_single 0).comp (((continuous_apply 3).mul
        ((hb.continuous_fderiv (by simp)).clm_apply continuous_const)).smul continuous_const))
    have hF0 : ∀ z, z ∉ tsupport b → F z = 0 := fun z hz => by
      have h0 : b =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz
      refine Prod.ext ?_ (funext fun μ => ?_) <;> simp [F, h0.eq_of_nhds, h0.fderiv_eq]
    have hjF : ∀ z ∈ 𝒰.region c, j c z = F z := fun z hz => by
      simp only [hj]
      rw [BoundaryPower.edgeJet_power (hb.differentiable (by simp)) _ _ _ hz.2]
      simp [F]
    obtain ⟨B, hB⟩ := hFc.bounded_above_of_compact_support (HasCompactSupport.intro hbc hF0)
    have hmem : ∀ d, MemLp (fun z => 𝒰.radialPower ρ₁ (-(mu - nu)) d z •
        ((j' d z, 0) : OneJet ℝ × OneJet ℝ)) 2 (volume.restrict (𝒰.region d)) := fun d => by
      by_cases hdc : d = c
      · subst hdc
        have hsh : ContinuousOn (fun z => shiftJet (θ d z) (F z)) (𝒰.region d) := by
          have hθc : ∀ μ, ContinuousOn (fun z => θ d z μ) (𝒰.region d) := fun μ =>
            (continuous_apply (3 : Fin 4)).continuousOn.mul
              ((hlf.isInteriorSmooth.contDiffOn_chartGrad (𝒰.isOrientedChart d).1
                μ).continuousOn.mono fun z hz => ⟨hz.1.1, hz.2⟩)
          refine hFc.fst.continuousOn.prodMk (continuousOn_pi.2 fun μ => continuousOn_pi.2 fun ν =>
            ((((continuous_apply ν).comp ((continuous_apply μ).comp hFc.snd)).continuousOn).add
              ((hθc μ).smul ((continuous_apply ν).comp hFc.fst).continuousOn)))
        have hcont : ContinuousOn (fun z => 𝒰.radialPower ρ₁ (-(mu - nu)) d z •
            ((j' d z, 0) : OneJet ℝ × OneJet ℝ)) (𝒰.region d) := by
          refine (continuousOn_radialPower hρ _ d).smul (ContinuousOn.prodMk ?_ continuousOn_const)
          exact ((Real.continuous_exp.comp_continuousOn
            ((hlf.isInteriorSmooth _ (𝒰.isOrientedChart d).1).continuousOn.mono
              fun z hz => ⟨hz.1.1, hz.2⟩)).smul hsh).congr fun z hz => by
            simp only [j', hjF z hz]; rfl
        refine memLp_of_le_radialPower ht hbc hm hbd (p := a - mu) (A := N * ((1 + N) * B))
          (by linarith) (hcont.aestronglyMeasurable (𝒰.isOpen_region d).measurableSet)
          fun z hz => ⟨?_, fun hzs => ?_⟩
        · obtain ⟨⟨hp, -, hN2⟩, hN3⟩ := hN z hz
          have hr := pos_of_mem_region hρ hz
          have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN3 0)
          have hexp : Real.exp (lf (param (𝒰.chart d) z)) ≤ N * 𝒰.radialPower ρ₁ (a - nu) d z := by
            rw [mul_inv, ← Real.exp_neg, neg_neg, ← div_eq_mul_inv, div_le_iff₀ hp] at hN2
            exact hN2
          have key : ∀ x : OneJet ℝ, ‖((x, 0) : OneJet ℝ × OneJet ℝ)‖ = ‖x‖ := fun x => by
            rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
          simp only [j', hjF z hz]
          rw [norm_smul, key, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
            Real.norm_of_nonneg (show 0 ≤ 𝒰.radialPower ρ₁ (-(mu - nu)) d z from
              Real.rpow_nonneg hr.le _)]
          calc 𝒰.radialPower ρ₁ (-(mu - nu)) d z *
                (Real.exp (lf (param (𝒰.chart d) z)) * ‖shiftJet (θ d z) (F z)‖)
              ≤ 𝒰.radialPower ρ₁ (-(mu - nu)) d z *
                ((N * 𝒰.radialPower ρ₁ (a - nu) d z) * ((1 + N) * B)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hexp ((norm_shiftJet_le hN3 (F z)).trans
                  (mul_le_mul_of_nonneg_left (hB z) (by linarith))) (norm_nonneg _)
                  (mul_nonneg hN0 hp.le)) (Real.rpow_nonneg hr.le _)
            _ = _ := by
              rw [Atlas.radialPower, Atlas.radialPower, Atlas.radialPower,
                show a - mu = -(mu - nu) + (a - nu) by ring, Real.rpow_add hr]
              ring
        · have h0 : shiftJet (θ d z) (0 : OneJet ℝ) = 0 := by
            simpa using shiftJet_smul (θ d z) 0 (0 : OneJet ℝ)
          simp [j', hjF z hz, hF0 z hzs, h0]
      · have h0 : ∀ z, j' d z = 0 := fun z => by
          have e := shiftJet_smul (θ d z) 0 (0 : OneJet ℝ)
          simp only [zero_smul] at e
          simp [j', hj0 d hdc, e]
        simp only [h0, Prod.mk_zero_zero, smul_zero]
        exact MemLp.zero
    obtain ⟨f, hf⟩ := exists_element hρ hmem hw' Atlas.IsWeightedForm.zero
    refine ⟨f, (max N 1)⁻¹, by positivity, ?_⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr (hf c), ae_restrict_mem hS]
      with z hz hzU
    obtain ⟨⟨hp, hN1, -⟩, -⟩ := hN z (hUr hzU)
    have hr := pos_of_mem_region hρ (hUr hzU)
    have hy : 0 < z 3 := hzU.2
    have e : (unweight nu (z 3) (f.rep c z).1).1 0 =
        z 3 ^ nu * Real.exp (lf (param (𝒰.chart c) z)) := by
      rw [hz]
      simp [j', unweight, shiftJet, hjF z (hUr hzU), F, (hU1 z hzU.1).2]
    rw [e, Real.div_rpow hy.le hr.le, inv_mul_le_iff₀ (by positivity),
      show ρ₁ (param (𝒰.chart c) z) ^ a * (z 3 ^ nu / ρ₁ (param (𝒰.chart c) z) ^ nu) =
        z 3 ^ nu * 𝒰.radialPower ρ₁ (a - nu) c z by
        rw [Atlas.radialPower, Real.rpow_sub hr]; ring, ← mul_assoc, mul_comm (max N 1),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hy.le _)
    rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hN1
    exact hN1.trans_eq (mul_comm _ _) |>.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

/-- Off the circle a jet vanishing outside a bump is square integrable after any power of the
distance when it is so itself. -/
theorem memLp_radialPower_smul {k : ℕ} {K : Fin k → Set Ball} {R : Ball → ℝ}
    (hR : IsKnotDistance K R) {𝒰 : Atlas (bundle (⊤ : Submonoid ℝ))
      (Manifold.ClosedBall.orientation 4)} {c : Fin 𝒰.size} {b : Coord → ℝ} {lo hi : ℝ}
    (hlo : 0 < lo) (hb : ∀ z ∈ tsupport b, 0 < z 3 →
      lo ≤ R (param (𝒰.chart c) z) ∧ R (param (𝒰.chart c) z) ≤ hi)
    (p : ℝ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Coord → V}
    (hg : MemLp g 2 (volume.restrict (𝒰.region c)))
    (h : ∀ z ∈ 𝒰.region c, z ∉ tsupport b → g z = 0) :
    MemLp (fun z => 𝒰.radialPower R p c z • g z) 2 (volume.restrict (𝒰.region c)) := by
  refine (hg.norm.const_mul (max (lo ^ p) (hi ^ p))).mono
    (((continuousOn_radialPower hR p c).aestronglyMeasurable
      (𝒰.isOpen_region c).measurableSet).smul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
  by_cases hzs : z ∈ tsupport b
  · obtain ⟨h1, h2⟩ := hb z hzs hz.2
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ 𝒰.radialPower R p c z from
      Real.rpow_nonneg (hlo.le.trans h1) p), norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_right ((rpow_le_max hlo h1 h2 p).trans (le_abs_self _))
      (norm_nonneg _)
  · simp [h z hz hzs]

/-- **The marginal power of `y`.**  At a boundary point off the circle the scalar value `y^a` is in
`R^μ s^ν L²` exactly for `ν - 1/2 < a`, whatever `μ` is. -/
theorem exists_iteratedEdgeLebesgue_normal_iff (hρ : IsKnotDistance ![ballCircle] ρ₁) :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (b : Coord → ℝ) (z₁ : Coord),
      z₁ 3 = 0 ∧ param (𝒰.chart c) z₁ ∉ ballCircle ∧ b =ᶠ[𝓝 z₁] 1 ∧
      (∀ᶠ z in 𝓝 z₁, 0 < z 3 → z ∈ 𝒰.region c) ∧
      ∀ mu nu a : ℝ,
        (∃ e : IteratedEdgeLebesgue 𝒰 hρ mu nu, ∀ᵐ z ∂volume.restrict (𝒰.region c),
          z 3 ^ nu * (e.rep c z).2.1 = z 3 ^ a * b z) ↔
        nu - 1 / 2 < a := by
  obtain ⟨𝒰, c, b, z₁, U, lo, hi, ⟨hb, hbc, hs, hd⟩, hoff, hz₁, ⟨hU, hUz, hUr, hU1⟩, hlo, hbd⟩ :=
    exists_atlas_off_knot hρ
  refine ⟨𝒰, c, b, z₁, hz₁, hoff,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz => (hU1 z hz).2.1,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz hy => hUr ⟨hz, hy⟩,
    fun mu nu a => ⟨?_, fun ha => ?_⟩⟩
  · rintro ⟨e, he⟩
    have hS : MeasurableSet (U ∩ {z : Coord | 0 < z 3}) :=
      (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet
    have hp : MemLp (fun z : Coord => z 3 ^ (a - nu)) 2
        (volume.restrict (U ∩ {z | 0 < z 3})) := by
      refine (((memLp_prod_iff.1 (memLp_prod_iff.1 (Lp.memLp (e.1 c))).2).1.norm.const_mul
        (max (lo ^ (mu - nu)) (hi ^ (mu - nu)))).mono_measure
          (Measure.restrict_mono hUr le_rfl)).mono
        ((measurable_pi_apply 3).pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr he, ae_restrict_mem hS]
        with z hz hzU
      obtain ⟨hzs, h1, -⟩ := hU1 z hzU.1
      obtain ⟨b1, b2⟩ := hbd z hzs hzU.2
      rw [h1, mul_one] at hz
      have e1 : z 3 ^ (a - nu) = 𝒰.radialPower ρ₁ (mu - nu) c z * (e.1 c z).2.1 := by
        rw [Real.rpow_sub hzU.2, div_eq_iff (Real.rpow_pos_of_pos hzU.2 nu).ne', mul_comm]
        exact hz.symm
      rw [e1, norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg
        (show 0 ≤ 𝒰.radialPower ρ₁ (mu - nu) c z from Real.rpow_nonneg (hlo.le.trans b1) _)]
      exact mul_le_mul_of_nonneg_right ((rpow_le_max hlo b1 b2 _).trans (le_abs_self _))
        (norm_nonneg _)
    have := BoundaryPower.neg_half_lt_of_memLp hz₁ (hU.mem_nhds hUz) Subset.rfl hp
    linarith
  · refine (exists_value_single hρ c (fun z => z 3 ^ (a - nu) * b z)
      (fun d hdc z hz hy => hd d hdc z (subset_tsupport b (right_ne_zero_of_mul hz)) hy) mu nu
      ?_).imp fun e he => ?_
    · exact memLp_radialPower_smul hρ hlo hbd _ (BoundaryPower.memLp_rpow_smul (F := b)
        hb.continuous hbc (𝒰.isOpen_region c).measurableSet (fun z hz => hz.2) (by linarith))
        fun z _ hzs => by simp [image_eq_zero_of_notMem_tsupport hzs]
    · filter_upwards [he, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
      rw [hz, ← mul_assoc, ← Real.rpow_add (show 0 < z 3 from hzr.2), add_sub_cancel]

/-- Off the circle the form `y^a b dx⁰` is an element for `ν - 1/2 < a`, its jets those of
`y^{a-ν} b` and of `0`. -/
theorem exists_element_power (hρ : IsKnotDistance ![ballCircle] ρ₁) {𝒰 : Atlas (bundle
      (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)} {c : Fin 𝒰.size} {b : Coord → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hs : tsupport b ∩ {z | 0 < z 3} ⊆ 𝒰.region c)
    (hd : ∀ d, d ≠ c → ∀ z ∈ tsupport b, 0 < z 3 → param (𝒰.chart c) z ∉ 𝒰.core d)
    {lo hi : ℝ} (hlo : 0 < lo) (hbd : ∀ z ∈ tsupport b, 0 < z 3 →
      lo ≤ ρ₁ (param (𝒰.chart c) z) ∧ ρ₁ (param (𝒰.chart c) z) ≤ hi)
    (mu : ℝ) {nu a : ℝ} (ha : nu - 1 / 2 < a) :
    ∃ f : IteratedEdgeSobolev 𝒰 hρ mu nu, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      f.rep c z = ((z 3 ^ (a - nu) • ((Pi.single 0 (b z • (1 : ℝ)), fun μ => Pi.single 0
        ((z 3 * fderiv ℝ b z (Pi.single μ 1) + (if μ = 3 then a - nu else 0) * b z) • (1 : ℝ))) :
          OneJet ℝ)), 0) := by
  obtain ⟨j, hm, hw, hj, hj0⟩ := EdgeSobolevSanity.exists_isWeightedForm_power (lam := nu) 𝒰 c
    hb hbc hs hd (Submodule.subset_span (Gauge.mem_lieAlgebra_top (1 : ℝ)))
    (show -(1 / 2) < a - nu by linarith)
  have he : ∀ z ∈ 𝒰.region c, j c z = z 3 ^ (a - nu) • ((Pi.single 0 (b z • (1 : ℝ)), fun μ =>
      Pi.single 0 ((z 3 * fderiv ℝ b z (Pi.single μ 1) + (if μ = 3 then a - nu else 0) * b z) •
        (1 : ℝ))) : OneJet ℝ) := fun z hz => by
    rw [hj]
    exact BoundaryPower.edgeJet_power (hb.differentiable (by simp)) (a - nu) (1 : ℝ) 0 hz.2
  have hmem : ∀ d, MemLp (fun z => 𝒰.radialPower ρ₁ (-(mu - nu)) d z •
      ((j d z, 0) : OneJet ℝ × OneJet ℝ)) 2 (volume.restrict (𝒰.region d)) := fun d => by
    by_cases hdc : d = c
    · subst hdc
      refine memLp_radialPower_smul hρ hlo hbd _ (memLp_prod_iff.2 ⟨hm d, MemLp.zero⟩)
        fun z hz hzs => ?_
      have h0 : b =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hzs
      rw [he z hz]
      refine Prod.ext (Prod.ext ?_ (funext fun μ => ?_)) rfl <;>
        simp [h0.eq_of_nhds, h0.fderiv_eq]
    · simp only [hj0 d hdc, Pi.zero_apply, Prod.mk_zero_zero, smul_zero]
      exact MemLp.zero
  obtain ⟨f, hf⟩ := exists_element hρ (j := fun d z => (j d z, (0 : OneJet ℝ))) (mu := mu)
    hmem hw Atlas.IsWeightedForm.zero
  refine ⟨f, ?_⟩
  filter_upwards [hf c, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
  rw [hz, he z hzr]

/-- **The marginal power of `y` for the Sobolev space.**  At a boundary point off the circle a
form equal to `y^a dx⁰` is in `R^μ s^ν H¹` exactly for `ν - 1/2 < a`, whatever `μ` is. -/
theorem exists_iteratedEdgeSobolev_normal_iff (hρ : IsKnotDistance ![ballCircle] ρ₁) :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (b : Coord → ℝ) (z₁ : Coord),
      z₁ 3 = 0 ∧ param (𝒰.chart c) z₁ ∉ ballCircle ∧ b =ᶠ[𝓝 z₁] 1 ∧
      (∀ᶠ z in 𝓝 z₁, 0 < z 3 → z ∈ 𝒰.region c) ∧
      ∀ mu nu a : ℝ,
        (∃ f : IteratedEdgeSobolev 𝒰 hρ mu nu, ∀ᵐ z ∂volume.restrict (𝒰.region c),
          (unweight nu (z 3) (f.rep c z).1).1 = Pi.single 0 (z 3 ^ a * b z)) ↔
        nu - 1 / 2 < a := by
  obtain ⟨𝒰, c, b, z₁, U, lo, hi, ⟨hb, hbc, hs, hd⟩, hoff, hz₁, ⟨hU, hUz, hUr, hU1⟩, hlo, hbd⟩ :=
    exists_atlas_off_knot hρ
  refine ⟨𝒰, c, b, z₁, hz₁, hoff,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz => (hU1 z hz).2.1,
    eventually_of_mem (hU.mem_nhds hUz) fun z hz hy => hUr ⟨hz, hy⟩,
    fun mu nu a => ⟨?_, fun ha => ?_⟩⟩
  · rintro ⟨f, hf⟩
    have hS : MeasurableSet (U ∩ {z : Coord | 0 < z 3}) :=
      (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet
    have hp : MemLp (fun z : Coord => z 3 ^ (a - nu)) 2
        (volume.restrict (U ∩ {z | 0 < z 3})) := by
      refine (((memLp_pi_iff.1 (memLp_prod_iff.1 (memLp_prod_iff.1 (Lp.memLp (f.1 c))).1).1
        0).norm.const_mul (max (lo ^ (mu - nu)) (hi ^ (mu - nu)))).mono_measure
          (Measure.restrict_mono hUr le_rfl)).mono
        ((measurable_pi_apply 3).pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr hf, ae_restrict_mem hS]
        with z hz hzU
      obtain ⟨hzs, h1, -⟩ := hU1 z hzU.1
      obtain ⟨b1, b2⟩ := hbd z hzs hzU.2
      have h0 := congrFun hz 0
      simp only [unweight, Pi.smul_apply, Pi.single_eq_same, h1, mul_one, smul_eq_mul] at h0
      have e1 : z 3 ^ (a - nu) = 𝒰.radialPower ρ₁ (mu - nu) c z * (f.1 c z).1.1 0 := by
        rw [Real.rpow_sub hzU.2, div_eq_iff (Real.rpow_pos_of_pos hzU.2 nu).ne', mul_comm]
        exact h0.symm
      rw [e1, norm_mul, norm_mul, norm_norm, Real.norm_of_nonneg
        (show 0 ≤ 𝒰.radialPower ρ₁ (mu - nu) c z from Real.rpow_nonneg (hlo.le.trans b1) _)]
      exact mul_le_mul_of_nonneg_right ((rpow_le_max hlo b1 b2 _).trans (le_abs_self _))
        (norm_nonneg _)
    have := BoundaryPower.neg_half_lt_of_memLp hz₁ (hU.mem_nhds hUz) Subset.rfl hp
    linarith
  · obtain ⟨f, hf⟩ := exists_element_power hρ hb hbc hs hd hlo hbd mu ha
    refine ⟨f, ?_⟩
    filter_upwards [hf, ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz hzr
    rw [hz]
    funext ν
    rcases eq_or_ne ν 0 with rfl | hν
    · simp [unweight, ← mul_assoc, ← Real.rpow_add (show 0 < z 3 from hzr.2)]
    · simp [unweight, hν]

/-! ### The linearisation along the circle -/

/-- On the ball the linearisation at zero fields exists, and is unique, between the spaces along
any link for every pair of weights. -/
theorem exists_isIteratedLinearisationOn_ball {k : ℕ} {K : Fin k → Set Ball} {R : Ball → ℝ}
    (hR : IsKnotDistance K R)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x))
    (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)) (mu nu : ℝ) :
    ∃! T : IteratedEdgeSobolev 𝒰 hR mu nu →L[ℝ] IteratedEdgeLebesgue 𝒰 hR (mu - 1) (nu - 1),
      IsIteratedLinearisationOn g (EdgeSobolevSanity.zeroFields ⊤) T := by
  obtain ⟨T, hT⟩ := exists_isIteratedLinearisationOn (isEdgeElliptic_of_continuousOn
    (g := g) (o := Manifold.ClosedBall.orientation 4) (F := EdgeSobolevSanity.zeroFields ⊤)
    (fun X _ Y _ => Submodule.subset_span (Gauge.mem_lieAlgebra_top _))
    fun φ _ i _ => ⟨0, 0, continuousOn_const, continuousOn_const, fun z _ _ => by
      simp [EdgeSobolevSanity.connectionIn_higgsIn_zeroFields φ i z]⟩)
    (fun X _ Y _ => Submodule.subset_span (Gauge.mem_lieAlgebra_top _)) 𝒰 hR mu nu
  exact ⟨T, hT, fun T' hT' => IsIteratedLinearisationOn.unique hT' hT⟩

/-- **The weights drop by one.**  At a boundary point off the circle, for all weights, the
linearisation at zero fields takes a form `y^a dx⁰` to the value with component `a y^{a-1}`. -/
theorem iteratedLinearisationOn_power_ball (hρ : IsKnotDistance ![ballCircle] ρ₁)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : Ball => TangentSpace (𝓡∂ 4) x)) :
    ∃ (𝒰 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4))
      (c : Fin 𝒰.size) (U : Set Coord),
      IsOpen U ∧ (∃ z₁ ∈ U, z₁ 3 = 0 ∧ param (𝒰.chart c) z₁ ∉ ballCircle) ∧
      U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
      ∀ mu nu a : ℝ, nu - 1 / 2 < a →
        ∃ (T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ]
            IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)) (f : IteratedEdgeSobolev 𝒰 hρ mu nu),
          IsIteratedLinearisationOn g (EdgeSobolevSanity.zeroFields ⊤) T ∧
            ∀ᵐ z ∂volume.restrict (U ∩ {z : Coord | 0 < z 3}),
              f.rep c z = (((Pi.single 0 (z 3 ^ (a - nu)), fun μ =>
                Pi.single 0 ((if μ = 3 then a - nu else 0) * z 3 ^ (a - nu))) : OneJet ℝ), 0) ∧
              z 3 ^ (nu - 1) * ((T f).rep c z).1 3 0 = a * z 3 ^ (a - 1) := by
  obtain ⟨𝒰, c, b, z₁, U, lo, hi, ⟨hb, hbc, hs, hd⟩, hoff, hz₁, ⟨hU, hUz, hUr, hU1⟩, hlo, hbd⟩ :=
    exists_atlas_off_knot hρ
  refine ⟨𝒰, c, U, hU, ⟨z₁, hUz, hz₁, hoff⟩, hUr, fun mu nu a ha => ?_⟩
  obtain ⟨T, hT, -⟩ := exists_isIteratedLinearisationOn_ball hρ g 𝒰 mu nu
  obtain ⟨f, hf⟩ := exists_element_power hρ hb hbc hs hd hlo hbd mu ha
  refine ⟨T, f, hT, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hUr hf,
    ae_restrict_of_ae_restrict_of_subset hUr (hT f c),
    ae_restrict_mem (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet]
    with z hz hzT hzU
  have hy : 0 < z 3 := hzU.2
  obtain ⟨-, hb1, hb0⟩ := hU1 z hzU.1
  rw [hb1, hb0] at hz
  rw [hz] at hzT ⊢
  refine ⟨?_, ?_⟩
  · refine Prod.ext (Prod.ext ?_ (funext fun μ => ?_)) rfl
    · funext ν
      rcases eq_or_ne ν 0 with rfl | hν <;> simp [*]
    · funext ν
      rcases eq_or_ne ν 0 with rfl | hν <;> simp [*, mul_comm]
  · rw [hzT]
    simp [unweight, linearization, jetLinearization, starTwo,
      EdgeSobolevSanity.connectionIn_higgsIn_zeroFields]
    have e1 : z 3 ^ (nu - 1) * z 3 ^ (1 - nu) = 1 := by
      rw [← Real.rpow_add hy]; norm_num
    have e2 : z 3 ^ (nu - 1) * z 3 ^ (a - nu) = z 3 ^ (a - 1) := by
      rw [← Real.rpow_add hy]; ring_nf
    linear_combination (z 3 ^ (nu - 1) * z 3 ^ (a - nu) * a) * e1 + a * e2

/-- **The weights drop by one**, on some manifold with a knot: for all weights the linearisation at
some fields takes a form `y^a dx⁰` off the knot to the value with component `a y^{a-1}`. -/
theorem exists_isIteratedLinearisationOn_power :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (K : Fin 1 → Set W) (ρ₁ : W → ℝ)
      (hρ : IsKnotDistance K ρ₁)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (F : Fields P) (𝒰 : Atlas P o) (c : Fin 𝒰.size) (U : Set Coord),
      IsBoundaryLink K ∧
      IsOpen U ∧ (∃ z₁ ∈ U, z₁ 3 = 0 ∧ param (𝒰.chart c) z₁ ∉ (⋃ j, K j)) ∧
      U ∩ {z | 0 < z 3} ⊆ 𝒰.region c ∧
      ∀ mu nu a : ℝ, nu - 1 / 2 < a →
        ∃ (T : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ]
            IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)) (f : IteratedEdgeSobolev 𝒰 hρ mu nu),
          IsIteratedLinearisationOn g F T ∧
            ∀ᵐ z ∂volume.restrict (U ∩ {z : Coord | 0 < z 3}),
              f.rep c z = (((Pi.single 0 (z 3 ^ (a - nu)), fun μ =>
                Pi.single 0 ((if μ = 3 then a - nu else 0) * z 3 ^ (a - nu))) : OneJet ℝ), 0) ∧
              z 3 ^ (nu - 1) * ((T f).rep c z).1 3 0 = a * z 3 ^ (a - 1) := by
  obtain ⟨ρ₁, hρ⟩ := exists_isKnotDistance_ballCircle
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
    (I := 𝓡∂ 4) (M := Ball)
  obtain ⟨𝒰, c, U, hU, hz, h⟩ := iteratedLinearisationOn_power_ball hρ g
  refine ⟨_, _, _, inferInstance, _, _, _, ρ₁, hρ, g, EdgeSobolevSanity.zeroFields ⊤, 𝒰, c, U,
    isBoundaryLink_ballCircle, hU, ?_, h⟩
  simpa only [iUnion_ballCircle] using hz

/-- The zero operator is not the linearisation: along the circle it fails for all weights. -/
theorem exists_not_isIteratedLinearisationOn_zero :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (K : Fin 1 → Set W) (ρ₁ : W → ℝ)
      (hρ : IsKnotDistance K ρ₁)
      (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (F : Fields P) (𝒰 : Atlas P o),
      IsBoundaryLink K ∧ ∀ mu nu : ℝ, ¬ IsIteratedLinearisationOn g F
        (0 : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ]
          IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)) := by
  obtain ⟨ρ₁, hρ⟩ := exists_isKnotDistance_ballCircle
  obtain ⟨g⟩ := FloerAnalysis.exists_riemannianMetric_of_modelWithCorners
    (I := 𝓡∂ 4) (M := Ball)
  obtain ⟨𝒰, c, U, hU, ⟨z₁, hzU, hz₁, -⟩, hUr, h⟩ := iteratedLinearisationOn_power_ball hρ g
  refine ⟨_, _, _, inferInstance, _, _, _, ρ₁, hρ, g, EdgeSobolevSanity.zeroFields ⊤, 𝒰,
    isBoundaryLink_ballCircle, fun mu nu h0 => ?_⟩
  obtain ⟨T, f, hT, hf⟩ := h mu nu (|nu| + 1) (by linarith [le_abs_self nu])
  obtain rfl := IsIteratedLinearisationOn.unique hT h0
  have hzero : ∀ᵐ z ∂volume.restrict (U ∩ {z : Coord | 0 < z 3}), False := by
    filter_upwards [hf, ae_restrict_of_ae_restrict_of_subset hUr (Lp.coeFn_zero (Target ℝ) 2
      (volume.restrict (𝒰.region c))), ae_restrict_mem
      (hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measurableSet]
      with z hz hz0 hzp
    have h2 : ((0 : IteratedEdgeSobolev 𝒰 hρ mu nu →L[ℝ]
        IteratedEdgeLebesgue 𝒰 hρ (mu - 1) (nu - 1)) f).rep c z = 0 := by
      show 𝒰.radialPower ρ₁ _ c z • (0 : Lp (Target ℝ) 2 (volume.restrict (𝒰.region c))) z = 0
      rw [hz0]
      exact smul_zero _
    have h3 := hz.2
    rw [h2] at h3
    have hne : (|nu| + 1) * z 3 ^ (|nu| + 1 - 1) ≠ 0 :=
      mul_ne_zero (by positivity) (Real.rpow_pos_of_pos hzp.2 _).ne'
    exact hne (h3.symm.trans (by simp))
  rw [ae_iff] at hzero
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hzero
  refine ((hU.inter (isOpen_lt continuous_const (continuous_apply 3))).measure_pos volume ?_).ne'
    hzero
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hzU)
  refine ⟨z₁ + Pi.single 3 (r / 2), hball ?_, by simp [hz₁, hr]⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
    Real.norm_of_nonneg (by linarith)]
  linarith

/-! ### A constant `R` -/

section Const

variable {r : ℝ} (hr : 0 < r) {h₀ : IsKnotDistance K fun _ => r}
include hr

/-- For a constant `R = r` the space of values is the edge space, `r ^ (μ - ν)` times its norm. -/
theorem exists_equiv_edgeLebesgue_const (𝒰 : Atlas P o) (mu nu : ℝ) :
    ∃ e : IteratedEdgeLebesgue 𝒰 h₀ mu nu ≃L[ℝ] EdgeLebesgue 𝒰 nu, ∀ f,
      (∀ c, (e f).rep c =ᵐ[volume.restrict (𝒰.region c)] f.rep c) ∧
        ‖e f‖ = r ^ (mu - nu) * ‖f‖ := by
  set k := r ^ (mu - nu) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hr _
  have h : iteratedEdgeLebesgueSubmodule 𝒰 (fun _ => r) mu nu = edgeLebesgueSubmodule 𝒰 nu := by
    ext F
    constructor
    · rintro ⟨v, hv, hw⟩
      have hF : k • F ∈ edgeLebesgueSubmodule 𝒰 nu :=
        ⟨fun c z => k • v c z, fun c => (Lp.coeFn_smul k _).trans ((hv c).const_smul k), hw⟩
      simpa [smul_smul, hk0.ne'] using Submodule.smul_mem _ k⁻¹ hF
    · intro hF
      obtain ⟨v, hv, hw⟩ := Submodule.smul_mem (edgeLebesgueSubmodule 𝒰 nu) k hF
      refine ⟨fun c z => k⁻¹ • v c z, fun c => ?_, ?_⟩
      · filter_upwards [hv c, Lp.coeFn_smul k (F c)] with z hz hz'
        rw [← hz, show (k • F) c = k • F c from rfl, hz', Pi.smul_apply, smul_smul,
          inv_mul_cancel₀ hk0.ne', one_smul]
      · simpa [Atlas.radialPower, ← hk, smul_smul, hk0.ne'] using hw
  refine ⟨(ContinuousLinearEquiv.ofEq _ _ h).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 k hk0.ne')), fun f => ⟨fun c => ?_, ?_⟩⟩
  · exact (Lp.coeFn_smul k (f.1 c)).trans (Eventually.of_forall fun z => rfl)
  · show ‖k • (ContinuousLinearEquiv.ofEq _ _ h f)‖ = k * ‖f‖
    rw [norm_smul, Real.norm_of_nonneg hk0.le]
    rfl

variable [CompleteSpace 𝔸]

/-- For a constant `R = r` the Sobolev space is the edge space, `r ^ (μ - ν)` times its norm. -/
theorem exists_equiv_edgeSobolev_const (𝒰 : Atlas P o) (mu nu : ℝ) :
    ∃ e : IteratedEdgeSobolev 𝒰 h₀ mu nu ≃L[ℝ] EdgeSobolev 𝒰 nu, ∀ f,
      (∀ c, (e f).rep c =ᵐ[volume.restrict (𝒰.region c)] f.rep c) ∧
        ‖e f‖ = r ^ (mu - nu) * ‖f‖ := by
  set k := r ^ (mu - nu) with hk
  have hk0 : 0 < k := Real.rpow_pos_of_pos hr _
  have h : iteratedEdgeSobolevSubmodule 𝒰 h₀ mu nu = edgeSobolevSubmodule 𝒰 nu := by
    ext F
    constructor
    · rintro ⟨v, hv, h1, h2⟩
      have hF : k • F ∈ edgeSobolevSubmodule 𝒰 nu :=
        ⟨fun c z => k • v c z, fun c => (Lp.coeFn_smul k _).trans ((hv c).const_smul k), h1, h2⟩
      simpa [smul_smul, hk0.ne'] using Submodule.smul_mem _ k⁻¹ hF
    · intro hF
      obtain ⟨v, hv, h1, h2⟩ := Submodule.smul_mem (edgeSobolevSubmodule 𝒰 nu) k hF
      refine ⟨fun c z => k⁻¹ • v c z, fun c => ?_, ?_, ?_⟩
      · filter_upwards [hv c, Lp.coeFn_smul k (F c)] with z hz hz'
        rw [← hz, show (k • F) c = k • F c from rfl, hz', Pi.smul_apply, smul_smul,
          inv_mul_cancel₀ hk0.ne', one_smul]
      · simpa [Atlas.radialPower, ← hk, smul_smul, hk0.ne'] using h1
      · simpa [Atlas.radialPower, ← hk, smul_smul, hk0.ne'] using h2
  refine ⟨(ContinuousLinearEquiv.ofEq _ _ h).trans
    (ContinuousLinearEquiv.smulLeft (Units.mk0 k hk0.ne')), fun f => ⟨fun c => ?_, ?_⟩⟩
  · exact (Lp.coeFn_smul k (f.1 c)).trans (Eventually.of_forall fun z => rfl)
  · show ‖k • (ContinuousLinearEquiv.ofEq _ _ h f)‖ = k * ‖f‖
    rw [norm_smul, Real.norm_of_nonneg hk0.le]
    rfl

end Const

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- A positive constant is a distance to the empty link. -/
theorem isKnotDistance_empty {r : ℝ} (hr : 0 < r) :
    IsKnotDistance (![] : Fin 0 → Set W) fun _ => r :=
  ⟨continuous_const, fun _ => hr.le, fun _ => by simp [hr.ne'], fun _ hx => by simp at hx⟩

/-- **A constant weight.**  On the ball, for the empty link, `R = 2` and every pair of weights, both spaces
are not zero, have the elements of the edge spaces of weight `ν`, and their norms are those times
`2 ^ (ν - μ)`. -/
theorem exists_constant_weight :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (P : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o : Manifold.Orientation (𝓡∂ 4) W) (𝒰 : Atlas P o)
      (h₀ : IsKnotDistance (![] : Fin 0 → Set W) fun _ => (2 : ℝ)), ∀ mu nu : ℝ,
      (∃ f : IteratedEdgeSobolev 𝒰 h₀ mu nu, f ≠ 0) ∧
      (∃ v : IteratedEdgeLebesgue 𝒰 h₀ mu nu, v ≠ 0) ∧
      (∃ e : IteratedEdgeSobolev 𝒰 h₀ mu nu ≃L[ℝ] EdgeSobolev 𝒰 nu, ∀ f,
        (∀ c, (e f).rep c =ᵐ[volume.restrict (𝒰.region c)] f.rep c) ∧
          ‖e f‖ = (2 : ℝ) ^ (mu - nu) * ‖f‖) ∧
      ∃ e : IteratedEdgeLebesgue 𝒰 h₀ mu nu ≃L[ℝ] EdgeLebesgue 𝒰 nu, ∀ f,
        (∀ c, (e f).rep c =ᵐ[volume.restrict (𝒰.region c)] f.rep c) ∧
          ‖e f‖ = (2 : ℝ) ^ (mu - nu) * ‖f‖ := by
  obtain ⟨𝒰, c, b, z₀, hb, hbc, hs, hd, hz₀, U, hU, hUz, hUr, hU1⟩ :=
    EdgeSobolevSanity.exists_atlas_boundary
  refine ⟨_, _, _, inferInstance, _, _, 𝒰, isKnotDistance_empty (by norm_num), fun mu nu => ?_⟩
  obtain ⟨e, he⟩ := exists_equiv_edgeSobolev_const (two_pos : (0 : ℝ) < 2) 𝒰 mu nu
  obtain ⟨e', he'⟩ := exists_equiv_edgeLebesgue_const (two_pos : (0 : ℝ) < 2) 𝒰 mu nu
  have hne : ∃ p ∈ U, 0 < p 3 := by
    obtain ⟨ε, hε, hb'⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hUz)
    refine ⟨z₀ + Pi.single 3 (ε / 2), hb' ?_, by simp [hz₀, hε]⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single,
      Real.norm_of_nonneg (half_pos hε).le]
    exact half_lt_self hε
  obtain ⟨p, hp, hp3⟩ := hne
  have hS : IsOpen (U ∩ {z : Coord | 0 < z 3}) :=
    hU.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hnot : ¬ ∀ᵐ z ∂volume.restrict (U ∩ {z : Coord | 0 < z 3}), (1 : ℝ) = 0 := fun h =>
    one_ne_zero (α := ℝ) (Measure.eqOn_of_ae_eq h continuousOn_const continuousOn_const
      (by rw [hS.interior_eq]; exact subset_closure) ⟨hp, hp3⟩)
  obtain ⟨j, hm, hw, hj, -⟩ := EdgeSobolevSanity.exists_isWeightedForm_power (lam := nu) 𝒰 c
    hb hbc hs hd (Submodule.subset_span (Gauge.mem_lieAlgebra_top (1 : ℝ)))
    (show -(1 / 2) < (0 : ℝ) by norm_num)
  have hp' : ∀ d, MemLp (fun z => (j d z, (0 : OneJet ℝ))) 2 (volume.restrict (𝒰.region d)) :=
    fun d => memLp_prod_iff.2 ⟨hm d, MemLp.zero⟩
  obtain ⟨f, hf⟩ : ∃ f : EdgeSobolev 𝒰 nu,
      f.rep c =ᵐ[volume.restrict (𝒰.region c)] fun z => (j c z, 0) :=
    ⟨⟨fun d => (hp' d).toLp _, fun d z => (j d z, 0), fun d => (hp' d).coeFn_toLp, hw,
      Atlas.IsWeightedForm.zero⟩, (hp' c).coeFn_toLp⟩
  obtain ⟨v, hv⟩ : ∃ v : EdgeLebesgue 𝒰 nu, ∀ᵐ z ∂volume.restrict (𝒰.region c),
      (v.rep c z).2.1 = (j c z).1 0 := by
    obtain ⟨v, hv⟩ := exists_value_single (isKnotDistance_empty (r := (1 : ℝ)) one_pos) c
      (fun z => (j c z).1 0) (fun d hdc z hz hy => hd d hdc z (by
        by_contra hzs
        simp [hj, jet, image_eq_zero_of_notMem_tsupport hzs] at hz) hy) nu nu
      (by simpa [Atlas.radialPower] using memLp_pi_iff.1 (memLp_prod_iff.1 (hm c)).1 0)
    obtain ⟨e₁, he₁⟩ := exists_equiv_edgeLebesgue nu (isKnotDistance_empty (W := Ball) one_pos) 𝒰
    exact ⟨e₁ v, by simpa only [he₁] using hv⟩
  have h1 : ∀ᵐ z ∂volume.restrict (U ∩ {z : Coord | 0 < z 3}), (j c z).1 0 = 1 := by
    filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    simp [hj, jet, (hU1 z hz.1).1]
  refine ⟨⟨e.symm f, fun h0 => hnot ?_⟩, ⟨e'.symm v, fun h0 => hnot ?_⟩, ⟨e, he⟩, e', he'⟩
  · have hf0 : f = 0 := by simpa using congrArg e h0
    filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hUr hf,
      ae_restrict_of_ae_restrict_of_subset hUr
        (Lp.coeFn_zero (OneJet ℝ × OneJet ℝ) 2 (volume.restrict (𝒰.region c)))] with z hz hz' hz''
    rw [hf0] at hz'
    rw [show EdgeSobolev.rep (0 : EdgeSobolev 𝒰 nu) c z = 0 from hz''] at hz'
    rw [← hz]
    exact (congrArg (fun J : OneJet ℝ × OneJet ℝ => J.1.1 0) hz'.symm)
  · have hv0 : v = 0 := by simpa using congrArg e' h0
    filter_upwards [h1, ae_restrict_of_ae_restrict_of_subset hUr hv,
      ae_restrict_of_ae_restrict_of_subset hUr
        (Lp.coeFn_zero (Target ℝ) 2 (volume.restrict (𝒰.region c)))] with z hz hz' hz''
    rw [hv0, show EdgeLebesgue.rep (0 : EdgeLebesgue 𝒰 nu) c z = 0 from hz''] at hz'
    rw [← hz]
    exact hz'.symm

end KapustinWitten.WeightedSpacesSanity

end
