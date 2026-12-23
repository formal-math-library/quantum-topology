/-
Tests of the solutions of the linearised equations in the doubly weighted spaces along a link.
-/
import Canon.Gauge.NahmPole.KernelElement.Sanity
import Canon.FurtherNotions.NahmPole.KnotKernelElement
import Canon.FurtherNotions.NahmPole.KnotKernelElement.Witnesses.LinkWeights

/-!
# Tests of the solutions in the spaces `R^μ s^ν L²`

* `isKnotKernelElement_iff`: the condition spelt out in terms of `R^μ s^ν`; the weight `λ` it
  mentions always exists.
* `isKnotKernelElement_iff_of_eq`, `isKnotKernelElement_empty_iff`: with equal weights, and for the
  empty link, these are the solutions in `y^ν L²`.
* `isKnotKernelElement_iff_of_distance`: all distances to the link give the same solutions.
* `isKnotKernelElement_dxZero_iff`: on the flat ball with a circle in its boundary, at zero
  fields, `(dx⁰, 0)` is a solution in `R^μ s^ν L²` exactly for `μ < 3/2` and `ν < 1/2`.
* `exists_isKnotKernelElement_iff`, `exists_not_isKnotKernelElement`: these weights on some
  manifold, and a square integrable form that is no solution.
-/

noncomputable section

namespace FurtherNotions.NahmPole.KnotKernelElementSanity

open Set MeasureTheory Filter KapustinWitten WeightedSpacesSanity BallModel EdgeSobolevSanity
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

universe w

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {G : Submonoid 𝔸} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {F : Fields P} {𝒰 : Atlas P o} {k : ℕ} {K : Fin k → Set W} {ρ ρ' : W → ℝ}
  {mu nu lam : ℝ} {ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}

omit [CompleteSpace 𝔸] in
/-- The elements of `R^μ s^ν L²` lie in some `y^λ L²`. -/
theorem exists_memLp_normal (hρ : IsKnotDistance K ρ)
    (h : ∀ c, MemLp (fun z => 𝒰.radialPower ρ (nu - mu) c z • z 3 ^ (-nu) • ψ c z) 2
      (volume.restrict (𝒰.region c))) :
    ∃ lam : ℝ, ∀ c, MemLp (fun z => z 3 ^ (-lam) • ψ c z) 2 (volume.restrict (𝒰.region c)) := by
  have := EdgeSobolevSanity.compactSpace_of_atlas 𝒰
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.1.continuousOn
  choose B hB hyB using fun c => LinkWeights.exists_le_distance (𝒰 := 𝒰) hρ c
  refine ⟨min mu nu, fun c => ?_⟩
  have hm := (𝒰.isOpen_region c).measurableSet
  -- the quotient of the weights is bounded
  obtain ⟨D, hD⟩ : ∃ D, ∀ z ∈ 𝒰.region c,
      z 3 ^ (nu - min mu nu) * 𝒰.radialPower ρ (-(nu - mu)) c z ≤ D := by
    rcases le_total mu nu with hle | hle
    · refine ⟨B c ^ (nu - mu), fun z hz => ?_⟩
      have hr := pos_of_mem_region hρ hz
      rw [min_eq_left hle, Atlas.radialPower, Real.rpow_neg hr.le, ← div_eq_mul_inv,
        ← Real.div_rpow (le_of_lt hz.2) hr.le]
      exact Real.rpow_le_rpow (div_nonneg (le_of_lt hz.2) hr.le)
        ((div_le_iff₀ hr).2 (hyB c z hz)) (by linarith)
    · refine ⟨C ^ (mu - nu), fun z hz => ?_⟩
      have hr := pos_of_mem_region hρ hz
      rw [min_eq_right hle, sub_self, Real.rpow_zero, one_mul, neg_sub]
      exact Real.rpow_le_rpow hr.le ((le_abs_self _).trans (hC _ (mem_univ _))) (by linarith)
  have hq : ContinuousOn (fun z => z 3 ^ (nu - min mu nu) * 𝒰.radialPower ρ (-(nu - mu)) c z)
      (𝒰.region c) :=
    ((continuous_apply 3).continuousOn.rpow_const fun _ hz => .inl (ne_of_gt hz.2)).mul
      (continuousOn_radialPower hρ _ c)
  refine (memLp_congr_ae ?_).1 (((h c).norm.const_mul D).mono
    ((hq.aestronglyMeasurable hm).smul (h c).1) ?_) <;>
    filter_upwards [ae_restrict_mem hm] with z hz
  · have hy : 0 < z 3 := hz.2
    rw [Pi.smul_apply', smul_smul, mul_assoc, mul_comm (𝒰.radialPower ρ _ c z),
      radialPower_mul_neg hρ _ hz, mul_one, smul_smul, ← Real.rpow_add hy]
    congr 2
    ring
  · have h0 : 0 ≤ z 3 ^ (nu - min mu nu) * 𝒰.radialPower ρ (-(nu - mu)) c z :=
      mul_nonneg (Real.rpow_nonneg (le_of_lt hz.2) _)
        (Real.rpow_nonneg (pos_of_mem_region hρ hz).le _)
    rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg h0, norm_mul, norm_norm]
    exact mul_le_mul_of_nonneg_right ((hD z hz).trans (le_abs_self D)) (norm_nonneg _)

/-- **The condition spelt out**: `ψ / (R^μ s^ν)` is square integrable for `s = y / R`, the values
lie in the Lie algebra, the components agree on overlaps, and the equation holds weakly. -/
theorem isKnotKernelElement_iff (hρ : IsKnotDistance K ρ) :
    IsKnotKernelElement g F 𝒰 hρ mu nu ψ ↔
      (∀ c, MemLp (fun z => (ρ (param (𝒰.chart c) z) ^ mu *
        (z 3 / ρ (param (𝒰.chart c) z)) ^ nu)⁻¹ • ψ c z) 2 (volume.restrict (𝒰.region c))) ∧
      (∀ c, ∀ᵐ z ∂volume.restrict (𝒰.region c), ψ c z ∈ fieldValues G) ∧
      (∀ c d, ∀ᵐ z ∂volume.restrict (𝒰.region c), param (𝒰.chart c) z ∈ 𝒰.core d → ∀ μ,
        (ψ c z).1 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).1 ν) ∧
        (ψ c z).2 μ = ∑ ν, 𝒰.jacobian c d z μ ν • 𝒰.carry c d z ((ψ d (𝒰.change c d z)).2 ν)) ∧
      ∀ c, ∀ η : Coord → Target 𝔸 →L[ℝ] ℝ, ContDiff ℝ ∞ η → HasCompactSupport η →
        tsupport η ⊆ 𝒰.region c → ∫ z in 𝒰.region c,
          transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (ψ c z) = 0 := by
  have hw : ∀ c, MemLp (fun z => 𝒰.radialPower ρ (nu - mu) c z • z 3 ^ (-nu) • ψ c z) 2
      (volume.restrict (𝒰.region c)) ↔ MemLp (fun z => (ρ (param (𝒰.chart c) z) ^ mu *
        (z 3 / ρ (param (𝒰.chart c) z)) ^ nu)⁻¹ • ψ c z) 2 (volume.restrict (𝒰.region c)) :=
    fun c => memLp_congr_ae (by
      filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
      have hr := pos_of_mem_region hρ hz
      have hy : 0 < z 3 := hz.2
      rw [smul_smul, Atlas.radialPower, Real.rpow_sub hr, Real.rpow_neg hy.le,
        Real.div_rpow hy.le hr.le]
      congr 1
      have h1 := Real.rpow_pos_of_pos hr nu
      have h2 := Real.rpow_pos_of_pos hr mu
      have h3 := Real.rpow_pos_of_pos hy nu
      field_simp)
  simp only [IsKnotKernelElement, hw]
  refine ⟨fun ⟨⟨_, h⟩, hm⟩ => ⟨hm, h.2, h.3, h.4⟩, fun ⟨hm, h⟩ => ⟨?_, hm⟩⟩
  obtain ⟨lam, hl⟩ := exists_memLp_normal hρ fun c => (hw c).2 (hm c)
  exact ⟨lam, hl, h.1, h.2.1, h.2.2⟩

/-- **Equal weights.**  In `R^ν s^ν L² = y^ν L²` these are the solutions in `y^ν L²`. -/
theorem isKnotKernelElement_iff_of_eq (hρ : IsKnotDistance K ρ) :
    IsKnotKernelElement g F 𝒰 hρ nu nu ψ ↔ IsKernelElement g F 𝒰 nu ψ := by
  simp only [IsKnotKernelElement, radialPower_self, one_smul]
  exact ⟨fun ⟨⟨_, h⟩, hm⟩ => ⟨hm, h.2, h.3, h.4⟩, fun h => ⟨⟨nu, h⟩, h.1⟩⟩

/-- **Independence of the distance**: all distances to the link give the same solutions. -/
theorem isKnotKernelElement_iff_of_distance (hρ : IsKnotDistance K ρ) (hρ' : IsKnotDistance K ρ') :
    IsKnotKernelElement g F 𝒰 hρ mu nu ψ ↔ IsKnotKernelElement g F 𝒰 hρ' mu nu ψ := by
  have key : ∀ {ρ ρ' : W → ℝ} (hρ : IsKnotDistance K ρ) (hρ' : IsKnotDistance K ρ'),
      IsKnotKernelElement g F 𝒰 hρ mu nu ψ → IsKnotKernelElement g F 𝒰 hρ' mu nu ψ :=
    fun {ρ ρ'} hρ hρ' h => ⟨h.1, fun c => by
      refine (memLp_congr_ae ?_).1 (rescale_memLp hρ hρ' (-(nu - mu)) c (h.2 c))
      filter_upwards [ae_restrict_mem (𝒰.isOpen_region c).measurableSet] with z hz
      rw [neg_neg, smul_smul (𝒰.radialPower ρ _ c z), mul_comm, radialPower_mul_neg hρ _ hz,
        one_smul]⟩
  exact ⟨key hρ hρ', key hρ' hρ⟩

/-- **No link.**  For the empty link these are the solutions in `y^ν L²`, whatever `μ` is. -/
theorem isKnotKernelElement_empty_iff {K : Fin 0 → Set W} (hρ : IsKnotDistance K ρ) :
    IsKnotKernelElement g F 𝒰 hρ mu nu ψ ↔ IsKernelElement g F 𝒰 nu ψ := by
  obtain rfl : K = ![] := Subsingleton.elim _ _
  rw [isKnotKernelElement_iff_of_distance hρ (isKnotDistance_empty one_pos)]
  simp only [IsKnotKernelElement, Atlas.radialPower, Real.one_rpow, one_smul]
  exact ⟨fun ⟨⟨_, h⟩, hm⟩ => ⟨hm, h.2, h.3, h.4⟩, fun h => ⟨⟨nu, h⟩, h.1⟩⟩

/-- **An example.**  On the flat ball with a circle in its boundary, at zero fields, `(dx⁰, 0)` is
a solution in `R^μ s^ν L²` exactly for `μ < 3/2` and `ν < 1/2`. -/
theorem isKnotKernelElement_dxZero_iff {ρ₁ : Ball → ℝ} (hρ₁ : IsKnotDistance ![ballCircle] ρ₁)
    (𝒱 : Atlas (bundle (⊤ : Submonoid ℝ)) (Manifold.ClosedBall.orientation 4)) (mu nu : ℝ) :
    IsKnotKernelElement euclideanMetric (zeroFields ⊤) 𝒱 hρ₁ mu nu (dxZero 𝒱) ↔
      mu < 3 / 2 ∧ nu < 1 / 2 := by
  rw [IsKnotKernelElement, LinkWeights.memLp_smul_dxZero_iff 𝒱 hρ₁]
  refine ⟨fun ⟨_, h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ =>
    ⟨⟨0, ?_⟩, by linarith, by linarith⟩⟩
  exact (KernelElementSanity.isKernelElement_dxZero_iff 0 𝒱).2 (by norm_num)

/-- **The weights on some manifold**: a solution such that `R^a y^b` times it is square integrable
exactly when `b` is above `-1/2` and `a + b` above `-3/2`; it is in `R^μ s^ν L²` exactly for
`μ < 3/2` and `ν < 1/2`. -/
theorem exists_isKnotKernelElement_iff :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o') (L : Fin 1 → Set W)
      (ρ₁ : W → ℝ) (hρ₁ : IsKnotDistance L ρ₁)
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      IsBoundaryLink L ∧ IsKernelElement g' F' 𝒲 0 ψ ∧
      (∀ a b : ℝ, (∀ e, MemLp (fun z => 𝒲.radialPower ρ₁ a e z • z 3 ^ b • ψ e z) 2
        (volume.restrict (𝒲.region e))) ↔ -(1 / 2) < b ∧ -(3 / 2) < a + b) ∧
      ∀ mu nu : ℝ, IsKnotKernelElement g' F' 𝒲 hρ₁ mu nu ψ ↔ mu < 3 / 2 ∧ nu < 1 / 2 := by
  obtain ⟨ρ₁, hρ₁⟩ := exists_isKnotDistance_ballCircle
  obtain ⟨𝒱⟩ := nonempty_atlas_ball (G := (⊤ : Submonoid ℝ))
  exact ⟨Ball, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊤, 𝒱, _, ρ₁, hρ₁, dxZero 𝒱,
    isBoundaryLink_ballCircle, (KernelElementSanity.isKernelElement_dxZero_iff 0 𝒱).2 (by norm_num),
    LinkWeights.memLp_smul_dxZero_iff 𝒱 hρ₁, isKnotKernelElement_dxZero_iff hρ₁ 𝒱⟩

/-- **A non-example**: on some manifold with a link there is a square integrable form that is no
solution. -/
theorem exists_not_isKnotKernelElement :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W)
      (g' : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
        (fun x : W => TangentSpace (𝓡∂ 4) x))
      (Q : Gauge.MatrixBundle.{0} (𝓡∂ 4) W (⊤ : Submonoid ℝ))
      (o' : Manifold.Orientation (𝓡∂ 4) W) (F' : Fields Q) (𝒲 : Atlas Q o') (L : Fin 1 → Set W)
      (ρ₁ : W → ℝ) (hρ₁ : IsKnotDistance L ρ₁)
      (ψ : Fin 𝒲.size → Coord → (Fin 4 → ℝ) × (Fin 4 → ℝ)),
      IsBoundaryLink L ∧ (∀ e, MemLp (ψ e) 2 (volume.restrict (𝒲.region e))) ∧
      ¬ IsKnotKernelElement g' F' 𝒲 hρ₁ 0 0 ψ := by
  obtain ⟨ρ₁, hρ₁⟩ := exists_isKnotDistance_ballCircle
  obtain ⟨𝒲, ψ, -, hm, -, -, hne⟩ :=
    KernelElementSanity.exists_not_isKernelElement_bump 0 euclideanMetric
  exact ⟨Ball, _, _, inferInstance, euclideanMetric, _, _, zeroFields ⊤, 𝒲, _, ρ₁, hρ₁, ψ,
    isBoundaryLink_ballCircle, by simpa using hm,
    fun h => hne ((isKnotKernelElement_iff_of_eq hρ₁).1 h)⟩

end FurtherNotions.NahmPole.KnotKernelElementSanity

end
