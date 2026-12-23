/-
Small energy on small squares of tamed maps of the strip into a symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LocalEnergy
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Small squares carry little energy

For maps of the strip into `Sym^d(S)` with entries in an open set on which the Kähler form has
primitives that kill the tangent vectors of the sets of the two edges, with derivatives that lift
to vectors bounded by their Kähler area, and for a map `e` into a normed space whose derivative
is bounded in the lifted lengths, the integral of `‖d(e ∘ v)‖²` over small squares tends to zero
with their size, uniformly in all such maps.  The radius depends on the four constants alone.

## Main definitions and results

* `FloerAnalysis.planeVel v z`: the derivative of a map of the plane.
* `FloerAnalysis.IsTamedAt g C v z`: the lifted derivative at `z` is bounded by its Kähler area.
* `FloerAnalysis.embedDeriv e x`: the derivative of a map into a normed space.
* `FloerAnalysis.exists_small_energy`: the bound on small squares of the strip.
-/

open Set Filter MeasureTheory Metric
open HeegaardFloer (torus IsTangentVector)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FloerAnalysis

open SymmetricProductSpace

universe u

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The derivative of a map of the plane into the symmetric product. -/
def planeVel (v : ℝ × ℝ → SymmetricProductSpace S d) (z : ℝ × ℝ) :
    ℝ × ℝ →L[ℝ] (Fin d → ℂ) :=
  mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z

/-- The preimages of the two partial derivatives of `v` at `z` have squared lengths at most `C`
times their Kähler area. -/
def IsTamedAt (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) (C : ℝ)
    (v : ℝ × ℝ → SymmetricProductSpace S d) (z : ℝ × ℝ) : Prop :=
  ∀ (p : Fin d → S) (x y : Fin d → ℂ), mk p = v z → Function.Injective p →
    mkDeriv p x = planeVel v z (1, 0) → mkDeriv p y = planeVel v z (0, 1) →
    ∑ k, (metricAt g (p k) (x k) (x k) + metricAt g (p k) (y k) (y k)) ≤
      C * ∑ k, metricAt g (p k) (Complex.I * x k) (y k)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of a map of the symmetric product into a normed space. -/
def embedDeriv (e : SymmetricProductSpace S d → W) (x : SymmetricProductSpace S d) :
    (Fin d → ℂ) →L[ℝ] W :=
  mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e x

variable {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
  fun p : S => TangentSpace 𝓘(ℝ, ℂ) p} {a : ℝ} {v : ℝ × ℝ → SymmetricProductSpace S d}
  {e : SymmetricProductSpace S d → W}

/-- Inside the half plane the derivative within it is the derivative. -/
theorem halfDeriv_eq_planeVel {z : ℝ × ℝ} (hz : a < z.1) :
    halfDeriv a v z = planeVel v z := by
  have : halfPlane a ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioi.preimage continuous_fst).mem_nhds hz)
      fun y hy => mem_halfPlane.2 (le_of_lt hy)
  exact mfderivWithin_of_mem_nhds this

/-- A linear map of the plane is bounded by the sum of the norms of its two values. -/
theorem sq_norm_le_of_plane (L : ℝ × ℝ →L[ℝ] W) :
    ‖L‖ ^ 2 ≤ 2 * (‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2) := by
  have h : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := L.opNorm_le_bound (by positivity) fun w => by
    have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, add_mul, mul_comm ‖L (1, 0)‖, mul_comm ‖L (0, 1)‖]
    exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le w) (norm_nonneg _))
      (mul_le_mul_of_nonneg_right (norm_snd_le w) (norm_nonneg _))
  nlinarith [norm_nonneg L, sq_nonneg (‖L (1, 0)‖ - ‖L (0, 1)‖)]

/-- The squared norm of `d(e ∘ v)` is bounded by the Kähler area. -/
theorem sq_norm_fderiv_comp_le {C₁ C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (he : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e)
    (hbd : ∀ (p : Fin d → S) (x : Fin d → ℂ), Function.Injective p →
      ‖embedDeriv e (mk p) (mkDeriv p x)‖ ^ 2 ≤ C₃ * ∑ k, metricAt g (p k) (x k) (x k))
    {z : ℝ × ℝ} (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z) (hz : a < z.1)
    (hnd : (points (v z)).Nodup) (ht : IsTamedAt g C₁ v z) :
    ‖fderiv ℝ (fun w => e (v w)) z‖ ^ 2 ≤ 2 * C₃ * C₁ * pullArea g a v z := by
  obtain ⟨p, hp⟩ := mk_surjective (v z)
  have hinj := nodup_points_mk.1 (hp ▸ hnd)
  obtain ⟨x, hx⟩ := (bijective_mkDeriv hinj).2 (planeVel v z (1, 0))
  obtain ⟨y, hy⟩ := (bijective_mkDeriv hinj).2 (planeVel v z (0, 1))
  have harea : pullArea g a v z = ∑ k, metricAt g (p k) (Complex.I * x k) (y k) := by
    rw [pullArea, halfDeriv_eq_planeVel hz]
    exact liftEval_eq hp hinj hx hy
  have hcomp : fderiv ℝ (fun w => e (v w)) z = (embedDeriv e (v z)).comp (planeVel v z) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp z (he _) hv
  have hsum := ht p x y hp hinj hx hy
  rw [Finset.sum_add_distrib] at hsum
  calc ‖fderiv ℝ (fun w => e (v w)) z‖ ^ 2
      ≤ 2 * (‖fderiv ℝ (fun w => e (v w)) z (1, 0)‖ ^ 2 +
          ‖fderiv ℝ (fun w => e (v w)) z (0, 1)‖ ^ 2) := sq_norm_le_of_plane _
    _ = 2 * (‖embedDeriv e (mk p) (mkDeriv p x)‖ ^ 2 +
          ‖embedDeriv e (mk p) (mkDeriv p y)‖ ^ 2) := by
        rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hp, hx, hy]
    _ ≤ 2 * (C₃ * (C₁ * ∑ k, metricAt g (p k) (Complex.I * x k) (y k))) := by
        gcongr
        refine (add_le_add (hbd p x hinj) (hbd p y hinj)).trans ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hsum hC₃
    _ = 2 * C₃ * C₁ * pullArea g a v z := by rw [harea]; ring

/-- The same for the left half of a strip: the integral of `‖d(e ∘ v)‖²` over the half disc of
radius `r`. -/
theorem exists_lintegral_sq_norm_le : ∃ K : ℝ, 0 ≤ K ∧ ∀
    {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {O : Set S} {lam : S → ℂ →L[ℝ] ℝ} {A : Fin d → Set S} {C₁ C₂ C₃ r : ℝ} {c : ℝ × ℝ} {n : ℕ}
    {a : ℝ} {v : ℝ × ℝ → SymmetricProductSpace S d} {e : SymmetricProductSpace S d → W}
    {U : Set (ℝ × ℝ)},
    IsInvariantI g → IsAreaPrimitive g O lam →
    (∀ p ∈ O, ∀ τ, lam p τ ^ 2 ≤ C₂ * metricAt g p τ τ) →
    (∀ i, IsClosed (A i)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
    (∀ i, ∀ (p : S) (τ : ℂ), IsTangentVector (A i) p τ → lam p τ = 0) →
    MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e →
    (∀ (p : Fin d → S) (x : Fin d → ℂ), Function.Injective p →
      ‖embedDeriv e (mk p) (mkDeriv p x)‖ ^ 2 ≤ C₃ * ∑ k, metricAt g (p k) (x k) (x k)) →
    0 < C₁ → 0 < C₂ → 0 < C₃ → 0 < r → n ≠ 0 →
    IsOpen U → Cutoff.halfDisc a c (2 ^ n * r) ⊆ U →
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (U ∩ halfPlane a) →
    (∀ z ∈ U ∩ halfPlane a, ∀ p ∈ points (v z), p ∈ O) →
    (∀ z ∈ U, z.1 = a → v z ∈ torus A) →
    {z ∈ U ∩ halfPlane a | ¬ (points (v z)).Nodup}.Finite →
    (∀ z ∈ U, a < z.1 → IsTamedAt g C₁ v z) →
    ∫⁻ z in Cutoff.halfDisc a c r, ENNReal.ofReal (‖fderiv ℝ (fun w => e (v w)) z‖ ^ 2) ≤
      ENNReal.ofReal (K * ((d + 1) * C₁ ^ 2 * C₂ * C₃) / n) := by
  obtain ⟨K, hK, hmain⟩ := exists_lintegral_pullArea_le (d := d)
  refine ⟨2 * K, by positivity,
    fun {S} _ _ _ _ {g O lam A C₁ C₂ C₃ r c n a v e U} hg hlam hbd hAc hAd hAlam he
    hebd hC₁ hC₂ hC₃ hr hn hU hDU hv hO hedge hZ htame => ?_⟩
  set Z := {z ∈ U ∩ halfPlane a | ¬ (points (v z)).Nodup} with hZdef
  have hnd : ∀ z ∈ U ∩ halfPlane a, z ∉ Z → (points (v z)).Nodup := fun z hz hzZ => by
    by_contra h
    exact hzZ ⟨hz, h⟩
  have harea := hmain hg hlam hbd hAc hAd hAlam hC₁ hC₂ hr hn hU hDU hv hO hedge hZ hnd
    fun z hz hza _ p x y hp hinj hx hy => by
      rw [halfDeriv_eq_planeVel hza] at hx hy
      exact htame z hz hza p x y hp hinj hx hy
  have hnull : volume (Z ∪ {z : ℝ × ℝ | z.1 = a}) = 0 := by
    refine measure_union_null (by rw [Measure.volume_eq_prod]; exact hZ.measure_zero _) ?_
    rw [show {z : ℝ × ℝ | z.1 = a} = {a} ×ˢ (univ : Set ℝ) by ext; simp, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hDsub : Cutoff.halfDisc a c r ⊆ U ∩ halfPlane a := fun z hz =>
    ⟨hDU ⟨hz.1, hz.2.trans (pow_le_pow_left₀ hr.le
      (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two)) 2)⟩, mem_halfPlane.2 hz.1⟩
  have hmeas : MeasurableSet (Cutoff.halfDisc a c r) :=
    (measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_le (Cutoff.continuous_distSq c).measurable measurable_const)
  calc ∫⁻ z in Cutoff.halfDisc a c r, ENNReal.ofReal (‖fderiv ℝ (fun w => e (v w)) z‖ ^ 2)
      ≤ ∫⁻ z in Cutoff.halfDisc a c r,
          ENNReal.ofReal (2 * C₃ * C₁) * ENNReal.ofReal (pullArea g a v z) := by
        refine lintegral_mono_ae ?_
        rw [ae_restrict_iff' hmeas]
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz hzD
        simp only [mem_union, mem_ofPred_eq, not_or] at hz
        have hza : a < z.1 := lt_of_le_of_ne hzD.1 (Ne.symm hz.2)
        have hzU := hDsub hzD
        have hvd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v z :=
          ((hv z hzU).contMDiffAt (inter_mem (hU.mem_nhds hzU.1)
            (mem_of_superset ((isOpen_Ioi.preimage continuous_fst).mem_nhds hza)
              fun y hy => mem_halfPlane.2 (le_of_lt hy)))).mdifferentiableAt (by simp)
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (sq_norm_fderiv_comp_le hC₃.le he hebd hvd hza
          (hnd z hzU hz.1) (htame z hzU.1 hza))
    _ ≤ ENNReal.ofReal (2 * C₃ * C₁) * ENNReal.ofReal (K * ((d + 1) * C₁ * C₂) / n) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = ENNReal.ofReal (2 * K * ((d + 1) * C₁ ^ 2 * C₂ * C₃) / n) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

/-- The reversal of the strip, which exchanges its two edges. -/
def stripReverse (z : ℝ × ℝ) : ℝ × ℝ := ((1 : ℝ), (0 : ℝ)) - z

/-- The reversal has derivative `-1`. -/
theorem hasFDerivAt_stripReverse (z : ℝ × ℝ) :
    HasFDerivAt stripReverse (-ContinuousLinearMap.id ℝ (ℝ × ℝ)) z :=
  (hasFDerivAt_id z).const_sub ((1 : ℝ), (0 : ℝ))

/-- The reversal is an involution. -/
theorem stripReverse_stripReverse (z : ℝ × ℝ) : stripReverse (stripReverse z) = z :=
  sub_sub_cancel _ _

/-- The derivative of a reversed map is the reversed one. -/
theorem planeVel_comp_stripReverse {z : ℝ × ℝ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (stripReverse z)) (ξ : ℝ × ℝ) :
    planeVel (v ∘ stripReverse) z ξ = -planeVel v (stripReverse z) ξ := by
  have h := HasMFDerivAt.comp (g := v) (f := stripReverse) z hv.hasMFDerivAt
    (hasFDerivAt_stripReverse z).hasMFDerivAt
  rw [planeVel, h.mfderiv]
  exact (map_neg (planeVel v (stripReverse z)) ξ)

/-- A tamed map stays tamed when the strip is reversed. -/
theorem IsTamedAt.comp_stripReverse {C : ℝ} {z : ℝ × ℝ}
    (hv : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (stripReverse z))
    (h : IsTamedAt g C v (stripReverse z)) : IsTamedAt g C (v ∘ stripReverse) z := by
  intro p x y hp hinj hx hy
  rw [planeVel_comp_stripReverse hv] at hx hy
  have := h p (-x) (-y) hp hinj (by rw [map_neg, hx, neg_neg]) (by rw [map_neg, hy, neg_neg])
  simpa only [Pi.neg_apply, map_neg, neg_apply, neg_neg, mul_neg] using this

/-- In a compact set a subset that consists of isolated points and is closed is finite. -/
theorem finite_of_isolated {K Z : Set (ℝ × ℝ)} (hK : IsCompact K) (hZK : Z ⊆ K)
    (hZ : IsClosed Z) (hiso : ∀ z ∈ Z, ∀ᶠ w in 𝓝[≠] z, w ∉ Z) : Z.Finite := by
  refine (hK.of_isClosed_subset hZ hZK).finite ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  intro z hz
  rw [inf_principal_eq_bot]
  exact hiso z hz

omit [Nonempty S] in
/-- On a compact set of the half plane the preimage of the diagonal is finite if it consists of
isolated points inside and the edge lies in a torus of disjoint sets. -/
theorem finite_not_nodup {U K : Set (ℝ × ℝ)} {A : Fin d → Set S}
    (hAd : Pairwise fun i j => Disjoint (A i) (A j)) (hK : IsCompact K) (hKh : K ⊆ halfPlane a)
    (hUK : U ∩ halfPlane a ⊆ K) (hvc : ContinuousOn v K)
    (hedge : ∀ z ∈ K, z.1 = a → v z ∈ torus A)
    (hdiscr : ∀ z ∈ K, a < z.1 → ∀ᶠ w in 𝓝[≠] z, (points (v w)).Nodup) :
    {z ∈ U ∩ halfPlane a | ¬ (points (v z)).Nodup}.Finite := by
  have hcl : IsClosed {z ∈ K | ¬ (points (v z)).Nodup} :=
    hvc.preimage_isClosed_of_isClosed hK.isClosed
      (SymmetricProductSpace.isOpen_setOf_nodup (S := S) (d := d)).isClosed_compl
  refine (finite_of_isolated hK (fun z hz => hz.1) hcl fun z hz => ?_).subset
    fun z hz => ⟨hUK hz.1, hz.2⟩
  have hza : a < z.1 := lt_of_le_of_ne (mem_halfPlane.1 (hKh hz.1)) fun h => hz.2 (by
    obtain ⟨q, hq, hqv⟩ := hedge z hz.1 h.symm
    refine hqv ▸ nodup_points_mk.2 fun i j hij => by_contra fun hne => ?_
    exact disjoint_left.1 (hAd hne) (hq i) (hij ▸ hq j))
  filter_upwards [hdiscr z hz.1 hza] with w hw hwZ
  exact hwZ.2 hw

/-- **Small squares carry little energy**, uniformly in the maps of the strip, the structures
and the classes: the radius depends on the constants alone, not even
on the surface.  The squares are those about points
of the strip whose square of half side `δ` lies in the domain `D`. -/
theorem exists_small_energy {C₁ C₂ C₃ δ η : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃)
    (hδ : 0 < δ) (hη : 0 < η) : ∃ r > 0, ∀
    {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {O : Set S} {lam₀ lam₁ : S → ℂ →L[ℝ] ℝ} {A₀ A₁ : Fin d → Set S} {D : Set (ℝ × ℝ)}
    {v : ℝ × ℝ → SymmetricProductSpace S d} {e : SymmetricProductSpace S d → W},
    IsInvariantI g → IsAreaPrimitive g O lam₀ → IsAreaPrimitive g O lam₁ →
    (∀ p ∈ O, ∀ τ, lam₀ p τ ^ 2 ≤ C₂ * metricAt g p τ τ) →
    (∀ p ∈ O, ∀ τ, lam₁ p τ ^ 2 ≤ C₂ * metricAt g p τ τ) →
    (∀ i, IsClosed (A₀ i)) → (∀ i, IsClosed (A₁ i)) →
    Pairwise (fun i j => Disjoint (A₀ i) (A₀ j)) → Pairwise (fun i j => Disjoint (A₁ i) (A₁ j)) →
    (∀ i, ∀ (p : S) (τ : ℂ), IsTangentVector (A₀ i) p τ → lam₀ p τ = 0) →
    (∀ i, ∀ (p : S) (τ : ℂ), IsTangentVector (A₁ i) p τ → lam₁ p τ = 0) →
    MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, W) e →
    (∀ (p : Fin d → S) (x : Fin d → ℂ), Function.Injective p →
      ‖embedDeriv e (mk p) (mkDeriv p x)‖ ^ 2 ≤ C₃ * ∑ k, metricAt g (p k) (x k) (x k)) →
    IsOpen D → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v (D ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
    (∀ z ∈ D ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ points (v z), p ∈ O) →
    (∀ t : ℝ, ((0, t) : ℝ × ℝ) ∈ D → v (0, t) ∈ torus A₀) →
    (∀ t : ℝ, ((1, t) : ℝ × ℝ) ∈ D → v (1, t) ∈ torus A₁) →
    (∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, ∀ᶠ w in 𝓝[≠] z, (points (v w)).Nodup) →
    (∀ z ∈ D ∩ Ioo (0 : ℝ) 1 ×ˢ univ, IsTamedAt g C₁ v z) →
    ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), closedBall z δ ⊆ D → ∀ s ≤ r,
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (fun w => e (v w)) w‖ ^ 2) ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hmain⟩ := exists_lintegral_sq_norm_le (d := d) (W := W)
  set B := K * ((d + 1) * C₁ ^ 2 * C₂ * C₃) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (B / η)
  have hn0 : 0 < n := by exact_mod_cast lt_of_le_of_lt (div_nonneg hB0 hη.le) hn
  have hBn : B / n ≤ η := by
    rw [div_lt_iff₀ hη] at hn
    rw [div_le_iff₀ (by positivity)]
    linarith
  set δ' := min δ (1 / 4) with hδ'
  have hδ0 : 0 < δ' := lt_min hδ (by norm_num)
  set r₀ := δ' / 2 / 2 ^ n with hr₀
  refine ⟨r₀ / 2, by positivity,
    fun {S} _ _ _ _ {g O lam₀ lam₁ A₀ A₁ D v e} hg hl₀ hl₁ hb₀ hb₁ hc₀ hc₁ hd₀
    hd₁ ht₀ ht₁ he hebd hD hv hO he₀ he₁ hdiscr htame z hz hzD s hs => ?_⟩
  have hballD : ∀ {w}, w ∈ closedBall z δ' → w ∈ D := fun {w} hw =>
    hzD (closedBall_subset_closedBall (min_le_left _ _) hw)
  -- the statement for a left half
  have hhalf : ∀ {lam : S → ℂ →L[ℝ] ℝ} {A : Fin d → Set S}
      {v' : ℝ × ℝ → SymmetricProductSpace S d} {c : ℝ × ℝ},
      IsAreaPrimitive g O lam → (∀ p ∈ O, ∀ τ, lam p τ ^ 2 ≤ C₂ * metricAt g p τ τ) →
      (∀ i, IsClosed (A i)) → Pairwise (fun i j => Disjoint (A i) (A j)) →
      (∀ i, ∀ (p : S) (τ : ℂ), IsTangentVector (A i) p τ → lam p τ = 0) →
      c.1 ≤ 1 / 2 → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ v'
        (closedBall c δ' ∩ Icc (0 : ℝ) 1 ×ˢ univ) →
      (∀ w ∈ closedBall c δ' ∩ Icc (0 : ℝ) 1 ×ˢ univ, ∀ p ∈ points (v' w), p ∈ O) →
      (∀ w ∈ closedBall c δ', w.1 = 0 → v' w ∈ torus A) →
      (∀ w ∈ closedBall c δ', 0 < w.1 → w.1 < 1 → ∀ᶠ y in 𝓝[≠] w, (points (v' y)).Nodup) →
      (∀ w ∈ closedBall c δ', 0 < w.1 → w.1 < 1 → IsTamedAt g C₁ v' w) →
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall c s,
        ENNReal.ofReal (‖fderiv ℝ (fun w => e (v' w)) w‖ ^ 2) ≤ ENNReal.ofReal η := by
    intro lam A v' c hl hb hc hd ht hc1 hv' hO' hedge' hdis' htame'
    have hlt : ∀ w ∈ closedBall c δ', w.1 < 1 := fun w hw => by
      have h := norm_fst_le (w - c) |>.trans (mem_closedBall_iff_norm.1 hw)
      rw [Prod.fst_sub, Real.norm_eq_abs, abs_le] at h
      linarith [h.2, min_le_right δ (1 / 4)]
    have hsub : closedBall c δ' ∩ halfPlane 0 ⊆ closedBall c δ' ∩ Icc (0 : ℝ) 1 ×ˢ univ :=
      fun w hw => ⟨hw.1, ⟨mem_halfPlane.1 hw.2, (hlt w hw.1).le⟩, mem_univ _⟩
    have hUK : ball c δ' ∩ halfPlane 0 ⊆ closedBall c δ' ∩ halfPlane 0 :=
      inter_subset_inter_left _ ball_subset_closedBall
    have hKc : IsCompact (closedBall c δ' ∩ halfPlane 0) :=
      (isCompact_closedBall c δ').inter_right (isClosed_Ici.prod isClosed_univ)
    have hfin := finite_not_nodup hd hKc inter_subset_right hUK
      (hv'.continuousOn.mono hsub) (fun w hw => hedge' w hw.1)
      fun w hw hwa => hdis' w hw.1 hwa (hlt w hw.1)
    have hdisc : Cutoff.halfDisc 0 c (2 ^ n * r₀) ⊆ ball c δ' := fun w hw => by
      have h2 : (2 : ℝ) ^ n * r₀ = δ' / 2 := by rw [hr₀]; field_simp
      have h := Cutoff.mem_Icc_of_distSq_le (by positivity) hw.2
      rw [h2, mem_Icc, Prod.le_def, Prod.le_def] at h
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
        linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    refine le_trans (le_trans (lintegral_mono_set ?_)
      (hmain hg hl hb hc hd ht he hebd hC₁ hC₂ hC₃ (by positivity) hn0.ne' isOpen_ball hdisc
        (hv'.mono (hUK.trans hsub)) (fun w hw => hO' w (hsub (hUK hw)))
        (fun w hw h => hedge' w (ball_subset_closedBall hw) h) hfin
        fun w hw hwa => htame' w (ball_subset_closedBall hw) hwa
          (hlt w (ball_subset_closedBall hw)))) (ENNReal.ofReal_le_ofReal hBn)
    rintro w ⟨hwI, hwB⟩
    refine ⟨hwI.1.1.le, ?_⟩
    rw [mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hwB
    have hr0 : 0 < r₀ := by positivity
    simp only [Cutoff.distSq]
    nlinarith [hwB.1.1, hwB.1.2, hwB.2.1, hwB.2.2]
  rcases le_or_gt z.1 (1 / 2) with hz1 | hz1
  · exact hhalf hl₀ hb₀ hc₀ hd₀ ht₀ hz1 (hv.mono fun w hw => ⟨hballD hw.1, hw.2⟩)
      (fun w hw => hO w ⟨hballD hw.1, hw.2⟩)
      (fun w hw h => by
        have h2 : w = (0, w.2) := Prod.ext h rfl
        rw [h2]
        exact he₀ _ (h2 ▸ hballD hw))
      (fun w hw h0 h1 => hdiscr w ⟨hballD hw, ⟨h0, h1⟩, mem_univ _⟩)
      (fun w hw h0 h1 => htame w ⟨hballD hw, ⟨h0, h1⟩, mem_univ _⟩)
  · set σ := stripReverse with hσ
    have hσfst : ∀ w, (σ w).1 = 1 - w.1 := fun w => rfl
    have hσball : ∀ {w : ℝ × ℝ} {t : ℝ}, w ∈ closedBall (σ z) t → σ w ∈ closedBall z t :=
      fun {w t} hw => by
        rw [mem_closedBall, dist_eq_norm] at hw ⊢
        rwa [show σ w - z = -(w - σ z) by simp only [hσ, stripReverse]; abel, norm_neg]
    have hσstrip : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), σ w ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      fun w hw => ⟨⟨by rw [hσfst]; linarith [hw.1.2], by rw [hσfst]; linarith [hw.1.1]⟩, mem_univ _⟩
    have hvd : ∀ w ∈ closedBall (σ z) δ', 0 < w.1 → w.1 < 1 →
        MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) v (σ w) := fun w hw h0 h1 => by
      have hmem : σ w ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
        ⟨⟨by rw [hσfst]; linarith, by rw [hσfst]; linarith⟩, mem_univ _⟩
      exact ((hv _ ⟨hballD (hσball hw), hσstrip w ⟨⟨h0.le, h1.le⟩, mem_univ _⟩⟩).contMDiffAt
        (inter_mem (hD.mem_nhds (hballD (hσball hw))) (mem_of_superset
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
          (prod_mono Ioo_subset_Icc_self Subset.rfl)))).mdifferentiableAt (by simp)
    have hsmooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ σ :=
      ((contDiff_const (c := ((1 : ℝ), (0 : ℝ)))).sub contDiff_id).contMDiff
    have key := hhalf (v' := v ∘ σ) (c := σ z) hl₁ hb₁ hc₁ hd₁ ht₁ (by rw [hσfst]; linarith)
      (hv.comp hsmooth.contMDiffOn fun w hw => ⟨hballD (hσball hw.1), hσstrip w hw.2⟩)
      (fun w hw => hO (σ w) ⟨hballD (hσball hw.1), hσstrip w hw.2⟩)
      (fun w hw h => by
        have h1 : σ w = ((1 : ℝ), -w.2) :=
          Prod.ext (by rw [hσfst, h, sub_zero]) (by simp [hσ, stripReverse])
        simp only [Function.comp_apply, h1]
        exact he₁ _ (h1 ▸ hballD (hσball hw)))
      (fun w hw h0 h1 => by
        have hne : Tendsto σ (𝓝[≠] w) (𝓝[≠] σ w) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hsmooth.continuous.tendsto w).mono_left nhdsWithin_le_nhds)
            (eventually_nhdsWithin_of_forall fun y hy h =>
              hy (by rw [← stripReverse_stripReverse y, ← stripReverse_stripReverse w]
                     exact congrArg stripReverse h))
        exact hne.eventually (hdiscr (σ w) ⟨hballD (hσball hw),
          ⟨by rw [hσfst]; linarith, by rw [hσfst]; linarith⟩, mem_univ _⟩))
      (fun w hw h0 h1 => IsTamedAt.comp_stripReverse (hvd w hw h0 h1) (htame (σ w)
        ⟨hballD (hσball hw), ⟨by rw [hσfst]; linarith, by rw [hσfst]; linarith⟩, mem_univ _⟩))
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    have hmp : MeasurePreserving σ (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_sub_left volume _
    have hemb : MeasurableEmbedding σ :=
      (Homeomorph.subLeft ((1 : ℝ), (0 : ℝ))).measurableEmbedding
    have hnorm : ∀ w, ‖fderiv ℝ (fun y => e (v y)) (σ w)‖ =
        ‖fderiv ℝ (fun y => e ((v ∘ σ) y)) w‖ := fun w => by
      have h : fderiv ℝ (fun y => e ((v ∘ σ) y)) w =
          (fderiv ℝ (fun y => e (v y)) (σ w)).comp
            (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)).toContinuousLinearMap := by
        have h2 := (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)).comp_right_fderiv
          (f := fun y => e (v (((1 : ℝ), (0 : ℝ)) + y))) (x := w)
        rw [fderiv_comp_add_left (f := fun y => e (v y))] at h2
        simpa [hσ, stripReverse, Function.comp_def, sub_eq_add_neg] using h2
      rw [h, show (fderiv ℝ (fun y => e (v y)) (σ w)).comp
          (ContinuousLinearEquiv.neg ℝ (M := ℝ × ℝ)).toContinuousLinearMap =
          -fderiv ℝ (fun y => e (v y)) (σ w) from ContinuousLinearMap.ext fun y => by simp,
        norm_neg]
    have hpre : σ ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s) =
        Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall (σ z) s := by
      ext w
      simp only [mem_preimage, mem_inter_iff, mem_prod, mem_Ioo, mem_univ, and_true,
        mem_closedBall, dist_eq_norm, hσfst]
      rw [show w - σ z = -(σ w - z) by simp only [hσ, stripReverse]; abel, norm_neg]
      constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
    rw [← hmp.setLIntegral_comp_preimage_emb hemb, hpre]
    simp only [hnorm]
    exact key

end FloerAnalysis
