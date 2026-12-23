/-
The cutoff limit on configurations near a cluster in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorCutoffLimit
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaceChart
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightLocal

/-!
# The cutoff limit at a cluster in the interior

Near a configuration at which a cluster of bulk points meets alone off the boundary, the integral
of the differential of the cutoff of a weight of the cluster against a product of regular factors
tends, as the scale tends to zero, to the difference of the integrals over outer configurations and
the two slices of relative positions of the density of the face, which is minus the face of the
cluster weighted at the collapsed configurations.

* `BVBFV.tendsto_interiorCutoff_density`: the limit.
* `BVBFV.tendsto_interiorCutoff_local`: the limit as minus the face.
-/

open Filter Function MeasureTheory Module Set Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

noncomputable section

namespace BVBFV

variable {n k m j kOut : ℕ} {σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k} {P : PolarisedManifold n}
  {G : GaugeData n P.M P.N} {S : List (PointFactor n k m P.M P.N)} {x₀ : Fin k → P.M}
  {y₀ : Fin m → P.N}

/-- The collapse of an outer configuration in the region is in the region. -/
theorem interiorModelMap_zero_mem_region (hbase : (x₀, y₀) ∈ interiorLocus P σ)
    {b : ConfigurationVector n (kOut + 1) m}
    (hb : b ∈ straightRegion P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) y₀)
    (s : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1))) :
    interiorModelMap σ 0 (b, s) ∈ straightRegion P x₀ y₀ := by
  refine ⟨fun v => ?_, hb.2⟩
  obtain ⟨i | i, rfl⟩ := σ.surjective v
  · have e : x₀ (σ (Sum.inl i)) = x₀ (σ (Sum.inl 0)) := hbase i
    simp only [interiorModelMap_fst_inl, zero_smul, add_zero, e]
    simpa using hb.1 0
  · rw [interiorModelMap_fst_inr]
    simpa using hb.1 i.succ

/-- **The limit of the cutoff integral at a cluster in the interior**, as the difference of the
integrals of the weighted density over outer configurations and the two slices. -/
theorem tendsto_interiorCutoff_density (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ i ∈ S, i.IsRegular)
    (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n)
    {Q : PointFunction k m P.M P.N} (hQ : Q.IsSmooth (n := n))
    (hgen : (x₀, y₀) ∈ interiorGenericLocus P σ)
    {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) {r : ℕ} {g : ConfigurationVector n k m → Fin r → ℝ}
    (hg : ContDiffOn ℝ 2 g (straightHalfBall P x₀ y₀ δ))
    (hQg : ∀ v ∈ straightHalfBall P x₀ y₀ δ,
      Q.eval P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) = ∑ i, g v i ^ 2 ∧
      ((interiorModelCoordinates σ v).2 = 0 → g v = 0) ∧
      c * ‖(interiorModelCoordinates σ v).2‖ ≤ ‖g v‖) :
    ∃ U : Set ((Fin k → P.M) × (Fin m → P.N)), IsOpen U ∧ (x₀, y₀) ∈ U ∧
      (∀ x y, (x, y) ∈ U → IsInCharts (n := n) x₀ y₀ x y ∧
        ∀ b, P.incl (y b) ∈ (extChartAt (𝓡∂ (n + 1)) (P.incl (y₀ b))).source) ∧
      (∀ v ∈ straightRegion P x₀ y₀, (straightBulk P x₀ v, straightBoundary P y₀ v) ∈ U →
        straightSign P x₀ y₀ v = straightSign P x₀ y₀ (straightBase P x₀ y₀)) ∧
      ∀ f : (Fin k → P.M) × (Fin m → P.N) → ℝ, Continuous f → tsupport f ⊆ U →
        let F := fun (ε : ℝ)
            (z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1) =>
          f (interiorCollapse P σ
            (straightBulk P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) z.1)
            (straightBoundary P y₀ z.1)) * interiorDensity σ P x₀ y₀ G S ε z
        let Z := fun ε : ℝ =>
          straightInterior P (Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)) y₀ ×ˢ
            interiorDomain (n := n) (j := j) ε
        (∀ ε : ℝ, |ε| = 1 → IntegrableOn (F ε) (Z ε)) ∧
        Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
            (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w) (𝓝[>] 0)
          (𝓝 ((straightSign P x₀ y₀ (straightBase P x₀ y₀) * ((-1) ^ (n * m) *
            signValue (sortingSign (interiorClusterOrder (n := n) (m := m) σ))) *
              ((∫ z in Z 1, F 1 z) - ∫ z in Z (-1), F (-1) z) : ℝ) : ℂ)) := by
  set base := straightBase P x₀ y₀ with hbdef
  set κ := straightSign P x₀ y₀ base
  have hh₀ := straightBase_height_pos σ hgen
  obtain ⟨δ₁, hδ₁, hδ₁le, hnb⟩ := exists_straightNeighbourhood x₀ y₀
    (lt_min hδ (half_pos hh₀))
  have hδ₁δ : δ₁ ≤ δ := hδ₁le.trans (min_le_left _ _)
  have hsub : straightHalfBall P x₀ y₀ δ₁ ⊆ straightHalfBall P x₀ y₀ δ :=
    inter_subset_inter_left _ (closedBall_subset_closedBall hδ₁δ)
  have hC : IsInteriorClusterChart σ P x₀ y₀ g δ₁ c :=
    ⟨hgen, hδ₁, hc, by linarith [hδ₁le.trans (min_le_right δ _)],
      fun v hv => (hnb v hv).1, fun v hv => (hnb v hv).2.2.2, fun v hv => (hnb v hv).2.2.1,
      hg.mono hsub, fun v hv => (hQg v (hsub hv)).2.1, fun v hv => (hQg v (hsub hv)).2.2⟩
  set a := ‖interiorScaling (n := n) (m := m) σ 0‖
  set δ' := min (δ₁ / (a + 1)) (δ₁ / 2)
  have hδ' : 0 < δ' := lt_min (by positivity) (half_pos hδ₁)
  have hδ'lt : δ' < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
  have hδ'S : δ' * (a + 1) ≤ δ₁ :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨U, hUo, hU0, hUc, hUball⟩ := exists_chartNeighbourhood x₀ y₀ hδ'
  have hmem : ∀ v ∈ straightRegion P x₀ y₀,
      (straightBulk P x₀ v, straightBoundary P y₀ v) ∈ U → v ∈ straightHalfBall P x₀ y₀ δ₁ :=
    fun v hv hU => ⟨ball_subset_closedBall (ball_subset_ball hδ'lt.le (hUball v hv hU)),
      straightRegion_subset_halfSpace hv⟩
  refine ⟨U, hUo, hU0, hUc, fun v hv hU => (hnb v (hmem v hv hU)).2.1, fun f hf hfU => ?_⟩
  intro F Z
  have hsupp : ∀ z, f z ≠ 0 → z ∈ U := fun z hz => hfU (subset_tsupport f hz)
  have hfv : ∀ v ∈ straightRegion P x₀ y₀,
      f (straightBulk P x₀ v, straightBoundary P y₀ v) ≠ 0 → v ∈ ball base δ' :=
    fun v hv h => hUball v hv (hsupp _ h)
  obtain ⟨Mf, hMf⟩ := (isCompact_range hf).exists_bound_of_continuousOn continuousOn_id
  have hMf' : ∀ z, |f z| ≤ Mf := fun z =>
    (Real.norm_eq_abs _).symm.trans_le (hMf _ (mem_range_self z))
  set I := straightInterior P x₀ y₀
  have hIm : MeasurableSet I := isOpen_straightInterior.measurableSet
  set J := fun ε v => cutoffCoefficient P x₀ y₀ G S f g δ₁ ε v (configurationBasis n k m)
  have hκ : κ ≠ 0 := abs_pos.1 (by rw [abs_straightSign]; exact one_pos)
  have hval : ∀ ε, IntegrableOn (J ε) I ∧
      configurationIntegral P.orientation P.boundaryOrientation (fun x y w =>
          (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w) =
        ((κ * ∫ v in I, J ε v : ℝ) : ℂ) := by
    intro ε
    obtain ⟨h1, h2⟩ := configurationIntegral_covectorProduct_straight (x₀ := x₀) (y₀ := y₀)
      hincl heta hS (hQ.comp (contDiff_faceCutoff ε)) hf fun x y h => hUc x y (hsupp _ h)
    have heq : EqOn (fun v => straightSign P x₀ y₀ v *
        (f (straightBulk P x₀ v, straightBoundary P y₀ v) *
          wedgeValue (⟨1, (Q.comp (faceCutoff ε)).covector G (straightBulk P x₀ v)
              (straightBoundary P y₀ v)⟩ ::
              valueList G S (straightBulk P x₀ v) (straightBoundary P y₀ v))
            (⇑(straightTangent P x₀ y₀ v) ∘ ⇑(configurationBasis n k m))))
        (fun v => κ * J ε v) I := by
      intro v hv
      simp only [J, cutoffCoefficient]
      by_cases hf0 : f (straightBulk P x₀ v, straightBoundary P y₀ v) = 0
      · simp [hf0]
      rw [(hnb v (hmem v hv.1.1 (hsupp _ hf0))).2.1, Complex.ofReal_inj.1
        (covectorProduct_straight (G := G) (S := S) hincl hQ hC.smooth
          (fun u hu => (hQg u (hsub hu)).1) hv.1.1 hv.2
          (halfBall_mem_nhds (ball_subset_ball hδ'lt.le (hfv v hv.1.1 hf0)) hv.2) ε
          (configurationBasis n k m))]
    refine ⟨?_, ?_⟩
    · have h3 := Integrable.const_mul ((integrableOn_congr_fun heq hIm).1 h1) κ⁻¹
      simp only [← mul_assoc, inv_mul_cancel₀ hκ, one_mul] at h3
      exact h3
    · rw [h2, Complex.ofReal_inj, setIntegral_congr_fun hIm heq, integral_const_mul]
  obtain ⟨hW, hlim⟩ := tendsto_integral_interiorCutoff hC heta hS hdeg hf hδ'lt hδ'S hfv hMf'
    fun ε _ => (hval ε).1
  have hZm : ∀ ε, MeasurableSet (Z ε) := fun ε =>
    isOpen_straightInterior.measurableSet.prod (isOpen_interiorSliceDomain ε).measurableSet
  have hWF : ∀ ε, interiorFaceWeight σ P x₀ y₀ G S f δ₁ ε = (Z ε).indicator (F ε) := fun ε =>
    funext fun z => by
      by_cases hz : z ∈ Z ε
      swap
      · rw [indicator_of_notMem hz, interiorFaceWeight,
          indicator_of_notMem fun h : z ∈ interiorFaceDomain σ P x₀ y₀ δ₁ ε =>
            hz ⟨h.2.1, h.2.2⟩]
      have hreg := interiorModelMap_zero_mem_region hgen.1 hz.1.1.1
        (0 : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
      have hp := straightPoints_interiorBlowup_zero σ hgen.1 z.1
        (0 : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
      rw [indicator_of_mem hz, interiorFaceWeight]
      by_cases hb : interiorModelMap σ 0 (z.1, 0) ∈ ball base δ₁
      · rw [indicator_of_mem (show z ∈ interiorFaceDomain σ P x₀ y₀ δ₁ ε from ⟨hb, hz.1, hz.2⟩)]
        exact congrArg (fun w => f w * interiorDensity σ P x₀ y₀ G S ε z) hp
      · rw [indicator_of_notMem fun h : z ∈ interiorFaceDomain σ P x₀ y₀ δ₁ ε => hb h.1]
        show 0 = f _ * _
        rw [← hp]
        refine (mul_eq_zero_of_left (by_contra fun h => hb ?_) _).symm
        exact ball_subset_ball hδ'lt.le (hfv _ hreg h)
  refine ⟨fun ε hε => (integrable_indicator_iff (hZm ε)).1 (hWF ε ▸ hW ε hε), ?_⟩
  simp only [hWF, integral_indicator (hZm _)] at hlim
  have hfin := (Complex.continuous_ofReal.tendsto _).comp (hlim.const_mul κ)
  have he : ∀ ε, interiorPolarSign n m σ ε = ε * ((-1) ^ (n * m) *
      signValue (sortingSign (interiorClusterOrder (n := n) (m := m) σ))) := fun _ => rfl
  refine (hfin.congr' ?_).trans (le_of_eq (congrArg 𝓝 ?_))
  · filter_upwards with ε using ((hval ε).2).symm
  · rw [Complex.ofReal_inj, he, he]
    ring

/-- **The cutoff limit is minus the face** near a cluster in the interior. -/
theorem tendsto_interiorCutoff_local (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ i ∈ S, i.IsRegular)
    (hdeg : (S.map PointFactor.degree).sum + 1 = k * (n + 1) + m * n)
    {Q : PointFunction k m P.M P.N} (hQ : Q.IsSmooth (n := n))
    (hgen : (x₀, y₀) ∈ interiorGenericLocus P σ)
    (hloc : ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧
      ∃ (r : ℕ) (g : ConfigurationVector n k m → Fin r → ℝ),
      closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m ⊆
        straightRegion P x₀ y₀ ∧
      ContDiffOn ℝ 2 g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m) ∧
      ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
        Q.eval P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) = ∑ i, g v i ^ 2 ∧
        ((interiorModelCoordinates σ v).2 = 0 → g v = 0) ∧
        c * ‖(interiorModelCoordinates σ v).2‖ ≤ ‖g v‖)
    (hface : IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x' y w =>
      (interiorClusterFace σ P.orientation (valueList G S) x' y w : ℂ)) :
    ∃ U : Set ((Fin k → P.M) × (Fin m → P.N)), IsOpen U ∧ (x₀, y₀) ∈ U ∧
      ∀ f : (Fin k → P.M) × (Fin m → P.N) → ℝ, Continuous f → tsupport f ⊆ U →
        Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
            (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w) (𝓝[>] 0)
          (𝓝 (-configurationIntegral P.orientation P.boundaryOrientation fun x' y w =>
            (f (interiorCollapse P σ x' y) : ℂ) *
              (interiorClusterFace σ P.orientation (valueList G S) x' y w : ℂ))) := by
  classical
  obtain ⟨δ, c, hδ, hc, r, g, -, hg, hQg⟩ := hloc
  obtain ⟨U, hUo, hU0, hUc, hUsign, hlim⟩ :=
    tendsto_interiorCutoff_density hincl heta hS hdeg hQ hgen hδ hc hg hQg
  refine ⟨U, hUo, hU0, fun f hf hfU => ?_⟩
  obtain ⟨hFint, hT⟩ := hlim f hf hfU
  refine hT.trans (le_of_eq (congrArg 𝓝 ?_))
  set X : Fin (kOut + 1) → P.M := Fin.cons (x₀ (σ (Sum.inl 0))) (outerBulk P x₀ σ)
  set κ := straightSign P x₀ y₀ (straightBase P x₀ y₀)
  set s := (-1 : ℝ) ^ (n * m) *
    signValue (sortingSign (interiorClusterOrder (n := n) (m := m) σ)) with hs
  set I := straightInterior P X y₀
  have hsupp : ∀ z, f z ≠ 0 → z ∈ U := fun z hz => hfU (subset_tsupport f hz)
  let pts : ConfigurationVector n (kOut + 1) m → (Fin k → P.M) × (Fin m → P.N) := fun b =>
    interiorCollapse P σ (straightBulk P X b) (straightBoundary P y₀ b)
  let dens : ℝ → ConfigurationVector n (kOut + 1) m → ℝ := fun ε b =>
    ∫ u in interiorDomain ε, interiorDensity σ P x₀ y₀ G S ε (b, u)
  let Ff : (Fin (kOut + 1) → P.M) → (Fin m → P.N) →
      (Fin ((kOut + 1) * (n + 1) + m * n) → ConfigurationVector n (kOut + 1) m) → ℂ :=
    fun x' y w => (f (interiorCollapse P σ x' y) : ℂ) *
      (interiorClusterFace σ P.orientation (valueList G S) x' y w : ℂ)
  have hint : IsConfigurationIntegrable P.orientation P.boundaryOrientation Ff :=
    hface.mul_continuous (hf.comp (continuous_interiorCollapse P σ))
  obtain ⟨-, hconf⟩ := configurationIntegral_eq_straight_density hint (x₀ := X) (y₀ := y₀)
    (fun x' y h w => by
      have h0 : f (interiorCollapse P σ x' y) = 0 := by_contra fun h0 => h ?_
      · simp [Ff, h0]
      obtain ⟨⟨h1, h2⟩, h3⟩ := hUc _ _ (hsupp _ h0)
      refine ⟨⟨fun i => ?_, h2⟩, h3⟩
      obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
      · simpa [X, interiorCollapse] using h1 (σ (Sum.inl 0))
      · simpa [X, interiorCollapse, Fin.tail] using h1 (σ (Sum.inr i)))
    fun x y _ _ _ hb => by
      set xk := (interiorCollapse P σ x y).1
      have e : Fin.cons (xk (σ (Sum.inl 0))) (outerBulk P xk σ) = x := by
        funext i
        obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [xk, interiorCollapse, Fin.tail]
      have hbase : (xk, y) ∈ interiorLocus P σ := fun i => by simp [xk, interiorCollapse]
      have hb' : straightBase P x y ∈
          straightInterior P (Fin.cons (xk (σ (Sum.inl 0))) (outerBulk P xk σ)) y := by
        rw [e]; exact hb
      have h := interiorClusterFace_straight (S := S) hincl heta hbase rfl hS hb'
        (interiorModelMap_zero_mem_region hbase hb'.1.1 0)
      rw [e] at h
      refine ⟨((f (interiorCollapse P σ (straightBulk P x (straightBase P x y))
          (straightBoundary P y (straightBase P x y))) *
        (-straightSign P xk y (interiorModelMap σ 0 (straightBase P x y, 0)) *
          s * ((∫ u in interiorDomain 1, interiorDensity σ P xk y G S 1 (straightBase P x y, u)) -
            ∫ u in interiorDomain (-1),
              interiorDensity σ P xk y G S (-1) (straightBase P x y, u))) : ℝ) : ℂ), fun w => ?_⟩
      rw [straightBulk_straightBase, straightBoundary_straightBase]
      simp only [Ff, hs, signValue]
      have h' := h w
      rw [straightBulk_straightBase, straightBoundary_straightBase] at h'
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj,
        mul_left_comm, h']
      ring
  have hZ : ∀ ε : ℝ, |ε| = 1 →
      IntegrableOn (fun b => f (pts b) * dens ε b) I ∧
      ∫ z in I ×ˢ interiorDomain (n := n) (j := j) ε,
          f (pts z.1) * interiorDensity σ P x₀ y₀ G S ε z = ∫ b in I, f (pts b) * dens ε b := by
    intro ε hε
    have h : Integrable (fun z : ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1 =>
        f (pts z.1) * interiorDensity σ P x₀ y₀ G S ε z)
        ((volume.restrict I).prod (volume.restrict (interiorDomain ε))) := by
      rw [Measure.prod_restrict]
      exact hFint ε hε
    refine ⟨?_, ?_⟩
    · simpa only [IntegrableOn, dens, integral_const_mul] using h.integral_prod_left
    · rw [show (volume : Measure (ConfigurationVector n (kOut + 1) m ×
          ConfigurationVector n j 1)) = volume.prod volume from rfl, ← Measure.prod_restrict,
        integral_prod _ h]
      simp only [dens, integral_const_mul]
  obtain ⟨hi1, he1⟩ := hZ 1 (by simp)
  obtain ⟨hi2, he2⟩ := hZ (-1) (by simp)
  have hIm : MeasurableSet I := isOpen_straightInterior.measurableSet
  have hcoef : EqOn (straightCoefficient P X y₀ Ff)
      (fun b => ((-κ * s * (f (pts b) * dens 1 b - f (pts b) * dens (-1) b) : ℝ) : ℂ)) I := by
    intro b hb
    have hreg := interiorModelMap_zero_mem_region hgen.1 hb.1.1
      (0 : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    have hp := straightPoints_interiorBlowup_zero σ hgen.1 b
      (0 : Fin (j + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    simp only [straightCoefficient, Ff]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, mul_left_comm,
      interiorClusterFace_straight hincl heta hgen.1 rfl hS hb hreg, Basis.det_self]
    show f (pts b) * _ = _
    by_cases h0 : f (pts b) = 0
    · simp [h0]
    · rw [hUsign _ hreg (hsupp _ (by rw [show ((straightBulk P x₀ (interiorModelMap σ 0 (b, 0)),
        straightBoundary P y₀ (interiorModelMap σ 0 (b, 0)))) = pts b from hp]; exact h0))]
      simp only [dens, hs, signValue]
      ring
  rw [hconf, setIntegral_congr_fun hIm hcoef, integral_complex_ofReal, ← Complex.ofReal_neg,
    Complex.ofReal_inj, integral_const_mul, integral_sub hi1 hi2]
  show κ * s * ((∫ z in I ×ˢ interiorDomain (n := n) (j := j) 1,
      f (pts z.1) * interiorDensity σ P x₀ y₀ G S 1 z) -
    ∫ z in I ×ˢ interiorDomain (n := n) (j := j) (-1),
      f (pts z.1) * interiorDensity σ P x₀ y₀ G S (-1) z) = _
  rw [he1, he2]
  ring

end BVBFV
