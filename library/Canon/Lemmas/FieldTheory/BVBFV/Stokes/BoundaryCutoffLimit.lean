/-
The limit of the differential of a cutoff at a cluster at the boundary is minus its face.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryCutoffDensity
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceChart
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.StraightLocal

/-!
# The cutoff limit at a cluster at the boundary

Near a configuration where a cluster is alone at a point of the boundary, the differential of the
cutoff of a weight of the cluster against a product of regular factors tends to minus the face of
the cluster, weighted at the collapsed configurations.

* `BVBFV.tendsto_boundaryCutoff_local`: the limit.
-/

open Filter Function MeasureTheory Module Set Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3
set_option synthInstance.maxSize 512

noncomputable section

namespace BVBFV

variable {n k m k' kOut m' mOut : ℕ} {σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k}
  {π : Fin m' ⊕ Fin mOut ≃ Fin m} {P : PolarisedManifold n} {G : GaugeData n P.M P.N}
  {S : List (PointFactor n k m P.M P.N)} {x₀ : Fin k → P.M} {y₀ : Fin m → P.N}

/-- The outer configuration of a collapsed configuration. -/
theorem outer_boundaryCollapse (x' : Fin kOut → P.M) (y' : Fin (mOut + 1) → P.N) :
    outerBulk P (boundaryCollapse P σ π x' y').1 σ = x' ∧
      outerBoundary π P (boundaryCollapse P σ π x' y').2 (y' 0) = y' := by
  refine ⟨funext fun i => by simp [outerBulk, boundaryCollapse], funext fun i => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [outerBoundary, boundaryCollapse, Fin.tail]

/-- A collapsed configuration lies in the locus. -/
theorem boundaryCollapse_mem_locus (x' : Fin kOut → P.M) (y' : Fin (mOut + 1) → P.N) :
    boundaryCollapse P σ π x' y' ∈ boundaryLocus P σ π ∧
      P.incl (y' 0) = (boundaryCollapse P σ π x' y').1 (σ (Sum.inl 0)) :=
  ⟨⟨by simpa [boundaryCollapse] using isBoundaryPoint_incl P (y' 0),
    fun i => by simp [boundaryCollapse], fun b => by simp [boundaryCollapse]⟩,
    by simp [boundaryCollapse]⟩

/-- **The cutoff limit at a cluster at the boundary.** -/
theorem tendsto_boundaryCutoff_local (hincl : G.incl = P.incl)
    (heta : IsSmoothOnTwoPoints P G.eta) (hS : ∀ j ∈ S, j.IsRegular)
    (hdeg : (S.map fun j => j.degree).sum + 1 = k * (n + 1) + m * n)
    {Q : PointFunction k m P.M P.N} (hQ : Q.IsSmooth (n := n))
    (hgen : (x₀, y₀) ∈ boundaryGenericLocus P σ π)
    (hQloc : ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∃ (r : ℕ) (g : ConfigurationVector n k m → Fin r → ℝ),
      closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m ⊆
        straightRegion P x₀ y₀ ∧
      ContDiffOn ℝ 2 g (closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m) ∧
      ∀ v ∈ closedBall (straightBase P x₀ y₀) δ ∩ configurationHalfSpace n k m,
        Q.eval P.incl (straightBulk P x₀ v) (straightBoundary P y₀ v) = ∑ i, g v i ^ 2 ∧
        ((boundaryModelCoordinates σ π v).2 = 0 → g v = 0) ∧
        c * ‖(boundaryModelCoordinates σ π v).2‖ ≤ ‖g v‖)
    (hface : IsConfigurationIntegrable P.orientation P.boundaryOrientation fun x' y' w =>
      (boundaryClusterFace G σ π P.boundaryOrientation (valueList G S) x' y' w : ℂ)) :
    ∃ U : Set ((Fin k → P.M) × (Fin m → P.N)), IsOpen U ∧ (x₀, y₀) ∈ U ∧
      ∀ f : (Fin k → P.M) × (Fin m → P.N) → ℝ, Continuous f → tsupport f ⊆ U →
        Tendsto (fun ε => configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
            (f (x, y) : ℂ) * covectorProduct G S (Q.comp (faceCutoff ε)) x y w) (𝓝[>] 0)
          (𝓝 (-configurationIntegral P.orientation P.boundaryOrientation fun x' y' w =>
            (f (boundaryCollapse P σ π x' y') : ℂ) *
              (boundaryClusterFace G σ π P.boundaryOrientation (valueList G S) x' y' w : ℂ))) := by
  obtain ⟨p₀, hp₀⟩ : x₀ (σ (Sum.inl 0)) ∈ range P.incl := by
    rw [P.isBoundary.2.2.1]
    exact hgen.1.1
  obtain ⟨δ, c, hδ, hc, r, g, -, hg, hQg⟩ := hQloc
  obtain ⟨U₀, hU₀, hU₀m, hcharts, hsign, hlim⟩ :=
    tendsto_boundaryCutoff_density σ π hincl heta hS hdeg hQ hgen hp₀ hδ hc hg hQg
  -- configurations whose point of collapse is in the chart of the boundary
  set W : Set P.M := (P.incl '' (extChartAt (𝓡 n) p₀).sourceᶜ)ᶜ
  have hW : IsOpen W := (((isOpen_extChartAt_source p₀).isClosed_compl.isCompact).image
    P.smooth_incl.continuous).isClosed.isOpen_compl
  refine ⟨U₀ ∩ {z | z.1 (σ (Sum.inl 0)) ∈ W},
    hU₀.inter (hW.preimage
    ((continuous_apply (A := fun _ => P.M) (σ (Sum.inl 0))).comp continuous_fst)), ⟨hU₀m, ?_⟩,
    fun f hf hfU => ?_⟩
  · rintro ⟨q, hq, hqe⟩
    exact hq ((P.isBoundary.2.1.injective (hqe.trans hp₀.symm)) ▸ mem_extChartAt_source _)
  obtain ⟨hFint, hT⟩ := hlim f hf (hfU.trans inter_subset_left)
  set xo := outerBulk P x₀ σ
  set yo := outerBoundary π P y₀ p₀
  set κ := straightSign P x₀ y₀ (straightBase P x₀ y₀)
  set SS := signValue (sortingSign (boundaryClusterOrder (n := n) σ π))
  set Fout : (Fin kOut → P.M) → (Fin (mOut + 1) → P.N) →
      (Fin (kOut * (n + 1) + (mOut + 1) * n) → ConfigurationVector n kOut (mOut + 1)) → ℂ :=
    fun x' y' w => (f (boundaryCollapse P σ π x' y') : ℂ) *
      (boundaryClusterFace G σ π P.boundaryOrientation (valueList G S) x' y' w : ℂ)
  have hsupp : ∀ z, f z ≠ 0 → z ∈ U₀ ∧ z.1 (σ (Sum.inl 0)) ∈ W := fun z hz =>
    hfU (subset_tsupport f hz)
  have houtsupp : ∀ x' y', ¬(IsInCharts (n := n) xo yo x' y' ∧ ∀ b, P.incl (y' b) ∈
      (extChartAt (𝓡∂ (n + 1)) (P.incl (yo b))).source) → ∀ w, Fout x' y' w = 0 := by
    intro x' y' hn w
    by_contra hne
    obtain ⟨h1, h2⟩ := hsupp (boundaryCollapse P σ π x' y') fun h => hne (by simp [Fout, h])
    obtain ⟨⟨h3, h4⟩, h5⟩ :=
      hcharts (boundaryCollapse P σ π x' y').1 (boundaryCollapse P σ π x' y').2 h1
    have hy0 : y' 0 ∈ (extChartAt (𝓡 n) p₀).source := by
      by_contra h
      exact h2 ⟨y' 0, h, by simp [boundaryCollapse]⟩
    refine hn ⟨⟨fun i => ?_, Fin.cases hy0 fun i => ?_⟩, Fin.cases ?_ fun i => ?_⟩
    · simpa [boundaryCollapse, xo] using h3 (σ (Sum.inr i))
    · simpa [boundaryCollapse, yo, Fin.tail] using h4 (π (Sum.inr i))
    · have h6 := h3 (σ (Sum.inl 0))
      simp only [boundaryCollapse, comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, ← hp₀] at h6
      exact h6
    · simpa [boundaryCollapse, yo, Fin.tail] using h5 (π (Sum.inr i))
  obtain ⟨-, hI⟩ := configurationIntegral_eq_straight_density
    (IsConfigurationIntegrable.mul_continuous hface
      (hf.comp (continuous_boundaryCollapse P σ π))) houtsupp fun x y _ _ _ hb => by
    obtain ⟨h1, h2⟩ := boundaryCollapse_mem_locus (σ := σ) (π := π) x y
    obtain ⟨e1, e2⟩ := outer_boundaryCollapse (σ := σ) (π := π) x y
    have h := fun b hb w => boundaryClusterFace_straight (x₀ := (boundaryCollapse P σ π x y).1)
      (y₀ := (boundaryCollapse P σ π x y).2) (p₀ := y 0) (b := b) hincl h1 h2 heta hS hb w
    rw [e1, e2] at h
    refine ⟨(f (boundaryCollapse P σ π x y) : ℂ) *
      ((-straightSign P (boundaryCollapse P σ π x y).1 (boundaryCollapse P σ π x y).2
          (boundaryBlowup σ π (0, (straightBase P x y, 0))) *
        (((sortingSign (boundaryClusterOrder (n := n) σ π) : ℤˣ) : ℤ) : ℝ) *
          ∫ u in relativeDomain (n := n) (k' := k') m', boundaryDensity σ π P
            (boundaryCollapse P σ π x y).1 (boundaryCollapse P σ π x y).2 G S
              (straightBase P x y, u) : ℝ) : ℂ), fun w => ?_⟩
    have h' := congrArg (fun a : ℝ => (a : ℂ)) (h _ hb w)
    rw [straightBulk_straightBase, straightBoundary_straightBase] at h'
    simp only [comp_def]
    push_cast at h' ⊢
    linear_combination (f (boundaryCollapse P σ π x y) : ℂ) * h'
  have hcoef : EqOn (straightCoefficient P xo yo Fout) (fun b => ((-(κ * SS) *
      ∫ u in relativeDomain (n := n) (k' := k') m',
        f (boundaryCollapse P σ π (straightBulk P xo b) (straightBoundary P yo b)) *
          boundaryDensity σ π P x₀ y₀ G S (b, u) : ℝ) : ℂ)) (straightInterior P xo yo) := by
    intro b hb
    have h := boundaryClusterFace_straight hincl hgen.1 hp₀ heta hS hb
      (configurationBasis n kOut (mOut + 1))
    rw [Basis.det_self, mul_one] at h
    show (straightSign P xo yo b : ℂ) * ((_ : ℂ) * (_ : ℂ)) = _
    simp only [integral_const_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
    set φ := f (boundaryCollapse P σ π (straightBulk P xo b) (straightBoundary P yo b)) with hφ
    by_cases h0 : φ = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := straightPoints_boundaryBlowup_zero σ π hgen.1 hp₀ (b := b) hb.1.1
      (0 : ConfigurationVector n k' m')
    have hκ : straightSign P x₀ y₀ (boundaryBlowup σ π (0, (b, 0))) = κ :=
      hsign _ h1 (h2 ▸ (hsupp _ h0).1)
    calc straightSign P xo yo b * (φ * boundaryClusterFace G σ π P.boundaryOrientation
          (valueList G S) (straightBulk P xo b) (straightBoundary P yo b)
          (⇑(straightTangent P xo yo b) ∘ ⇑(configurationBasis n kOut (mOut + 1))))
        = φ * (straightSign P xo yo b * boundaryClusterFace G σ π P.boundaryOrientation
          (valueList G S) (straightBulk P xo b) (straightBoundary P yo b)
          (fun i => straightTangent P xo yo b (configurationBasis n kOut (mOut + 1) i))) := by
          rw [comp_def]; ring
      _ = _ := by rw [h, hκ]; simp only [SS, signValue]; ring
  have hI' : configurationIntegral P.orientation P.boundaryOrientation Fout =
      ∫ v in straightInterior P xo yo, straightCoefficient P xo yo Fout v := hI
  refine hT.trans (le_of_eq (congrArg 𝓝 ?_))
  rw [hI', setIntegral_congr_fun isOpen_straightInterior.measurableSet hcoef,
    integral_complex_ofReal,
    integral_const_mul, ← Complex.ofReal_neg, Complex.ofReal_inj]
  rw [show (volume :
      Measure (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m')) =
    volume.prod volume from rfl] at hFint ⊢
  rw [setIntegral_prod _ hFint]
  ring

end BVBFV
