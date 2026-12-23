/-
Every class of Whitney disks has a representative transverse to the divisor of a point off the
curves, and so has a multiplicity there.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.FloerAnalysis.CLS.DiskModification
import Canon.Lemmas.FloerAnalysis.CLS.DivisorCoordinates
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Existence of multiplicities

A continuous map of the closed disk into the symmetric product of a Riemann surface, sending the
circle off the divisor of a point `w`, is homotopic relative to the circle to one transverse to
this divisor.  The map is first made continuously differentiable near the preimage of the divisor,
chart by chart; then, chart by chart, the value and the slope at `w` of the polynomial
coordinates are moved by small constants, the first to a regular value and the second off the
finitely many values at the zeros.

## Main results

* `FloerAnalysis.CLS.exists_homotopicRel_hasMultiplicity`: the transverse map.
* `FloerAnalysis.CLS.exists_hasClassMultiplicity`,
  `FloerAnalysis.CLS.existsUnique_hasClassMultiplicity`: every class of Whitney disks has exactly
  one multiplicity at a point off the curves.
-/

open Set Filter Metric MeasureTheory
open HeegaardFloer
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.CLS

variable {d : ℕ}

/-- The displacement of coordinates that adds `A` to the value and, in degree at least two, `B`
to the slope at `ζ`. -/
def shift (ζ A B : ℂ) (i : Fin d) : ℂ :=
  if (i : ℕ) = 0 then (if 1 < d then A - B * ζ else A) else if (i : ℕ) = 1 then B else 0

/-- The effect of the displacement on the value. -/
theorem value_add_shift (hd : 0 < d) (ζ A B : ℂ) (e : Fin d → ℂ) :
    value ζ (e + shift ζ A B) = value ζ e + A := by
  have key : ∑ i : Fin d, shift ζ A B i * ζ ^ (i : ℕ) = A := by
    simp only [shift]
    rw [Fin.sum_univ_eq_sum_range (fun i => (if i = 0 then (if 1 < d then A - B * ζ else A)
      else if i = 1 then B else 0) * ζ ^ i) d]
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
    rcases n with _ | n
    · simp
    · rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp
  simp only [value, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linear_combination key

/-- The effect of the displacement on the slope. -/
theorem slope_add_shift (hd : 1 < d) (ζ A B : ℂ) (e : Fin d → ℂ) :
    slope ζ (e + shift ζ A B) = slope ζ e + B := by
  have key : ∑ i : Fin d, shift ζ A B i * ((i : ℕ) * ζ ^ ((i : ℕ) - 1)) = B := by
    simp only [shift]
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (if i = 0 then (if 1 < d then A - B * ζ else A)
      else if i = 1 then B else 0) * ((i : ℂ) * ζ ^ (i - 1))) d]
    obtain ⟨n, rfl⟩ : ∃ n, d = n + 2 := ⟨d - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp
  simp only [slope, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  linear_combination key

/-- For tuples of one point the slope is one. -/
theorem slope_of_eq_one (hd : d = 1) (ζ : ℂ) (e : Fin d → ℂ) : slope ζ e = 1 := by
  subst hd
  simp [slope]

/-- The value at a point is a smooth function of the coordinates. -/
theorem contDiff_value (ζ : ℂ) : ContDiff ℝ 1 (value ζ : (Fin d → ℂ) → ℂ) := by
  unfold value
  fun_prop

/-- The slope at a point is a continuous function of the coordinates. -/
theorem continuous_slope (ζ : ℂ) : Continuous (slope ζ : (Fin d → ℂ) → ℂ) := by
  unfold slope
  fun_prop

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- At `z` the map `f` either misses the divisor of `w` or crosses it transversally, read in the
chart `φ`. -/
def IsRegularIn (φ : OpenPartialHomeomorph S ℂ) (w : S)
    (f : ℂ → SymmetricProductSpace S d) (z : ℂ) : Prop :=
  value (φ w) (SymmetricProductSpace.coefficients φ (f z)) ≠ 0 ∨
    (fderiv ℝ (fun y => value (φ w) (SymmetricProductSpace.coefficients φ (f y))) z).det ≠ 0 ∧
      slope (φ w) (SymmetricProductSpace.coefficients φ (f z)) ≠ 0

omit [Nonempty S] in
/-- The divisor of a point is closed. -/
theorem isClosed_divisor (w : S) :
    IsClosed {s : SymmetricProductSpace S d | w ∈ SymmetricProductSpace.points s} := by
  refine (SymmetricProductSpace.isQuotientMap_mk (S := S) (d := d)).isClosed_preimage.1 ?_
  have h : SymmetricProductSpace.mk (d := d) ⁻¹' {s | w ∈ SymmetricProductSpace.points s} =
      ⋃ k, (fun p : Fin d → S => p k) ⁻¹' {w} := by
    ext p
    simp [SymmetricProductSpace.mem_points_mk]
  rw [h]
  exact isClosed_iUnion_of_finite fun k => isClosed_singleton.preimage (continuous_apply k)

/-- The chart of the symmetric product given by a chart of the maximal atlas of the surface is in
the smooth maximal atlas. -/
theorem chart_mem_maximalAtlas {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    SymmetricProductSpace.chart (d := d) φ ∈
      IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) :=
  IsManifold.subset_maximalAtlas ⟨φ, hφ, rfl⟩

/-- Zeros at which the derivative is invertible are finitely many in a compact set. -/
theorem finite_zeros {g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K) (hg : ContinuousOn g K)
    (hreg : ∀ z ∈ K, g z = 0 → ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt g L z ∧ L.det ≠ 0) :
    {z ∈ K | g z = 0}.Finite := by
  refine IsCompact.finite (hK.of_isClosed_subset (hg.preimage_isClosed_of_isClosed hK.isClosed
    isClosed_singleton) fun z hz => hz.1) ?_
  rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
  rintro z ⟨hzK, hz⟩
  obtain ⟨L, hL, hdet⟩ := hreg z hzK hz
  have hker : LinearMap.ker (L : ℂ →ₗ[ℝ] ℂ) = ⊥ := by
    by_contra h
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.2 h)
  obtain ⟨C, -, hC⟩ := (L : ℂ →ₗ[ℝ] ℂ).exists_antilipschitzWith hker
  rw [inf_principal_eq_bot]
  filter_upwards [hL.eventually_ne (c := 0) ⟨C, hC⟩] with y hy h
  exact hy h.2

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Small displacements making one chart regular on a disk: a regular value for the value and,
then, a shift of the slope. -/
theorem exists_small_shift (hd : 0 < d) {φ : OpenPartialHomeomorph S ℂ} {w : S} {z₀ : ℂ}
    {r : ℝ} {F : ℂ → Fin d → ℂ} (hF : ∀ z ∈ closedBall z₀ r, ContDiffAt ℝ 1 F z) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ c : Fin d → ℂ, ‖c‖ < δ ∧ ∀ z ∈ closedBall z₀ r, value (φ w) (F z + c) = 0 →
      (fderiv ℝ (fun y => value (φ w) (F y + c)) z).det ≠ 0 ∧
        slope (φ w) (F z + c) ≠ 0 := by
  set ζ := φ w
  set g : ℂ → ℂ := fun z => value ζ (F z) with hg
  have hgd : ∀ z ∈ closedBall z₀ r, DifferentiableAt ℝ g z := fun z hz =>
    ((contDiff_value ζ).contDiffAt.comp z (hF z hz)).differentiableAt (by simp)
  set Bad := g '' {z ∈ closedBall z₀ r | (fderiv ℝ g z).det = 0}
  have hnull : volume Bad = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun z hz => (hgd z hz.1).hasFDerivAt.hasFDerivWithinAt) fun z hz => hz.2
  have hsmall : ∀ᶠ p : ℂ × ℂ in 𝓝 0, ‖(shift ζ p.1 p.2 : Fin d → ℂ)‖ < δ := by
    have hc : Continuous fun p : ℂ × ℂ => (shift ζ p.1 p.2 : Fin d → ℂ) := by
      refine continuous_pi fun i => ?_
      unfold shift
      split_ifs <;> fun_prop
    refine hc.norm.continuousAt.eventually_lt continuousAt_const ?_
    have : (shift ζ (0 : ℂ × ℂ).1 (0 : ℂ × ℂ).2 : Fin d → ℂ) = 0 := by
      funext i
      simp [shift]
    rw [this, norm_zero]
    exact hδ
  obtain ⟨ρ, hρ, hρδ⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨a, haρ, ha⟩ : ∃ a ∈ ball (0 : ℂ) ρ, a ∉ Bad := by
    by_contra h
    push Not at h
    exact (measure_ball_pos volume (0 : ℂ) hρ).ne' (measure_mono_null h hnull)
  have hval : ∀ (B : ℂ) y, value ζ (F y + shift ζ (-a) B) = g y + -a := fun B y =>
    value_add_shift hd ζ (-a) B (F y)
  have hdet : ∀ z ∈ closedBall z₀ r, g z + -a = 0 → (fderiv ℝ g z).det ≠ 0 := fun z hz h h0 =>
    ha ⟨z, ⟨hz, h0⟩, by linear_combination h⟩
  have hfin : {z ∈ closedBall z₀ r | g z + -a = 0}.Finite :=
    finite_zeros (isCompact_closedBall _ _)
      (fun z hz => ((hgd z hz).continuousAt.add continuousAt_const).continuousWithinAt)
      fun z hz h => ⟨_, (hgd z hz).hasFDerivAt.add_const (-a), hdet z hz h⟩
  have hne : (ball (0 : ℂ) ρ \
      ((fun z => -slope ζ (F z)) '' {z ∈ closedBall z₀ r | g z + -a = 0})).Nonempty := by
    refine (Set.Infinite.sdiff ?_ (hfin.image _)).nonempty
    exact infinite_of_mem_nhds _ (ball_mem_nhds (0 : ℂ) hρ)
  obtain ⟨B, hBρ, hB⟩ := hne
  refine ⟨shift ζ (-a) B, hρδ (y := (-a, B)) ?_, fun z hz h => ?_⟩
  · rw [dist_zero_right, Prod.norm_def, norm_neg]
    exact max_lt (mem_ball_zero_iff.1 haρ) (mem_ball_zero_iff.1 hBρ)
  · rw [hval] at h
    refine ⟨?_, ?_⟩
    · simp only [hval, fderiv_add_const]
      exact hdet z hz h
    · rcases Nat.lt_or_ge 1 d with h1 | h1
      · rw [slope_add_shift h1]
        exact fun h0 => hB ⟨z, ⟨hz, h⟩, by linear_combination -h0⟩
      · rw [slope_of_eq_one (by omega)]
        exact one_ne_zero

/-- Regularity in a chart at every point of a compact set survives small moves in another
chart. -/
theorem eventually_isRegularIn {z₀ : ℂ} {χ : ContDiffBump z₀}
    {e : OpenPartialHomeomorph (SymmetricProductSpace S d) (Fin d → ℂ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)) {R : ℝ}
    (hR : χ.rOut < R) {f : ℂ → SymmetricProductSpace S d} (hs : MapsTo f (closedBall z₀ R) e.source)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w : S}
    {C : Set ℂ} (hC : IsCompact C)
    (hfd : ∀ z ∈ C, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) 1 f z)
    (hfC : MapsTo f C (SymmetricProductSpace.chart (d := d) φ).source)
    (hreg : ∀ z ∈ C, IsRegularIn φ w f z) :
    ∀ᶠ c : Fin d → ℂ in 𝓝 0, ∀ z ∈ C, IsRegularIn φ w (moved e χ (fun _ => c) f) z := by
  refine hC.eventually_forall_of_forall_eventually fun z hz => ?_
  set m := fun p : (Fin d → ℂ) × ℂ => moved e χ (fun _ => p.1) f p.2 with hm
  have hm0 : m (0, z) = f z :=
    moved_zero rfl fun h => hs (closedBall_subset_closedBall hR.le h)
  have hmd : ContMDiffAt 𝓘(ℝ, (Fin d → ℂ) × ℂ) 𝓘(ℝ, Fin d → ℂ) 1 m (0, z) :=
    contMDiffAt_moved (h := fun c _ => c) he hR hs (hfd z hz) (fun _ => contDiffAt_fst)
      fun hzb => by
        rw [smul_zero, add_zero]
        exact e.map_source (hs (ball_subset_closedBall hzb))
  set G := fun p => SymmetricProductSpace.coefficients φ (m p) with hG
  have hGd : ContDiffAt ℝ 1 G (0, z) := by
    have h1 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) 1
        (SymmetricProductSpace.coefficients (d := d) φ) (m (0, z)) := by
      rw [hm0]
      exact (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas hφ) (hfC hz)).of_le
        (WithTop.coe_le_coe.2 le_top)
    exact (h1.comp (0, z) hmd).contDiffAt
  set P := fun p => value (φ w) (G p) with hP
  have hPd : ContDiffAt ℝ 1 P (0, z) := (contDiff_value _).contDiffAt.comp _ hGd
  have hpart : ∀ p : (Fin d → ℂ) × ℂ, DifferentiableAt ℝ P p →
      fderiv ℝ (fun y => value (φ w) (SymmetricProductSpace.coefficients φ
        (moved e χ (fun _ => p.1) f y))) p.2 =
        (fderiv ℝ P p).comp (ContinuousLinearMap.inr ℝ (Fin d → ℂ) ℂ) := fun p hp =>
    (hp.hasFDerivAt.comp (f := fun y : ℂ => (p.1, y)) p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv
  obtain ⟨U, hU, hPU⟩ := hPd.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨V, hVU, hVo, hzV⟩ := _root_.mem_nhds_iff.1 hU
  have hdiff : ∀ᶠ p in 𝓝 ((0 : Fin d → ℂ), z), DifferentiableAt ℝ P p := by
    filter_upwards [hVo.mem_nhds hzV] with p hp
    exact ((hPU.mono hVU).differentiableOn (by simp)).differentiableAt (hVo.mem_nhds hp)
  rcases hreg z hz with h | ⟨hd0, hs0⟩
  · have : P (0, z) ≠ 0 := by simpa [hP, hG, hm0] using h
    filter_upwards [hPd.continuousAt.eventually_ne this] with p hp using Or.inl hp
  · have hc : ContinuousAt (fun p => ((fderiv ℝ P p).comp
        (ContinuousLinearMap.inr ℝ (Fin d → ℂ) ℂ)).det) (0, z) :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hPd.continuousAt_fderiv (by simp)).clm_comp continuousAt_const)
    have h0 : ((fderiv ℝ P (0, z)).comp (ContinuousLinearMap.inr ℝ (Fin d → ℂ) ℂ)).det ≠ 0 := by
      rw [← hpart (0, z) (hPd.differentiableAt (by simp))]
      have hm : moved e χ (fun _ => (0 : Fin d → ℂ)) f = f :=
        funext fun y => moved_zero rfl fun h => hs (closedBall_subset_closedBall hR.le h)
      rw [hm]
      exact hd0
    have h1 : slope (φ w) (G (0, z)) ≠ 0 := by simpa [hG, hm0] using hs0
    filter_upwards [hdiff, hc.eventually_ne h0,
      ((continuous_slope _).continuousAt.comp hGd.continuousAt).eventually_ne h1]
      with p hp hpd hps
    exact Or.inr ⟨by rw [hpart p hp]; exact hpd, hps⟩

/-- A continuous map of the closed disk that sends the circle off the divisor of `w` is homotopic
relative to the circle to one with a multiplicity at `w`. -/
theorem exists_homotopicRel_hasMultiplicity
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) {w : S}
    (hu : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → w ∉ SymmetricProductSpace.points (u z)) :
    ∃ v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧
        ∃ n, HasMultiplicity SymmetricProductSpace.mk w v n := by
  classical
  set D := {s : SymmetricProductSpace S d | w ∈ SymmetricProductSpace.points s} with hD
  set K := closedBall (0 : ℂ) 1 ∩ diskExtension u ⁻¹' D with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).of_isClosed_subset
    ((continuousOn_extension u).preimage_isClosed_of_isClosed isClosed_closedBall
      (isClosed_divisor w)) inter_subset_left
  have hKb : ∀ z ∈ K, z ∈ ball (0 : ℂ) 1 := fun z hz => mem_ball_zero_iff.2
    (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1) fun h => hu ⟨z, hz.1⟩ h (by
      rw [← diskExtension_apply]
      exact hz.2))
  -- charts around the preimage of the divisor
  have hloc : ∀ z : K, ∃ (φ : OpenPartialHomeomorph S ℂ) (r : ℝ),
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S ∧ w ∈ φ.source ∧ 0 < r ∧
      closedBall (z : ℂ) (3 * r) ⊆ ball 0 1 ∧
      MapsTo (diskExtension u) (closedBall z (3 * r))
        (SymmetricProductSpace.chart (d := d) φ).source := by
    intro z
    obtain ⟨φ, hφ, hsrc⟩ :=
      SymmetricProductSpace.exists_mem_maximalAtlas_forall_mem_source (diskExtension u z)
    have h1 : ball (0 : ℂ) 1 ∩ diskExtension u ⁻¹'
        (SymmetricProductSpace.chart (d := d) φ).source ∈ 𝓝 (z : ℂ) :=
      inter_mem (isOpen_ball.mem_nhds (hKb z z.2))
        (((continuousOn_extension u).continuousAt
          (mem_of_superset (isOpen_ball.mem_nhds (hKb z z.2)) ball_subset_closedBall)).preimage_mem_nhds
          ((SymmetricProductSpace.chart (d := d) φ).open_source.mem_nhds hsrc))
    obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 h1
    exact ⟨φ, ρ / 3, hφ, hsrc w z.2.2, by linarith, by
      rw [show 3 * (ρ / 3) = ρ by ring]
      exact ⟨fun y hy => (hρs hy).1, fun y hy => (hρs hy).2⟩⟩
  choose φ r hφ hwφ hr hsub hmaps using hloc
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover (fun z : K => ball (z : ℂ) (r z))
    (fun _ => isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hr _)⟩
  -- the conditions kept by the moves
  set C : Option T → Set ℂ := fun j => j.elim
    (closedBall 0 1 \ ⋃ i ∈ T, ball (i : ℂ) (r i)) fun i => closedBall (i : ℂ) (3 * r i) with hCdef
  set O : Option T → Set (SymmetricProductSpace S d) := fun j => j.elim Dᶜ
    fun i => (SymmetricProductSpace.chart (d := d) (φ i)).source with hOdef
  have hCc : ∀ j, IsCompact (C j) := fun j => by
    cases j with
    | none => exact (isCompact_closedBall _ _).diff (isOpen_biUnion fun i _ => isOpen_ball)
    | some i => exact isCompact_closedBall _ _
  have hCd : ∀ j, C j ⊆ closedBall 0 1 := fun j => by
    cases j with
    | none => exact sdiff_subset
    | some i => exact (hsub i).trans ball_subset_closedBall
  have hO : ∀ j, IsOpen (O j) := fun j => by
    cases j with
    | none => exact (isClosed_divisor w).isOpen_compl
    | some i => exact (SymmetricProductSpace.chart (d := d) (φ i)).open_source
  set Kept := fun v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d) =>
    u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1} ∧ ∀ j, MapsTo (diskExtension v) (C j) (O j) with hKept
  have h0 : Kept u := by
    refine ⟨.refl u, fun j => ?_⟩
    cases j with
    | none => exact fun z hz hzD => hz.2 (hT ⟨hz.1, hzD⟩)
    | some i => exact hmaps i
  -- smoothing
  have hsmooth : ∀ A : Finset T, ∃ v, Kept v ∧ ∀ i ∈ A, ∀ z ∈ ball ((i : K) : ℂ) (2 * r i),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) 1 (diskExtension v) z := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨u, h0, by simp⟩
    | insert i A _ ih =>
      obtain ⟨v, ⟨hv, hvC⟩, hvA⟩ := ih
      obtain ⟨v', hv', hvC', hvd⟩ := exists_smoothing v (chart_mem_maximalAtlas (hφ i))
        (hr i) (hsub i) (hvC (some i)) hCc hCd hO hvC
      refine ⟨v', ⟨hv.trans hv', hvC'⟩, fun j hj z hz => hvd z ?_ ?_⟩
      · exact hsub j (closedBall_subset_closedBall (by linarith [hr j.1])
          (ball_subset_closedBall hz))
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact Or.inl hz
        · exact Or.inr (hvA j hj z hz)
  obtain ⟨v₀, hv₀, hv₀d⟩ := hsmooth Finset.univ
  -- transversality
  have htrans : ∀ A : Finset T, ∃ v, Kept v ∧ (∀ i : T, ∀ z ∈ ball ((i : K) : ℂ) (2 * r i),
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) 1 (diskExtension v) z) ∧
      ∀ i ∈ A, ∀ z ∈ closedBall ((i : K) : ℂ) (r i),
        IsRegularIn (φ i) w (diskExtension v) z := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨v₀, hv₀, fun i => hv₀d i (Finset.mem_univ i), by simp⟩
    | insert i A _ ih =>
      obtain ⟨v, ⟨hv, hvC⟩, hvd, hvA⟩ := ih
      set f := diskExtension v
      set e := SymmetricProductSpace.chart (d := d) (φ i)
      set ρ := r i
      have hρ : 0 < ρ := hr i
      let χ : ContDiffBump ((i : K) : ℂ) := ⟨3 / 2 * ρ, 2 * ρ, by linarith, by linarith⟩
      have hR : χ.rOut < 5 / 2 * ρ := show 2 * ρ < 5 / 2 * ρ by linarith
      have hsR : MapsTo f (closedBall _ (5 / 2 * ρ)) e.source :=
        (hvC (some i)).mono (closedBall_subset_closedBall (by linarith)) (Subset.refl _)
      obtain ⟨δ, hδ, hmod⟩ := exists_pos_forall_modify (χ := χ) (e := e) v
        ((closedBall_subset_closedBall (show 2 * ρ ≤ 3 * ρ by linarith)).trans (hsub i))
        (hsR.mono (closedBall_subset_closedBall hR.le) (Subset.refl _)) hCc hCd hO hvC
      have hold : ∀ᶠ c : Fin d → ℂ in 𝓝 0, ∀ j ∈ A, ∀ z ∈ closedBall ((j : K) : ℂ) (r j),
          IsRegularIn (φ j) w (moved e χ (fun _ => c) f) z := by
        rw [Finset.eventually_all]
        intro j hj
        refine eventually_isRegularIn (chart_mem_maximalAtlas (hφ i)) hR hsR (hφ j)
          (isCompact_closedBall _ _) (fun z hz => hvd j z (closedBall_subset_ball ?_ hz))
          ((hvC (some j)).mono (closedBall_subset_closedBall ?_) (Subset.refl _)) (hvA j hj)
        · linarith [hr j.1]
        · linarith [hr j.1]
      obtain ⟨δ', hδ', hold'⟩ := Metric.eventually_nhds_iff.1 hold
      have hd : 0 < d := by
        obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension u i.1.1)
        have hmem : w ∈ SymmetricProductSpace.points (diskExtension u i.1.1) := i.1.2.2
        rw [← hp] at hmem
        obtain ⟨k, -⟩ := SymmetricProductSpace.mem_points_mk.1 hmem
        exact k.pos
      have hin : closedBall ((i : K) : ℂ) ρ ⊆ ball _ (2 * ρ) :=
        closedBall_subset_ball (by linarith)
      obtain ⟨c, hc, hcreg⟩ := exists_small_shift hd (φ := φ i) (w := w)
        (F := fun z => e (f z)) (z₀ := ((i : K) : ℂ)) (r := ρ) (fun z hz =>
          (((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (hφ i))
            (hvC (some i) (closedBall_subset_closedBall (by linarith) hz))).of_le
              (WithTop.coe_le_coe.2 le_top)).comp z (hvd i z (hin hz))).contDiffAt)
        (lt_min hδ hδ')
      obtain ⟨v', hv', hhom, htar, hvC'⟩ := hmod (fun _ => c) continuousOn_const
        fun _ _ => hc.trans_le (min_le_left _ _)
      have heq : ∀ z ∈ ball (0 : ℂ) 1,
          diskExtension v' =ᶠ[𝓝 z] moved e χ (fun _ => c) f := fun z hz => by
        filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hv' y (ball_subset_closedBall hy)
      have hball : ∀ j : T, ∀ z ∈ closedBall ((j : K) : ℂ) (2 * r j), z ∈ ball (0 : ℂ) 1 :=
        fun j z hz => hsub j (closedBall_subset_closedBall (by linarith [hr j.1]) hz)
      have hd' : ∀ j : T, ∀ z ∈ ball ((j : K) : ℂ) (2 * r j),
          ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) 1 (diskExtension v') z := by
        intro j z hz
        refine ContMDiffAt.congr_of_eventuallyEq ?_ (heq z (hball j z (ball_subset_closedBall hz)))
        refine (contMDiffAt_moved (P := Fin d → ℂ) (c := c) (h := fun c _ => c)
          (chart_mem_maximalAtlas (hφ i)) hR hsR (hvd j z hz) (fun _ => contDiffAt_fst) ?_).comp z
          (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
        intro hzb
        by_cases hzc : z ∈ closedBall ((i : K) : ℂ) χ.rOut
        · exact htar z hzc
        · rw [χ.zero_of_le_dist (not_le.1 hzc).le, zero_smul, add_zero]
          exact e.map_source (hsR (ball_subset_closedBall hzb))
      refine ⟨v', ⟨hv.trans hhom, hvC'⟩, hd', fun j hj z hz => ?_⟩
      have hz2 : z ∈ closedBall ((j : K) : ℂ) (2 * r j) :=
        closedBall_subset_closedBall (by linarith [hr j.1]) hz
      have hev := heq z (hball j z hz2)
      suffices IsRegularIn (φ j) w (moved e χ (fun _ => c) f) z by
        have hder : fderiv ℝ (fun y => value (φ j w)
              (SymmetricProductSpace.coefficients (φ j) (diskExtension v' y))) z =
            fderiv ℝ (fun y => value (φ j w)
              (SymmetricProductSpace.coefficients (φ j) (moved e χ (fun _ => c) f y))) z := by
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [hev] with y hy
          rw [hy]
        unfold IsRegularIn at this ⊢
        rwa [hder, hev.eq_of_nhds]
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have hcoord : ∀ y ∈ ball ((j : K) : ℂ) (3 / 2 * ρ),
            SymmetricProductSpace.coefficients (φ j) (moved e χ (fun _ => c) f y) =
              e (f y) + c := by
          intro y hy
          have hyi : y ∈ closedBall ((j : K) : ℂ) χ.rIn := ball_subset_closedBall hy
          rw [moved_eq_of_mem (hsR (closedBall_subset_closedBall (show 3 / 2 * ρ ≤ 5 / 2 * ρ by linarith) hyi)),
            χ.one_of_mem_closedBall hyi, one_smul]
          refine e.right_inv ?_
          have := htar y (closedBall_subset_closedBall χ.rIn_lt_rOut.le hyi)
          rwa [χ.one_of_mem_closedBall hyi, one_smul] at this
        have hzb : z ∈ ball ((j : K) : ℂ) (3 / 2 * ρ) := closedBall_subset_ball (by linarith) hz
        by_cases h : value (φ j w) (e (f z) + c) = 0
        · obtain ⟨h1, h2⟩ := hcreg z hz h
          refine Or.inr ⟨?_, by rwa [hcoord z hzb]⟩
          have hlocal : (fun y => value (φ j w) (SymmetricProductSpace.coefficients (φ j)
              (moved e χ (fun _ => c) f y))) =ᶠ[𝓝 z] fun y => value (φ j w) (e (f y) + c) := by
            filter_upwards [isOpen_ball.mem_nhds hzb] with y hy
            rw [hcoord y hy]
          rw [hlocal.fderiv_eq]
          exact h1
        · exact Or.inl (by rwa [hcoord z hzb])
      · exact hold' (by rw [dist_zero_right]; exact hc.trans_le (min_le_right _ _)) j hj z hz
  obtain ⟨v, ⟨hv, hvC⟩, hvd, hreg⟩ := htrans Finset.univ
  refine ⟨v, hv, ?_⟩
  -- the crossings
  have hzero : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension v z ∈ D →
      ∃ i : T, z ∈ closedBall ((i : K) : ℂ) (r i) := by
    intro z hz hzD
    by_contra h
    push Not at h
    refine hvC none ⟨hz, ?_⟩ hzD
    simp only [mem_iUnion, not_exists]
    exact fun i hi hzi => h ⟨i, hi⟩ (ball_subset_closedBall hzi)
  have hsrc : ∀ i : T, MapsTo (diskExtension v) (closedBall ((i : K) : ℂ) (r i))
      (SymmetricProductSpace.chart (d := d) (φ i)).source := fun i =>
    (hvC (some i)).mono (closedBall_subset_closedBall (by linarith [hr i.1])) (Subset.refl _)
  have hdi : ∀ i : T, ∀ z ∈ closedBall ((i : K) : ℂ) (r i), DifferentiableAt ℝ
      (fun y => value (φ i w) (SymmetricProductSpace.coefficients (φ i) (diskExtension v y))) z :=
    fun i z hz => ((contDiff_value _).contDiffAt.comp z
      (((contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (hφ i)) (hsrc i hz)).of_le
        (WithTop.coe_le_coe.2 le_top)).comp z
          (hvd i z (closedBall_subset_ball (by linarith [hr i.1]) hz))).contDiffAt).differentiableAt
      (by simp)
  have hfin : (closedBall (0 : ℂ) 1 ∩ diskExtension v ⁻¹' D).Finite := by
    refine (finite_iUnion fun i : T => finite_zeros (isCompact_closedBall ((i : K) : ℂ) (r i))
      (fun z hz => (hdi i z hz).continuousAt.continuousWithinAt) fun z hz h =>
        ⟨_, (hdi i z hz).hasFDerivAt,
          (((hreg i (Finset.mem_univ i) z hz).resolve_left fun h' => h' h)).1⟩).subset ?_
    rintro z ⟨hz, hzD⟩
    obtain ⟨i, hi⟩ := hzero z hz hzD
    exact mem_iUnion.2 ⟨i, hi, (mem_points_iff (hsrc i hi) (hwφ i)).1 hzD⟩
  have hcross : ∀ z ∈ hfin.toFinset,
      ∃ ε, ‖z‖ < 1 ∧ IsTransverseCrossing SymmetricProductSpace.mk w v z ε := by
    intro z hz
    obtain ⟨hz1, hzD⟩ := hfin.mem_toFinset.1 hz
    obtain ⟨i, hi⟩ := hzero z hz1 hzD
    have h0 := (mem_points_iff (hsrc i hi) (hwφ i)).1 hzD
    obtain ⟨h1, h2⟩ := (hreg i (Finset.mem_univ i) z hi).resolve_left fun h => h h0
    obtain ⟨ε, hε⟩ := exists_isTransverseCrossing (hφ i) (hwφ i) (hsrc i hi)
      (hvd i z (closedBall_subset_ball (by linarith [hr i.1]) hi)) h0 h2
      (hdi i z hi).hasFDerivAt h1
    exact ⟨ε, mem_ball_zero_iff.1 (hsub i (closedBall_subset_closedBall
      (by linarith [hr i.1]) hi)), hε⟩
  choose! ε hε using hcross
  refine ⟨_, hfin.toFinset, ε, fun z hz => ?_, hε, rfl⟩
  rw [hfin.mem_toFinset]
  constructor
  · rintro ⟨p, hp, k, hk⟩
    exact ⟨hz, show w ∈ SymmetricProductSpace.points _ from
      hp ▸ SymmetricProductSpace.mem_points_mk.2 ⟨k, hk⟩⟩
  · rintro ⟨-, hzD⟩
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective (diskExtension v z)
    have hmem : w ∈ SymmetricProductSpace.points (diskExtension v z) := hzD
    rw [← hp] at hmem
    exact ⟨p, hp, SymmetricProductSpace.mem_points_mk.1 hmem⟩

/-- A homotopy relative to the circle from a Whitney disk is one through Whitney disks. -/
theorem homotopicWith_of_homotopicRel {X : Type*} [TopologicalSpace X] {Tα Tβ : Set X} {x y : X}
    {u v : C(closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk Tα Tβ x y u)
    (h : u.HomotopicRel v {z | ‖(z : ℂ)‖ = 1}) :
    IsWhitneyDisk Tα Tβ x y v ∧ u.HomotopicWith v (IsWhitneyDisk Tα Tβ x y) := by
  obtain ⟨H⟩ := h
  have hW : ∀ f : C(closedBall (0 : ℂ) 1, X),
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → f z = u z) →
        IsWhitneyDisk Tα Tβ x y f := fun f hf =>
    ⟨fun z hz => (hf z (by simp [hz])).trans (hu.1 z hz),
      fun z hz => (hf z (by simp [hz])).trans (hu.2.1 z hz),
      fun z hn hre => hf z hn ▸ hu.2.2.1 z hn hre, fun z hn hre => hf z hn ▸ hu.2.2.2 z hn hre⟩
  exact ⟨hW v fun z hz => (H.fst_eq_snd hz).symm,
    ⟨{ toHomotopy := H.toHomotopy, prop' := fun t => hW _ fun z hz => H.eq_fst t hz }⟩⟩

variable {a b : Fin d → Set S} {x y : SymmetricProductSpace S d}

/-- Every class of Whitney disks has a multiplicity at a point off the curves. -/
theorem exists_hasClassMultiplicity {p : S} (hpa : ∀ k, p ∉ a k)
    (hpb : ∀ k, p ∉ b k) (φ : WhitneyClass (torus a) (torus b) x y) :
    ∃ n, HasClassMultiplicity SymmetricProductSpace.mk a b p φ n := by
  induction φ using Quot.ind with
  | mk u =>
    obtain ⟨u, hu⟩ := u
    have hoff : ∀ {c : Fin d → Set S}, (∀ k, p ∉ c k) → ∀ {s}, s ∈ torus c →
        p ∉ SymmetricProductSpace.points s := by
      rintro c hc s ⟨t, ht, rfl⟩ hs
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hs
      exact hc k (ht k)
    obtain ⟨v, hv, n, hn⟩ := exists_homotopicRel_hasMultiplicity u (w := p) fun z hz => by
      rcases le_total 0 (z : ℂ).re with hre | hre
      · exact hoff hpa (hu.2.2.1 z hz hre)
      · exact hoff hpb (hu.2.2.2 z hz hre)
    obtain ⟨hvW, huv⟩ := homotopicWith_of_homotopicRel hu hv
    exact ⟨n, v, hvW, (Quot.sound huv).symm, hn⟩

/-- Every class of Whitney disks has exactly one multiplicity at a point off the curves. -/
theorem existsUnique_hasClassMultiplicity {p : S} (hpa : ∀ k, p ∉ a k)
    (hpb : ∀ k, p ∉ b k) (φ : WhitneyClass (torus a) (torus b) x y) :
    ∃! n, HasClassMultiplicity SymmetricProductSpace.mk a b p φ n := by
  obtain ⟨n, hn⟩ := exists_hasClassMultiplicity hpa hpb φ
  exact ⟨n, hn, fun m hm => DiagramClasses.hasClassMultiplicity_unique hpa hpb hm hn⟩

end FloerAnalysis.CLS
