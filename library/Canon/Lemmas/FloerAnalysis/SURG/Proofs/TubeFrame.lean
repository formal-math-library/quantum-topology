/-
The frame of the winding diagrams on the surface of a framed knot.
-/
import Canon.Lemmas.FloerAnalysis.SURG.AxesVelocity
import Canon.Lemmas.FloerAnalysis.SURG.WindingFrame
import Canon.Lemmas.FloerAnalysis.MOV.DiscTransfer
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CoreDiagram
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FrameBands
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FrameCircleMap
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.SurfaceLongitude
import Canon.Manifold.Orientation.Sphere

/-!
# The frame of a framed knot

On the Riemann surface of a zero-framed tube with tunnels around a knot in the three-sphere there
is a frame for winding diagrams: the upper circles are those of the meridian filling, the band of
the meridian is a band of the boundary torus and the longitude is a parallel.  The frame comes
with far data whose compact set misses the middle halves of the bands and whose far points
include one point of the radius of the longitude on either side of the meridian.

## Main definitions and results

* `FloerAnalysis.Surgery.IsTubeFrame`: the frame lies on the tube in this way.
* `FloerAnalysis.Surgery.IsRadialBands`: bands in which lower circles and a parallel are radii.
* `FloerAnalysis.Surgery.exists_radialBands`: they exist for suitable circles.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_tubeFrame_of_radialBands_of_map`: thinner bands and a
  map to the circle give a frame, in any three-manifold.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_circleMap_of_radialBands`: the map to the circle.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_radialBands_farData`: bands with far data exist.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_tubeFrame_of_radialBands`: the frame of thinner ones.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_tubeFrame`: the frame exists.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open HeegaardFloer (velocity)
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FloerAnalysis.Surgery

/-- The frame `F` on the surface `S`, read in the three-manifold by `ι`, lies on the tube `T` with
tunnels `φ`: the lower circles bound discs of the exterior, the cores are the upper circles of the
meridian filling at `a₀`, and the band of the meridian has half width `δ₀` and angle `σ`. -/
structure IsTubeFrame {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (T : Knot.Tube K) (φ : Fin t → E3 → Y) (ι : S → Y) (F : WindingFrame S (t + 1))
    (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) : Prop where
  index_eq : F.μ = Fin.last t
  pos : 0 < δ₀
  le_one : δ₀ ≤ 1
  band_notMem_feet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ₀ →
    T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet
  parallel_notMem_feet : ∀ a : ℝ, T 0 (a, (Circle.exp F.s₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet
  contDiff_angle : ContDiff ℝ ∞ σ
  angle_add_two_pi : ∀ s u, σ (s + 2 * π, u) = σ (s, u) + 2 * π
  angle_zero : ∀ s, σ (s, 0) = s
  level_band : ∀ p : ℝ × ℝ, |p.2| < 1 →
    ι (F.band F.μ p) = T 0 (a₀ - δ₀ * p.2, (Circle.exp (σ p) : ℂ))
  level_long : range (fun u => ι (F.long u)) =
    range fun a : ℝ => T 0 (a, (Circle.exp F.s₀ : ℂ))
  level_core : ∀ j, ι '' range (graphCircle (F.band j) 0) =
    range (upperCircle T φ (fun _ => 0) 1 0 0 1 (fun _ => a₀) j)
  lower_disc : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) (ι '' range (F.lower i))

/-- A parallel is the upper circle of the slope `(0, 1, -1, 0)`. -/
theorem range_slopeLoop_parallel {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) (θ₀ : ℝ) :
    range (slopeLoop T 0 1 (-1) 0 fun _ => -θ₀) =
      range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) := by
  refine subset_antisymm (range_subset_iff.2 fun u => ⟨Complex.arg (u : ℂ), by simp [slopeLoop]⟩) ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨Circle.exp a, ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a))
  simp only [slopeLoop, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, add_zero,
    zero_add, neg_mul, neg_neg, hk]
  exact T.apply_add_int_mul 0 a k _

/-- The bands `B` about the upper circles of the meridian filling, the one of the meridian being
last, have the circles `α` and the parallel `c` at `θ₀` as radii; that of the meridian has half
width `δ` and angle `σ`, the others are off the boundary torus, and the circles miss the special
points of the cores. -/
structure IsRadialBands {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (T : Knot.Tube K) (φ : Fin t → E3 → Y) (ι : S → Y) (a₀ θ₀ : ℝ)
    (α : Fin (t + 1) → Circle → S) (B : Fin (t + 1) → ℝ × ℝ → S) (c : Circle → S)
    (δ : ℝ) (σ : ℝ × ℝ → ℝ) : Prop where
  isBand : ∀ j, IsBand (B j)
  band_pos : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
    0 < signedArea (bandDeriv (B j) p ((1 : ℝ), (0 : ℝ))) (bandDeriv (B j) p ((0 : ℝ), (1 : ℝ)))
  band_disjoint : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j
  notMem_torus : ∀ (i : Fin t) (p : ℝ × ℝ), |p.2| < 1 → ι (B i.castSucc p) ∉ T.boundaryTorus 0
  pos : 0 < δ
  le_one : δ ≤ 1
  notMem_feet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
    T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet
  parallel_notMem_feet : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet
  contDiff_angle : ContDiff ℝ ∞ σ
  angle_add_two_pi : ∀ s u, σ (s + 2 * π, u) = σ (s, u) + 2 * π
  angle_zero : ∀ s, σ (s, 0) = s
  level_band : ∀ p : ℝ × ℝ, |p.2| < 1 →
    ι (B (Fin.last t) p) = T 0 (a₀ - δ * p.2, (Circle.exp (σ p) : ℂ))
  level_core : ∀ j, ι '' range (graphCircle (B j) 0) =
    range (upperCircle T φ (fun _ => 0) 1 0 0 1 (fun _ => a₀) j)
  level_long : range (fun u => ι (c u)) = range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ))
  isSmoothEmbedding_long : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c
  long_zero : B (Fin.last t) (θ₀, 0) ∈ range c
  isRadial : ∀ j, IsRadialFamily (B j) (fun o : Option (Fin (t + 1)) => o.elim c α)
    fun o => {s | B j (s, 0) ∈ range (o.elim c α)}
  lower_disjoint : Pairwise fun i j => Disjoint (range (α i)) (range (α j))
  crosses_core : HeegaardFloer.CurveFamily.Crosses α fun j => graphCircle (B j) 0
  crosses_long : ∀ i u v, α i u = c v →
    ((starRingEnd ℂ) (velocity (α i) u) * velocity c v).im ≠ 0
  zero_notMem : ∀ j i (m : ℤ),
    B j ((if j = Fin.last t then θ₀ else 0) + m * π, 0) ∉ range (α i)

/-- In such bands the lower circles alone are radii. -/
theorem IsRadialBands.isRadial_lower {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y]
    {K : Knot.Link (𝓡 3) Y 1} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    {T : Knot.Tube K} {φ : Fin t → E3 → Y} {ι : S → Y} {a₀ θ₀ δ : ℝ}
    {α : Fin (t + 1) → Circle → S} {B : Fin (t + 1) → ℝ × ℝ → S} {c : Circle → S}
    {σ : ℝ × ℝ → ℝ} (R : IsRadialBands T φ ι a₀ θ₀ α B c δ σ) (j : Fin (t + 1)) :
    IsRadialFamily (B j) α fun i => {s | B j (s, 0) ∈ range (α i)} :=
  ⟨fun i => (R.isRadial j).isSmoothEmbedding (some i),
    fun i p hp => (R.isRadial j).mem_iff (some i) p hp,
    fun i => (R.isRadial j).discrete (some i)⟩

/-- The half turns from a level of a band are two up to whole turns. -/
theorem exists_halfTurn_eq {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S}
    (hG : IsBand G) (x : ℝ) (m : ℤ) :
    ∃ e : Bool, G (x + m * π, 0) = G (x + (if e then π else 0), 0) := by
  rcases Int.even_or_odd' m with ⟨k, rfl | rfl⟩
  · refine ⟨false, ?_⟩
    simp only [Bool.false_eq_true, if_false, add_zero, Int.cast_mul, Int.cast_ofNat]
    rw [← hG.periodic_int k x 0]
    ring_nf
  · refine ⟨true, ?_⟩
    simp only [if_true, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat]
    rw [← hG.periodic_int k (x + π) 0]
    ring_nf

/-- Two transverse circles are the axes of a chart. -/
theorem exists_axesChart_of_im_ne_zero {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] {S : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a b : Circle → S}
    (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hb : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b) {u v : Circle} (e : a u = b v)
    (hne : ((starRingEnd ℂ) (velocity a u) * velocity b v).im ≠ 0) :
    ∃ c ∈ IsManifold.maximalAtlas (𝓡 2) ∞ X, Φ (a u) ∈ c.source ∧ c (Φ (a u)) = 0 ∧
      (∀ᶠ z in 𝓝 (Φ (a u)), z ∈ range (Φ ∘ a) ↔ c z 1 = 0) ∧
        ∀ᶠ z in 𝓝 (Φ (a u)), z ∈ range (Φ ∘ b) ↔ c z 0 = 0 := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  set x₀ := chartAt ℂ (a u)
  set ℓ : ℂ →L[ℝ] ℝ := Complex.imCLM.comp
    (ContinuousLinearMap.mul ℝ ℂ ((starRingEnd ℂ) (velocity b v)))
  have hcirc : ∀ (k : Circle → S) (z : Circle) (hk : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ k),
      k z = a u → deriv (fun θ : ℝ => ℓ (x₀ (k (z * Circle.exp θ)))) 0 = ℓ (velocity k z) := by
    intro k z hk hz
    obtain ⟨r, rfl⟩ := Circle.exp_surjective z
    have h1 : HasDerivAt (fun θ : ℝ => x₀ (k (Circle.exp θ))) (velocity k (Circle.exp r)) r := by
      have := HeegaardFloer.CurveFamily.hasDerivAt_velocity
        ((hk.contMDiff.comp contMDiff_circleExp).of_le (by simp)) r
      rwa [hz] at this
    have h2 : HasDerivAt (fun θ : ℝ => x₀ (k (Circle.exp r * Circle.exp θ)))
        (velocity k (Circle.exp r)) 0 := by
      simp only [← Circle.exp_add]
      exact HasDerivAt.comp_const_add r 0 (by rwa [add_zero])
    exact (ℓ.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h2).deriv
  refine exists_axesChart (X := X) Φ (a := Φ ∘ a) (b := Φ ∘ b)
    (isSmoothEmbedding_symm_comp Φ ha) (isSmoothEmbedding_symm_comp Φ hb)
    (s := u) (t := v) (congrArg Φ e) (h := fun x => ℓ (x₀ (Φ.symm x))) ?_ ?_ ?_
  · refine ℓ.contDiff.contDiffAt.contMDiffAt.comp _ (ContMDiffAt.comp _
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (a u))
        (by simp [comp_apply, x₀])) Φ.symm.contMDiff.contMDiffAt)
  · simp only [comp_apply, Φ.symm_apply_apply]
    rw [hcirc b v hb e.symm]
    simp [ℓ, ← Complex.normSq_eq_conj_mul_self]
  · simp only [comp_apply, Φ.symm_apply_apply]
    rw [hcirc a u ha rfl]
    intro h0
    refine hne ?_
    simp [ℓ, Complex.mul_im] at h0 ⊢
    linarith

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [IsManifold (𝓡 2) ∞ X] in
/-- **Radial bands.**  Bands about the upper circles are straightened about lower circles that
cross the cores and the parallel transversally and miss the special points. -/
theorem exists_radialBands
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) {a₀ δ θ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    {B : Fin (t + 1) → ℝ × ℝ → S} (hB : ∀ j, IsBand (B j))
    (hBpos : ∀ j (p : ℝ × ℝ), |p.2| < 1 →
      0 < signedArea (bandDeriv (B j) p ((1 : ℝ), (0 : ℝ))) (bandDeriv (B j) p ((0 : ℝ), (1 : ℝ))))
    (hBd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B i p = B j q → i = j)
    (hBl : ∀ x, level C (Φ (B (Fin.last t) x)) = bandPlane T a₀ δ x)
    (hBoff : ∀ (i : Fin t) (p : ℝ × ℝ), |p.2| < 1 →
      level C (Φ (B i.castSucc p)) ∉ T.boundaryTorus 0)
    (hBr : ∀ j, (level C ∘ Φ) '' range (graphCircle (B j) 0) =
      range (upperCircle T φ (fun _ => 0) 1 0 0 1 (fun _ => a₀) j))
    {c₀ : Circle → S} (hc₀ : IsBandRadius (B (Fin.last t)) c₀ θ₀)
    (hc₀r : range (fun u => level C (Φ (c₀ u))) =
      range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)))
    {α : Fin (t + 1) → Circle → S}
    (hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hαcore : ∀ i j u v, α i u = graphCircle (B j) 0 v →
      ((starRingEnd ℂ) (velocity (α i) u) * velocity (graphCircle (B j) 0) v).im ≠ 0)
    (hαlong : ∀ i u v, α i u = c₀ v →
      ((starRingEnd ℂ) (velocity (α i) u) * velocity c₀ v).im ≠ 0)
    (hP : ∀ j i (m : ℤ),
      B j ((if j = Fin.last t then θ₀ else 0) + m * π, 0) ∉ range (α i)) :
    ∃ (B' : Fin (t + 1) → ℝ × ℝ → S) (δ' : ℝ) (σ : ℝ × ℝ → ℝ),
      IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B' c₀ δ' σ ∧ ∀ j s, B' j (s, 0) = B j (s, 0) := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hcs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (hB j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  have hc₀tor : ∀ u, level C (Φ (c₀ u)) ∈ T.boundaryTorus 0 := fun u => by
    obtain ⟨a, ha⟩ := hc₀r ▸ mem_range_self (f := fun u => level C (Φ (c₀ u))) u
    exact ha ▸ T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
  set μ : Fin (t + 1) := Fin.last t
  have hμ : ∀ j (p : ℝ × ℝ), |p.2| < 1 → B j p ∈ range c₀ → j = μ := fun j p hp ⟨u, hu⟩ => by
    induction j using Fin.lastCases with
    | last => rfl
    | cast i => exact absurd (hu ▸ hc₀tor u) (hBoff i p hp)
  -- straighten all bands
  have hstr := fun j => exists_positive_straighten (hB j) (hBpos j)
    (c := fun o : Option (Fin (t + 1)) => o.elim c₀ α)
    (fun o => by cases o; exacts [hc₀.isSmoothEmbedding, hαs _])
    (fun i k s hi hk => by
      have hcore : B j (s, 0) ∈ range c₀ → B j (s, 0) = B μ (θ₀, 0) := fun hmem => by
        obtain rfl := hμ j (s, 0) (by simp) hmem
        obtain ⟨u, hu⟩ := hmem
        obtain ⟨τ, hτ, rfl⟩ := hc₀.eq_exp u (s, 0) (by simp) hu
        rw [hc₀.apply_exp τ hτ] at hu
        obtain ⟨h0, -⟩ := (hB μ).injective (θ₀, τ) (s, 0) hτ (by simp) hu
        simp only at h0
        subst h0
        exact hu.symm
      have hPμ : ∀ l, B μ (θ₀, 0) ∉ range (α l) := fun l => by
        simpa using hP μ l 0
      rcases i with _ | i <;> rcases k with _ | k <;> simp only [Option.elim] at hi hk
      · rfl
      · exact absurd (hcore hi ▸ hk) (hPμ k)
      · exact absurd (hcore hk ▸ hi) (hPμ i)
      · by_contra hne
        exact disjoint_left.1 (hαd fun e => hne (congrArg some e)) hi hk)
    (fun o u v e => by
      rcases o with _ | i <;> simp only [Option.elim] at e ⊢
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective v
        rw [velocity_graphCircle_zero (hB j)]
        rw [graphCircle_zero_exp (hB j)] at e
        obtain rfl := hμ j (s, 0) (by simp) (e ▸ mem_range_self u)
        obtain ⟨τ, hτ, rfl⟩ := hc₀.eq_exp u (s, 0) (by simp) e
        rw [hc₀.apply_exp τ hτ] at e
        obtain ⟨h0, k, hk⟩ := (hB μ).injective (θ₀, τ) (s, 0) hτ (by simp) e
        simp only at h0 hk
        subst h0
        have hv : velocity c₀ (Circle.exp 0) = bandDeriv (B μ) (s, 0) (0, 1) := by
          refine (hB μ).velocity_eq ((hc₀.isSmoothEmbedding.contMDiff.comp
            contMDiff_circleExp).of_le (by simp)) (q := fun φ : ℝ => (s, φ))
            ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0)) ?_
          filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds
            (Iio_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with φ hφ
          rw [hc₀.apply_exp φ hφ, show θ₀ = s + k * (2 * π) by linarith, (hB μ).periodic_int]
        rw [hv]
        exact (hB μ).im_conj_mul_ne_zero (by simp) (by simp)
      · exact hαcore i j u v e)
  choose η hη hη1 σ B' hB' hB'pos hB'0 hσ hσ2 hσ0 hB'eq hB'rad using hstr
  have hηlt : ∀ j {u : ℝ}, |u| < 1 → |η j * u| < 1 := fun j u hu =>
    abs_mul_lt (hη j) (hη1 j).le hu
  have hB'd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B' i p = B' j q → i = j :=
    fun i j p q hp hq e => by
      rw [hB'eq i p hp, hB'eq j q hq] at e
      exact hBd i j _ _ (hηlt i hp) (hηlt j hq) e
  have hB'off : ∀ (i : Fin t) (p : ℝ × ℝ), |p.2| < 1 →
      level C (Φ (B' i.castSucc p)) ∉ T.boundaryTorus 0 := fun i p hp => by
    rw [hB'eq _ p hp]
    exact hBoff i _ (hηlt _ hp)
  have hgraph : ∀ j, graphCircle (B' j) 0 = graphCircle (B j) 0 := fun j =>
    graphCircle_zero_congr (hB'0 j)
  have hrad : ∀ j, IsRadialFamily (B' j) α fun i => {s | B j (s, 0) ∈ range (α i)} := fun j =>
    ⟨hαs, fun i p hp => (hB'rad j).mem_iff (some i) p hp, fun i => (hB'rad j).discrete (some i)⟩
  have hcd : HeegaardFloer.CurveFamily.IsCurveFamily fun j => graphCircle (B' j) 0 :=
    TorusChart.isCurveFamily (fun j => hgraph j ▸ hcs j) fun i j hij => by
      refine disjoint_left.2 ?_
      rintro x ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (hB' i) u
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (hB' j) v
      rw [hr, hs] at hv
      exact hij (hB'd j i _ _ (by simp) (by simp) hv).symm
  have hδle : δ * η μ ≤ δ := mul_le_of_le_one_right hδ.le (hη1 μ).le
  refine ⟨B', δ * η μ, σ μ, ⟨hB', hB'pos, hB'd, hB'off, mul_pos hδ (hη μ), hδle.trans hδ1,
    fun a θ ha => hfeet a θ (ha.trans (by linarith)), hlong, hσ μ, hσ2 μ, hσ0 μ, fun p hp => ?_,
    fun j => by rw [hgraph, hBr], hc₀r, hc₀.isSmoothEmbedding,
    ⟨Circle.exp 0, by rw [hc₀.apply_exp 0 (by simp), hB'0]⟩, fun j => ?_, hαd,
    fun i j u v e => ?_, hαlong, fun j i m => by rw [hB'0]; exact hP j i m⟩, fun j s => hB'0 j s⟩
  · show level C (Φ (B' μ p)) = _
    rw [hB'eq μ p hp, hBl, bandPlane, clampParam_of_abs_le (hηlt μ hp).le]
    simp only [mul_assoc]
  · simpa only [hB'0] using hB'rad j
  · simp only [hgraph] at e ⊢
    exact hαcore i j u v e

/-- **A frame from radial bands and a map to the circle**, the height being scaled by `w`. -/
theorem SurfaceCollar.exists_tubeFrame_of_radialBands_of_map (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    {a₀ δ θ₀ : ℝ} {α : Fin (t + 1) → Circle → S} {B' : Fin (t + 1) → ℝ × ℝ → S}
    {c₀ : Circle → S} {σ : ℝ × ℝ → ℝ}
    (R : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B' c₀ δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α i))) (f : C(X, Circle)) (hf1 : ∀ i v, f (Φ (α i v)) = 1)
    (hfside : ∀ (i : Fin t) (c : C(Circle, X)),
      ⇑c = Φ ∘ graphCircle (B' i.castSucc) 0 → Circle.degree (f.comp c) = 0)
    (hfμ : ∀ c : C(Circle, X),
      ⇑c = Φ ∘ graphCircle (B' (Fin.last t)) 0 → Circle.degree (f.comp c) = 1)
    (hflong : ∀ (c : C(Circle, X)) (A : ℝ → ℝ), Continuous A →
      (∀ s, A (s + 2 * π) = A s + (-1) * (2 * π)) →
      (∀ s, level C (c (Circle.exp s)) = T 0 (A s, (Circle.exp θ₀ : ℂ))) →
      Circle.degree (f.comp c) = 0)
    {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ F : WindingFrame S (t + 1),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ (δ * w) (fun p => σ (p.1, w * p.2)) ∧
      F.lower = α ∧ F.s₀ = θ₀ ∧ F.band = (fun j p => B' j (p.1, w * p.2)) ∧
      range F.long = range c₀ := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  set μ : Fin (t + 1) := Fin.last t
  have hc₀r := R.level_long
  have hB' := R.isBand
  have hB'd := R.band_disjoint
  have hrad := R.isRadial_lower
  have hfeet := R.notMem_feet
  have hlong := R.parallel_notMem_feet
  have hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i) :=
    (hrad μ).isSmoothEmbedding
  have hαd := R.lower_disjoint
  have hc₀tor : ∀ u, level C (Φ (c₀ u)) ∈ T.boundaryTorus 0 := fun u => by
    obtain ⟨a, ha⟩ : level C (Φ (c₀ u)) ∈ range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) :=
      hc₀r ▸ mem_range_self (f := fun u => (level C ∘ Φ) (c₀ u)) u
    exact ha ▸ T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
  have hwlt : ∀ {u : ℝ}, |u| < 1 → |w * u| < 1 := fun hu => abs_mul_lt hw hw1 hu
  set D : Fin (t + 1) → ℝ × ℝ → S := fun j p => B' j (p.1, w * p.2) with hD
  have hDb : ∀ j, IsBand (D j) := fun j => isBand_scale (hB' j) hw hw1
  have hDgraph : ∀ j, graphCircle (D j) 0 = graphCircle (B' j) 0 := fun j =>
    graphCircle_zero_congr fun s => by simp [hD]
  have hcs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B' j) 0) := fun j =>
    (hB' j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  -- the longitude in the thin band
  set δ₀ : ℝ := δ * w
  set σ₀ : ℝ × ℝ → ℝ := fun p => σ (p.1, w * p.2)
  have hδ₀ : 0 < δ₀ := mul_pos R.pos hw
  have hδle : δ₀ ≤ δ := mul_le_of_le_one_right R.pos.le hw1
  have hδ1 : δ₀ ≤ 1 := hδle.trans R.le_one
  have hlev : ∀ p : ℝ × ℝ, |p.2| < 1 →
      level C (Φ (D μ p)) = T 0 (a₀ - δ₀ * p.2, (Circle.exp (σ₀ p) : ℂ)) := fun p hp => by
    have := R.level_band (p.1, w * p.2) (hwlt hp)
    simpa only [hD, δ₀, σ₀, comp_apply, mul_assoc] using this
  have hfeet' : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ₀ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet :=
    fun a θ ha => hfeet a θ (ha.trans (by linarith))
  obtain ⟨G₁, -, hG₁l⟩ := exists_band h hφ Φ hδ₀
    (by linarith [Real.pi_gt_three]) hfeet'
  obtain ⟨c, hc, hcr, A, hA, hA2, hcA⟩ :=
    exists_longitude h hφ Φ hδ₀ hδ1 hG₁l hlong
  have hsame : ∀ p : ℝ × ℝ, |p.2| < 1 → D μ p = G₁ (σ₀ p, p.2) := fun p hp => hι <| by
    show level C (Φ _) = level C (Φ _)
    rw [hlev p hp, hG₁l, bandPlane, clampParam_of_abs_le hp.le]
  have hθ₀ : ∀ τ : ℝ, |τ| < 1 → Circle.exp (σ₀ (θ₀, τ)) = Circle.exp θ₀ := fun τ hτ => by
    obtain ⟨u, hu⟩ : B' μ (θ₀, w * τ) ∈ range c₀ :=
      ((R.isRadial μ).mem_iff none (θ₀, w * τ) (hwlt hτ)).2 R.long_zero
    obtain ⟨a, ha⟩ : level C (Φ (D μ (θ₀, τ))) ∈
        range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) := by
      rw [← hc₀r]
      exact ⟨u, congrArg (fun x => level C (Φ x)) hu⟩
    rw [hlev _ hτ] at ha
    exact (Subtype.coe_injective (T.disc_eq_of_apply_eq ha)).symm
  have hradius : IsBandRadius (D μ) c θ₀ := by
    refine ⟨hc.isSmoothEmbedding, fun τ hτ => ?_, fun u p hp hu => ?_⟩
    · rw [hc.apply_exp τ hτ]
      refine hι ?_
      show level C (Φ _) = level C (Φ _)
      rw [hlev (θ₀, τ) hτ, hG₁l, bandPlane, clampParam_of_abs_le hτ.le, hθ₀ τ hτ]
    · exact hc.eq_exp u (σ₀ p, p.2) hp (hu.trans (hsame p hp))
  have hrange : range c = range c₀ := by
    refine image_injective.2 hι ?_
    rw [← range_comp, ← range_comp]
    exact hcr.trans hc₀r.symm
  have hlongoff : ∀ (i : Fin t) (p : ℝ × ℝ) u, |p.2| < 1 → c u ≠ D i.castSucc p :=
    fun i p u hp e => by
      obtain ⟨v, hv⟩ : c u ∈ range c₀ := hrange ▸ mem_range_self u
      refine R.notMem_torus i (p.1, w * p.2) (hwlt hp) ?_
      show level C (Φ (B' i.castSucc (p.1, w * p.2))) ∈ _
      rw [show B' i.castSucc (p.1, w * p.2) = c₀ v from (hv.trans e).symm]
      exact hc₀tor v
  -- cutting along the upper circles of the meridian and of the parallel
  have himage : ∀ k : Circle → S, level C '' range (Φ ∘ k) = (level C ∘ Φ) '' range k := fun k => by
    rw [← range_comp, ← range_comp]
    rfl
  have hcut : ∀ k : Fin (t + 1) → Circle → S,
      IsConnected (⋃ j, range (Φ ∘ k j))ᶜ → IsPreconnected (⋃ j, range (k j))ᶜ := fun k hk => by
    have e : (⋃ j, range (k j))ᶜ = Φ.symm '' (⋃ j, range (Φ ∘ k j))ᶜ := by
      rw [image_compl_eq (f := ⇑Φ.symm) Φ.symm.bijective, image_iUnion]
      simp only [← range_comp, comp_def, Φ.symm_apply_apply]
    rw [e]
    exact hk.isPreconnected.image _ Φ.symm.continuous.continuousOn
  have hcoreconn : IsPreconnected (⋃ j, range (graphCircle (D j) 0))ᶜ :=
    hcut _ (h.disjoint_and_isConnected_compl hφ (p := 1) (q := 0) (r := 0) (s := 1)
      (b := fun j => Φ ∘ graphCircle (D j) 0) (by norm_num) (f := fun _ => a₀) contMDiff_const
      (disjoint_left.2 fun x ⟨u, hu⟩ hx => hfeet a₀ (Complex.arg (u : ℂ))
        (by rw [sub_self, abs_zero]; linarith [R.pos])
        (by rw [← hu] at hx; simpa [slopeLoop] using hx))
      fun j => by rw [himage, hDgraph, R.level_core]).2
  have hlongconn : IsPreconnected
      (⋃ j, range (update (fun j => graphCircle (D j) translateHeight) μ c j))ᶜ := by
    have hpar := hcut _ (h.disjoint_and_isConnected_compl hφ (p := 0) (q := 1) (r := -1) (s := 0)
      (b := fun j => Φ ∘ update (fun j => graphCircle (D j) 0) μ c j) (by norm_num)
      (f := fun _ => -θ₀) contMDiff_const
      (by
        rw [range_slopeLoop_parallel, disjoint_left]
        rintro _ ⟨a, rfl⟩
        exact hlong a)
      fun j => by
        rw [himage]
        induction j using Fin.lastCases with
        | last =>
          rw [update_self, ← range_comp]
          simp only [upperCircle, Fin.snoc_last, range_slopeLoop_parallel]
          exact hcr
        | cast i =>
          rw [update_of_ne (Fin.castSucc_ne_last i), hDgraph, R.level_core]
          simp [upperCircle]).2
    have hsplit : ∀ k : Fin (t + 1) → Circle → S, (⋃ j, range (update k μ c j)) =
        (⋃ i : Fin t, range (k i.castSucc)) ∪ range c := fun k => by
      ext x
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ']
      simp [μ]
    have hr : ∀ (i : Fin t) (f : ℝ → ℝ), Periodic f (2 * π) →
        range (graphCircle (D i.castSucc) f) = range fun s => D i.castSucc (s, f s) :=
        fun i f hf => by
      rw [← Circle.exp_surjective.range_comp (graphCircle (D i.castSucc) f)]
      exact congrArg range
        (funext fun s => Manifold.circleDescent_exp ((hDb _).periodic_graph hf) s)
    rw [hsplit] at hpar ⊢
    simp only [hr _ _ translateHeight_spec.2.1, hr _ 0 (fun _ => rfl), Pi.zero_apply] at hpar ⊢
    have hd : ∀ (i k : Fin t) (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 →
        D i.castSucc p = D k.castSucc q → i = k := fun i k p q hp hq e =>
      Fin.castSucc_inj.1 (hB'd _ _ _ _ (hwlt hp) (hwlt hq) e)
    have hoff : ∀ (i : Fin t) (p : ℝ × ℝ), |p.2| < 1 → D i.castSucc p ∉ range c :=
      fun i p hp ⟨u, hu⟩ => hlongoff i p u hp hu
    exact isPreconnected_diff_graphs (fun i : Fin t => hDb i.castSucc) hd hoff
      (a := 1 / 2) (by norm_num) (fun _ => translateHeight_spec.2.1)
      (fun _ s => (translateHeight_spec.2.2 s).trans_lt (by norm_num))
      (isPreconnected_diff_strips (fun i : Fin t => hDb i.castSucc) hd hoff (by norm_num)
        (by norm_num) hpar)
  -- the map to the circle
  set aX : Fin (t + 1) → Circle → X := fun i => Φ ∘ α i with haX
  have ha : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (aX i) := fun i =>
    isSmoothEmbedding_symm_comp Φ (hαs i)
  let cX : Fin (t + 1) → C(Circle, X) := fun j =>
    ⟨Φ ∘ graphCircle (D j) 0, Φ.continuous.comp (hDgraph j ▸ (hcs j).isEmbedding.continuous)⟩
  have hdegμ : Circle.degree (f.comp (cX μ)) = 1 := hfμ _ (congrArg (Φ ∘ ·) (hDgraph μ))
  have hdegside : ∀ i : Fin t, Circle.degree (f.comp (cX i.castSucc)) = 0 := fun i =>
    hfside i _ (congrArg (Φ ∘ ·) (hDgraph i.castSucc))
  have hdeglong : Circle.degree (f.comp ⟨Φ ∘ c,
      Φ.continuous.comp hc.isSmoothEmbedding.isEmbedding.continuous⟩) = 0 :=
    hflong _ A hA (fun s => by rw [hA2]; simp; ring) fun s => by
      show level C (Φ (c (Circle.exp s))) = _
      rw [hcA]
  let F : WindingFrame S (t + 1) :=
    { lower := α
      band := D
      μ := μ
      long := c
      level := fun j i => {s | B' j (s, 0) ∈ range (α i)}
      s₀ := θ₀
      map := f.comp ⟨Φ, Φ.continuous⟩
      isOfType := hS
      lower_isSmoothEmbedding := hαs
      lower_disjoint := hαd
      isBand := hDb
      band_pos := fun j => signedArea_pos_of_change (hB' j) (hDb j) (σ := Prod.fst) hw contDiff_fst
        (fun _ => rfl) (fun _ _ => rfl) (R.band_pos j)
      band_disjoint := fun i j p q hp hq e => hB'd i j _ _ (hwlt hp) (hwlt hq) e
      isRadial := fun j => (hrad j).scale hw hw1
      zero_notMem := fun j i m hj => by simpa [μ, if_neg hj] using R.zero_notMem j i m
      radius_notMem := fun i m => by simpa [μ] using R.zero_notMem μ i m
      isRadius := hradius
      long_notMem_band := fun j p u hj hp => by
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hj
        exact hlongoff i p u hp
      long_transverse := fun i s u hu => by
        obtain ⟨u₀, hu₀⟩ : c u ∈ range c₀ := hrange ▸ mem_range_self u
        obtain ⟨ch, hch, hsrc, -, hA', hB''⟩ := exists_axesChart_of_im_ne_zero Φ (hαs i)
          R.isSmoothEmbedding_long (hu.trans hu₀.symm) (R.crosses_long i s u₀ (hu.trans hu₀.symm))
        have hv := im_conj_velocity_ne_zero_of_axesChart Φ (ha i) (b := Φ ∘ c)
          (isSmoothEmbedding_symm_comp Φ hc.isSmoothEmbedding) (t := u)
          (show aX i s = Φ (c u) from congrArg Φ hu) hch hsrc hA'
          (by simpa only [range_comp, hrange, haX, comp_apply] using hB'')
        rwa [show Φ.symm ∘ (Φ ∘ c) = c from funext fun _ => Φ.symm_apply_apply _,
          show Φ.symm ∘ aX i = α i from funext fun _ => Φ.symm_apply_apply _] at hv
      lower_isPreconnected := hαc
      core_isPreconnected := hcoreconn
      long_isPreconnected := hlongconn
      map_lower := fun i u => hf1 i u
      degree_core := fun j H hH s => by
        rw [IsCircleLift.add_two_pi (f := f) (c := cX j) hH s]
        induction j using Fin.lastCases with
        | last => rw [hdegμ, if_pos rfl, Int.cast_one, one_mul]
        | cast i => rw [hdegside, if_neg (Fin.castSucc_ne_last i), Int.cast_zero, zero_mul]
      degree_long := fun H hH s => by
        rw [IsCircleLift.add_two_pi (f := f) (c := ⟨Φ ∘ c,
          Φ.continuous.comp hc.isSmoothEmbedding.isEmbedding.continuous⟩) hH s, hdeglong]
        simp }
  refine ⟨F, ⟨rfl, hδ₀, hδ1, hfeet', hlong,
    R.contDiff_angle.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)),
    fun s u => R.angle_add_two_pi s _, fun s => by simp [σ₀, R.angle_zero], hlev, hcr,
    fun j => ?_, hαD⟩, rfl, rfl, rfl, hrange⟩
  show (level C ∘ Φ) '' range (graphCircle (D j) 0) = _
  rw [hDgraph, R.level_core]

/-- **The map to the circle on radial bands.**  If every map of the manifold to the circle has a
logarithm, some map of the surface is `1` on the lower circles, has degree zero on the cores around
the tunnels and positive degree on that of the meridian. -/
theorem SurfaceCollar.exists_circleMap_of_radialBands (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
    {a₀ δ θ₀ : ℝ} {α : Fin (t + 1) → Circle → S} {B : Fin (t + 1) → ℝ × ℝ → S}
    {c₀ : Circle → S} {σ : ℝ × ℝ → ℝ}
    (R : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c₀ δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α i))) :
    ∃ f : C(X, Circle), (∀ i v, f (Φ (α i v)) = 1) ∧
      (∀ (i : Fin t) (c : C(Circle, X)),
        ⇑c = Φ ∘ graphCircle (B i.castSucc) 0 → Circle.degree (f.comp c) = 0) ∧
      ∀ c : C(Circle, X),
        ⇑c = Φ ∘ graphCircle (B (Fin.last t)) 0 → 0 < Circle.degree (f.comp c) := by
  set μ : Fin (t + 1) := Fin.last t
  have hp : B μ (θ₀, 1 / 4) ∉
      (⋃ i, range (α i)) ∪ ⋃ j, range (graphCircle (B j) 0) := by
    rintro (hm | hm) <;> obtain ⟨j, hm⟩ := mem_iUnion.1 hm
    · refine R.zero_notMem μ j 0 ?_
      simpa [μ] using ((R.isRadial μ).mem_iff (some j) (θ₀, 1 / 4) (by norm_num)).1 hm
    · obtain ⟨u, hu⟩ := hm
      obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (R.isBand j) u
      rw [hs] at hu
      obtain rfl := R.band_disjoint j μ (s, 0) (θ₀, 1 / 4) (by simp) (by norm_num) hu
      obtain ⟨h0, -⟩ := (R.isBand μ).injective (s, 0) (θ₀, 1 / 4) (by simp) (by norm_num) hu
      norm_num at h0
  obtain ⟨f, hf, hside, hμ⟩ := h.exists_circleMap_of_cores ho hφ hH hY
    (fun θ => R.notMem_feet a₀ θ (by rw [sub_self, abs_zero]; linarith [R.pos]))
    (R.isRadial_lower μ).isSmoothEmbedding R.lower_disjoint hαc hαD
    (k := fun j => graphCircle (B j) 0) (fun j =>
      (R.isBand j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp)
    R.level_core R.crosses_core hp
  refine ⟨f, hf, fun i c hc => ?_, fun c hc => ?_⟩
  · exact (congrArg (fun c => Circle.degree (f.comp c)) (ContinuousMap.ext (congrFun hc))).trans
      (hside i)
  · exact hμ.trans_eq
      (congrArg (fun c => Circle.degree (f.comp c)) (ContinuousMap.ext (congrFun hc))).symm

/-- **Radial bands with far data**: lower circles, bands about the upper circles of the meridian
filling and a width within which the far data miss the middle halves of the bands. -/
theorem SurfaceCollar.exists_radialBands_farData (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ)
    {a₀ δ θ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ (α : Fin (t + 1) → Circle → S) (B : Fin (t + 1) → ℝ × ℝ → S) (c₀ : Circle → S)
      (δ' : ℝ) (σ : ℝ × ℝ → ℝ) (w : ℝ),
      IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B c₀ δ' σ ∧
      IsPreconnected (⋃ i, range (α i))ᶜ ∧
      (∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ) ((level C ∘ Φ) '' range (α i))) ∧
      0 < w ∧ w ≤ 1 / 2 ∧
      ∃ (Q K' : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData α (fun j => graphCircle (B j) 0) Q K' circ lo hi ch q ∧
        B (Fin.last t) (θ₀, w * -(3 / 4)) ∈ Q ∧ B (Fin.last t) (θ₀, w * (3 / 4)) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → B j (p.1, w * p.2) ∉ K' := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  obtain ⟨B, hB, hBpos, hBd, hBl, hBoff, hBr⟩ :=
    h.exists_frameBands ho hφ hoS Φ hΦ hδ hδ1 hfeet
  set μ : Fin (t + 1) := Fin.last t
  obtain ⟨c₀, hc₀, hc₀r, -⟩ := exists_longitude h hφ Φ hδ hδ1 hBl hlong
  have hc₀tor : ∀ u, level C (Φ (c₀ u)) ∈ T.boundaryTorus 0 := fun u => by
    obtain ⟨a, ha⟩ := hc₀r ▸ mem_range_self (f := fun u => level C (Φ (c₀ u))) u
    exact ha ▸ T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
  have hμ : ∀ j (p : ℝ × ℝ), |p.2| < 1 → B j p ∈ range c₀ → j = μ := fun j p hp ⟨u, hu⟩ => by
    induction j using Fin.lastCases with
    | last => rfl
    | cast i => exact absurd (hu ▸ hc₀tor u) (hBoff i p hp)
  have hcs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (hB j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp
  -- the lower circles
  set base : Fin (t + 1) → ℝ := fun j => if j = μ then θ₀ else 0
  obtain ⟨aX, ha, had, hac, haD, haP, haT, haC⟩ := h.exists_lowerCircles hφ hH Φ
    (b := fun o : Option (Fin (t + 1)) => o.elim (Φ ∘ c₀) fun j => Φ ∘ graphCircle (B j) 0)
    (fun o => by
      cases o
      exacts [isSmoothEmbedding_symm_comp Φ hc₀.isSmoothEmbedding,
        isSmoothEmbedding_symm_comp Φ (hcs _)])
    (P := range fun p : Fin (t + 1) × Bool =>
      Φ (B p.1 (base p.1 + if p.2 then π else 0, 0))) (finite_range _)
  set α : Fin (t + 1) → Circle → S := fun i => Φ.symm ∘ aX i with hα
  have hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i) := fun i =>
    isSmoothEmbedding_diffeomorph_comp Φ.symm (ha i)
  have hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)) := fun i j hij => by
    simpa only [hα, range_comp] using
      (disjoint_image_iff (f := ⇑Φ.symm) Φ.symm.injective).2 (had hij)
  have hP : ∀ j i (m : ℤ), B j (base j + m * π, 0) ∉ range (α i) := fun j i m hm => by
    obtain ⟨e, he⟩ := exists_halfTurn_eq (hB j) (base j) m
    obtain ⟨u, hu⟩ := he ▸ hm
    exact disjoint_left.1 (haP i) (mem_range_self u) ⟨(j, e), by simp [← hu, hα]⟩
  have hcc₀ : Φ.symm ∘ (Φ ∘ c₀) = c₀ := funext fun _ => Φ.symm_apply_apply _
  have hαcore : ∀ i j u v, α i u = graphCircle (B j) 0 v →
      ((starRingEnd ℂ) (velocity (α i) u) * velocity (graphCircle (B j) 0) v).im ≠ 0 :=
    fun i j u v e => by
      have e' : aX i u = (Φ ∘ graphCircle (B j) 0) v := by simp [← e, hα]
      have := haT i (some j) u v e'
      rwa [show Φ.symm ∘ (Option.elim (some j) (Φ ∘ c₀) fun j => Φ ∘ graphCircle (B j) 0) =
        graphCircle (B j) 0 from funext fun _ => Φ.symm_apply_apply _] at this
  obtain ⟨B', δ', σ, R, hB'0⟩ := exists_radialBands Φ hδ hδ1 hfeet hlong hB hBpos hBd hBl hBoff
    hBr hc₀ hc₀r hαs hαd hαcore
    (fun i u v e => by
      have hcc₀ : Φ.symm ∘ (Φ ∘ c₀) = c₀ := funext fun _ => Φ.symm_apply_apply _
      have := haT i none u v (by simp [← e, hα])
      rwa [show Φ.symm ∘ (Option.elim none (Φ ∘ c₀) fun j => Φ ∘ graphCircle (B j) 0) =
        c₀ from hcc₀] at this) hP
  have hgraph : ∀ j, graphCircle (B' j) 0 = graphCircle (B j) 0 := fun j =>
    graphCircle_zero_congr (hB'0 j)
  have hcd : HeegaardFloer.CurveFamily.IsCurveFamily fun j => graphCircle (B' j) 0 :=
    TorusChart.isCurveFamily (fun j => hgraph j ▸ hcs j) fun i j hij => by
      refine disjoint_left.2 ?_
      rintro x ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (R.isBand i) u
      obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (R.isBand j) v
      rw [hr, hs] at hv
      exact hij (R.band_disjoint j i _ _ (by simp) (by simp) hv).symm
  obtain ⟨w, hw, hw1, Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂, hK'⟩ :=
    exists_thin_farData R.isBand R.band_disjoint R.isRadial_lower
      (TorusChart.isCurveFamily hαs hαd) hcd R.crosses_core (μ := μ) (s₀ := θ₀)
      fun i hi => R.zero_notMem μ i 0 (by simpa [μ] using hi)
  refine ⟨α, B', c₀, δ', σ, w, R, ?_,
    fun i => by simpa only [hα, ← range_comp, comp_def, Φ.apply_symm_apply] using haD i,
    hw, hw1, Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂, hK'⟩
  have e : (⋃ i, range (α i))ᶜ = Φ.symm '' (⋃ i, range (aX i))ᶜ := by
    rw [image_compl_eq (f := ⇑Φ.symm) Φ.symm.bijective, image_iUnion]
    simp only [hα, range_comp]
  exact e ▸ hac.isPreconnected.image _ Φ.symm.continuous.continuousOn

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {T : Knot.Tube K} {φ : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **A frame from radial bands**, the height being scaled by `w`. -/
theorem SurfaceCollar.exists_tubeFrame_of_radialBands
    (h : SurfaceCollar (Manifold.sphereOrientation 3) T φ oX C)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    (hφ : IsTunnelCharts T.closedTube φ) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S]
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    {a₀ δ θ₀ : ℝ} {α : Fin (t + 1) → Circle → S} {B' : Fin (t + 1) → ℝ × ℝ → S}
    {c₀ : Circle → S} {σ : ℝ × ℝ → ℝ}
    (R : IsRadialBands T φ (level C ∘ Φ) a₀ θ₀ α B' c₀ δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α i))) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) :
    ∃ F : WindingFrame S (t + 1),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ (δ * w) (fun p => σ (p.1, w * p.2)) ∧
      F.lower = α ∧ F.s₀ = θ₀ ∧ F.band = (fun j p => B' j (p.1, w * p.2)) ∧
      range F.long = range c₀ := by
  have hαs := (R.isRadial_lower (Fin.last t)).isSmoothEmbedding
  have hs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (Φ ∘ α i) := fun i =>
    isSmoothEmbedding_symm_comp Φ (hαs i)
  obtain ⟨f, hf1, hfdisc, hfdeg⟩ := h.exists_circleMap ho hz
    (fun i => (⟨Φ ∘ α i, (hs i).isEmbedding.continuous⟩ : C(Circle, X)))
    (fun i => (hs i).isEmbedding.injective)
    (fun i j hij => by
      simpa only [ContinuousMap.coe_mk, range_comp] using
        (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (R.lower_disjoint hij))
    fun i => by
      obtain ⟨D, hD, hDT, hDe⟩ := hαD i _
        (((Continuous.isClosedEmbedding (contMDiff_level h.isLocalDiffeomorph).continuous
          fun _ _ e => congrArg Prod.fst (h.injective e)).isEmbedding).comp (hs i).isEmbedding)
        (by simp only [← range_comp, comp_assoc])
      exact ⟨⟨D, hD⟩, range_subset_iff.2 hDT, hDe⟩
  refine h.exists_tubeFrame_of_radialBands_of_map hφ Φ hS R hαc hαD f hf1 (fun i c hc => ?_)
    (fun c hc => hfdeg c (fun _ => a₀) id (fun _ => 1) 1 0 continuous_const continuous_id
      continuous_const (fun _ => one_pos) (fun _ => rfl) (fun _ => by simp) (fun _ => by simp)
      fun s => ?_)
    (fun c A hA hA2 hcA => hfdeg c A (fun _ => θ₀) (fun _ => 1) 0 (-1) hA continuous_const
      continuous_const (fun _ => one_pos) (fun _ => rfl) (fun s => by rw [hA2]; simp)
      (fun _ => by simp) fun s => by rw [hcA]; simp [Circle.coe_exp]) hw hw1
  · refine hfdisc _ ?_
    obtain ⟨E, hE, -, hEm, -, hEe⟩ := exists_tunnelDisc (f := fun _ => 0) continuous_const
      fun _ => by simp
    refine MOV.exists_disc_of_range_eq
      (isSmoothEmbedding_sideCircle hφ i (z := 0) (by simp)).isEmbedding
      ((contMDiff_level h.isLocalDiffeomorph).continuous.comp c.continuous) ?_
      ⟨⟨fun z => φ i (E z), (continuous_chart hφ i).comp hE⟩, ?_, fun z u hz =>
        congrArg (φ i) (hEe z u hz)⟩
    · intro y hy
      have hy' : y ∈ (level C ∘ Φ) '' range (graphCircle (B' i.castSucc) 0) := by
        obtain ⟨u, rfl⟩ := hy
        exact ⟨_, ⟨u, rfl⟩, by simp [hc]⟩
      rw [R.level_core] at hy'
      simpa [upperCircle] using hy'
    · rintro _ ⟨z, rfl⟩
      exact apply_mem_complement_of_abs_le T (continuous_chart hφ i) (hφ.2.2 i) (hEm z).1.le
  · show level C (c (Circle.exp s)) = _
    rw [hc, comp_apply, graphCircle_zero_exp (R.isBand _)]
    have := R.level_band (s, 0) (by simp)
    simpa [R.angle_zero, Circle.coe_exp] using this

/-- **The frame of a framed knot**, with far data beside the meridian. -/
theorem SurfaceCollar.exists_tubeFrame
    (h : SurfaceCollar (Manifold.sphereOrientation 3) T φ oX C)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X) (hΦ : oS.Preserves oX Φ)
    (hS : _root_.Surface.IsOfType S (t + 1) 0 0) {a₀ δ θ₀ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hfeet : ∀ a θ : ℝ, |a - a₀| ≤ 2 * δ →
      T 0 (a, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hlong : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) :
    ∃ (F : WindingFrame S (t + 1)) (δ₀ : ℝ) (σ : ℝ × ℝ → ℝ),
      IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ ∧
      ∃ (Q K' : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  obtain ⟨α, B', c₀, δ', σ, w, R, hαc, hαD, hw, hw1, Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂,
    hK'⟩ := h.exists_radialBands_farData ho hφ hH hoS Φ hΦ hδ hδ1 hfeet hlong
  obtain ⟨F, hF, hlow, hs₀, hband, -⟩ :=
    h.exists_tubeFrame_of_radialBands ho hz hφ Φ hS R hαc hαD hw (by linarith)
  refine ⟨F, _, _, hF, Q, K', circ, lo, hi, ch, q, ?_, ?_, ?_, fun j p hp => ?_⟩
  · rw [hlow, show F.core = fun j => graphCircle (B' j) 0 from funext fun j => by
      rw [WindingFrame.core, hband]
      exact graphCircle_zero_congr fun s => by simp]
    exact hfar
  · rw [hband, hs₀, hF.index_eq]
    exact hQ₁
  · rw [hband, hs₀, hF.index_eq]
    exact hQ₂
  · rw [hband]
    exact hK' j p hp

end FloerAnalysis.Surgery

end
