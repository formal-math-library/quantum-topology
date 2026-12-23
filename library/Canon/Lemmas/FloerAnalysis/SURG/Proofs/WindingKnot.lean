/-
The cores of a tube frame present the knot.
-/
import Canon.Lemmas.FloerAnalysis.Diag.Assembly
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknotSingly
import Canon.Lemmas.FloerAnalysis.SURG.ArcDisc
import Canon.Lemmas.FloerAnalysis.SURG.ArcHeight
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CoreDiagram
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingSlope
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeOffset

/-!
# The diagram of the knot

The knot is isotopic in its tube to a section over the parallel of the frame that leaves the tube
between the two basepoints and stays inside elsewhere.  The two discs between this section and
the parallel show that the lower circles and the cores of the frame, with the basepoints on the
two sides of the meridian, are a doubly pointed diagram of the knot.

## Main definitions and results

* `FloerAnalysis.Surgery.parallelPush`: the half plane over a parallel.
* `FloerAnalysis.Surgery.exists_diffeomorph_section`: a section over a parallel is carried to the
  knot.
* `FloerAnalysis.Surgery.IsTubeFrame.isDiagramOf_tripleW_core`: the diagram of the manifold.
* `FloerAnalysis.Surgery.IsTubeFrame.isKnotDiagramOf_tripleW`: the diagram of the knot.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FloerAnalysis.Surgery

/-- **A section of a tube over a parallel** is carried to the knot by a diffeomorphism that
preserves every orientation. -/
theorem exists_diffeomorph_section {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
    {K : Knot.Link (𝓡 3) Y 1} (T : Knot.Tube K) (e : Circle)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hper : Periodic g (2 * π)) (hpos : ∀ s, 0 < g s) :
    ∃ Ψ : Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Y, (∀ o : Manifold.Orientation (𝓡 3) Y, o.Preserves o Ψ) ∧
      ∀ s, Ψ (T 0 (s, (g s : ℂ) * e)) = K 0 s := by
  obtain ⟨K', T', hT'⟩ := T.exists_offset (fun _ => -(e : ℂ)) (fun _ => 0) fun _ => le_rfl
  set ρ : ℝ → ℝ → ℂ := fun u t => (Real.exp ((1 - u) * Real.log (1 + g t)) : ℝ) with hρd
  have hρ : ContDiff ℝ ∞ fun x : ℝ × ℝ => ρ x.1 x.2 :=
    Complex.ofRealCLM.contDiff.comp (((contDiff_const.sub contDiff_fst).mul
      ((contDiff_const.add (hg.comp contDiff_snd)).log fun x =>
        (add_pos one_pos (hpos x.2)).ne')).exp)
  have hρp : ∀ u t, ρ u (t + 2 * π) = ρ u t := fun u t => by simp only [hρd, hper t]
  have hΓ := Knot.isCoreFamily_of_frame (a := ρ) (b := fun u t => ρ u t * Complex.I) hρ
    (hρ.mul contDiff_const) hρp (fun u t => by simp only [hρp]) fun u t => by
      simp only [hρd, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
        Complex.im_ofReal_mul, Complex.I_im, mul_one]
      positivity
  obtain ⟨Ψ, hΨ, h1, -⟩ := T'.exists_diffeomorph_of_isCoreFamily_supported fun _ => hΓ
  refine ⟨Ψ, hΨ, fun s => ?_⟩
  have hs : ∀ u, ((e : ℂ).re : ℂ) * ρ u s + ((e : ℂ).im : ℂ) * (ρ u s * Complex.I) =
      ρ u s * e := fun u => by
    conv_rhs => rw [← Complex.re_add_im (e : ℂ)]
    ring
  have h : Ψ (T' 0 (s, ((e : ℂ).re : ℂ) * ρ 0 s + ((e : ℂ).im : ℂ) * (ρ 0 s * Complex.I))) =
      T' 0 (s, ((e : ℂ).re : ℂ) * ρ 1 s + ((e : ℂ).im : ℂ) * (ρ 1 s * Complex.I)) :=
    h1 0 (s, (e : ℂ)) (Circle.norm_coe e).le
  have h0 : ρ 0 s = 1 + g s := by
    simp only [hρd, sub_zero, one_mul, Real.exp_log (add_pos one_pos (hpos s))]
    push_cast
    rfl
  have h2 : ρ 1 s = 1 := by simp [hρd]
  rw [hs, hs, hT', hT', Knot.radialShrink_zero_left, Knot.radialShrink_zero_left, h0, h2, add_mul,
    one_mul, neg_add_cancel, neg_add_cancel_left, T.core] at h
  exact h

/-- The point of the tube over the angle `θ₀` at `x` along the knot and the radius `1 + v`. -/
def parallelPush {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
    (T : Knot.Tube K) (θ₀ : ℝ) (p : ℝ × ℝ) : Y :=
  T 0 (p.1, ((1 + p.2 : ℝ) : ℂ) * (Circle.exp θ₀ : ℂ))

section ParallelPush

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} (T : Knot.Tube K) (θ₀ : ℝ)

/-- The pushed parallel is continuous. -/
theorem continuous_parallelPush : Continuous (parallelPush T θ₀) :=
  (T.continuous 0).comp (by fun_prop)

/-- At radius one it is the parallel. -/
theorem parallelPush_zero (x : ℝ) :
    parallelPush T θ₀ (x, 0) = T 0 (x, (Circle.exp θ₀ : ℂ)) := by
  simp [parallelPush]

/-- The distance from the core. -/
theorem norm_push {v : ℝ} (hv : -1 ≤ v) :
    ‖((1 + v : ℝ) : ℂ) * (Circle.exp θ₀ : ℂ)‖ = 1 + v := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg
      (neg_le_iff_add_nonneg'.1 hv)]

/-- Equal points have equal radii and parameters that differ by turns. -/
theorem parallelPush_eq {p q : ℝ × ℝ} (h : parallelPush T θ₀ p = parallelPush T θ₀ q) :
    p.2 = q.2 ∧ ∃ k : ℤ, p.1 - q.1 = k * (2 * π) := by
  obtain ⟨-, hw, hk⟩ := T.injective h
  exact ⟨by simpa using Complex.ofReal_injective (mul_right_cancel₀ (Circle.coe_ne_zero _) hw), hk⟩

/-- The pushed parallel is periodic. -/
theorem parallelPush_add_int (x : ℝ) (k : ℤ) (v : ℝ) :
    parallelPush T θ₀ (x + k * (2 * π), v) = parallelPush T θ₀ (x, v) :=
  T.apply_add_int_mul 0 x k _

/-- Inside the tube the pushed parallel is off the exterior. -/
theorem parallelPush_notMem_exterior {φ : Fin t → E3 → Y} {x v : ℝ} (h1 : -1 < v) (h2 : v < 0) :
    parallelPush T θ₀ (x, v) ∉ tunnelExterior T φ := fun hx => by
  have ho : parallelPush T θ₀ (x, v) ∈ T.openTube := T.apply_mem_openTube_iff.2 (by
    rw [norm_push θ₀ h1.le]; exact add_lt_of_le_of_neg (by norm_num) h2)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hx _ T.isOpen_openTube ho
  exact hy' (Or.inl (T.closedTube_eq ▸ Or.inl hy))

/-- Up to the boundary torus the pushed parallel is in the tube with tunnels. -/
theorem parallelPush_mem_body {φ : Fin t → E3 → Y} {x v : ℝ} (h1 : -1 < v) (h2 : v ≤ 0) :
    parallelPush T θ₀ (x, v) ∈ tunnelBody T φ :=
  Or.inl (T.apply_mem_closedTube_iff.2 (by rw [norm_push θ₀ h1.le]; linarith))

/-- A parallel off the feet lies on the surface of the tube with tunnels. -/
theorem parallelPush_zero_mem [T2Space Y] {φ : Fin t → E3 → Y}
    (hφ : IsTunnelCharts T.closedTube φ)
    (hfeet : ∀ a : ℝ, T 0 (a, (Circle.exp θ₀ : ℂ)) ∉ ⋃ i, φ i '' closedFeet) (x : ℝ) :
    parallelPush T θ₀ (x, 0) ∈ tunnelExterior T φ ∧
      parallelPush T θ₀ (x, 0) ∈ tunnelBody T φ := by
  have h : parallelPush T θ₀ (x, 0) ∈ frontier (tunnelBody T φ) := by
    rw [parallelPush_zero, frontier_tunnelBody hφ]
    exact Or.inl ⟨T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩, fun hy =>
      hfeet x (iUnion_mono (fun i => image_mono fun y (hy : y ∈ tunnelFeet) =>
        (⟨hy.1, hy.2.le⟩ : y ∈ closedFeet)) hy)⟩
  rwa [← tunnelExterior_inter_tunnelBody hφ] at h

end ParallelPush

section Manifold

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

omit [Nonempty S] in
/-- The lower circles and the cores with any basepoint off them. -/
theorem IsTubeFrame.isSmoothDiagram_core (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {p : S}
    (hp : p ∉ circleSet F.lower ∪ circleSet F.core) :
    IsSmoothDiagram oY (t + 1) 1 oX C (tunnelExterior T φ)
      (tunnelBody T φ) (fun i => Φ ∘ F.lower i) (fun j => Φ ∘ F.core j)
      ![Φ p] := by
  exact h.isSmoothDiagram_of_cores ho hφ hH
    (fun θ => W.band_notMem_feet a₀ θ (by rw [sub_self, abs_zero]; exact
      (mul_pos two_pos W.pos).le))
    F.lower_isSmoothEmbedding F.lower_disjoint F.lower_isPreconnected W.lower_disc
    F.isSmoothEmbedding_core W.level_core F.crosses_lower_core hp

/-- **The diagram of the manifold**: in the triple with `w` the lower circles and the cores
present the manifold of the knot. -/
theorem IsTubeFrame.isDiagramOf_tripleW_core (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C) (ho : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (a b : ℕ) :
    ((F.tripleW a b).pair 0 2 (by decide)).IsDiagramOf oY := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hd := (W.isSmoothDiagram_core h ho hφ hH (p := F.wPoint) fun hm =>
    hm.elim (F.notMem_lower (by norm_num))
      (F.notMem_core (by norm_num) (by norm_num))).isComplexHeegaardDiagram hoS hΦ
  rw [show level C ∘ ![Φ F.wPoint] = fun _ : Fin 1 => level C (Φ F.wPoint) from
    funext fun m => by rw [Subsingleton.elim m 0]; rfl] at hd
  exact ⟨tunnelExterior T φ, tunnelBody T φ,
    (level (IsSmoothDiagram.pullCollar (S := S) Φ C) : S → Y), hd⟩

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] [Nonempty S] in
/-- Over the middle of the band of the meridian the parallel is the radius of the longitude. -/
theorem IsTubeFrame.parallelPush_eq_band (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ) {x : ℝ}
    (hx : |x - a₀| ≤ δ₀ / 4) :
    parallelPush T F.s₀ (x, 0) = level C (Φ (F.band F.μ (F.s₀, (a₀ - x) / δ₀))) ∧
      |(a₀ - x) / δ₀| ≤ 1 / 4 := by
  have hτ : |(a₀ - x) / δ₀| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos W.pos, div_le_iff₀ W.pos, abs_sub_comm]
    linarith
  refine ⟨?_, hτ⟩
  have h1 := W.level_band (F.s₀, (a₀ - x) / δ₀) (hτ.trans_lt (by norm_num))
  have h2 := angle_eq_of_parallel W.contDiff_angle.continuous W.angle_add_two_pi W.angle_zero
    W.level_band F.isRadius.apply_exp W.level_long 0 (hτ.trans_lt (by norm_num : (1 / 4 : ℝ) < 1))
  simp only [Int.cast_zero, zero_mul, add_zero] at h2
  simp only [comp_apply] at h1 h2
  rw [h1, h2, mul_div_cancel₀ _ W.pos.ne', sub_sub_cancel]
  exact parallelPush_zero T _ x

omit [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] [Nonempty S] in
/-- Beside the middle of the band just outside the torus one is outside the tube with tunnels. -/
theorem IsTubeFrame.exists_width (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (hφ : IsTunnelCharts T.closedTube φ) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 4 ∧
      ∀ x v : ℝ, |x - a₀| ≤ δ₀ / 4 → 0 < v → v ≤ 2 * ε →
        parallelPush T F.s₀ (x, v) ∉ tunnelBody T φ := by
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ x ∈ Icc (a₀ - δ₀ / 4) (a₀ + δ₀ / 4),
      parallelPush T F.s₀ (x, v) ∈ tunnelBody T φ →
        parallelPush T F.s₀ (x, v) ∈ T.closedTube := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x _ => ?_
    refine (((continuous_parallelPush T F.s₀).comp continuous_swap).tendsto (0, x)).eventually
      (eventually_tunnelBody_subset hφ (y := parallelPush T F.s₀ (x, 0)) ?_ ?_)
    · rw [parallelPush_zero]
      exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩
    · rw [parallelPush_zero]
      exact W.parallel_notMem_feet x
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min (η / 4) (1 / 4), lt_min (div_pos hη zero_lt_four) (by norm_num), min_le_right _ _,
    fun x v hx hv hv2 hb => ?_⟩
  have hd : dist v 0 < η := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hv]
    linarith [min_le_left (η / 4) (1 / 4)]
  have hc := T.apply_mem_closedTube_iff.1
    (hball hd x ⟨by linarith [(abs_le.1 hx).1], sub_le_iff_le_add'.1 (abs_le.1 hx).2⟩ hb)
  rw [norm_push _ (le_trans (by norm_num) hv.le)] at hc
  exact hc.not_gt (lt_add_of_pos_right _ hv)

omit [T2Space X] [CompactSpace X] [RiemannSurface S] [Nonempty S] in
/-- The disc between the parallel and a section outside the tube over the middle of the band. -/
theorem IsTubeFrame.exists_lowerArc (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) {ε : ℝ}
    (hout : ∀ x v : ℝ, |x - a₀| ≤ δ₀ / 4 → 0 < v → v ≤ 2 * ε →
      parallelPush T F.s₀ (x, v) ∉ tunnelBody T φ)
    {g : ℝ → ℝ} (hgc : Continuous g) (hl : g (a₀ - δ₀ / 4) = 0) (hr : g (a₀ + δ₀ / 4) = 0)
    (hpos : ∀ x, |x - a₀| < δ₀ / 4 → 0 < g x) (hnonneg : ∀ x, |x - a₀| ≤ δ₀ / 4 → 0 ≤ g x)
    (hgε : ∀ x, g x ≤ 2 * ε) :
    ∃ D : closedBall (0 : ℂ) 1 → ℝ × ℝ, Topology.IsEmbedding (parallelPush T F.s₀ ∘ D) ∧
      (∀ x, parallelPush T F.s₀ (D x) ∈
        tunnelExterior T φ \ Manifold3.circleSet fun i => level C ∘ (Φ ∘ F.lower i)) ∧
      (∀ x, parallelPush T F.s₀ (D x) ∈ tunnelBody T φ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ x, (D x).2 = g (D x).1 ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      ∀ y ∈ Icc (a₀ - δ₀ / 4) (a₀ + δ₀ / 4), ∃ x, D x = (y, g y) := by
  have hπ := Real.pi_gt_three
  have hδ1 := W.le_one
  have hδ0 := W.pos
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  obtain ⟨D, hD, hDi, hDm, hD0, hDg, hDs⟩ := exists_lensDisc
    (show a₀ - δ₀ / 4 < a₀ + δ₀ / 4 by linarith) hgc hl hr
    fun x hx => (hpos x (abs_lt.2 ⟨lt_sub_iff_add_lt'.2 hx.1, sub_lt_iff_lt_add'.2 hx.2⟩)).ne'
  have hmem : ∀ x, |(D x).1 - a₀| ≤ δ₀ / 4 ∧ 0 ≤ (D x).2 ∧ (D x).2 ≤ 2 * ε := fun x => by
    obtain ⟨⟨h1, h2⟩, u, ⟨hu0, hu1⟩, hu⟩ := hDm x
    have habs : |(D x).1 - a₀| ≤ δ₀ / 4 := abs_le.2
        ⟨le_sub_iff_add_le'.2 h1, sub_le_iff_le_add'.2 h2⟩
    have h0 := hnonneg _ habs
    rw [hu]
    refine ⟨habs, mul_nonneg hu0 h0, ?_⟩
    calc u * g (D x).1 ≤ 1 * g (D x).1 := mul_le_mul_of_nonneg_right hu1 h0
      _ ≤ 2 * ε := by rw [one_mul]; exact hgε _
  refine ⟨D, (((continuous_parallelPush T F.s₀).comp hD).isClosedEmbedding fun x y hxy =>
    hDi ?_).isEmbedding, fun x => ?_, fun x => ?_, hDg, hDs⟩
  · obtain ⟨h2, k, hk⟩ := parallelPush_eq T F.s₀ hxy
    obtain ⟨hx1, hx2⟩ := abs_le.1 (hmem x).1
    obtain ⟨hy1, hy2⟩ := abs_le.1 (hmem y).1
    have hk0 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by nlinarith
      have h4 : (-1 : ℝ) < k := by nlinarith
      have : k < 1 := by exact_mod_cast h3
      have : (-1 : ℤ) < k := by exact_mod_cast h4
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext hk h2
  · obtain ⟨hx, h1, h2⟩ := hmem x
    have hext : parallelPush T F.s₀ (D x) ∈ tunnelExterior T φ := by
      rcases h1.eq_or_lt with h0 | h0
      · rw [show D x = ((D x).1, 0) from Prod.ext rfl h0.symm]
        exact (parallelPush_zero_mem T _ hφ W.parallel_notMem_feet _).1
      · exact subset_closure (hout _ _ hx h0 h2)
    refine ⟨hext, fun hα => ?_⟩
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 hα
    replace hu : level C (Φ (F.lower i u)) = parallelPush T F.s₀ (D x) := hu
    rcases h1.eq_or_lt with h0 | h0
    · have hDx : D x = ((D x).1, 0) := Prod.ext rfl h0.symm
      obtain ⟨hb, hτ⟩ := W.parallelPush_eq_band hx
      refine F.notMem_lower (hτ.trans_lt (by norm_num)) (mem_iUnion.2 ⟨i, u, hι ?_⟩)
      exact hu.trans ((congrArg (parallelPush T F.s₀) hDx).trans hb)
    · refine hout _ _ hx h0 h2 ?_
      have hfr : level C (Φ (F.lower i u)) ∈ frontier (tunnelBody T φ) :=
        h.range_level ▸ mem_range_self _
      rw [hu, ← tunnelExterior_inter_tunnelBody hφ] at hfr
      exact hfr.2
  · refine Iff.trans ?_ (hD0 x)
    refine ⟨fun hb => ?_, fun h0 => ?_⟩
    · exact le_antisymm (not_lt.1 fun hlt => hout _ _ (hmem x).1 hlt (hmem x).2.2 hb) (hmem x).2.1
    · rw [show D x = ((D x).1, 0) from Prod.ext rfl h0]
      exact (parallelPush_zero_mem T _ hφ W.parallel_notMem_feet _).2

omit [T2Space X] [CompactSpace X] [RiemannSurface S] [Nonempty S] in
/-- The disc between the parallel and a section inside the tube off the middle of the band. -/
theorem IsTubeFrame.exists_upperArc (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C)
    (hφ : IsTunnelCharts T.closedTube φ) {g : ℝ → ℝ} (hgc : Continuous g)
    (hl : g (a₀ + δ₀ / 4) = 0) (hr : g (a₀ - δ₀ / 4 + 2 * π) = 0) (hgneg : ∀ x, -1 < g x)
    (hneg : ∀ x ∈ Ioo (a₀ + δ₀ / 4) (a₀ - δ₀ / 4 + 2 * π), g x < 0)
    (hnonpos : ∀ x ∈ Icc (a₀ + δ₀ / 4) (a₀ - δ₀ / 4 + 2 * π), g x ≤ 0) :
    ∃ D : closedBall (0 : ℂ) 1 → ℝ × ℝ, Topology.IsEmbedding (parallelPush T F.s₀ ∘ D) ∧
      (∀ x, parallelPush T F.s₀ (D x) ∈
        tunnelBody T φ \ Manifold3.circleSet fun j => level C ∘ (Φ ∘ F.core j)) ∧
      (∀ x, parallelPush T F.s₀ (D x) ∈ tunnelExterior T φ ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ x, (D x).2 = g (D x).1 ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      ∀ y ∈ Icc (a₀ + δ₀ / 4) (a₀ - δ₀ / 4 + 2 * π), ∃ x, D x = (y, g y) := by
  have hπ := Real.pi_gt_three
  have hδ1 := W.le_one
  have hδ0 := W.pos
  obtain ⟨D, hD, hDi, hDm, hD0, hDg, hDs⟩ := exists_lensDisc
    (show a₀ + δ₀ / 4 < a₀ - δ₀ / 4 + 2 * π by linarith) hgc hl hr fun x hx => (hneg x hx).ne
  have hmem : ∀ x, (D x).1 ∈ Icc (a₀ + δ₀ / 4) (a₀ - δ₀ / 4 + 2 * π) ∧
      -1 < (D x).2 ∧ (D x).2 ≤ 0 := fun x => by
    obtain ⟨h1, u, ⟨hu0, hu1⟩, hu⟩ := hDm x
    rw [hu]
    refine ⟨h1, ?_, mul_nonpos_of_nonneg_of_nonpos hu0 (hnonpos _ h1)⟩
    nlinarith [hgneg (D x).1, hnonpos _ h1]
  refine ⟨D, (((continuous_parallelPush T F.s₀).comp hD).isClosedEmbedding fun x y hxy =>
    hDi ?_).isEmbedding, fun x => ?_, fun x => ?_, hDg, hDs⟩
  · obtain ⟨h2, k, hk⟩ := parallelPush_eq T F.s₀ hxy
    obtain ⟨hx1, hx2⟩ := (hmem x).1
    obtain ⟨hy1, hy2⟩ := (hmem y).1
    have hk0 : k = 0 := by
      have h3 : (k : ℝ) < 1 := by nlinarith
      have h4 : (-1 : ℝ) < k := by nlinarith
      have : k < 1 := by exact_mod_cast h3
      have : (-1 : ℤ) < k := by exact_mod_cast h4
      omega
    rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
    exact Prod.ext hk h2
  · obtain ⟨hx, h1, h2⟩ := hmem x
    refine ⟨parallelPush_mem_body T _ h1 h2, fun hβ => ?_⟩
    obtain ⟨j, u, hu⟩ := mem_iUnion.1 hβ
    replace hu : level C (Φ (F.core j u)) = parallelPush T F.s₀ (D x) := hu
    rcases h2.eq_or_lt with h0 | h0
    · have hm : (level C ∘ Φ) (F.core j u) ∈ (level C ∘ Φ) '' range (graphCircle (F.band j) 0) :=
        mem_image_of_mem _ (mem_range_self u)
      rw [W.level_core j] at hm
      obtain ⟨v, hv⟩ := hm
      rw [comp_apply, hu, show D x = ((D x).1, 0) from Prod.ext rfl h0, parallelPush_zero] at hv
      induction j using Fin.lastCases with
      | cast i =>
        simp only [upperCircle, Fin.snoc_castSucc] at hv
        exact sideCircle_notMem_boundaryTorus hφ i (show |(0 : ℝ)| < 1 by simp) v
          (hv ▸ T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩)
      | last =>
        simp only [upperCircle, Fin.snoc_last, slopeLoop, Int.cast_zero, Int.cast_one,
          zero_mul, one_mul, zero_add] at hv
        obtain ⟨k, hk⟩ := T.exists_int_of_apply_eq hv
        have h3 : (k : ℝ) < 0 := by nlinarith [hx.1]
        have h4 : (-1 : ℝ) < k := by nlinarith [hx.2]
        have : k < 0 := by exact_mod_cast h3
        have : (-1 : ℤ) < k := by exact_mod_cast h4
        omega
    · refine parallelPush_notMem_exterior T F.s₀ (φ := φ) (x := (D x).1) h1 h0 ?_
      have hfr : level C (Φ (F.core j u)) ∈ frontier (tunnelBody T φ) :=
        h.range_level ▸ mem_range_self _
      rw [hu, ← tunnelExterior_inter_tunnelBody hφ] at hfr
      exact hfr.1
  · refine Iff.trans ?_ (hD0 x)
    refine ⟨fun hb => ?_, fun h0 => ?_⟩
    · exact le_antisymm (hmem x).2.2 (not_lt.1 fun hlt =>
        parallelPush_notMem_exterior T _ (hmem x).2.1 hlt hb)
    · rw [show D x = ((D x).1, 0) from Prod.ext rfl h0]
      exact (parallelPush_zero_mem T _ hφ W.parallel_notMem_feet _).1

/-- **The diagram of the knot.**  The basepoint `w` below the meridian is where the knot leaves
the exterior. -/
theorem IsTubeFrame.isKnotDiagramOf_tripleW (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (a b : ℕ) :
    ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf oY
      (fun _ => F.zPoint) K := by
  have hπ := Real.pi_gt_three
  have hδ1 := W.le_one
  have hδ0 := W.pos
  obtain ⟨ε, hε, hε1, hout⟩ := W.exists_width hφ
  obtain ⟨g, hg, hgper, hgbd, hgr, hgl, hgl2, hpos, hnonneg, hneg, hnonpos, hlow, hupp⟩ :=
    exists_arcHeight a₀ (show 0 < δ₀ / 4 from div_pos hδ0 zero_lt_four)
        ((div_le_one₀ zero_lt_four).2 (hδ1.trans (by norm_num))) hε
  have hgneg : ∀ x, -1 < g x := fun x => by linarith [(hgbd x).1]
  have hgε : ∀ x, g x ≤ 2 * ε := fun x => (le_add_of_le_of_nonneg (hgbd x).2 hε.le).trans_eq
      (two_mul _).symm
  have hw' : level C (Φ F.wPoint) = parallelPush T F.s₀ (a₀ + δ₀ / 4, 0) := by
    rw [(W.parallelPush_eq_band (x := a₀ + δ₀ / 4) (by
        simp [abs_of_pos (show 0 < δ₀ / 4 from div_pos hδ0 zero_lt_four)])).1,
      show (a₀ - (a₀ + δ₀ / 4)) / δ₀ = -(1 / 4) by field_simp; exact sub_add_cancel_left _ _]
    rfl
  have hz' : level C (Φ F.zPoint) = parallelPush T F.s₀ (a₀ - δ₀ / 4, 0) := by
    rw [(W.parallelPush_eq_band (x := a₀ - δ₀ / 4) (by
        simp [abs_of_pos (show 0 < δ₀ / 4 from div_pos hδ0 zero_lt_four)])).1,
      show (a₀ - (a₀ - δ₀ / 4)) / δ₀ = 1 / 4 by field_simp; exact sub_sub_cancel _ _]
    rfl
  set ψ := parallelPush T F.s₀
  have hposbody : ∀ x, 0 < g x → ψ (x, g x) ∉ tunnelBody T φ := fun x hx => by
    obtain ⟨y, k, rfl, hy⟩ := hlow x hx.le
    rw [hgper] at hx ⊢
    rw [show ψ (y + k * (2 * π), g y) = ψ (y, g y) from parallelPush_add_int T _ y k _]
    exact hout y _ hy hx (hgε y)
  obtain ⟨Ψ, hΨ, hΨK⟩ := exists_diffeomorph_section T (Circle.exp F.s₀) (g := fun s => 1 + g s)
    (contDiff_const.add hg) (fun s => by
      have := hgper s 1
      simp only [Int.cast_one, one_mul] at this
      simp only [this]) fun s => by linarith [hgneg s]
  set K' : Knot.Link (𝓡 3) Y 1 := K.mapDiffeo Ψ.symm
  have hK : ∀ s, K' 0 s = ψ (s, g s) := fun s => Ψ.toEquiv.symm_apply_eq.2 (hΨK s).symm
  have hcar : ∀ p : ℝ × ℝ, ψ p ∈ K'.carrier ↔ p.2 = g p.1 := fun p => by
    constructor
    · intro hp
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 hp
      rw [Subsingleton.elim i 0, hK] at hs
      obtain ⟨h1, k, hk⟩ := parallelPush_eq T F.s₀ hs
      simp only at h1 hk
      rw [← h1, show s = p.1 + k * (2 * π) from le_antisymm (sub_le_iff_le_add'.1 hk.le)
          (le_sub_iff_add_le'.1 hk.ge), hgper]
    · intro hp
      exact mem_iUnion.2 ⟨0, p.1, (hK p.1).trans (by rw [← hp])⟩
  have hboth := parallelPush_zero_mem T F.s₀ hφ W.parallel_notMem_feet
  have hsw := W.isSmoothDiagram_core h ho hφ hH (p := F.wPoint) fun hm =>
    hm.elim (F.notMem_lower (by norm_num)) (F.notMem_core (by norm_num) (by norm_num))
  have hsz := W.isSmoothDiagram_core h ho hφ hH (p := F.zPoint) fun hm =>
    hm.elim (F.notMem_lower (by norm_num)) (F.notMem_core (by norm_num) (by norm_num))
  have hcol : ∀ x : S, level C ∘ ![Φ x] = fun _ : Fin 1 => level C (Φ x) := fun x =>
    funext fun m => by rw [Subsingleton.elim m 0]; rfl
  have hknot : IsKnotDiagram (t + 1) 1 (tunnelExterior T φ) (tunnelBody T φ)
      (fun i => level C ∘ (Φ ∘ F.lower i)) (fun j => level C ∘ (Φ ∘ F.core j))
      (level C ∘ ![Φ F.wPoint]) (level C ∘ ![Φ F.zPoint]) K' := by
    refine ⟨⟨hsw.isPointed, hsz.isPointed⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro m
      refine ⟨a₀ + δ₀ / 4, a₀ - δ₀ / 4, δ₀ / 4, div_pos hδ0 zero_lt_four, ?_, ?_, fun u hu => ?_⟩
      · rw [hcol, hK, hgr]
        exact hw'.symm
      · rw [hcol, hK, hgl]
        exact hz'.symm
      · obtain ⟨hu0, hu1⟩ := hu
        simp only [hK]
        refine ⟨hposbody _ (hpos _ (abs_lt.2 ⟨by linarith, sub_lt_iff_lt_add'.2
            (sub_lt_self _ hu0)⟩)),
          parallelPush_notMem_exterior T _ (hgneg _) (hneg _
              ⟨lt_add_of_pos_right _ hu0, by linarith⟩),
          parallelPush_notMem_exterior T _ (hgneg _) ?_,
          hposbody _ (hpos _ (abs_lt.2
              ⟨lt_sub_iff_add_lt'.2 (lt_add_of_pos_right _ hu0), by linarith⟩))⟩
        rw [← hgper (a₀ - δ₀ / 4 - u) 1]
        exact hneg _ ⟨by push_cast; linarith, by push_cast; linarith⟩
    · rw [hcol, hcol, range_const, range_const, disjoint_singleton]
      intro heq
      obtain ⟨-, k, hk⟩ := parallelPush_eq T F.s₀ (hw'.symm.trans (heq.trans hz'))
      simp only at hk
      have h1 : (0 : ℝ) < k := by nlinarith
      have h2 : (k : ℝ) < 1 := by nlinarith
      have : (0 : ℤ) < k := by exact_mod_cast h1
      have : k < 1 := by exact_mod_cast h2
      omega
    · rw [hcol, hcol, range_const, range_const]
      refine subset_antisymm ?_ ?_
      · rintro y ⟨hy, hy1, hy2⟩
        obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
        rw [Subsingleton.elim i 0, hK] at hy1 hy2 ⊢
        have h0 : g s = 0 := le_antisymm (not_lt.1 fun hlt => hposbody s hlt hy2)
          (not_lt.1 fun hlt => parallelPush_notMem_exterior T _ (hgneg s) hlt hy1)
        obtain ⟨y, k, rfl, hy'⟩ := hlow s h0.ge
        rw [hgper] at h0
        rw [show ψ (y + k * (2 * π), g (y + k * (2 * π))) = ψ (y, 0) by
          rw [hgper, h0]; exact parallelPush_add_int T _ y k _]
        rcases hy'.eq_or_lt with he' | hlt
        · rcases (abs_eq (div_nonneg hδ0.le (by norm_num))).1 he' with he' | he'
          · exact Or.inl (by rw [show y = a₀ + δ₀ / 4 from le_antisymm (sub_le_iff_le_add'.1 he'.le)
              (le_sub_iff_add_le'.1 he'.ge)]; exact hw'.symm)
          · exact Or.inr (by rw [show y = a₀ - δ₀ / 4 by linarith]; exact hz'.symm)
        · exact absurd h0 (hpos y hlt).ne'
      · rintro y (rfl | rfl)
        · exact ⟨hw' ▸ (hcar _).2 hgr.symm, hw' ▸ hboth _⟩
        · exact ⟨hz' ▸ (hcar _).2 hgl.symm, hz' ▸ hboth _⟩
    · obtain ⟨D, hDe, hDr, hD0, hDg, hDs⟩ :=
        W.exists_lowerArc h hφ hout hg.continuous hgl hgr hpos hnonneg hgε
      refine ⟨fun _ => ψ ∘ D, fun _ => ⟨hDe, range_subset_iff.2 hDr⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => hD0,
        fun _ x => (hcar (D x)).trans (hDg x), ?_⟩
      rintro y ⟨hy, hy1⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      rw [Subsingleton.elim i 0, hK] at hy1 ⊢
      obtain ⟨y, k, rfl, hy'⟩ := hlow s
        (not_lt.1 fun hlt => parallelPush_notMem_exterior T _ (hgneg s) hlt hy1)
      obtain ⟨h1, h2⟩ := abs_le.1 hy'
      obtain ⟨x, hx⟩ := hDs y ⟨by linarith, sub_le_iff_le_add'.1 h2⟩
      refine mem_iUnion.2 ⟨0, x, ?_⟩
      show ψ (D x) = _
      rw [hx, hgper]
      exact (parallelPush_add_int T _ y k _).symm
    · obtain ⟨D, hDe, hDr, hD0, hDg, hDs⟩ :=
        W.exists_upperArc h hφ hg.continuous hgr hgl2 hgneg hneg hnonpos
      refine ⟨fun _ => ψ ∘ D, fun _ => ⟨hDe, range_subset_iff.2 hDr⟩,
        fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => hD0,
        fun _ x => (hcar (D x)).trans (hDg x), ?_⟩
      rintro y ⟨hy, hy2⟩
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      rw [Subsingleton.elim i 0, hK] at hy2 ⊢
      obtain ⟨y, k, rfl, hy'⟩ := hupp s (not_lt.1 fun hlt => hposbody s hlt hy2)
      obtain ⟨x, hx⟩ := hDs y hy'
      refine mem_iUnion.2 ⟨0, x, ?_⟩
      show ψ (D x) = _
      rw [hx, hgper]
      exact (parallelPush_add_int T _ y k _).symm
  refine PointedDiagram.IsKnotDiagramOf.map_diffeomorph ?_ Ψ (hΨ oY) (K := K')
    fun s => (Ψ.apply_symm_apply (K 0 s)).symm
  have hd := hsw.isComplexHeegaardDiagram hoS hΦ
  rw [hcol] at hd
  rw [hcol, hcol] at hknot
  exact ⟨tunnelExterior T φ, tunnelBody T φ,
    (level (IsSmoothDiagram.pullCollar (S := S) Φ C) :
      S → Y), hd, hknot⟩

end Manifold

end FloerAnalysis.Surgery

end
