/-
The wedge between an axis, a graph and a strand as a triangular region, and the directions of its
sides.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.OrientedTriangle
import Canon.Lemmas.FloerAnalysis.HS.TriangleShape
import Canon.Lemmas.FloerAnalysis.ISO.Proofs.RectangleCharts

/-!
# The wedge as a triangle

Let `G` be positive and injective on an open set of the plane that holds the wedge of the data
`θ, s₁, σ, h`.  Its image is a triangular region with vertices the images of `(σ 0, 0)`,
`(s₁, h s₁)` and `(θ, 0)`.  If `h` increases at `θ`, the directions of three curves along the
sides have continuous arguments with corner shifts `1`, `0` and `1`, so the triangle has index
zero.

## Main results

* `FloerAnalysis.HS.exists_wedgeRegion`: the triangular region.
* `FloerAnalysis.HS.exists_wedgeDirections`: the arguments of its sides.
-/

noncomputable section

open Set Metric Filter Topology Function Complex HeegaardFloer HeegaardFloer.ClassMaslov
open FloerAnalysis.NICE
open scoped Manifold ContDiff Real

namespace FloerAnalysis.HS

/-- The wedge in the coordinates of the plane. -/
def wedge (θ s₁ : ℝ) (σ h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun z => shapeCoord θ s₁ σ h (triangleCoord z)) '' closedBall 0 1

/-- A point of the wedge lies over a segment from `θ` to the strand, under the graph. -/
theorem IsShapeData.exists_of_mem_wedge {θ s₁ : ℝ} {σ h : ℝ → ℝ} {J : Set ℝ}
    (hD : IsShapeData θ s₁ σ h J) {p : ℝ × ℝ} (hp : p ∈ wedge θ s₁ σ h) :
    ∃ t ∈ J, ∃ a ∈ Icc (0 : ℝ) 1, p.1 = θ + a * (σ t - θ) ∧ p.2 ∈ J ∧ |p.2| ≤ |h p.1| := by
  obtain ⟨z, hz, rfl⟩ := hp
  have hx : triangleCoord z ∈ shapeDomain := triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
  obtain ⟨-, hτ, hp, hB, ht⟩ := hD.shapeCoord_mem hx
  refine ⟨_, hτ, _, hp, rfl, ht, ?_⟩
  simp only [shapeCoord]
  rw [abs_mul, abs_of_nonneg hB.1]
  exact mul_le_of_le_one_left (abs_nonneg _) hB.2

/-- The right half of the circle is the first arc. -/
theorem mem_arc_of_re_nonneg {z : ℂ} (hz : ‖z‖ = 1) (h : 0 ≤ z.re) :
    z ∈ arc (-(π / 2)) (π / 2) :=
  ⟨z.arg, abs_le.1 (abs_arg_le_pi_div_two_iff.2 h), by
    have := norm_mul_exp_arg_mul_I z
    rwa [hz, Complex.ofReal_one, one_mul] at this⟩

/-- The left half of the circle is the rest. -/
theorem mem_arc_of_re_nonpos {z : ℂ} (hz : ‖z‖ = 1) (h : z.re ≤ 0) :
    z ∈ arc (π / 2) (3 * π / 2) := by
  obtain ⟨t, ht, e⟩ := mem_arc_of_re_nonneg (z := -z) (by rwa [norm_neg]) (by simpa using h)
  refine ⟨t + π, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
  rw [circlePoint_add, e, circlePoint, exp_pi_mul_I]
  ring

/-- Real and imaginary part of a point of the circle. -/
theorem circlePoint_re_im (t : ℝ) :
    (circlePoint t).re = Real.cos t ∧ (circlePoint t).im = Real.sin t :=
  ⟨exp_ofReal_mul_I_re t, exp_ofReal_mul_I_im t⟩

/-- A curve runs at the point `G p` along the vector `v` of the plane. -/
def RunsAlong {S : Type*} (G : ℝ × ℝ → S) (c : Circle → S) (p v : ℝ × ℝ) : Prop :=
  ∃ u : Circle, c u = G p ∧ ∃ q : ℝ → ℝ × ℝ, ∃ μ : ℝ, μ ≠ 0 ∧ HasDerivAt q (μ • v) 0 ∧ q 0 = p ∧
    (fun φ => c (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ q

/-- A curve parametrised along a graph runs along it. -/
theorem runsAlong_of_graph {S : Type*} {G : ℝ × ℝ → S} {c : Circle → S} {w : ℝ → ℝ} {w' s : ℝ}
    (hc : ∀ᶠ t in 𝓝 s, c (Circle.exp t) = G (t, w t)) (hw : HasDerivAt w w' s) :
    RunsAlong G c (s, w s) (1, w') := by
  refine ⟨Circle.exp s, hc.self_of_nhds, fun φ => (s + φ, w (s + φ)), 1, one_ne_zero, ?_,
    by simp, ?_⟩
  · simpa using ((hasDerivAt_id (0 : ℝ)).const_add s).prodMk
      (HasDerivAt.comp_const_add (a := s) (x := (0 : ℝ)) (by simpa using hw))
  · have hl : Tendsto (fun φ : ℝ => s + φ) (𝓝 0) (𝓝 s) := by
      have hc' : Continuous fun φ : ℝ => s + φ := by fun_prop
      simpa using hc'.tendsto 0
    filter_upwards [hl.eventually hc] with φ hφ
    rw [← Circle.exp_add]
    exact hφ

section Region

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [PreconnectedSpace S] {G : ℝ × ℝ → S} {W : Set (ℝ × ℝ)} {θ s₁ : ℝ} {σ h : ℝ → ℝ} {J : Set ℝ}

/-- **The wedge as a triangular region.**  The map `pos` reads it in the plane. -/
theorem exists_wedgeRegion (hW : IsOpen W) (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G W)
    (hinj : InjOn G W) (hpos : ∀ p ∈ W, 0 < bandArea G (G p) p)
    (hD : IsShapeData θ s₁ σ h J) (hsub : wedge θ s₁ σ h ⊆ W) {A B : Set S}
    (hA : ∀ p ∈ wedge θ s₁ σ h, G p ∈ A → p.1 = σ p.2)
    (hB : ∀ p ∈ wedge θ s₁ σ h, G p ∈ B → p.2 = 0 ∨ p.2 = h p.1) :
    ∃ (Φ : S → ℂ) (Ψ : ℂ → S) (pos : ℂ → ℝ × ℝ),
      IsTriangleRegion (G '' wedge θ s₁ σ h) A B Φ Ψ ∧ ContinuousOn pos (closedBall 0 1) ∧
      MapsTo pos (closedBall 0 1) (wedge θ s₁ σ h) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, Ψ z = G (pos z)) ∧
      pos (-I) = (σ 0, 0) ∧ pos I = (s₁, h s₁) ∧ pos (-1) = (θ, 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (pos z).2 ∈ J ∧ (pos z).1 = σ (pos z).2) ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (pos z).2 = h (pos z).1) ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (pos z).2 = 0 := by
  set c : ℂ → ℝ × ℝ := fun z => shapeCoord θ s₁ σ h (triangleCoord z) with hc
  set e : ℂ → S := fun z => G (c z) with he
  have hdom : MapsTo triangleCoord (closedBall 0 1) shapeDomain := fun z hz =>
    triangleCoord_mem (mem_closedBall_zero_iff.1 hz)
  have hcm : MapsTo c (closedBall 0 1) W := fun z hz => hsub (mem_image_of_mem c hz)
  have hcc : ContinuousOn c (closedBall 0 1) :=
    hD.continuousOn.comp continuous_triangleCoord.continuousOn hdom
  have hec : ContinuousOn e (closedBall 0 1) := hG.continuousOn.comp hcc hcm
  have hei : InjOn e (closedBall 0 1) := hinj.comp (hD.injOn.comp injOn_triangleCoord hdom) hcm
  obtain ⟨ho, hne⟩ := isOpen_image_ball_and_ne_univ hec hei
  -- the inner point
  obtain ⟨Lt, hLt, hdt, ha, hat⟩ := exists_hasFDerivAt_triangleCoord
  have hax : triangleCoord (I / 2) ∈ shapeDomain := hdom (mem_closedBall_zero_iff.2 ha.le)
  obtain ⟨Lc, hLc, hdc⟩ := hD.exists_hasFDerivAt hax (by rw [hat]; norm_num)
  have hcW : c (I / 2) ∈ W := hcm (mem_closedBall_zero_iff.2 ha.le)
  set φ := chartAt ℂ (e (I / 2))
  have hΓ : DifferentiableAt ℝ (fun r => φ (G r)) (c (I / 2)) :=
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := 1)
      (IsManifold.chart_mem_maximalAtlas (e (I / 2)))
      (x := G (c (I / 2))) (mem_chart_source ℂ (e (I / 2)))).comp (c (I / 2))
      (hG.contMDiffAt (hW.mem_nhds hcW)))).differentiableAt one_ne_zero
  set Lg := fderiv ℝ (fun r => φ (G r)) (c (I / 2))
  have hL : HasFDerivAt (φ ∘ e) (Lg.comp (Lc.comp Lt)) (I / 2) :=
    hΓ.hasFDerivAt.comp (I / 2) (hLc.comp (I / 2) hLt)
  have hLpos : 0 < signedArea (Lg.comp (Lc.comp Lt) 1) (Lg.comp (Lc.comp Lt) I) := by
    have h1 := Isotopy.signedArea_map (Lg.comp Lc) (Lt 1) (Lt I)
    simp only [ContinuousLinearMap.comp_apply] at h1 ⊢
    rw [h1, Isotopy.signedArea_map]
    exact mul_pos hdt (mul_pos hdc (hpos _ hcW))
  -- the sides
  have hπ := Real.pi_pos
  have hAarc : e '' closedBall 0 1 ∩ A ⊆ e '' arc (-(π / 2)) (π / 2) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzA⟩
    obtain ⟨h1, h2⟩ := eq_of_triangleCoord_fst (mem_closedBall_zero_iff.1 hz)
      (hD.eq_of_strand (hdom hz) (hA _ (mem_image_of_mem c hz) hzA))
    exact mem_image_of_mem e (mem_arc_of_re_nonneg h1 h2)
  have hBarc : e '' closedBall 0 1 ∩ B ⊆ e '' arc (π / 2) (3 * π / 2) := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzB⟩
    rcases hB _ (mem_image_of_mem c hz) hzB with h0 | h0
    · obtain ⟨h1, h2, -⟩ :=
        eq_of_triangleCoord_snd (mem_closedBall_zero_iff.1 hz) (hD.eq_of_axis (hdom hz) h0)
      exact mem_image_of_mem e (mem_arc_of_re_nonpos h1 h2)
    · obtain ⟨h1, h2, -⟩ :=
        eq_of_triangleCoord_diag (mem_closedBall_zero_iff.1 hz) (hD.eq_of_graph (hdom hz) h0)
      exact mem_image_of_mem e (mem_arc_of_re_nonpos h1 h2)
  obtain ⟨Φ, Ψ, hR, v0, v1, v2, s0, s1, s2⟩ := exists_isTriangleRegion_of_positive hec hei ho hne
    ha hL hLpos (θ₁ := π / 2) (θ₂ := π) (by linarith) (by linarith) (by linarith) hAarc hBarc
  have himg : e '' closedBall 0 1 = G '' wedge θ s₁ σ h := by rw [wedge, image_image]
  set inv : S → ℂ := invFunOn e (closedBall 0 1)
  have hback : ∀ w ∈ closedBall (0 : ℂ) 1, inv (e w) = w := fun w hw => hei.leftInvOn_invFunOn hw
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, inv (Ψ z) ∈ closedBall (0 : ℂ) 1 ∧
      e (inv (Ψ z)) = Ψ z := fun z hz =>
    ⟨invFunOn_mem (hR.inv_mapsTo hz), invFunOn_eq (hR.inv_mapsTo hz)⟩
  have hcp : ∀ t, circlePoint t ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_circlePoint t).le
  refine ⟨Φ, Ψ, fun z => c (inv (Ψ z)), himg ▸ hR, ?_,
    fun z hz => mem_image_of_mem c (hmem z hz).1,
    fun z hz => (hmem z hz).2.symm, ?_, ?_, ?_, fun z hz hre => ?_, fun z hz hre him => ?_,
    fun z hz hre him => ?_⟩
  · exact hcc.comp ((continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) hec hei).comp
      hR.inv_continuousOn hR.inv_mapsTo) fun z hz => (hmem z hz).1
  · simp only [v0, hback (-I) (by simp), hc, triangleCoord_corners.1, hD.coord_corners.1]
  · rw [show circlePoint (π / 2) = I by simp [circlePoint, exp_pi_div_two_mul_I]] at v1
    simp only [v1, hback I (by simp), hc, triangleCoord_corners.2.1, hD.coord_corners.2.1]
  · rw [show circlePoint π = -1 by simp [circlePoint, exp_pi_mul_I]] at v2
    simp only [v2, hback (-1) (by simp), hc, triangleCoord_corners.2.2, hD.coord_corners.2.2]
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s0 z hz hre
    simp only [← e', hback _ (hcp t), hc]
    have hx := triangleCoord_fst_of_re_nonneg (norm_circlePoint t)
      (by rw [(circlePoint_re_im t).1]; exact Real.cos_nonneg_of_mem_Icc ht)
    rw [hD.coord_strand (hdom (hcp t)) hx]
    exact ⟨(hD.shapeCoord_mem (hdom (hcp t))).2.1, rfl⟩
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s1 z hz hre him
    simp only [← e', hback _ (hcp t), hc]
    rw [hD.coord_graph (hdom (hcp t)) (triangleCoord_diag_of_im_nonneg (norm_circlePoint t)
      (by rw [(circlePoint_re_im t).1]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
      (by rw [(circlePoint_re_im t).2]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2))]
  · obtain ⟨_, ⟨t, ht, rfl⟩, e'⟩ := s2 z hz hre him
    simp only [← e', hback _ (hcp t), hc]
    rw [IsShapeData.coord_axis (triangleCoord_snd_of_im_nonpos (norm_circlePoint t)
      (by rw [(circlePoint_re_im t).1]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
      (by rw [(circlePoint_re_im t).2, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2])
            (by linarith [ht.1])))]

end Region

/-- The line of `s + ρ` is less than a half turn ahead of that of `1 + m ρ` when `m s < 1`. -/
theorem arg_sub_arg_mem_of_mul_lt_one {ρ : ℂ} (hρ : 0 < ρ.im) {m s : ℝ} (hms : m * s < 1) :
    ((s : ℂ) + ρ).arg - (1 + m * ρ).arg ∈ Ioo 0 π := by
  set A := (s : ℂ) + ρ with hA
  set C := (1 : ℂ) + m * ρ with hC
  have hAim : A.im = ρ.im := by simp [hA]
  have hAne : A ≠ 0 := fun e => by rw [e, zero_im] at hAim; linarith
  have hCne : C ≠ 0 := fun e => by
    have him : C.im = m * ρ.im := by simp [hC]
    rw [e, zero_im, eq_comm, mul_eq_zero, or_iff_left hρ.ne'] at him
    simp [hC, him] at e
  have hA0 : 0 < A.arg ∧ A.arg < π :=
    ⟨lt_of_le_of_ne (arg_nonneg_iff.2 (by linarith)) fun e => by
      have := (arg_eq_zero_iff.1 e.symm).2
      linarith, arg_lt_pi_iff.2 (Or.inr (by linarith))⟩
  have hC0 : C.arg < π := arg_lt_pi_iff.2 (by
    by_cases hm : m = 0
    · left; simp [hC, hm]
    · right; simpa [hC] using mul_ne_zero hm hρ.ne')
  have hsin : 0 < Real.sin (A.arg - C.arg) := by
    rw [Real.sin_sub, sin_arg, cos_arg hAne, sin_arg, cos_arg hCne,
      show A.im / ‖A‖ * (C.re / ‖C‖) - A.re / ‖A‖ * (C.im / ‖C‖) =
        (A.im * C.re - A.re * C.im) / (‖A‖ * ‖C‖) by field_simp]
    refine div_pos ?_ (mul_pos (norm_pos_iff.2 hAne) (norm_pos_iff.2 hCne))
    have : A.im * C.re - A.re * C.im = (1 - m * s) * ρ.im := by
      simp [hA, hC]
      ring
    rw [this]
    exact mul_pos (sub_pos.2 hms) hρ
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hle) (by linarith))
  · by_contra hle
    have h' := Real.sin_nonneg_of_nonneg_of_le_pi (x := A.arg - C.arg - π)
      (by linarith [not_lt.1 hle]) (by linarith [neg_pi_lt_arg C])
    rw [Real.sin_sub_pi] at h'
    linarith

section Directions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {G : ℝ × ℝ → S}
  {O P : Set (ℝ × ℝ)} {θ s₁ : ℝ} {σ h : ℝ → ℝ} {J : Set ℝ}

omit [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The direction in a chart of a curve that runs along a vector. -/
theorem exists_turn_of_runsAlong {φ : OpenPartialHomeomorph S ℂ} {U : ℝ × ℝ → ℝ}
    {ρ : ℝ × ℝ → ℂ} {c : Circle → S} {p v : ℝ × ℝ}
    (hd : DifferentiableAt ℝ (fun r => φ (G r)) p)
    (hturn : turn (fderiv ℝ (fun r => φ (G r)) p v) =
      exp ((2 * (U p + ((v.1 : ℂ) + v.2 * ρ p).arg) : ℝ) * I))
    (hr : RunsAlong G c p v) :
    ∃ u, c u = G p ∧
      turn (chartVelocity φ c u) = exp ((2 * (U p + ((v.1 : ℂ) + v.2 * ρ p).arg) : ℝ) * I) := by
  obtain ⟨u, hu, q, μ, hμ, hq, hq0, hev⟩ := hr
  refine ⟨u, hu, ?_⟩
  have hd' : HasFDerivAt (fun r => φ (G r)) (fderiv ℝ (fun r => φ (G r)) p) (q 0) := by
    rw [hq0]
    exact hd.hasFDerivAt
  have e : chartVelocity φ c u = fderiv ℝ (fun r => φ (G r)) p (μ • v) := by
    refine ((hd'.comp_hasDerivAt (0 : ℝ) hq).congr_of_eventuallyEq ?_).deriv
    filter_upwards [hev] with θ' hθ' using congrArg φ hθ'
  rw [e, map_smul, Complex.real_smul, turn_mul, hturn]
  have h1 : turn (μ : ℂ) = 1 := by
    rw [turn, Complex.norm_real, Real.norm_eq_abs, div_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, sq_abs, div_self]
    exact_mod_cast pow_ne_zero 2 hμ
  rw [h1, one_mul]

/-- **The directions of the sides of a wedge.**  Their shifts at the corners `(σ 0, 0)`, `(θ, 0)`
and `(s₁, h s₁)` are `1`, `0` and `1`. -/
theorem exists_wedgeDirections {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hO : IsOpen O) (hPO : P ⊆ O) (hPc : IsCompact P)
    (hP : Convex ℝ P) (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) 1 G O) (hGφ : MapsTo G O φ.source)
    (hpos : ∀ p ∈ P, 0 < bandArea G (G p) p) (hD : IsShapeData θ s₁ σ h J)
    (hsub : wedge θ s₁ σ h ⊆ P) {Ψ : ℂ → S} {pos : ℂ → ℝ × ℝ}
    (hc : ContinuousOn pos (closedBall 0 1))
    (hm : MapsTo pos (closedBall 0 1) (wedge θ s₁ σ h))
    (hΨ : ∀ z ∈ closedBall (0 : ℂ) 1, Ψ z = G (pos z))
    (hv : pos I = (s₁, h s₁)) (hy : pos (-1) = (θ, 0))
    (hright : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (pos z).2 ∈ J ∧ (pos z).1 = σ (pos z).2)
    (hupper : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (pos z).2 = h (pos z).1)
    (hlower : ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (pos z).2 = 0)
    (hσ' : ContinuousOn (deriv σ) J) (hh' : ContinuousOn (deriv h) (Prod.fst '' wedge θ s₁ σ h))
    (hslope : 0 < deriv h θ) {α β γ : Circle → S}
    (hα : ∀ p ∈ wedge θ s₁ σ h, p.2 ∈ J → p.1 = σ p.2 → RunsAlong G α p (deriv σ p.2, 1))
    (hβ : ∀ p ∈ wedge θ s₁ σ h, p.2 = 0 → RunsAlong G β p (1, 0))
    (hγ : ∀ p ∈ wedge θ s₁ σ h, p.2 = h p.1 → RunsAlong G γ p (1, deriv h p.1)) :
    ∃ (σa σb σc : ℝ → Circle) (La Lb Lc : ℝ → ℝ),
      (∀ t ∈ Icc (-(π / 2)) (π / 2), α (σa t) = Ψ (exp (t * I))) ∧
      (∀ t ∈ Icc (π / 2) π, γ (σc t) = Ψ (exp (t * I))) ∧
      (∀ t ∈ Icc π (3 * π / 2), β (σb t) = Ψ (exp (t * I))) ∧
      ContinuousOn La (Icc (-(π / 2)) (π / 2)) ∧ ContinuousOn Lc (Icc (π / 2) π) ∧
      ContinuousOn Lb (Icc π (3 * π / 2)) ∧
      (∀ t ∈ Icc (-(π / 2)) (π / 2),
        turn (chartVelocity φ α (σa t)) = exp ((2 * La t : ℝ) * I)) ∧
      (∀ t ∈ Icc (π / 2) π, turn (chartVelocity φ γ (σc t)) = exp ((2 * Lc t : ℝ) * I)) ∧
      (∀ t ∈ Icc π (3 * π / 2),
        turn (chartVelocity φ β (σb t)) = exp ((2 * Lb t : ℝ) * I)) ∧
      Lb (3 * π / 2) - La (-(π / 2)) + π ∈ Ioo 0 π ∧ Lc π - Lb π ∈ Ioo 0 π ∧
      Lc (π / 2) - La (π / 2) + π ∈ Ioo 0 π := by
  obtain ⟨U, ρ, hU, hρc, hρ, hturn⟩ := Isotopy.exists_frame hφ hO hPO hPc hP hG hGφ hpos
  -- the velocity of a curve that runs along a vector
  have key : ∀ (c : Circle → S) (p v : ℝ × ℝ), p ∈ P → v ≠ 0 → RunsAlong G c p v →
      ∃ u, c u = G p ∧
        turn (chartVelocity φ c u) = exp ((2 * (U p + ((v.1 : ℂ) + v.2 * ρ p).arg) : ℝ) * I) :=
    fun c p v hp hv0 hr => exists_turn_of_runsAlong
      ((contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_of_mem_maximalAtlas
        (mem_maximalAtlas_real hφ) (hGφ (hPO hp))).of_le (by simp)).comp p
        (hG.contMDiffAt (hO.mem_nhds (hPO hp))))).differentiableAt one_ne_zero)
      (hturn p hp v hv0) hr
  have hcirc : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (norm_exp_ofReal_mul_I t).le
  set P' : ℝ → ℝ × ℝ := fun t => pos (exp (t * I))
  have hP'm : ∀ t, P' t ∈ wedge θ s₁ σ h := fun t => hm (hcirc t)
  have hP'c : Continuous P' := hc.comp_continuous (by fun_prop) hcirc
  have hreim := circlePoint_re_im
  have hπ := Real.pi_pos
  have hAt : ∀ t ∈ Icc (-(π / 2)) (π / 2), (P' t).2 ∈ J ∧ (P' t).1 = σ (P' t).2 := fun t ht =>
    hright _ (norm_exp_ofReal_mul_I t)
      (le_of_le_of_eq (Real.cos_nonneg_of_mem_Icc ht) (hreim t).1.symm)
  have hCt : ∀ t ∈ Icc (π / 2) π, (P' t).2 = h (P' t).1 := fun t ht =>
    hupper _ (norm_exp_ofReal_mul_I t) ((hreim t).1.trans_le
      (Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])))
      ((Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2).trans_eq (hreim t).2.symm)
  have hBt : ∀ t ∈ Icc π (3 * π / 2), (P' t).2 = 0 := fun t ht =>
    hlower _ (norm_exp_ofReal_mul_I t) ((hreim t).1.trans_le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])))
      ((hreim t).2.trans_le (by
        rw [show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])))
  have hva : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∃ u, α u = Ψ (exp (t * I)) ∧
      turn (chartVelocity φ α u) = exp ((2 * (U (P' t) +
        (((deriv σ (P' t).2 : ℝ) : ℂ) + ρ (P' t)).arg) : ℝ) * I) := fun t ht => by
    obtain ⟨u, hu, e⟩ := key α (P' t) (deriv σ (P' t).2, 1) (hsub (hP'm t))
      (by simp) (hα _ (hP'm t) (hAt t ht).1 (hAt t ht).2)
    refine ⟨u, hu.trans (hΨ _ (hcirc t)).symm, e.trans ?_⟩
    simp only [Complex.ofReal_one, one_mul]
  have hvc : ∀ t ∈ Icc (π / 2) π, ∃ u, γ u = Ψ (exp (t * I)) ∧
      turn (chartVelocity φ γ u) = exp ((2 * (U (P' t) +
        (1 + ((deriv h (P' t).1 : ℝ) : ℂ) * ρ (P' t)).arg) : ℝ) * I) := fun t ht => by
    obtain ⟨u, hu, e⟩ := key γ (P' t) (1, deriv h (P' t).1) (hsub (hP'm t))
      (by simp) (hγ _ (hP'm t) (hCt t ht))
    refine ⟨u, hu.trans (hΨ _ (hcirc t)).symm, e.trans ?_⟩
    simp only [Complex.ofReal_one]
  have hvb : ∀ t ∈ Icc π (3 * π / 2), ∃ u, β u = Ψ (exp (t * I)) ∧
      turn (chartVelocity φ β u) = exp ((2 * U (P' t) : ℝ) * I) := fun t ht => by
    obtain ⟨u, hu, e⟩ := key β (P' t) (1, 0) (hsub (hP'm t))
      (by simp) (hβ _ (hP'm t) (hBt t ht))
    refine ⟨u, hu.trans (hΨ _ (hcirc t)).symm, e.trans ?_⟩
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, arg_one]
  choose! σa hσa hLa using hva
  choose! σc hσc hLc using hvc
  choose! σb hσb hLb using hvb
  have hUc : Continuous fun t => U (P' t) := hU.comp_continuous hP'c fun t => hsub (hP'm t)
  have hρc' : Continuous fun t => ρ (P' t) := hρc.comp_continuous hP'c fun t => hsub (hP'm t)
  refine ⟨σa, σb, σc, _, _, _, hσa, hσc, hσb, ?_, ?_, hUc.continuousOn, hLa, hLc, hLb,
    ?_, ?_, ?_⟩
  · refine hUc.continuousOn.add fun t ht => ?_
    refine (continuousAt_arg (Or.inr ?_)).comp_continuousWithinAt
      (((continuous_ofReal.comp_continuousOn (hσ'.comp (continuous_snd.comp hP'c).continuousOn
        fun t ht => (hAt t ht).1)).add hρc'.continuousOn) t ht)
    simpa using (hρ _ (hsub (hP'm t))).ne'
  · refine hUc.continuousOn.add fun t ht => ?_
    refine (continuousAt_arg ?_).comp_continuousWithinAt
      ((continuousOn_const.add ((continuous_ofReal.comp_continuousOn
        (hh'.comp (continuous_fst.comp hP'c).continuousOn fun t _ =>
          mem_image_of_mem Prod.fst (hP'm t))).mul hρc'.continuousOn)) t ht)
    rw [mem_slitPlane_iff]
    by_cases h0 : deriv h (P' t).1 = 0
    · left; simp [h0]
    · right; simpa using mul_ne_zero h0 (hρ _ (hsub (hP'm t))).ne'
  · have e : P' (3 * π / 2) = P' (-(π / 2)) := by
      simp only [P']
      rw [show ((3 * π / 2 : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I + 2 * π * I by
        push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
    have hp := hρ _ (hsub (hP'm (-(π / 2))))
    have h1 := arg_sub_arg_mem_of_mul_lt_one hp (m := 0) (s := deriv σ (P' (-(π / 2))).2) (by simp)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, arg_one, sub_zero] at h1
    rw [e, sub_add_eq_sub_sub, sub_self]
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  · have e : (P' π).1 = θ := by simp [P', exp_pi_mul_I, hy]
    have him : 0 < (1 + ((deriv h (P' π).1 : ℝ) : ℂ) * ρ (P' π)).im := by
      simpa [e] using mul_pos hslope (hρ _ (hsub (hP'm π)))
    rw [add_sub_cancel_left]
    exact ⟨lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun e' => by
      have := (arg_eq_zero_iff.1 e'.symm).2
      linarith, arg_lt_pi_iff.2 (Or.inr him.ne')⟩
  · have e : P' (π / 2) = (s₁, h s₁) := by simp [P', exp_pi_div_two_mul_I, hv]
    have hfl : deriv h s₁ * deriv σ (h s₁) < 1 := by
      have := (abs_lt.1 (hD.flat _ hD.top_mem)).2
      rwa [hD.corner] at this
    have h1 := arg_sub_arg_mem_of_mul_lt_one (hρ _ (hsub (hP'm (π / 2)))) hfl
    simp only [e] at h1 ⊢
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩

end Directions

end FloerAnalysis.HS
