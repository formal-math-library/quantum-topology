/-
Invariance of domain, from Brouwer's fixed point theorem.
-/
import Canon.Lemmas.Brouwer.FixedPoint

/-!
# Invariance of domain

* `Brouwer.mem_interior_image_closedBall`: a continuous injective map of the closed unit ball of
  a finite-dimensional real inner product space into the space sends the centre to an interior
  point of the image.
* `Brouwer.isOpen_image_of_injOn`, `Brouwer.isOpen_image_of_injOn_of_finrank_eq`: the image of an
  open set under a continuous injective map between finite-dimensional real normed spaces of the
  same dimension is open.
* `Brouwer.isOpenMap_of_continuous_of_injective`: a continuous injective map between manifolds of
  the same dimension, the target possibly with boundary or corners, is open. Manifolds enter only
  through their charts, as open partial homeomorphisms.
* `Brouwer.isOpen_image_ball_of_continuous_of_injective`: an embedded closed ball of full
  dimension in a manifold has open interior.

The proof of the first statement follows a note of Tao. The inverse of `f` on the image of the
ball extends to a continuous map `G` of the whole space by Tietze's theorem, and by the fixed
point theorem every continuous map within distance one of `G` on the image has a zero there. If
`f 0` were not interior to the image, there would be a point `c` off the image near `f 0`; pushing
the part of the image near `c` radially onto a small sphere around `c` and replacing `G` by a
smooth approximation, moved slightly so as to miss zero on that sphere (whose image under a
smooth map is a null set), gives such a map without zeros.
-/

open Set Metric MeasureTheory Topology Module

namespace Brouwer

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Stability of a zero under perturbation. Let `G` be a left inverse of `f` on the closed unit
ball. Every map `H`, continuous on the image of the ball and within distance one of `G` there,
vanishes somewhere on the image of the ball. -/
theorem exists_eq_zero_of_norm_sub_le {f G H : E → E}
    (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hG : ∀ x ∈ closedBall (0 : E) 1, G (f x) = x)
    (hH : ContinuousOn H (f '' closedBall (0 : E) 1))
    (hclose : ∀ y ∈ f '' closedBall (0 : E) 1, ‖G y - H y‖ ≤ 1) :
    ∃ y ∈ f '' closedBall (0 : E) 1, H y = 0 := by
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_closedBall (f := fun x => x - H (f x))
    (continuousOn_id.sub (hH.comp hf (mapsTo_image f _))) (by
      intro x hx
      rw [mem_closedBall_zero_iff]
      have := hclose (f x) (mem_image_of_mem f hx)
      rwa [hG x hx] at this)
  exact ⟨f x, mem_image_of_mem f hx, by simpa using hfix⟩

/-- A continuous injective map of the closed unit ball of a finite-dimensional real inner
product space into the space sends the centre to an interior point of the image. -/
theorem mem_interior_image_closedBall {f : E → E} (hf : ContinuousOn f (closedBall (0 : E) 1))
    (hinj : InjOn f (closedBall (0 : E) 1)) : f 0 ∈ interior (f '' closedBall (0 : E) 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : f '' closedBall (0 : E) 1 = univ := by
      ext y
      simp only [mem_image, mem_univ, iff_true]
      exact ⟨0, by simp, Subsingleton.elim _ _⟩
    rw [this, interior_univ]
    trivial
  have hBc : IsCompact (closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hKc : IsCompact (f '' closedBall (0 : E) 1) := hBc.image_of_continuousOn hf
  -- the inverse of `f` on the image, extended to the whole space
  obtain ⟨G, hGc, hG⟩ : ∃ G : E → E, Continuous G ∧ ∀ x ∈ closedBall (0 : E) 1, G (f x) = x := by
    have : CompactSpace (closedBall (0 : E) 1) := isCompact_iff_compactSpace.mp hBc
    have hfBc : Continuous fun x : closedBall (0 : E) 1 => f x :=
      hf.domRestrict
    have hfBi : Function.Injective fun x : closedBall (0 : E) 1 => f x :=
      fun x y h => Subtype.ext (hinj x.2 y.2 h)
    obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' (hfBc.isClosedEmbedding hfBi)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(closedBall (0 : E) 1, E))
    exact ⟨G, G.continuous, fun x hx => congrFun hG ⟨x, hx⟩⟩
  by_contra hint
  have hG0 : G (f 0) = 0 := hG 0 (by simp)
  obtain ⟨ε, hε, hεG⟩ : ∃ ε > 0, ∀ y, dist y (f 0) < 2 * ε → ‖G y‖ < 1 / 10 := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hGc.continuousAt (1 / 10) (by norm_num)
    refine ⟨δ / 2, by positivity, fun y hy => ?_⟩
    have := h (by linarith : dist y (f 0) < δ)
    rwa [hG0, dist_zero_right] at this
  -- a point `c` off the image, close to `f 0`
  obtain ⟨c, hcK, hc⟩ : ∃ c, c ∉ f '' closedBall (0 : E) 1 ∧ dist c (f 0) < ε := by
    by_contra h
    push Not at h
    refine hint (mem_interior.mpr ⟨ball (f 0) ε, fun y hy => ?_, isOpen_ball, mem_ball_self hε⟩)
    by_contra hyK
    exact absurd (mem_ball.mp hy) (not_lt.mpr (h y hyK))
  have hdc : ∀ y ∈ f '' closedBall (0 : E) 1, dist y c ≠ 0 := fun y hy =>
    dist_ne_zero.mpr (ne_of_mem_of_not_mem hy hcK)
  -- `G` is bounded away from zero on the part of the image far from `c`
  have hGS1 : ∀ y ∈ f '' closedBall (0 : E) 1 ∩ {y | ε ≤ dist y c}, G y ≠ 0 := by
    rintro y ⟨⟨x, hx, rfl⟩, hy⟩ h0
    have hx0 : x = 0 := by rw [← hG x hx, h0]
    subst hx0
    have hy' : ε ≤ dist (f 0) c := hy
    rw [dist_comm] at hy'
    linarith
  obtain ⟨δ, hδ, hδ1, hδS⟩ : ∃ δ > 0, δ ≤ 1 / 10 ∧
      ∀ y ∈ f '' closedBall (0 : E) 1 ∩ {y | ε ≤ dist y c}, δ ≤ ‖G y‖ := by
    have hS1c : IsCompact (f '' closedBall (0 : E) 1 ∩ {y | ε ≤ dist y c}) :=
      hKc.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
    rcases (f '' closedBall (0 : E) 1 ∩ {y | ε ≤ dist y c}).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 10, by norm_num, le_rfl, by simp [h]⟩
    · obtain ⟨y0, hy0, hmin⟩ := hS1c.exists_isMinOn h hGc.norm.continuousOn
      exact ⟨min ‖G y0‖ (1 / 10), lt_min (norm_pos_iff.mpr (hGS1 y0 hy0)) (by norm_num),
        min_le_right _ _, fun y hy => (min_le_left _ _).trans (hmin hy)⟩
  -- a smooth approximation of `G`, moved off zero on the sphere around `c`
  obtain ⟨P, hP, hPG, -⟩ := hGc.exists_contDiff_approx (1 : ℕ∞) (ε := fun _ => δ / 2)
    continuous_const (fun _ => by positivity)
  borelize E
  have hnull : (volume : Measure E) (P '' sphere c ε) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hP.differentiable (by norm_num)).differentiableOn (Measure.addHaar_sphere volume c ε)
  obtain ⟨v, hv, hvP⟩ : ∃ v : E, ‖v‖ < δ / 2 ∧ v ∉ P '' sphere c ε := by
    by_contra h
    push Not at h
    have hsub : ball (0 : E) (δ / 2) ⊆ P '' sphere c ε := fun v hv => h v (mem_ball_zero_iff.mp hv)
    exact (measure_ball_pos volume (0 : E) (by positivity)).ne' (measure_mono_null hsub hnull)
  -- the retraction of the image onto its far part and the sphere
  have hΦc : ContinuousOn (fun y => c + max (ε / dist y c) 1 • (y - c))
      (f '' closedBall (0 : E) 1) := by
    have hdiv : ContinuousOn (fun y => ε / dist y c) (f '' closedBall (0 : E) 1) :=
      continuousOn_const.div (continuous_id.dist continuous_const).continuousOn hdc
    have hmax : ContinuousOn (fun y => max (ε / dist y c) 1) (f '' closedBall (0 : E) 1) :=
      ContinuousOn.sup hdiv continuousOn_const
    exact continuousOn_const.add (ContinuousOn.smul hmax (continuousOn_id.sub continuousOn_const))
  have hΦfar : ∀ y, ε ≤ dist y c → c + max (ε / dist y c) 1 • (y - c) = y := by
    intro y hy
    have : ε / dist y c ≤ 1 := div_le_one_of_le₀ hy dist_nonneg
    rw [max_eq_right this, one_smul, add_sub_cancel]
  have hΦnear : ∀ y ∈ f '' closedBall (0 : E) 1, dist y c < ε →
      c + max (ε / dist y c) 1 • (y - c) ∈ sphere c ε := by
    intro y hy hyc
    have hd : 0 < dist y c := lt_of_le_of_ne dist_nonneg (hdc y hy).symm
    have : 1 ≤ ε / dist y c := (one_le_div hd).mpr hyc.le
    rw [max_eq_left this, mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity), ← dist_eq_norm, div_mul_cancel₀ _ hd.ne']
  obtain ⟨y, hyK, hy0⟩ := exists_eq_zero_of_norm_sub_le (G := G)
    (H := fun y => P (c + max (ε / dist y c) 1 • (y - c)) - v) hf hG
    ((hP.continuous.comp_continuousOn hΦc).sub continuousOn_const) (by
      intro y hy
      rcases le_or_gt ε (dist y c) with hfar | hnear
      · rw [hΦfar y hfar]
        have h1 := hPG y
        rw [dist_eq_norm] at h1
        calc ‖G y - (P y - v)‖ = ‖v - (P y - G y)‖ := by congr 1; abel
          _ ≤ ‖v‖ + ‖P y - G y‖ := norm_sub_le _ _
          _ ≤ 1 := by linarith
      · have hs := hΦnear y hy hnear
        set z := c + max (ε / dist y c) 1 • (y - c) with hz
        have h1 := hPG z
        rw [dist_eq_norm] at h1
        have h2 : ‖G y‖ < 1 / 10 := hεG y (by
          calc dist y (f 0) ≤ dist y c + dist c (f 0) := dist_triangle _ _ _
            _ < 2 * ε := by linarith)
        have h3 : ‖G z‖ < 1 / 10 := hεG z (by
          calc dist z (f 0) ≤ dist z c + dist c (f 0) := dist_triangle _ _ _
            _ < 2 * ε := by rw [mem_sphere.mp hs]; linarith)
        calc ‖G y - (P z - v)‖ = ‖G y + v - (P z - G z) - G z‖ := by congr 1; abel
          _ ≤ ‖G y + v - (P z - G z)‖ + ‖G z‖ := norm_sub_le _ _
          _ ≤ ‖G y + v‖ + ‖P z - G z‖ + ‖G z‖ := by gcongr; exact norm_sub_le _ _
          _ ≤ ‖G y‖ + ‖v‖ + ‖P z - G z‖ + ‖G z‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 1 := by linarith)
  -- but the perturbed map has no zero on the image
  rcases le_or_gt ε (dist y c) with hfar | hnear
  · rw [hΦfar y hfar] at hy0
    have h1 := hPG y
    rw [dist_eq_norm] at h1
    have h2 := hδS y ⟨hyK, hfar⟩
    have h3 : P y = v := sub_eq_zero.mp hy0
    have h4 : ‖G y‖ ≤ ‖P y - G y‖ + ‖P y‖ := by
      calc ‖G y‖ = ‖P y - (P y - G y)‖ := by congr 1; abel
        _ ≤ ‖P y‖ + ‖P y - G y‖ := norm_sub_le _ _
        _ = ‖P y - G y‖ + ‖P y‖ := add_comm _ _
    rw [h3] at h1 h4
    linarith
  · exact hvP ⟨_, hΦnear y hyK hnear, sub_eq_zero.mp hy0⟩

/-- **Invariance of domain** in a finite-dimensional real inner product space: a continuous
injective map into the same space sends open sets to open sets. -/
theorem isOpen_image_of_injOn {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContinuousOn f U)
    (hinj : InjOn f U) : IsOpen (f '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  have hmaps : MapsTo (fun z => x + r • z) (closedBall (0 : E) 1) U := by
    intro z hz
    apply hrU
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    have := mem_closedBall_zero_iff.mp hz
    nlinarith
  have h := mem_interior_image_closedBall (f := fun z => f (x + r • z))
    (hf.comp (by fun_prop : Continuous fun z : E => x + r • z).continuousOn hmaps) (by
      intro z hz w hw h
      exact smul_right_injective E hr.ne' (add_left_cancel (hinj (hmaps hz) (hmaps hw) h)))
  simp only [smul_zero, add_zero] at h
  refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp h) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨_, hmaps hz, rfl⟩

end InnerProduct

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Invariance of domain** between finite-dimensional real normed spaces of the same
dimension: the image of an open set under a continuous injective map is open. -/
theorem isOpen_image_of_injOn_of_finrank_eq (hdim : finrank ℝ E = finrank ℝ F) {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : ContinuousOn f U) (hinj : InjOn f U) : IsOpen (f '' U) := by
  let e₁ : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := toEuclidean
  let e₂ : F ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hdim])
  have hopen : IsOpen (e₁ '' U) := e₁.toHomeomorph.isOpenMap U hU
  have hcont : ContinuousOn (fun z => e₂ (f (e₁.symm z))) (e₁ '' U) := by
    refine e₂.continuous.comp_continuousOn (hf.comp e₁.symm.continuous.continuousOn ?_)
    rintro _ ⟨x, hx, rfl⟩
    simpa using hx
  have hinj' : InjOn (fun z => e₂ (f (e₁.symm z))) (e₁ '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    simp only [ContinuousLinearEquiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq] at h
    rw [hinj hx hy h]
  have h := isOpen_image_of_injOn hopen hcont hinj'
  have heq : f '' U = e₂.symm '' ((fun z => e₂ (f (e₁.symm z))) '' (e₁ '' U)) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and, ContinuousLinearEquiv.symm_apply_apply]
  rw [heq]
  exact e₂.symm.toHomeomorph.isOpenMap _ h

variable {N M H : Type*} [TopologicalSpace N] [TopologicalSpace M] [TopologicalSpace H]

/-- **Invariance of domain for manifolds.** Let `N` be locally homeomorphic to `E` and let `M` be
locally homeomorphic to a space `H` that is mapped into `F` by a continuous injective map `ι`
(the identity, the inclusion of a half-space or of a quadrant, a model with corners), where `E`
and `F` are finite-dimensional real normed spaces of the same dimension. Then every continuous
injective map `N → M` is open. -/
theorem isOpenMap_of_continuous_of_injective (hdim : finrank ℝ E = finrank ℝ F) {ι : H → F}
    (hι : Continuous ι) (hιinj : Function.Injective ι)
    (hN : ∀ p : N, ∃ φ : OpenPartialHomeomorph N E, p ∈ φ.source)
    (hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M H, q ∈ ψ.source)
    {g : N → M} (hg : Continuous g) (hinj : Function.Injective g) : IsOpenMap g := by
  intro W hW
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨φ, hφ⟩ := hN p
  obtain ⟨ψ, hψ⟩ := hM (g p)
  -- a small open neighbourhood of `p` that both charts see
  have hV : IsOpen (W ∩ φ.source ∩ g ⁻¹' ψ.source) :=
    (hW.inter φ.open_source).inter (ψ.open_source.preimage hg)
  have hVφ : W ∩ φ.source ∩ g ⁻¹' ψ.source ⊆ φ.source := fun x hx => hx.1.2
  have hpV : p ∈ W ∩ φ.source ∩ g ⁻¹' ψ.source := ⟨⟨hp, hφ⟩, hψ⟩
  have hU : IsOpen (φ '' (W ∩ φ.source ∩ g ⁻¹' ψ.source)) :=
    φ.isOpen_image_of_subset_source hV hVφ
  have hcont : ContinuousOn (fun z => ι (ψ (g (φ.symm z))))
      (φ '' (W ∩ φ.source ∩ g ⁻¹' ψ.source)) := by
    refine hι.comp_continuousOn (ψ.continuousOn.comp (hg.comp_continuousOn
      (φ.continuousOn_symm.mono ?_)) ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact φ.map_source (hVφ hx)
    · rintro _ ⟨x, hx, rfl⟩
      change g (φ.symm (φ x)) ∈ ψ.source
      rw [φ.left_inv (hVφ hx)]
      exact hx.2
  have hinj' : InjOn (fun z => ι (ψ (g (φ.symm z))))
      (φ '' (W ∩ φ.source ∩ g ⁻¹' ψ.source)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    simp only [φ.left_inv (hVφ hx), φ.left_inv (hVφ hy)] at h
    rw [hinj (ψ.injOn hx.2 hy.2 (hιinj h))]
  have h := isOpen_image_of_injOn_of_finrank_eq hdim hU hcont hinj'
  -- pull the open image back through the chart of `M`
  have h1 : ψ '' (g '' (W ∩ φ.source ∩ g ⁻¹' ψ.source)) =
      ι ⁻¹' ((fun z => ι (ψ (g (φ.symm z)))) '' (φ '' (W ∩ φ.source ∩ g ⁻¹' ψ.source))) := by
    ext y
    simp only [mem_image, exists_exists_and_eq_and, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [φ.left_inv (hVφ hx)]⟩
    · rintro ⟨x, hx, hxy⟩
      rw [φ.left_inv (hVφ hx)] at hxy
      exact ⟨x, hx, hιinj hxy⟩
  have h2 : IsOpen (ψ '' (g '' (W ∩ φ.source ∩ g ⁻¹' ψ.source))) := by
    rw [h1]
    exact h.preimage hι
  have h3 : g '' (W ∩ φ.source ∩ g ⁻¹' ψ.source) ⊆ ψ.source := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  have h4 : IsOpen (g '' (W ∩ φ.source ∩ g ⁻¹' ψ.source)) := by
    have := ψ.symm.isOpen_image_of_subset_source h2 (by
      rintro _ ⟨y, hy, rfl⟩
      exact ψ.map_source (h3 hy))
    have heq : ψ.symm '' (ψ '' (g '' (W ∩ φ.source ∩ g ⁻¹' ψ.source))) =
        g '' (W ∩ φ.source ∩ g ⁻¹' ψ.source) := by
      ext y
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        rwa [ψ.left_inv (h3 hx)]
      · intro hy
        exact ⟨ψ y, ⟨y, hy, rfl⟩, ψ.left_inv (h3 hy)⟩
    rwa [heq] at this
  exact Filter.mem_of_superset (h4.mem_nhds ⟨p, hpV, rfl⟩)
    (image_mono fun x hx => hx.1.1)

/-- An injective continuous map of the closed unit ball of `E` into a space locally homeomorphic
to a space `H` that is mapped into `F` by a continuous injective map (so: into a manifold of the
dimension of `E`, possibly with boundary or corners) sends the open unit ball onto an open
set. -/
theorem isOpen_image_ball_of_continuous_of_injective (hdim : finrank ℝ E = finrank ℝ F)
    {ι : H → F} (hι : Continuous ι) (hιinj : Function.Injective ι)
    (hM : ∀ q : M, ∃ ψ : OpenPartialHomeomorph M H, q ∈ ψ.source)
    {f : closedBall (0 : E) 1 → M} (hf : Continuous f) (hinj : Function.Injective f) :
    IsOpen (f '' {x | ‖(x : E)‖ < 1}) := by
  have hN : ∀ p : ball (0 : E) 1, ∃ φ : OpenPartialHomeomorph (ball (0 : E) 1) E,
      p ∈ φ.source := by
    intro p
    have : Nonempty (ball (0 : E) 1) := ⟨p⟩
    exact ⟨IsOpenEmbedding.toOpenPartialHomeomorph _ isOpen_ball.isOpenEmbedding_subtypeVal,
      by simp⟩
  have hg : Continuous fun x : ball (0 : E) 1 => f ⟨x, ball_subset_closedBall x.2⟩ :=
    hf.comp (by fun_prop)
  have hgi : Function.Injective fun x : ball (0 : E) 1 => f ⟨x, ball_subset_closedBall x.2⟩ :=
    fun x y h => Subtype.ext (congrArg (fun z : closedBall (0 : E) 1 => (z : E)) (hinj h))
  have h := (isOpenMap_of_continuous_of_injective hdim hι hιinj hN hM hg hgi).isOpen_range
  convert h using 1
  ext y
  simp only [mem_image, mem_ofPred_eq, Subtype.exists, mem_closedBall, dist_zero_right, mem_range,
    mem_ball]
  constructor
  · rintro ⟨x, hx, hx1, rfl⟩
    exact ⟨x, hx1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx.le, hx, rfl⟩

end Normed

end Brouwer
