import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NaturalDisc
import Canon.Lemmas.AdditionalLemmas.InstantonFloer.NaturalTubes
import Canon.Lemmas.AdditionalLemmas.NormalDiscs.Discs

/-!
# Straight discs form a bundle of planes

Discs over the points of a curve that are straight in charts are made into planes by a radial
squeeze of `ℂ` to a short disc.

## Main results

* `AdditionalLemmas.NormalDiscs.IsStraightFamily.isPlaneBundle`: the planes form a bundle.
* `AdditionalLemmas.NormalDiscs.IsStraightFamily.isNormalVector`: they leave the surface in normal
  directions.
* `AdditionalLemmas.NormalDiscs.IsStraightFamily.isStraightTube`: their unit circles and radii are in
  straight position.
-/

open Set Topology Filter InstantonFloer SingularInstanton
open scoped Manifold ContDiff

noncomputable section

namespace AdditionalLemmas.NormalDiscs

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (3 + 1)) W]

/-- The discs `D x` of radius `δ` over the points of the curve `C` are straight in charts around
these points. -/
def IsStraightFamily (S C : Set W) (D : W → ℂ → W) (δ : ℝ) : Prop :=
  ∀ x ∈ C, ∃ κ, IsStraight S C D δ κ ∧ ∀ᶠ y in 𝓝 x, y ∈ C → ∀ z : ℂ, ‖z‖ < δ → D y z ∈ κ.source

/-- The point of the half-space with first coordinate `s` on the curve. -/
def axisPoint (s : ℝ) : EuclideanHalfSpace (3 + 1) :=
  (𝓡∂ (3 + 1)).symm (s • EuclideanSpace.single 0 1)

/-- It depends continuously on the coordinate. -/
theorem continuous_axisPoint : Continuous axisPoint :=
  (𝓡∂ (3 + 1)).continuous_symm.comp (by fun_prop)

variable {S C : Set W} {D : W → ℂ → W} {δ : ℝ}
  {κ : OpenPartialHomeomorph W (EuclideanHalfSpace (3 + 1))}

/-- A point of the curve is determined by its first coordinate. -/
theorem IsStraight.eq_axisPoint (h : IsStraight S C D δ κ) {x : W} (hx : x ∈ κ.source)
    (hxC : x ∈ C) : κ x = axisPoint ((κ x).1 0) := by
  obtain ⟨h1, h2, h3⟩ := (h.mem_curve x hx).1 hxC
  have h4 : (κ x).1 = (κ x).1 0 • EuclideanSpace.single 0 1 := by
    ext i
    fin_cases i <;> simp [h1, h2, h3]
  exact ((𝓡∂ (3 + 1)).left_inv _).symm.trans (congrArg (𝓡∂ (3 + 1)).symm h4)

/-- The centre of a disc, computed from one of its points. -/
theorem IsStraight.foot_eq (h : IsStraight S C D δ κ) {x : W} (hx : x ∈ C) {z : ℂ} (hz : ‖z‖ < δ)
    (hD : D x z ∈ κ.source) : x = κ.symm (axisPoint ((κ (D x z)).1 0)) := by
  obtain ⟨ε, -, h1⟩ := h.apply_disc x hx
  obtain ⟨h2, h3, -⟩ := h1 z hz hD
  rw [h3, ← h.eq_axisPoint h2 hx, κ.left_inv h2]

/-- Discs over different points are disjoint. -/
theorem IsStraightFamily.foot_unique (h : IsStraightFamily S C D δ) {x x' : W} (hx : x ∈ C)
    (hx' : x' ∈ C) {z z' : ℂ} (hz : ‖z‖ < δ) (hz' : ‖z'‖ < δ) (he : D x z = D x' z') : x = x' := by
  obtain ⟨κ, hκ, h1⟩ := h x hx
  have h2 := h1.self_of_nhds hx z hz
  rw [hκ.foot_eq hx hz h2, hκ.foot_eq hx' hz' (he ▸ h2), he]

/-- The discs meet the surface at their centres only. -/
theorem IsStraightFamily.mem_surface_iff (h : IsStraightFamily S C D δ) {x : W} (hx : x ∈ C) {z : ℂ}
    (hz : ‖z‖ < δ) : D x z ∈ S ↔ z = 0 := by
  obtain ⟨κ, hκ, h1⟩ := h x hx
  obtain ⟨ε, hε, h2⟩ := hκ.apply_disc x hx
  have h3 := h1.self_of_nhds hx z hz
  obtain ⟨-, -, -, h4, h5⟩ := h2 z hz h3
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  rw [hκ.mem_surface _ h3, h4, h5, mul_eq_zero, or_iff_right hε0, Complex.ext_iff]
  rfl

/-- The radial squeeze commutes with the reflection in the real axis. -/
theorem radialSqueeze_conj (M : ℝ) (z : ℂ) :
    radialSqueeze M (starRingEnd ℂ z) = starRingEnd ℂ (radialSqueeze M z) := by
  simp [radialSqueeze]

/-- The point with coordinates `s` along the curve and `w` in the disc. -/
def discPoint (p : ℝ × ℂ) : EuclideanHalfSpace (3 + 1) :=
  (𝓡∂ (3 + 1)).symm (p.1 • EuclideanSpace.single 0 1 +
    (p.2.re • EuclideanSpace.single 2 1 + p.2.im • EuclideanSpace.single 3 1))

/-- It depends continuously on the coordinates. -/
theorem continuous_discPoint : Continuous discPoint :=
  (𝓡∂ (3 + 1)).continuous_symm.comp (by fun_prop)

/-- Its coordinates in `ℝ⁴`. -/
theorem val_discPoint {p : ℝ × ℂ} (hp : 0 ≤ p.1) :
    (discPoint p).1 = p.1 • EuclideanSpace.single 0 1 +
      (p.2.re • EuclideanSpace.single 2 1 + p.2.im • EuclideanSpace.single 3 1) := by
  refine (𝓡∂ (3 + 1)).right_inv ?_
  rw [range_modelWithCornersEuclideanHalfSpace]
  simpa using hp

/-- A point with vanishing second coordinate is of this form. -/
theorem eq_discPoint {q : EuclideanHalfSpace (3 + 1)} (h1 : q.1 1 = 0) :
    q = discPoint (q.1 0, ⟨q.1 2, q.1 3⟩) := by
  refine ((𝓡∂ (3 + 1)).left_inv q).symm.trans (congrArg (𝓡∂ (3 + 1)).symm ?_)
  show q.1 = _
  ext i
  fin_cases i <;> simp [h1]

/-- **Straight discs form a bundle of planes.** -/
theorem IsStraightFamily.isPlaneBundle {M : ℝ} (hM : 0 < M) (h : IsStraightFamily S C D M⁻¹) :
    IsPlaneBundle fun p : C × ℂ => D p.1 (radialSqueeze M p.2) := by
  have hσ (z : ℂ) : ‖radialSqueeze M z‖ < M⁻¹ := norm_radialSqueeze_lt hM z
  constructor
  · let π : range (fun p : C × ℂ => D p.1 (radialSqueeze M p.2)) → C := fun y => y.2.choose.1
    have hπ' (y) : D (π y) (radialSqueeze M y.2.choose.2) = y := y.2.choose_spec
    have hπ (p : C × ℂ) (hy) : π ⟨D p.1 (radialSqueeze M p.2), hy⟩ = p.1 :=
      Subtype.ext (h.foot_unique (π _).2 p.1.2 (hσ _) (hσ _) (hπ' _))
    refine ⟨π, continuous_iff_continuousAt.2 ?_, fun p => hπ p _⟩
    rintro ⟨_, ⟨x, z⟩, rfl⟩
    obtain ⟨κ, hκ, h1⟩ := h x x.2
    have h2 : D x (radialSqueeze M z) ∈ κ.source := h1.self_of_nhds x.2 _ (hσ z)
    have h3 := hκ.foot_eq x.2 (hσ z) h2
    have h4 : κ x = axisPoint ((κ (D x (radialSqueeze M z))).1 0) := by
      obtain ⟨ε, -, h4⟩ := hκ.apply_disc x x.2
      obtain ⟨h5, h6, -⟩ := h4 _ (hσ z) h2
      rw [h6, ← hκ.eq_axisPoint h5 x.2]
    have h5 : (x : W) ∈ κ.source := by
      obtain ⟨ε, -, h4⟩ := hκ.apply_disc x x.2
      exact (h4 _ (hσ z) h2).1
    refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
    have hg : ContinuousAt (fun y : range (fun p : C × ℂ => D p.1 (radialSqueeze M p.2)) =>
        κ.symm (axisPoint ((κ y).1 0))) ⟨_, ⟨x, z⟩, rfl⟩ := by
      refine ContinuousAt.comp (g := κ.symm) ?_ ?_
      · show ContinuousAt κ.symm (axisPoint ((κ (D x (radialSqueeze M z))).1 0))
        rw [← h4]
        exact κ.continuousAt_symm (κ.map_source h5)
      · exact continuous_axisPoint.continuousAt.comp
          (((EuclideanSpace.proj (0 : Fin (3 + 1)) :
            EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).continuous.comp
              continuous_subtype_val).continuousAt.comp
              ((κ.continuousAt h2).comp_of_eq continuous_subtype_val.continuousAt rfl))
    refine hg.congr ?_
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (κ.open_source.mem_nhds h2)] with y hy
    have h6 := hκ.foot_eq (π y).2 (hσ y.2.choose.2) (by rw [hπ']; exact hy)
    rw [hπ'] at h6
    exact h6.symm
  · intro x
    obtain ⟨κ, hκ, h1⟩ := h x x.2
    let U : Set C := {y | ∀ z, ‖z‖ < M⁻¹ → D y z ∈ κ.source}
    have hU : U ∈ 𝓝 x := by
      filter_upwards [continuous_subtype_val.continuousAt.eventually h1] with y hy using hy y.2
    -- the discs in the chart
    have hp (y : U) (w : ℂ) (hw : ‖w‖ < M⁻¹) {ε : ℝ} (h3 : (κ (D y w)).1 0 = (κ y).1 0 ∧
        (κ (D y w)).1 1 = 0 ∧ (κ (D y w)).1 2 = w.re ∧ (κ (D y w)).1 3 = ε * w.im) :
        discPoint ((κ y).1 0, ⟨w.re, ε * w.im⟩) ∈ κ.target ∧
          κ.symm (discPoint ((κ y).1 0, ⟨w.re, ε * w.im⟩)) = D y w := by
      have h2 : D y w ∈ κ.source := y.2 w hw
      have h4 : κ (D y w) = discPoint ((κ y).1 0, ⟨w.re, ε * w.im⟩) := by
        rw [eq_discPoint h3.2.1, h3.1, h3.2.2.1, h3.2.2.2]
      rw [← h4]
      exact ⟨κ.map_source h2, κ.left_inv h2⟩
    have hc (y : U) : (∀ z, discPoint ((κ y).1 0, radialSqueeze M z) ∈ κ.target ∧
          κ.symm (discPoint ((κ y).1 0, radialSqueeze M z)) = D y (radialSqueeze M z)) ∨
        ∀ z, discPoint ((κ y).1 0, radialSqueeze M z) ∈ κ.target ∧
          κ.symm (discPoint ((κ y).1 0, radialSqueeze M z)) =
            D y (radialSqueeze M (starRingEnd ℂ z)) := by
      obtain ⟨ε, hε, h2⟩ := hκ.apply_disc y y.1.2
      rcases hε with rfl | rfl
      · refine .inl fun z => ?_
        have h3 := hp y _ (hσ z) (h2 _ (hσ z) (y.2 _ (hσ z))).2
        rwa [one_mul] at h3
      · refine .inr fun z => ?_
        have h3 := hp y _ (hσ (starRingEnd ℂ z)) (h2 _ (hσ _) (y.2 _ (hσ _))).2
        rw [radialSqueeze_conj] at h3 ⊢
        simpa using h3
    refine ⟨U, hU, fun p => κ.symm (discPoint ((κ p.1).1 0, radialSqueeze M p.2)), ?_, fun y =>
      (hc y).imp (fun h z => (h z).2) fun h z => (h z).2⟩
    have hs (y : U) : (y : W) ∈ κ.source := by
      obtain ⟨ε, -, h2⟩ := hκ.apply_disc y y.1.2
      exact (h2 0 (by simpa using hM) (y.2 0 (by simpa using hM))).1
    have hval : IsEmbedding fun y : U => (⟨y, hs y⟩ : κ.source) :=
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).codRestrict κ.source hs
    have hκU : IsEmbedding fun y : U => κ y :=
      IsEmbedding.subtypeVal.comp (κ.toHomeomorphSourceTarget.isEmbedding.comp hval)
    have hcoord : Continuous fun q : EuclideanHalfSpace (3 + 1) => q.1 0 :=
      (EuclideanSpace.proj (0 : Fin (3 + 1)) :
        EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
    have h0 : IsEmbedding fun y : U => (κ y).1 0 := by
      refine IsEmbedding.of_comp (hcoord.comp hκU.continuous) continuous_axisPoint ?_
      have h2 : axisPoint ∘ (fun y : U => (κ y).1 0) = fun y : U => κ y :=
        funext fun y => (hκ.eq_axisPoint (hs y) y.1.2).symm
      rwa [h2]
    have hG : IsEmbedding fun p : U × ℂ => discPoint ((κ p.1).1 0, radialSqueeze M p.2) := by
      let g : EuclideanHalfSpace (3 + 1) → ℝ × ℂ := fun q => (q.1 0, q.1 2 + q.1 3 * Complex.I)
      have hg : Continuous g := by
        have hq (i : Fin (3 + 1)) : Continuous fun q : EuclideanHalfSpace (3 + 1) => q.1 i :=
          (EuclideanSpace.proj i :
            EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ).continuous.comp continuous_subtype_val
        exact (hq 0).prodMk ((Complex.continuous_ofReal.comp (hq 2)).add
          ((Complex.continuous_ofReal.comp (hq 3)).mul continuous_const))
      refine IsEmbedding.of_comp (continuous_discPoint.comp
        ((h0.continuous.comp continuous_fst).prodMk
          ((contDiff_radialSqueeze M).continuous.comp continuous_snd))) hg ?_
      have h2 : g ∘ (fun p : U × ℂ => discPoint ((κ p.1).1 0, radialSqueeze M p.2)) =
          Prod.map (fun y : U => (κ y).1 0) (radialSqueeze M) := by
        funext p
        have h3 := val_discPoint (p := ((κ p.1).1 0, radialSqueeze M p.2)) (κ p.1).2
        refine Prod.ext ?_ (Complex.ext ?_ ?_)
        · simp [g, h3]
        · simp [g, h3]
        · simp [g, h3]
      rw [h2]
      exact h0.prodMap (isEmbedding_radialSqueeze hM)
    exact IsEmbedding.subtypeVal.comp (κ.toHomeomorphSourceTarget.symm.isEmbedding.comp
      (hG.codRestrict κ.target fun p => (hc p.1).elim (fun h => (h p.2).1) fun h => (h p.2).1))

/-- The radius of the circle to which the unit circle is squeezed. -/
def squeezedRadius (M : ℝ) : ℝ := (√(1 + M ^ 2))⁻¹

/-- It is positive. -/
theorem squeezedRadius_pos (M : ℝ) : 0 < squeezedRadius M := by
  unfold squeezedRadius
  positivity

/-- Its square. -/
theorem sq_squeezedRadius (M : ℝ) : squeezedRadius M ^ 2 = (1 + M ^ 2)⁻¹ := by
  rw [squeezedRadius, inv_pow, Real.sq_sqrt (by positivity)]

/-- The radial squeeze is a dilation on the unit circle. -/
theorem radialSqueeze_of_norm_eq_one {M : ℝ} {z : ℂ} (hz : ‖z‖ = 1) :
    radialSqueeze M z = squeezedRadius M • z := by
  rw [radialSqueeze, hz, one_pow, mul_one, squeezedRadius]

/-- It maps the unit interval to the interval of this length. -/
theorem exists_radialSqueeze_ofReal {M t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ squeezedRadius M ∧ radialSqueeze M t = s := by
  refine ⟨(√(1 + M ^ 2 * t ^ 2))⁻¹ * t, mul_nonneg (by positivity) ht.1, ?_, ?_⟩
  · refine (sq_le_sq₀ (mul_nonneg (by positivity) ht.1) (squeezedRadius_pos M).le).1 ?_
    rw [sq_squeezedRadius, mul_pow, inv_pow, Real.sq_sqrt (by positivity), inv_mul_eq_div,
      ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [ht.1, ht.2, sq_nonneg M]
  · rw [radialSqueeze, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp

/-- The points of that interval are values on the unit interval. -/
theorem exists_ofReal_radialSqueeze {M s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ squeezedRadius M) :
    ∃ t ∈ Icc (0 : ℝ) 1, radialSqueeze M t = s := by
  have h1 : s ^ 2 * (1 + M ^ 2) ≤ 1 := by
    have := pow_le_pow_left₀ hs hs1 2
    rwa [sq_squeezedRadius, ← one_div, le_div_iff₀ (by positivity)] at this
  have h2 : 0 < 1 - M ^ 2 * s ^ 2 := by
    rcases hs.eq_or_lt with rfl | hs
    · simp
    · linarith [pow_pos hs 2]
  refine ⟨(√(1 - M ^ 2 * s ^ 2))⁻¹ * s, ⟨mul_nonneg (by positivity) hs, ?_⟩, ?_⟩
  · rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 h2), mul_one]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · have h3 : 1 + M ^ 2 * ((√(1 - M ^ 2 * s ^ 2))⁻¹ * s) ^ 2 = (1 - M ^ 2 * s ^ 2)⁻¹ := by
      rw [mul_pow, inv_pow, Real.sq_sqrt h2.le]
      field_simp
      ring
    rw [radialSqueeze, Complex.norm_real, Real.norm_eq_abs, sq_abs, h3, Real.sqrt_inv, inv_inv,
      Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel_left₀ (Real.sqrt_pos.2 h2).ne']

/-- The dilation of the last two of three coordinates. -/
def dilate {r : ℝ} (hr : r ≠ 0) : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun x := !₂[x 0, r * x 1, r * x 2]
  invFun x := !₂[x 0, r⁻¹ * x 1, r⁻¹ * x 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp [hr]
  right_inv x := by
    ext i
    fin_cases i <;> simp [hr]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The dilation is smooth. -/
theorem contDiff_dilate {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ ∞ (dilate hr) := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact contDiff_const.mul (contDiff_coord 1)
  · exact contDiff_const.mul (contDiff_coord 2)

/-- Its inverse is smooth. -/
theorem contDiff_dilate_symm {r : ℝ} (hr : r ≠ 0) : ContDiff ℝ ∞ (dilate hr).symm := by
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact contDiff_coord 0
  · exact contDiff_const.mul (contDiff_coord 1)
  · exact contDiff_const.mul (contDiff_coord 2)

/-- The differential of a squeezed disc at its centre. -/
theorem hasMFDerivAt_squeeze {x : W} {A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1))}
    (hA : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (D x) 0 A) (M : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (fun z => D x (radialSqueeze M z)) 0 A := by
  have k : ∀ z, z = 0 → HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (D x) z A := by
    rintro _ rfl
    exact hA
  have h1 : HasFDerivAt (radialSqueeze M) (ContinuousLinearMap.id ℝ ℂ) 0 := by
    rw [← fderiv_radialSqueeze_zero M]
    exact ((contDiff_radialSqueeze M).differentiable (by simp) 0).hasFDerivAt
  exact (k _ (radialSqueeze_zero M)).comp 0 h1.hasMFDerivAt

/-- Straight discs leave the surface in normal directions. -/
theorem IsStraightFamily.isNormalVector (hδ : 0 < δ) (h : IsStraightFamily S C D δ) {x : W}
    (hx : x ∈ C) (hD : D x 0 = x) {A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (3 + 1))}
    (hA : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ (3 + 1)) (D x) 0 A) {z : ℂ} (hz : z ≠ 0) :
    IsNormalVector (𝓡∂ (3 + 1)) S x (A z) := by
  obtain ⟨κ, hκ, h1⟩ := h x hx
  obtain ⟨ε, hε, h2⟩ := hκ.apply_disc x hx
  have hxκ : x ∈ κ.source := (h2 0 (by simpa using hδ) (h1.self_of_nhds hx 0 (by simpa using hδ))).1
  let L : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj 2).prod (EuclideanSpace.proj 3)
  have hg : MDifferentiableAt (𝓡∂ (3 + 1)) 𝓘(ℝ, ℝ × ℝ) (fun y => L (κ y).1) x := by
    refine L.mdifferentiableAt.comp x ((𝓡∂ (3 + 1)).mdifferentiableAt.comp x ?_)
    exact ((contMDiffOn_of_mem_maximalAtlas hκ.mem_maximalAtlas).contMDiffAt
      (κ.open_source.mem_nhds hxκ)).mdifferentiableAt (by simp)
  refine isNormalVector_of_mfderiv_ne_zero hg ?_ ?_
  · have hx0 : L (κ x).1 = 0 := Prod.mk_eq_zero.2 ((hκ.mem_curve x hxκ).1 hx).2
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (κ.open_source.mem_nhds hxκ)]
      with y hy hyκ
    rw [hx0]
    exact Prod.mk_eq_zero.2 ((hκ.mem_surface y hyκ).1 hy)
  · let G : EuclideanSpace ℝ (Fin (3 + 1)) →L[ℝ] ℝ × ℝ :=
      mfderiv (𝓡∂ (3 + 1)) 𝓘(ℝ, ℝ × ℝ) (fun y => L (κ y).1) x
    have k : ∀ y, y = x → HasMFDerivAt (𝓡∂ (3 + 1)) 𝓘(ℝ, ℝ × ℝ) (fun y => L (κ y).1) y G := by
      rintro _ rfl
      exact hg.hasMFDerivAt
    have h3 : HasFDerivAt (fun z => L (κ (D x z)).1) (G.comp A) 0 :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((k _ hD).comp 0 hA)
    let B : ℂ →L[ℝ] ℝ × ℝ := Complex.reCLM.prod (ε • Complex.imCLM)
    have h4 : HasFDerivAt (fun z => L (κ (D x z)).1) B 0 := by
      refine B.hasFDerivAt.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hδ] with w hw
      have hw : ‖w‖ < δ := mem_ball_zero_iff.1 hw
      exact Prod.ext (h2 w hw (h1.self_of_nhds hx w hw)).2.2.2.1
        (h2 w hw (h1.self_of_nhds hx w hw)).2.2.2.2
    have h5 : G (A z) = B z := DFunLike.congr_fun (h3.unique h4) z
    intro h0
    have h6 : B z = 0 := h5.symm.trans h0
    have h7 : z.re = 0 := congrArg Prod.fst h6
    have h8 : ε * z.im = 0 := congrArg Prod.snd h6
    have h9 : z.im = 0 := by rcases hε with rfl | rfl <;> simpa using h8
    exact hz (Complex.ext h7 h9)

variable [IsManifold (𝓡∂ (3 + 1)) ∞ W]

/-- The unit circles and the radii of a straight family of discs are in straight position. -/
theorem IsStraightFamily.isStraightTube {M : ℝ} (hM : 0 < M) (h : IsStraightFamily S C D M⁻¹) :
    IsStraightTube S ((fun p : C × ℂ => D p.1 (radialSqueeze M p.2)) '' (univ ×ˢ Metric.sphere 0 1))
      ((fun p : C × ℂ => D p.1 (radialSqueeze M p.2)) ''
        (univ ×ˢ (Complex.ofReal '' Icc 0 1))) := by
  have hσ (z : ℂ) : ‖radialSqueeze M z‖ < M⁻¹ := norm_radialSqueeze_lt hM z
  have hr := squeezedRadius_pos M
  intro y₀ hy₀
  obtain ⟨x, z, rfl⟩ : ∃ (x : C) (z : ℂ), D x (radialSqueeze M z) = y₀ := by
    rcases hy₀ with ⟨p, -, hp⟩ | ⟨p, -, hp⟩ <;> exact ⟨p.1, p.2, hp⟩
  obtain ⟨κ, hκ, h1⟩ := h x x.2
  obtain ⟨ψ, hψ, hs, hc⟩ := exists_chart_side hκ.mem_maximalAtlas
    (dilate (inv_ne_zero hr.ne')).toOpenPartialHomeomorph (contDiff_dilate _).contDiffOn
    (contDiff_dilate_symm _).contDiffOn
  have c1 (y) : (ψ y).1 1 = (κ y).1 1 := (hc y).2 0
  have c2 (y) : (ψ y).1 2 = (squeezedRadius M)⁻¹ * (κ y).1 2 := (hc y).2 1
  have c3 (y) : (ψ y).1 3 = (squeezedRadius M)⁻¹ * (κ y).1 3 := (hc y).2 2
  refine ⟨ψ, hψ, (hs _).2 ⟨h1.self_of_nhds x.2 _ (hσ z), mem_univ _⟩, fun y hy => ?_⟩
  have hyκ : y ∈ κ.source := ((hs y).1 hy).1
  rw [c1, c2, c3, hκ.mem_surface y hyκ]
  have hrM : squeezedRadius M ^ 2 < M⁻¹ ^ 2 := by
    rw [sq_squeezedRadius, inv_pow]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  -- the points of the disc bundle in the chart
  have hfwd (x' : C) (w : ℂ) (hw : ‖w‖ < M⁻¹) (hy' : D x' w = y) : (κ y).1 1 = 0 ∧
      (κ y).1 2 = w.re ∧ (κ y).1 3 ^ 2 = w.im ^ 2 := by
    obtain ⟨ε, hε, h2⟩ := hκ.apply_disc x' x'.2
    obtain ⟨-, -, h3, h4, h5⟩ := h2 w hw (hy' ▸ hyκ)
    rw [hy'] at h3 h4 h5
    refine ⟨h3, h4, ?_⟩
    rw [h5]
    rcases hε with rfl | rfl <;> ring
  have hbwd (h3 : (κ y).1 1 = 0) (h4 : (κ y).1 2 ^ 2 + (κ y).1 3 ^ 2 ≤ squeezedRadius M ^ 2) :
      ∃ (x' : C) (w : ℂ), ‖w‖ < M⁻¹ ∧ D x' w = y := by
    obtain ⟨x', hx', w, hw⟩ := hκ.exists_disc y hyκ h3 (h4.trans_lt hrM)
    exact ⟨⟨x', hx'⟩, w, hw⟩
  have hr1 : (squeezedRadius M)⁻¹ ^ 2 * squeezedRadius M ^ 2 = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  refine ⟨by simp [hr.ne'], ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨x', z'⟩, ⟨-, hz'⟩, hy'⟩
    obtain ⟨h3, h4, h5⟩ := hfwd x' _ (hσ z') hy'
    have hz : ‖z'‖ = 1 := mem_sphere_zero_iff_norm.1 hz'
    have hz2 : z'.re * z'.re + z'.im * z'.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
    rw [radialSqueeze_of_norm_eq_one hz, Complex.smul_re, smul_eq_mul] at h4
    rw [radialSqueeze_of_norm_eq_one hz, Complex.smul_im, smul_eq_mul] at h5
    refine ⟨h3, ?_⟩
    rw [mul_pow, mul_pow, h4, h5]
    linear_combination (z'.re * z'.re + z'.im * z'.im) * hr1 + hz2
  · rintro ⟨h3, h4⟩
    have h5 : (κ y).1 2 ^ 2 + (κ y).1 3 ^ 2 = squeezedRadius M ^ 2 := by
      linear_combination squeezedRadius M ^ 2 * h4 - ((κ y).1 2 ^ 2 + (κ y).1 3 ^ 2) * hr1
    obtain ⟨x', w, hw, hy'⟩ := hbwd h3 h5.le
    obtain ⟨-, h6, h7⟩ := hfwd x' w hw hy'
    have hw2 : ‖w‖ = squeezedRadius M := by
      refine (sq_eq_sq₀ (norm_nonneg _) hr.le).1 ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← h5, h7, h6]
      ring
    have hz : ‖(squeezedRadius M)⁻¹ • w‖ = 1 := by
      rw [norm_smul, hw2, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    refine ⟨⟨x', (squeezedRadius M)⁻¹ • w⟩, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 hz⟩, ?_⟩
    show D x' (radialSqueeze M ((squeezedRadius M)⁻¹ • w)) = y
    rw [radialSqueeze_of_norm_eq_one hz, smul_inv_smul₀ hr.ne', hy']
  · rintro ⟨⟨x', _⟩, ⟨-, t, ht, rfl⟩, hy'⟩
    obtain ⟨h3, h4, h5⟩ := hfwd x' _ (hσ t) hy'
    obtain ⟨s, hs0, hs1, hs2⟩ := exists_radialSqueeze_ofReal (M := M) ht
    rw [hs2, Complex.ofReal_re] at h4
    rw [hs2, Complex.ofReal_im] at h5
    have h6 : (κ y).1 3 = 0 := by simpa using h5
    rw [h4, h6]
    refine ⟨h3, mul_zero _, by positivity, ?_⟩
    rwa [inv_mul_le_iff₀ hr, mul_one]
  · rintro ⟨h3, h4, h5, h6⟩
    have h4 : (κ y).1 3 = 0 := by simpa [hr.ne'] using h4
    have h5 : 0 ≤ (κ y).1 2 := by
      have := mul_nonneg hr.le h5
      rwa [mul_inv_cancel_left₀ hr.ne'] at this
    rw [inv_mul_le_iff₀ hr, mul_one] at h6
    obtain ⟨x', w, hw, hy'⟩ := hbwd h3 (by rw [h4]; nlinarith)
    obtain ⟨-, h7, h8⟩ := hfwd x' w hw hy'
    obtain ⟨t, ht, hts⟩ := exists_ofReal_radialSqueeze (M := M) h5 h6
    refine ⟨⟨x', t⟩, ⟨mem_univ _, t, ht, rfl⟩, ?_⟩
    show D x' (radialSqueeze M t) = y
    have h9 : w.im = 0 := by simpa [h4] using h8.symm
    rw [hts, h7]
    exact (congrArg (D x') (Complex.ext (by simp) (by simp [h9]))).trans hy'

end AdditionalLemmas.NormalDiscs
