import Canon.Lemmas.Homfly.FramedSkein.Spanning.DiagramSwitch

/-!
# Changing one double point of a diagram inside a small disc

`Goldman.IsDiagram.exists_switch` changes the order at one double point of a diagram on a surface:
the difference of the two links is a multiple of a link over a diagram with fewer double points.
Here the smoothing is made inside any given neighbourhood of the double point, and outside it the
new diagram consists of pieces of the old one, run in the same direction.

## Main results

* `ComparisonTheorems.AnnulusClosure.exists_crossingChart_subset`: small charts at a double point.
* `ComparisonTheorems.AnnulusClosure.exists_switch_off`: the change of one double point.
-/

open Set Function Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComparisonTheorems.AnnulusClosure

open Goldman Skein Homfly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold J ∞ F]
  {n : ℕ} {γ : Fin n → ℝ → F} {o : Manifold.Orientation J F}
  {i₁ i₂ : Fin n} {t₁ t₂ σ a : ℝ} {Γ : EuclideanSpace ℝ (Fin 2) → F}

/-- The plane squeezed into the square of half the side `5 c`. -/
def squeezePlane (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun k => c * Skein.Homotopy.squashLine (q k)

/-- The coordinates of a point of the squeezed plane. -/
@[simp] theorem squeezePlane_apply (c : ℝ) (q : EuclideanSpace ℝ (Fin 2)) (k : Fin 2) :
    squeezePlane c q k = c * Skein.Homotopy.squashLine (q k) :=
  rfl

/-- In the middle the plane is scaled. -/
theorem squeezePlane_of_abs_le (c : ℝ) {q : EuclideanSpace ℝ (Fin 2)} (hq : ∀ k, |q k| ≤ 4) :
    squeezePlane c q = !₂[c * q 0, c * q 1] := by
  ext k
  fin_cases k <;> simp [Skein.Homotopy.squashLine_of_abs_le (hq _)]

/-- The plane is squeezed smoothly. -/
theorem contDiff_squeezePlane (c : ℝ) : ContDiff ℝ ∞ (squeezePlane c) := by
  rw [contDiff_euclidean]
  exact fun k => contDiff_const.mul
    (Skein.Homotopy.contDiff_squashLine.comp (contDiff_euclidean.1 contDiff_id k))

/-- The squeezed plane keeps its orientation. -/
theorem det_fderiv_squeezePlane {c : ℝ} (hc : 0 < c) (q : EuclideanSpace ℝ (Fin 2)) :
    0 < (fderiv ℝ (squeezePlane c) q).det := by
  have h : ∀ (v : EuclideanSpace ℝ (Fin 2)) (k : Fin 2), fderiv ℝ (squeezePlane c) q v k =
      c * deriv Skein.Homotopy.squashLine (q k) * v k := fun v k => by
    have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
      ((contDiff_squeezePlane c).differentiable (by simp) q).hasFDerivAt.hasFDerivWithinAt
      k).hasFDerivAt Filter.univ_mem
    have hl : HasDerivAt (fun t => c * Skein.Homotopy.squashLine t)
        (c * deriv Skein.Homotopy.squashLine (q k)) (q k) :=
      ((Skein.Homotopy.contDiff_squashLine.differentiable (by simp) (q k)).hasDerivAt).const_mul c
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y k)
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) q :=
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
    have h2 := hl.comp_hasFDerivAt q hp
    have h3 := h1.unique h2
    simpa [mul_comm] using congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L v) h3
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  have h0 := Skein.Homotopy.deriv_squashLine_pos (q 0)
  have h1 := Skein.Homotopy.deriv_squashLine_pos (q 1)
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, h]
  simp
  positivity

/-- **Small charts at a double point.**  A chart at a double point can be replaced by one with
values in a given neighbourhood. -/
theorem exists_crossingChart_subset (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a Γ) {V : Set F}
    (hV : V ∈ 𝓝 (γ i₁ t₁)) :
    ∃ a' Γ', IsCrossingChart o γ i₁ t₁ i₂ t₂ σ a' Γ' ∧ range Γ' ⊆ V := by
  have h0 : Γ 0 = γ i₁ t₁ := by
    have h := hΓ.axis_fst 0 (by norm_num)
    rw [mul_zero, add_zero] at h
    rw [h]
    congr 1
    ext k
    fin_cases k <;> simp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hΓ.contMDiff.continuous.continuousAt.preimage_mem_nhds (h0 ▸ hV) :
      Γ ⁻¹' V ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 2)))
  set c := min (ε / 10) 1 with hc
  have hcpos : 0 < c := lt_min (by positivity) one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hle : ∀ {x : ℝ}, |x| ≤ 4 → |c * x| ≤ 4 := fun hx => by
    rw [abs_mul, abs_of_pos hcpos]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc1).trans hx
  have hac : a * c ≤ a := mul_le_of_le_one_right hΓ.pos.le hc1
  have h5 : ∀ {d : ℝ}, |d| ≤ 5 * (a * c) → |d| ≤ 5 * a := fun hd => hd.trans (by linarith)
  have hS := contDiff_squeezePlane c
  refine ⟨a * c, Γ ∘ squeezePlane c, ⟨hΓ.contMDiff.comp hS.contMDiff, fun q q' hqq => ?_,
    fun q => Manifold.Orientation.PreservesAt.comp (hΓ.preserves _)
      (Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (det_fderiv_squeezePlane hcpos q))
      (hΓ.contMDiff.mdifferentiableAt (by simp)) (hS.contMDiff.mdifferentiableAt (by simp)),
    mul_pos hΓ.pos hcpos, by linarith [hΓ.small], hΓ.abs_sign, fun x hx => ?_, fun y hy => ?_,
    fun j s q hq hjs => ?_, fun d d' hd hd' => hΓ.windows d d' (h5 hd) (h5 hd'),
    fun d j s hd => hΓ.only_fst d j s (h5 hd), fun d j s hd => hΓ.only_snd d j s (h5 hd)⟩, ?_⟩
  · ext k
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p k) (hΓ.injective hqq)
    exact Skein.Homotopy.injective_squashLine (mul_left_cancel₀ hcpos.ne' h)
  · rw [mul_assoc, hΓ.axis_fst _ (hle hx), comp_apply, squeezePlane_of_abs_le]
    · simp
    · intro k; fin_cases k <;> simp [hx]
  · rw [show σ * (a * c) * y = σ * a * (c * y) by ring, hΓ.axis_snd _ (hle hy), comp_apply,
      squeezePlane_of_abs_le]
    · simp
    · intro k; fin_cases k <;> simp [hy]
  · rw [comp_apply, squeezePlane_of_abs_le c hq] at hjs
    rcases hΓ.box j s _ (fun k => by fin_cases k <;> simpa using hle (hq _)) hjs with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨by simpa [hcpos.ne'] using h1, by simpa [mul_assoc] using h2⟩
    · exact Or.inr ⟨by simpa [hcpos.ne'] using h1, by simpa [mul_assoc] using h2⟩
  · rintro _ ⟨q, rfl⟩
    refine hball ?_
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' hε,
      Fin.sum_univ_two]
    have hk : ∀ k, ‖squeezePlane c q k‖ ^ 2 < (ε / 2) ^ 2 := fun k => by
      rw [Real.norm_eq_abs, squeezePlane_apply, abs_mul, abs_of_pos hcpos]
      refine pow_lt_pow_left₀ ?_ (by positivity) (by norm_num)
      have h1 := Skein.Homotopy.abs_squashLine_lt (q k)
      have h2 : c ≤ ε / 10 := min_le_left _ _
      nlinarith [abs_nonneg (Skein.Homotopy.squashLine (q k))]
    nlinarith [hk 0, hk 1]

/-- The curve `c` runs near the parameter `s` along a curve of the system `γ`, in the same
direction. -/
def RunsOn (γ : Fin n → ℝ → F) (c : ℝ → F) (s : ℝ) : Prop :=
  ∃ (i : Fin n) (a w : ℝ), 0 < w ∧ ∀ᶠ u in 𝓝 s, c u = γ i (a + w * u)

variable {R : Type*} [CommRing R] {a' z δ : R} [FiniteDimensional ℝ E] [T2Space F]

/-- Changing the double point of a chart with sign one: outside the chart the curves of the
smoothing run along the old ones. -/
theorem exists_switch_of_chart (hΓ : IsCrossingChart o γ i₁ t₁ i₂ t₂ 1 a Γ)
    (h : IsDiagram J γ) (heq : γ i₁ t₁ = γ i₂ t₂) (hne : ¬ SameParam i₁ t₁ i₂ t₂)
    {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g) (hg' : IsHeights γ g')
    (hgt : g i₂ t₂ < g i₁ t₁) (hlt : g' i₁ t₁ < g' i₂ t₂)
    (hsame : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → γ i t ≠ γ i₁ t₁ →
      g i t < g j t' → g' i t < g' j t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r') :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → F × ℝ) (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz),
      IsDiagram J (coreShadow bz) ∧ doublePoints (coreShadow bz) ⊂ doublePoints γ ∧
      (∀ i s, coreShadow bz i s ∉ range Γ → RunsOn γ (coreShadow bz i) s) ∧
      FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg.contDiff hg.periodic hr) -
          FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') =
        z • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz := by
  set W := crossWindows i₁ t₁ i₂ t₂ 1 a with hW
  obtain ⟨r₁, hr₁⟩ := (hΓ.isHeights_cross h hg one_ne_zero).exists_isGap h
  obtain ⟨r₂, hr₂⟩ := (hΓ.isHeights_cross h hg (neg_ne_zero.2 one_ne_zero)).exists_isGap h
  set ρ := min (min r₁ r₂) (1 / 4)
  have hρpos : 0 < ρ := lt_min (lt_min hr₁.1 hr₂.1) (by norm_num)
  have hρ₁ : IsGap γ (crossHeights W g 1) ρ :=
    hr₁.mono hρpos ((min_le_left _ _).trans (min_le_left _ _))
  have hρ₂ : IsGap γ (crossHeights W g (-1)) ρ :=
    hr₂.mono hρpos ((min_le_left _ _).trans (min_le_right _ _))
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  have he : |(-1 : ℝ)| = 1 := by simp
  have hord₂ : SameOrder γ g' (crossHeights W g (-1)) := by
    have hper : ∀ {i j : Fin n} {t t' : ℝ}, SameParam i t j t' → g' j t' = g' i t := by
      rintro i j t t' ⟨rfl, k, rfl⟩
      simpa using (hg'.periodic i).int_mul k t
    intro i t j t' heq' hn hlt'
    rcases hΓ.crossHeights_meeting h g (-1) heq' hn with ⟨h1, h2, hn₁, hn₂⟩ | ⟨hi', hj', h1, h2⟩ |
      ⟨hi', hj', h1, h2⟩
    · rw [h1, h2]
      rcases lt_or_gt_of_ne (hg.ne i t j t' heq' hn) with hc | hc
      · exact hc
      · exact absurd hlt' (hsame j t' i t heq'.symm (fun hs => hn hs.symm) (fun hx =>
          (h.eq_or_eq i₁ t₁ i₂ t₂ i t heq (hx.symm.trans heq'.symm) hne).elim hn₁ hn₂) hc).not_gt
    · rw [h1, h2]
      norm_num
    · rw [hper hi', hper hj'] at hlt'
      exact absurd hlt' hlt.not_gt
  rw [hΓ.mk_liftBands_eq a' z δ h hg hg abs_one (hΓ.sameOrder_cross h hg (by linarith)) hρ₁ hρ4 hr,
    hΓ.mk_liftBands_eq a' z δ h hg hg' he hord₂ hρ₂ hρ4 hr']
  have hp := hΓ.isBandFamily_crossBands h hg abs_one hρ₁ hρ4 (right_mem_Icc.2 zero_le_one)
  have hm := hΓ.isBandFamily_crossBands h hg he hρ₂ hρ4 (right_mem_Icc.2 zero_le_one)
  have hball : IsOrientedBall (thickenedOrientation o) (crossingBall Γ) := hΓ.isOrientedBall_chart
  have hi : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatBands W 1 γ Γ g 1 ρ i₁ (t₁ + a * x, 1 * s) = crossingBall Γ (overStrip (x, s)) ∧
      flatBands W 1 γ Γ g (-1) ρ i₁ (t₁ + a * x, 1 * s) =
        crossingBall Γ (oppositeUnderStrip (x, s)) := fun x hx s _ => by
    constructor
    · rw [hΓ.flatBands_fst h g 1 ρ (abs_le.2 hx), one_mul, one_mul]; rfl
    · rw [hΓ.flatBands_fst h g (-1) ρ (abs_le.2 hx), one_mul, neg_one_mul]; rfl
  have hj : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      flatBands W 1 γ Γ g 1 ρ i₂ (t₂ + a * y, -1 * s) = crossingBall Γ (underStrip (y, s)) ∧
      flatBands W 1 γ Γ g (-1) ρ i₂ (t₂ + a * y, -1 * s) =
        crossingBall Γ (oppositeOverStrip (y, s)) := fun y hy s _ => by
    constructor
    · have := hΓ.flatBands_snd h g 1 ρ (abs_le.2 hy) (-1 * s)
      simp only [one_mul] at this
      rw [this]
      congr 1
      simp [underStrip, neg_div]
    · have := hΓ.flatBands_snd h g (-1) ρ (abs_le.2 hy) (-1 * s)
      simp only [one_mul] at this
      rw [this]
      congr 1
      simp [oppositeOverStrip, neg_div]
  have hinter : bandSet (flatBands W 1 γ Γ g 1 ρ) ∩ crossingBall Γ '' standardBall =
      crossingBall Γ '' (crossingTangle ∩ standardBall) := by
    rw [hΓ.bandSet_flatBands_inter h g 1 ρ, signedTangle_one]
  obtain ⟨m, bz, hz, hset, hcore, hr₀, hr₀', hlocal⟩ :=
    exists_bands_of_oriented_smoothing_strips hp hball hΓ.pos hΓ.pos
      (fun x hx s hs => (hi x hx s hs).1) (fun y hy s hs => (hj y hy s hs).1) hinter
  have hruns : ∀ i s, (∃ (i₀ : Fin n) (c w : ℝ), 0 < w ∧ ∀ᶠ u in 𝓝 s, bz i (u, 0) =
      flatBands W 1 γ Γ g 1 ρ i₀ (c + w * u, 0)) ∨
      bz i (s, 0) ∈ crossingBall Γ '' KauffmanSphere.crossBox := fun i s => by
    refine (hlocal i s).imp ?_ And.left
    rintro ⟨i₀, c, w, e, hw, -, hev⟩
    refine ⟨i₀, c, w, hw, ?_⟩
    filter_upwards [((Continuous.prodMk_left (0 : ℝ)).tendsto s).eventually hev] with u hu
    simp only [mul_zero] at hu
    exact hu
  obtain ⟨hdiag, hsub⟩ := hΓ.isDiagram_coreShadow h hne heq hg ρ hz hcore fun i s =>
    (hruns i s).imp (fun ⟨i₀, c, w, hw, hev⟩ => ⟨i₀, c, w, hw.ne', hev⟩) id
  refine ⟨m, bz, hz, hdiag, hsub, fun i s hs => ?_, FramedSkein.mk_triple hp hm hz ?_⟩
  · rcases hruns i s with ⟨i₀, c, w, hw, hev⟩ | ⟨p, -, hp⟩
    · exact ⟨i₀, c, w, hw, hev.mono fun u hu => by
        rw [coreShadow, hu]; exact congrArg Prod.fst (hΓ.flatBands_core h g 1 ρ i₀ _)⟩
    · exact absurd ⟨_, (congrArg Prod.fst hp : _ = coreShadow bz i s)⟩ hs
  refine ⟨_, hball, hp, hm, hz, ⟨i₁, t₁, a, 1, hΓ.pos, abs_one, hi⟩,
    ⟨i₂, t₂, a, -1, hΓ.pos, by simp, hj⟩, hinter,
    fun k s u hu hout => hΓ.flatBands_eq_of_notMem h g (by simp) (-1) ρ hu hout, ?_, ?_, hr₀, hr₀'⟩
  · rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono inter_subset_right)
  · rw [hset, union_sdiff_distrib, Set.sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]

/-- **Changing one double point inside a neighbourhood.**  If two systems of heights over a diagram
differ in the order at one double point only, the difference of the two links is a multiple of a
link over a diagram with fewer double points, the curves of which run along the old ones outside a
given neighbourhood of the double point. -/
theorem exists_switch_off (o : Manifold.Orientation J F) (h : IsDiagram J γ)
    (hE : finrank ℝ E = 2) (heq : γ i₁ t₁ = γ i₂ t₂)
    (hne : ¬ SameParam i₁ t₁ i₂ t₂) {g g' : Fin n → ℝ → ℝ} (hg : IsHeights γ g)
    (hg' : IsHeights γ g') (hgt : g i₂ t₂ < g i₁ t₁) (hlt : g' i₁ t₁ < g' i₂ t₂)
    (hsame : ∀ i t j t', γ i t = γ j t' → ¬ SameParam i t j t' → γ i t ≠ γ i₁ t₁ →
      g i t < g j t' → g' i t < g' j t')
    {r r' : ℝ} (hr : IsGap γ g r) (hr' : IsGap γ g' r') {V : Set F} (hV : V ∈ 𝓝 (γ i₁ t₁)) :
    ∃ (m : ℕ) (bz : Fin m → ℝ × ℝ → F × ℝ) (hz : IsBandFamily (J.prod 𝓘(ℝ, ℝ)) bz) (c : R),
      IsDiagram J (coreShadow bz) ∧ doublePoints (coreShadow bz) ⊂ doublePoints γ ∧
      (∀ i s, coreShadow bz i s ∉ V → RunsOn γ (coreShadow bz i) s) ∧
      FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg.contDiff hg.periodic hr) -
          FramedSkein.mk (thickenedOrientation o) a' z δ _
            (isBandFamily_liftBands h hg'.contDiff hg'.periodic hr') =
        c • FramedSkein.mk (thickenedOrientation o) a' z δ bz hz := by
  obtain ⟨A, hA0, hA⟩ := h.exists_crossingChart o hE heq hne
  obtain ⟨B, hB0, hB⟩ := h.exists_crossingChart o hE heq.symm fun hs => hne hs.symm
  obtain ⟨_, hΓ₀⟩ := hA A hA0 le_rfl
  obtain ⟨_, hΓ₀'⟩ := hB B hB0 le_rfl
  obtain ⟨_, Γ, hΓ, hsub⟩ := exists_crossingChart_subset hΓ₀ hV
  obtain ⟨_, Γ', hΓ', hsub'⟩ := exists_crossingChart_subset hΓ₀' (heq ▸ hV)
  rcases crossSign_eq_one_or_swap (o := o) hE (γ i₁ t₁) (h.transverse _ _ _ _ heq hne) with
    hs | hs
  · rw [hs] at hΓ
    obtain ⟨m, bz, hz, h1, h2, h3, h4⟩ := exists_switch_of_chart (a' := a') (z := z) (δ := δ) hΓ h
      heq hne hg hg' hgt hlt hsame hr hr'
    exact ⟨m, bz, hz, z, h1, h2, fun i s hs => h3 i s fun h' => hs (hsub h'), h4⟩
  · rw [← heq, hs] at hΓ'
    obtain ⟨m, bz, hz, h1, h2, h3, h4⟩ := exists_switch_of_chart (a' := a') (z := z) (δ := δ) hΓ' h
      heq.symm (fun hs => hne hs.symm) hg' hg hlt hgt (fun i t j t' he hn hx hl => by
        rcases lt_or_gt_of_ne (hg.ne i t j t' he hn) with hc | hc
        · exact hc
        · exact absurd hl (hsame j t' i t he.symm (fun hs => hn hs.symm)
            (fun hx' => hx (he.trans (hx'.trans heq))) hc).not_gt) hr' hr
    exact ⟨m, bz, hz, -z, h1, h2, fun i s hs => h3 i s fun h' => hs (hsub' h'),
      by rw [neg_smul, ← h4, neg_sub]⟩

end ComparisonTheorems.AnnulusClosure
