/-
A smooth level beside a collared torus in space.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.Topology.Grid.SideFunction
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Smooth
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# A smooth level beside a collared torus in space

A torus in space with a product neighbourhood gets, by the uniqueness of smooth structures on
3-manifolds, a collar with a smooth height on the same open set.  A smooth function on space is
then the height near the torus and locally constant, positive on one side and negative on the other,
off a compact part of the collar; one of its small levels crosses every simplex of a given finite
complex.

Route: the smooth structure is that of space, so no smoothing of a triangulation is needed: the
thickened torus is carried diffeomorphically from the model solid torus of revolution, whose tube
radius is smooth.

## Main results

* `LowDimensionalTopology.Tower.exists_smoothHeight`: the collar with a smooth height.
* `LowDimensionalTopology.Tower.exists_torusLevel`: the function across the simplices.
* `LowDimensionalTopology.Tower.hasRisingDirection_affine`: rising directions in an affine tetrahedron.
-/

open Set Filter Topology Metric
open Geometry (SimplicialComplex)
open Skein.TorusChart (thickTorusEmbedding thickTorusCover torusChart radius)
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

/-- Euclidean three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The model thickened torus is an open subset of space. -/
theorem isOpenEmbedding_thickTorusEmbedding : IsOpenEmbedding thickTorusEmbedding := by
  have hchart : IsOpenMap torusChart := isOpenMap_iff_nhds_le.2 fun p =>
    ((Skein.TorusChart.contDiff_torusChart.contDiffAt.hasStrictFDerivAt
      (by simp)).map_nhds_eq_of_equiv
      (f' := (LinearEquiv.ofInjectiveEndo (fderiv ℝ torusChart p : E3 →ₗ[ℝ] E3)
        (Skein.TorusChart.injective_fderiv_torusChart p)).toContinuousLinearEquiv)).ge
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    Skein.TorusChart.contMDiff_thickTorusEmbedding.continuous
    Skein.TorusChart.injective_thickTorusEmbedding fun W hW => ?_
  rw [← image_preimage_eq W Skein.TorusChart.surjective_thickTorusCover, ← image_comp,
    Skein.TorusChart.thickTorusEmbedding_comp_cover]
  exact hchart _ (hW.preimage Skein.TorusChart.contMDiff_thickTorusCover.continuous)

/-- An injective map of the thickened torus into space is an open embedding. -/
theorem isOpenEmbedding_of_injective {c : (Circle × Circle) × ℝ → E3} (hc : Continuous c)
    (hi : Function.Injective c) : IsOpenEmbedding c := by
  have hj := isOpenEmbedding_thickTorusEmbedding
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc hi fun W hW => ?_
  have e : c '' W = (c ∘ Function.invFun thickTorusEmbedding) '' (thickTorusEmbedding '' W) := by
    rw [← image_comp]
    refine image_congr fun p _ => ?_
    exact congrArg c (Function.leftInverse_invFun hj.injective p).symm
  have hcont : ContinuousOn (c ∘ Function.invFun thickTorusEmbedding) (thickTorusEmbedding '' W) := by
    refine hc.comp_continuousOn (ContinuousOn.mono (s := range thickTorusEmbedding) ?_ (image_subset_range _ _))
    rw [continuousOn_iff_continuous_domRestrict]
    refine hj.isEmbedding.toHomeomorph.symm.continuous.congr fun y => hj.injective ?_
    exact (congrArg Subtype.val (hj.isEmbedding.toHomeomorph.apply_symm_apply y)).trans
      (Function.invFun_eq y.2).symm
  rw [e]
  refine Brouwer.isOpen_image_of_injOn (hj.isOpenMap _ hW) hcont ?_
  rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ h
  rw [Function.comp_apply, Function.comp_apply, Function.leftInverse_invFun hj.injective p,
    Function.leftInverse_invFun hj.injective q] at h
  rw [hi h]

/-- The tube radius recovers the height in the model thickened torus. -/
theorem exists_modelHeight : ∃ ρ : E3 → ℝ, ContDiffOn ℝ ∞ ρ (range thickTorusEmbedding) ∧
    ∀ p, ρ (thickTorusEmbedding p) = p.2 := by
  let A : E3 → ℝ := fun x => x 1 ^ 2 + x 2 ^ 2
  let B : E3 → ℝ := fun x => x 0 ^ 2 + (Real.sqrt (A x) - 4) ^ 2
  have hval : ∀ p : (Circle × Circle) × ℝ, 0 < A (thickTorusEmbedding p) ∧
      B (thickTorusEmbedding p) = radius p.2 ^ 2 := by
    rintro ⟨⟨a, b⟩, t⟩
    have ha : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe a
      rw [Complex.normSq_apply] at h
      linarith
    have hb : (b : ℂ).re ^ 2 + (b : ℂ).im ^ 2 = 1 := by
      have h := Circle.normSq_coe b
      rw [Complex.normSq_apply] at h
      linarith
    have hr := Skein.TorusChart.radius_pos t
    have hr4 : radius t < 4 := by
      unfold radius
      linarith [Real.arctan_lt_pi_div_two t, Real.pi_lt_four]
    have hre : -1 ≤ (a : ℂ).re := by nlinarith [sq_nonneg (a : ℂ).im]
    have hR : 0 < 4 + radius t * (a : ℂ).re := by nlinarith
    have hA : A (thickTorusEmbedding ((a, b), t)) = (4 + radius t * (a : ℂ).re) ^ 2 := by
      simp [A, thickTorusEmbedding]
      linear_combination (4 + radius t * (a : ℂ).re) ^ 2 * hb
    refine ⟨by rw [hA]; positivity, ?_⟩
    show thickTorusEmbedding ((a, b), t) 0 ^ 2 +
      (Real.sqrt (A (thickTorusEmbedding ((a, b), t))) - 4) ^ 2 = _
    rw [hA, Real.sqrt_sq hR.le]
    simp [thickTorusEmbedding]
    linear_combination radius t ^ 2 * ha
  refine ⟨fun x => Real.tan (Real.sqrt (B x) - 2), ?_, fun p => ?_⟩
  · rintro _ ⟨p, rfl⟩
    obtain ⟨hA, hB⟩ := hval p
    refine ContDiffAt.contDiffWithinAt ?_
    have hcA : ContDiffAt ℝ ∞ A (thickTorusEmbedding p) := by fun_prop
    have hcB : ContDiffAt ℝ ∞ B (thickTorusEmbedding p) :=
      (by fun_prop : ContDiffAt ℝ ∞ (fun x : E3 => x 0 ^ 2) _).add
        (((hcA.sqrt hA.ne').sub contDiffAt_const).pow 2)
    have hne : B (thickTorusEmbedding p) ≠ 0 := by
      rw [hB]
      exact pow_ne_zero 2 (Skein.TorusChart.radius_pos p.2).ne'
    refine (Real.contDiffAt_tan.2 ?_).comp _ ((hcB.sqrt hne).sub contDiffAt_const)
    rw [hB, Real.sqrt_sq (Skein.TorusChart.radius_pos p.2).le]
    simp only [radius, add_sub_cancel_left]
    exact (Real.cos_arctan_pos p.2).ne'
  · show Real.tan (Real.sqrt (B (thickTorusEmbedding p)) - 2) = p.2
    rw [(hval p).2, Real.sqrt_sq (Skein.TorusChart.radius_pos p.2).le]
    simp [radius]

/-- **A collared torus in space has a collar with a smooth height on the same open set.** -/
theorem exists_smoothHeight {c : (Circle × Circle) × ℝ → E3} (hc : IsOpenEmbedding c) :
    ∃ (c' : (Circle × Circle) × ℝ → E3) (ρ : E3 → ℝ), IsOpenEmbedding c' ∧ range c' = range c ∧
      ContDiffOn ℝ ∞ ρ (range c) ∧ ∀ p, ρ (c' p) = p.2 := by
  classical
  have hj := isOpenEmbedding_thickTorusEmbedding
  obtain ⟨ρ₀, hρ₀, hval⟩ := exists_modelHeight
  let V : TopologicalSpace.Opens E3 := ⟨range thickTorusEmbedding, hj.isOpen_range⟩
  let U : TopologicalSpace.Opens E3 := ⟨range c, hc.isOpen_range⟩
  let e : V ≃ₜ U := hj.isEmbedding.toHomeomorph.symm.trans hc.isEmbedding.toHomeomorph
  obtain ⟨Φ⟩ := Manifold3.munkresWhitehead_nonempty_diffeomorph_proved e
  let jV : (Circle × Circle) × ℝ ≃ₜ V := hj.isEmbedding.toHomeomorph
  let c' : (Circle × Circle) × ℝ → E3 := fun p => ((Φ (jV p) : U) : E3)
  let ρ : E3 → ℝ := fun y => if h : y ∈ U then ρ₀ (Φ.symm ⟨y, h⟩ : V) else 0
  refine ⟨c', ρ, hc.isOpen_range.isOpenEmbedding_subtypeVal.comp
    (Φ.toHomeomorph.isOpenEmbedding.comp jV.isOpenEmbedding), ?_, fun y hy => ?_, fun p => ?_⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => (Φ (jV p)).2) fun y hy => ?_
    exact ⟨jV.symm (Φ.symm ⟨y, hy⟩), by simp [c']⟩
  · have hV : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun v : V => ρ₀ v :=
      hρ₀.contMDiffOn.comp_contMDiff contMDiff_subtype_val fun v => v.2
    have hat : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun u : U => ρ u) ⟨y, hy⟩ := by
      refine ((hV.comp Φ.symm.contMDiff) ⟨y, hy⟩).congr_of_eventuallyEq
        (Eventually.of_forall fun u => ?_)
      simp only [ρ]
      rw [dif_pos u.2]
      rfl
    exact (contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 hat)).contDiffWithinAt
  · show ρ ((Φ (jV p) : U) : E3) = p.2
    simp only [ρ, dif_pos (Φ (jV p)).2, Subtype.coe_eta, Diffeomorph.symm_apply_apply]
    exact hval p

/-- A collared torus in space separates: beside a collar with a smooth height a smooth function
is the height near the torus, has the torus as each small level and is locally constant and not
small off a compact part of the collar. -/
theorem exists_sideLevel {c : (Circle × Circle) × ℝ → E3} (hc : IsOpenEmbedding c)
    {ρ : E3 → ℝ} (hρ : ContDiffOn ℝ ∞ ρ (range c)) (hρc : ∀ p, ρ (c p) = p.2) :
    ∃ (lev : E3 → ℝ) (C : Set E3), ContDiff ℝ ∞ lev ∧ IsCompact C ∧ C ⊆ range c ∧
      (∀ A : Set E3, IsPreconnected A → Disjoint A C →
        (∀ y ∈ A, lev y = 1) ∨ ∀ y ∈ A, lev y = -1) ∧
      ∀ τ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), ∀ y, lev y = τ ↔ ∃ p, p.2 = τ ∧ c p = y := by
  have hband : ∀ r : ℝ, IsCompact (c '' (univ ×ˢ Icc (-r) r)) := fun r =>
    (isCompact_univ.prod isCompact_Icc).image hc.continuous
  have hopen : ∀ r : ℝ, IsOpen (c '' (univ ×ˢ Ioo (-r) r)) := fun r =>
    hc.isOpenMap _ (isOpen_univ.prod isOpen_Ioo)
  have hdisj : Disjoint (c '' (univ ×ˢ Ioo (-(3 / 4) : ℝ) (3 / 4)))ᶜ
      (c '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
    disjoint_compl_left.mono_right (image_mono (prod_mono_right
      (Icc_subset_Ioo (by norm_num) (by norm_num))))
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_of_isClosed (I := 𝓡 3) (n := ⊤)
    (hopen _).isClosed_compl (hband _).isClosed hdisj
  have hχ : ContDiff ℝ ∞ fun y => χ y := contMDiff_iff_contDiff.1 χ.contMDiff
  set C := c '' (univ ×ˢ Icc (-(3 / 4) : ℝ) (3 / 4))
  have hχC : ∀ y ∉ C, χ y = 0 := fun y hy =>
    hχ0 fun h => hy (image_mono (prod_mono_right Ioo_subset_Icc_self) h)
  set h : E3 → ℝ := fun y => χ y * ρ y
  have hh : ContDiff ℝ ∞ h := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ range c
    · exact hχ.contDiffAt.mul (hρ.contDiffAt (hc.isOpen_range.mem_nhds hy))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(hband (3 / 4)).isClosed.isOpen_compl.mem_nhds fun e =>
        hy (image_subset_range _ _ e)] with y' hy'
      simp [h, hχC y' hy']
  have hin : ∀ p : (Circle × Circle) × ℝ, p.2 ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → χ (c p) = 1 :=
    fun p hp => hχ1 ⟨p, ⟨mem_univ _, hp⟩, rfl⟩
  -- the two sides of the torus
  set ℓ : Set E3 := c '' (univ ×ˢ ({0} : Set ℝ))
  have hℓ : IsCompact ℓ := (isCompact_univ.prod isCompact_singleton).image hc.continuous
  have hℓc : IsPreconnected ℓ :=
    (isPreconnected_univ.prod isPreconnected_singleton).image _ hc.continuous.continuousOn
  obtain ⟨s, hs, hs0, hsign⟩ := (show (univ : Set E3).IsRetractOf univ from
      ⟨subset_rfl, id, continuousOn_id, mapsTo_univ _ _, fun x _ => rfl⟩).exists_sideFunction
    isClosed_univ hℓc ⟨c ((1, 1), 0), mem_image_of_mem _ ⟨mem_univ _, rfl⟩⟩ hℓ.isClosed
    (subset_univ _) (hopen (1 / 2))
    (image_mono (prod_mono_right (singleton_subset_iff.2 (by norm_num)))) hh.continuous (by
      rintro _ ⟨-, p, ⟨-, hp⟩, rfl⟩
      simp only [h, hρc, hin p (Ioo_subset_Icc_self hp), one_mul]
      exact ⟨fun e => ⟨p, ⟨mem_univ _, e⟩, rfl⟩,
        fun ⟨q, ⟨_, hq⟩, e⟩ => hc.injective e ▸ hq⟩)
  rw [continuousOn_univ] at hs
  have hsℓ : ∀ y, s y = 0 ↔ y ∈ ℓ := fun y => hs0 y (mem_univ y)
  have hconst : ∀ A : Set E3, IsPreconnected A → (∀ y ∈ A, s y ≠ 0) →
      (∀ y ∈ A, 0 < s y) ∨ ∀ y ∈ A, s y < 0 := fun A hA h0 => by
    by_contra hcon
    simp only [not_or, not_forall, not_lt] at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨y, hy, hy0⟩ := hA.intermediate_value ha hb hs.continuousOn (mem_Icc.2 ⟨ha', hb'⟩)
    exact h0 y hy hy0
  have hpos : ∀ p : (Circle × Circle) × ℝ, p.2 ≠ 0 → SignType.sign (s (c p)) = SignType.sign p.2 := by
    intro p hp
    have hne : ∀ t : ℝ, t ≠ 0 → s (c (p.1, t)) ≠ 0 := fun t ht e => by
      obtain ⟨q, ⟨-, hq⟩, hq'⟩ := (hsℓ _).1 e
      exact ht (by rw [← hq, hc.injective hq'])
    have htend : Tendsto (fun t : ℝ => c (p.1, t)) (𝓝 0) (𝓝 (c (p.1, 0))) :=
      (hc.continuous.comp (Continuous.prodMk_right p.1)).tendsto 0
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), SignType.sign (s (c (p.1, t))) = SignType.sign t := by
      filter_upwards [htend.eventually (nhdsWithin_univ (c (p.1, 0)) ▸
          hsign _ ⟨(p.1, 0), ⟨mem_univ _, rfl⟩, rfl⟩),
        Ioo_mem_nhds (show (-(1 / 2) : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)]
        with t ht htI
      rw [ht]
      simp [h, hρc, hin (p.1, t) (Ioo_subset_Icc_self htI)]
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    rcases hp.lt_or_gt with hlt | hgt
    · have h2 : s (c (p.1, -(ε / 2))) < 0 := sign_eq_neg_one_iff.1 ((hball (by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hε)]
        linarith)).trans (sign_neg (by linarith)))
      rcases hconst ((fun t => c (p.1, t)) '' Iio 0) (isPreconnected_Iio.image _
        (hc.continuous.comp (Continuous.prodMk_right p.1)).continuousOn) (by
          rintro _ ⟨t, ht, rfl⟩
          exact hne t ht.ne) with e | e
      · exact absurd (e _ ⟨-(ε / 2), by simpa using hε, rfl⟩) h2.not_gt
      · rw [sign_neg (e _ ⟨p.2, hlt, rfl⟩), sign_neg hlt]
    · have h2 : 0 < s (c (p.1, ε / 2)) := sign_eq_one_iff.1 ((hball (by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
        linarith)).trans (sign_pos (half_pos hε)))
      rcases hconst ((fun t => c (p.1, t)) '' Ioi 0) (isPreconnected_Ioi.image _
        (hc.continuous.comp (Continuous.prodMk_right p.1)).continuousOn) (by
          rintro _ ⟨t, ht, rfl⟩
          exact hne t ht.ne') with e | e
      · rw [sign_pos (e _ ⟨p.2, hgt, rfl⟩), sign_pos hgt]
      · exact absurd (e _ ⟨ε / 2, half_pos hε, rfl⟩) h2.not_gt
  let σ : E3 → ℝ := fun y => if 0 < s y then 1 else -1
  set lev : E3 → ℝ := fun y => h y + (1 - χ y) * σ y with hlev
  refine ⟨lev, C, contDiff_iff_contDiffAt.2 fun y => ?_, hband _, image_subset_range _ _,
    fun A hA hAC => ?_, fun τ hτ y => ?_⟩
  · by_cases hy : y ∈ ℓ
    · obtain ⟨p, ⟨-, hp⟩, rfl⟩ := hy
      refine hh.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(hopen (1 / 2)).mem_nhds
        ⟨p, ⟨mem_univ _, (hp : p.2 = 0).symm ▸ by norm_num⟩, rfl⟩] with y' hy'
      obtain ⟨q, ⟨-, hq⟩, rfl⟩ := hy'
      simp [hlev, hin q (Ioo_subset_Icc_self hq)]
    · have hne : s y ≠ 0 := fun e => hy ((hsℓ y).1 e)
      have hloc : σ =ᶠ[𝓝 y] fun _ => σ y := by
        rcases hne.lt_or_gt with hlt | hgt
        · filter_upwards [hs.continuousAt.eventually_lt_const hlt] with y' hy'
          simp [σ, hy'.not_gt, hlt.not_gt]
        · filter_upwards [hs.continuousAt.eventually_const_lt hgt] with y' hy'
          simp [σ, hy', hgt]
      exact hh.contDiffAt.add ((contDiffAt_const.sub hχ.contDiffAt).mul
        (contDiffAt_const.congr_of_eventuallyEq hloc))
  · have hA0 : ∀ y ∈ A, s y ≠ 0 := fun y hy e => disjoint_left.1 hAC hy
      (image_mono (prod_mono_right (singleton_subset_iff.2 (by norm_num))) ((hsℓ y).1 e))
    have hA' : ∀ y ∈ A, lev y = σ y := fun y hy => by
      simp [hlev, h, hχC y (disjoint_left.1 hAC hy)]
    exact (hconst A hA hA0).imp (fun e y hy => by simp [hA' y hy, σ, e y hy]) fun e y hy => by
      simp [hA' y hy, σ, (e y hy).not_gt]
  constructor
  · intro hy
    obtain ⟨p, rfl⟩ : y ∈ range c := by
      by_contra hyc
      have h0 := hχC y fun e => hyc (image_subset_range _ _ e)
      simp only [hlev, h, h0, σ] at hy
      split_ifs at hy <;> linarith [hτ.1, hτ.2]
    refine ⟨p, ?_, rfl⟩
    rcases le_or_gt |p.2| (1 / 2) with hp | hp
    · simpa [hlev, h, hρc, hin p (abs_le.1 hp)] using hy
    · exfalso
      obtain ⟨h0, h1⟩ := hχI (c p)
      have hsg := hpos p fun e => by
        rw [e] at hp
        norm_num at hp
      simp only [hlev, h, hρc, σ] at hy
      rcases lt_abs.1 hp with hgt | hlt
      · rw [sign_pos (show 0 < p.2 by linarith), sign_eq_one_iff] at hsg
        rw [if_pos hsg] at hy
        nlinarith [hτ.2]
      · rw [sign_neg (show p.2 < 0 by linarith), sign_eq_neg_one_iff] at hsg
        rw [if_neg hsg.not_gt] at hy
        nlinarith [hτ.1]
  · rintro ⟨p, hp, rfl⟩
    simp [hlev, h, hρc, hin p (hp ▸ Ioo_subset_Icc_self hτ), hp]

/-- In an affine tetrahedron a smooth function that is critical along no open face at a zero has
a rising direction there. -/
theorem hasRisingDirection_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} (hF : ContDiff ℝ ∞ F) (p : Fin 4 → E) {z : Fin 4 → ℝ}
    (hz : z ∈ stdSimplex ℝ (Fin 4)) {w : E}
    (hw : w ∈ vectorSpan ℝ (p '' {b | z b ≠ 0}))
    (hd : deriv (fun u : ℝ => F (Fintype.linearCombination ℝ p z + u • w)) 0 ≠ 0) :
    NormalSurfaces.Haken.HasRisingDirection (F ∘ Fintype.linearCombination ℝ p) z := by
  classical
  set L := Fintype.linearCombination ℝ p with hL
  let Z : Submodule ℝ (Fin 4 → ℝ) :=
    { carrier := {v | ∑ b, v b = 0 ∧ ∀ b, z b = 0 → v b = 0}
      add_mem' := fun ha hb => ⟨by simp [Finset.sum_add_distrib, ha.1, hb.1],
        fun b h => by simp [ha.2 b h, hb.2 b h]⟩
      zero_mem' := by simp
      smul_mem' := fun r v hv => ⟨by simp [← Finset.mul_sum, hv.1],
        fun b h => by simp [hv.2 b h]⟩ }
  obtain ⟨v, ⟨hsum, hsupp⟩, rfl⟩ : w ∈ Z.map L := by
    refine Submodule.span_le.2 ?_ hw
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨Pi.single a 1 - Pi.single b 1, ⟨by simp, fun c hc => ?_⟩, ?_⟩
    · simp [show c ≠ a from fun e => ha (e ▸ hc), show c ≠ b from fun e => hb (e ▸ hc)]
    · simp [hL, Fintype.linearCombination_apply_single, vsub_eq_sub]
  let G : (Fin 4 → ℝ) → ℝ := F ∘ L
  have hLc : ContDiff ℝ ∞ L := L.toContinuousLinearMap.contDiff
  have hG : ContDiff ℝ ∞ G := hF.comp hLc
  have hne : fderiv ℝ G z v ≠ 0 := by
    have e : HasDerivAt (fun u : ℝ => F (L z + u • L v)) (fderiv ℝ G z v) 0 := by
      have h := ((hG.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
        (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z) (by simp)
      simpa [G, Function.comp_def, map_add, map_smul] using h
    exact e.deriv ▸ hd
  -- turn the direction upwards
  obtain ⟨v, hsum, hsupp, hpos⟩ : ∃ v : Fin 4 → ℝ, ∑ b, v b = 0 ∧ (∀ b, z b = 0 → v b = 0) ∧
      0 < fderiv ℝ G z v := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨-v, by simp [hsum], fun b hb => by simp [hsupp b hb], by simpa using h⟩
    · exact ⟨v, hsum, hsupp, h⟩
  have hcd : Continuous fun q => fderiv ℝ G q v :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdir : ∀ᶠ q : (Fin 4 → ℝ) × ℝ in 𝓝 (z, 0),
      0 < fderiv ℝ G (q.1 + q.2 • v) v ∧ ∀ b, z b ≠ 0 → 0 < (q.1 + q.2 • v) b := by
    refine ((hcd.comp (continuous_fst.add (continuous_snd.smul continuous_const))).tendsto'
      (z, 0) _ (by simp)).eventually_const_lt hpos |>.and (eventually_all.2 fun b => ?_)
    by_cases hb : z b = 0
    · exact Eventually.of_forall fun q h => absurd hb h
    · refine (((continuous_apply b).comp (continuous_fst.add
        (continuous_snd.smul continuous_const))).tendsto' (z, 0) (z b) (by simp)
        |>.eventually_const_lt ((hz.1 b).lt_of_ne' hb)).mono fun q hq _ => hq
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hdir
  refine ⟨v, fun e => by simp [e] at hpos, hsum, hsupp, r, hr, r / 2, half_pos hr,
    fun q hq hqz => ?_⟩
  have hnear : ∀ u ∈ Icc (-(r / 2)) (r / 2), 0 < fderiv ℝ G (q + u • v) v ∧
      ∀ b, z b ≠ 0 → 0 < (q + u • v) b := fun u hu => by
    refine hball (y := (q, u)) ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, sub_zero]
    exact ⟨hqz, (abs_le.2 hu).trans_lt (half_lt_self hr)⟩
  refine ⟨fun u hu => ⟨fun b => ?_, by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hq.2]⟩, ?_⟩
  · by_cases hb : z b = 0
    · simpa [hsupp b hb] using hq.1 b
    · exact ((hnear u hu).2 b hb).le
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((hG.continuous.comp (by fun_prop)).continuousOn) fun u hu => ?_
    rw [interior_Icc] at hu
    have h := ((hG.differentiable (by simp)) (q + u • v)).hasFDerivAt.comp_hasDerivAt u
      (((hasDerivAt_id u).smul_const v).const_add q)
    rw [show deriv (fun u : ℝ => G (q + u • v)) u = fderiv ℝ G (q + u • v) v from by
      simpa [Function.comp_def] using h.deriv]
    exact (hnear u (Ioo_subset_Icc_self hu)).1

/-- **A collared torus in space gives a smooth function whose zeros are one copy of the torus, in
a collar on the same open set, which is a non-zero constant on each connected set off a compact
part of the collar and has a rising direction at each zero in every tetrahedron of a given finite
complex.** -/
theorem exists_torusLevel {c : (Circle × Circle) × ℝ → E3} (hc : IsOpenEmbedding c)
    {K : SimplicialComplex ℝ E3} (hK : K.faces.Finite) :
    ∃ (c' : (Circle × Circle) × ℝ → E3) (F : E3 → ℝ) (C : Set E3) (t₀ : ℝ),
      IsOpenEmbedding c' ∧ range c' = range c ∧ ContDiff ℝ ∞ F ∧ IsCompact C ∧ C ⊆ range c ∧
      (∀ A : Set E3, IsPreconnected A → Disjoint A C → ∃ v ≠ 0, ∀ y ∈ A, F y = v) ∧
      (∀ y, F y = 0 ↔ ∃ p, p.2 = t₀ ∧ c' p = y) ∧
      ∀ p : Fin 4 → E3, Function.Injective p → Finset.univ.image p ∈ K.faces →
        ∀ z ∈ stdSimplex ℝ (Fin 4), F (Fintype.linearCombination ℝ p z) = 0 →
          NormalSurfaces.Haken.HasRisingDirection (F ∘ Fintype.linearCombination ℝ p) z := by
  classical
  obtain ⟨c', ρ, hc', hrange, hρ, hρc⟩ := exists_smoothHeight hc
  obtain ⟨lev, C, hlev, hC, hCc, hoff, hlevels⟩ :=
    exists_sideLevel hc' (hrange ▸ hρ) hρc
  obtain ⟨τ, hτ, hgen⟩ := NormalSurfaces.Haken.exists_generic_level hK (F := lev)
    (fun σ _ x _ => ⟨lev, univ, univ_mem, fun y _ => hlev.contDiffAt, fun y _ => rfl⟩)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨c', fun y => lev y - τ, C, τ, hc', hrange, hlev.sub contDiff_const, hC,
    hrange ▸ hCc, fun A hA hAC => ?_, fun y => sub_eq_zero.trans (hlevels τ hτ y),
    fun p hp hpK z hz h0 => ?_⟩
  · rcases hoff A hA hAC with h | h
    · exact ⟨1 - τ, by linarith [hτ.2], fun y hy => by simp [h y hy]⟩
    · exact ⟨-1 - τ, by linarith [hτ.1], fun y hy => by simp [h y hy]⟩
  set S : Finset (Fin 4) := Finset.univ.filter fun b => z b ≠ 0
  have hSne : S.Nonempty := by
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hz.2.trans_ne one_ne_zero)
    exact ⟨b, Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩⟩
  have hface : S.image p ∈ K.faces :=
    K.down_closed hpK (Finset.image_subset_image (Finset.subset_univ S)) (hSne.image p)
  have hsum : Fintype.linearCombination ℝ p z = ∑ y ∈ S.image p, z (Function.invFun p y) • y := by
    rw [Finset.sum_image hp.injOn, Fintype.linearCombination_apply]
    simp only [Function.leftInverse_invFun hp _]
    refine (Finset.sum_subset (Finset.subset_univ S) fun b _ hb => ?_).symm
    simp [show z b = 0 by simpa [S] using hb]
  have hx : Fintype.linearCombination ℝ p z ∈ Canon.openFace (S.image p) := by
    refine ⟨fun y => z (Function.invFun p y), fun y hy => ?_, ?_, hsum.symm⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      show 0 < z (Function.invFun p (p b))
      rw [Function.leftInverse_invFun hp b]
      exact (hz.1 b).lt_of_ne' (Finset.mem_filter.1 hb).2
    · rw [Finset.sum_image hp.injOn]
      simp only [Function.leftInverse_invFun hp _]
      rw [Finset.sum_subset (Finset.subset_univ S) fun b _ hb => by simpa [S] using hb]
      exact hz.2
  obtain ⟨w, hw, hd⟩ := hgen _ hface _ hx (sub_eq_zero.1 h0)
  refine hasRisingDirection_affine (hlev.sub contDiff_const) p hz (w := w) ?_
    (by simpa [deriv_sub_const] using hd)
  simpa [Finset.coe_image, S] using hw

end LowDimensionalTopology.Tower
