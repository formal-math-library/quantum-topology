import Canon.CobordismLow.DimensionOne.Proofs.Open.Member
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A smooth parameter on a member without compact piece

The flow time of the field of unit length is a parameter on the components of a member which are
not compact.  It is smooth in each chart, since its derivative there is the speed of the chart;
a partition of unity makes it the restriction of a smooth function near a given compact part.  It
increases along the framing, whose vectors are positive multiples of the unit ones.

## Main results

* `CobordismLow.DimensionOne.IsTangentField.exists_smooth_parameter`.
* `CobordismLow.DimensionOne.exists_smooth_parameter`: for the members of open framed families.
-/

open Set Filter Topology Canon.Bordism
open scoped ContDiff Manifold

namespace CobordismLow.DimensionOne

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {P : Type*} [MetricSpace P] {S : Set (E × P)} {v : E × P → E} {s : P}

/-- A field divided by its Euclidean length. -/
noncomputable def unitField (v : E × P → E) (q : E × P) : E :=
  ‖toEuclidean (v q)‖⁻¹ • v q

/-- The field of unit length is a tangent field. -/
theorem IsTangentField.unitField (hv : IsTangentField S v) :
    IsTangentField S (CobordismLow.DimensionOne.unitField v) where
  submanifold := hv.submanifold
  continuousOn := ((toEuclidean.continuous.comp_continuousOn hv.continuousOn).norm.inv₀
    fun q hq ↦ by simpa using hv.ne_zero q hq).smul hv.continuousOn
  mem_tangent q hq := Submodule.smul_mem _ _ (hv.mem_tangent q hq)
  ne_zero q hq := smul_ne_zero (by simpa using hv.ne_zero q hq) (hv.ne_zero q hq)

/-- The field of unit length has unit length. -/
theorem norm_toEuclidean_unitField (hv : IsTangentField S v) {q : E × P} (hq : q ∈ S) :
    ‖toEuclidean (CobordismLow.DimensionOne.unitField v q)‖ = 1 := by
  rw [CobordismLow.DimensionOne.unitField, map_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (by simpa using hv.ne_zero q hq)]

/-- The flow time of the unit field is smooth in the charts of the member: it is the restriction
of a smooth function near each point. -/
theorem IsTangentField.exists_local_parameter (hv : IsTangentField S v) {I : Set ℝ}
    (hI : IsOpen I) {γ : ℝ → E} (hγ : IsFlowPath S (CobordismLow.DimensionOne.unitField v) s γ I)
    (hinj : InjOn γ I) (hprop : ∀ C ⊆ {y | (y, s) ∈ S}, IsCompact C → IsCompact (I ∩ γ ⁻¹' C))
    {y : E} (hy : y ∈ γ '' I) (himg : γ '' I = connectedComponentIn {y | (y, s) ∈ S} y) :
    ∃ (O : Set E) (g : E → ℝ), IsOpen O ∧ y ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ z ∈ O, (z, s) ∈ S → z ∈ γ '' I ∧ g z = Function.invFunOn γ I z := by
  classical
  set M : Set E := {y | (y, s) ∈ S}
  set inv := Function.invFunOn γ I
  have hinv : ∀ z ∈ γ '' I, inv z ∈ I ∧ γ (inv z) = z := fun z hz ↦
    ⟨Function.invFunOn_mem hz, Function.invFunOn_eq hz⟩
  have hyM : y ∈ M := by
    obtain ⟨t, ht, rfl⟩ := hy
    exact (hγ t ht).1
  obtain ⟨ℓ, r, U, σ, W, hr, hU, hsU, hW, hyW, hσ, hval, huniq⟩ :=
    hv.unitField.exists_chart (p := (y, s)) hyM
  dsimp only at hsU hσ hval huniq
  set x₀ := ℓ y
  set J := Ioo (x₀ - r) (x₀ + r)
  let c : ℝ → E := fun x ↦ σ (x, s)
  have hcS : ∀ x ∈ J, c x ∈ M := fun x hx ↦ (hval (x, s) ⟨hx, hsU⟩).1
  have hcℓ : ∀ x ∈ J, ℓ (c x) = x := fun x hx ↦ (hval (x, s) ⟨hx, hsU⟩).2.1
  have hc : ContinuousOn c J := hσ.continuousOn.comp (Continuous.prodMk_left s).continuousOn
    fun x hx ↦ ⟨hx, hsU⟩
  obtain ⟨hxJ, hcy⟩ := huniq (y, s) hyW hyM
  have hcI : ∀ x ∈ J, c x ∈ γ '' I := fun x hx ↦ by
    rw [himg]
    exact (isPreconnected_Ioo.image c hc).subset_connectedComponentIn
      ⟨x₀, hxJ.1, hcy⟩ (show c '' J ⊆ M by rintro _ ⟨z, hz, rfl⟩; exact hcS z hz) ⟨x, hx, rfl⟩
  let ψ : ℝ → ℝ := fun x ↦ inv (c x)
  have hψmem : ∀ x ∈ J, ψ x ∈ I ∧ γ (ψ x) = c x := fun x hx ↦ hinv _ (hcI x hx)
  have hψc : ∀ x ∈ J, ContinuousAt ψ x := fun x hx ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_Ioo (a := x₀ - r) (b := x₀ + r)) x hx
    have hsub : Metric.closedBall x (ε / 2) ⊆ J :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    set Q := Metric.closedBall x (ε / 2)
    have hQ : IsCompact Q := isCompact_closedBall x _
    have hK : IsCompact (I ∩ γ ⁻¹' (c '' Q)) := hprop _
      (image_subset_iff.2 fun z hz ↦ hcS z (hsub hz)) (hQ.image_of_continuousOn (hc.mono hsub))
    have hcont : ContinuousOn ψ Q := by
      rw [continuousOn_iff_isClosed]
      intro Z hZ
      have himgc : IsClosed (γ '' (I ∩ γ ⁻¹' (c '' Q) ∩ Z)) :=
        ((hK.inter_right hZ).image_of_continuousOn
        (hγ.continuousOn.mono (inter_subset_left.trans inter_subset_left))).isClosed
      obtain ⟨u, hu, hueq⟩ := continuousOn_iff_isClosed.1 (hc.mono hsub) _ himgc
      refine ⟨u, hu, ?_⟩
      rw [← hueq]
      ext z
      refine and_congr_left fun hz ↦ ⟨fun h ↦ ⟨ψ z, ⟨⟨(hψmem z (hsub hz)).1,
        ⟨z, hz, (hψmem z (hsub hz)).2.symm⟩⟩, h⟩, (hψmem z (hsub hz)).2⟩, ?_⟩
      rintro ⟨t, ⟨⟨htI, -⟩, htZ⟩, ht⟩
      change ψ z ∈ Z
      rwa [hinj (hψmem z (hsub hz)).1 htI ((hψmem z (hsub hz)).2.trans ht.symm)]
    exact hcont.continuousAt (Metric.closedBall_mem_nhds x (by linarith))
  let D : ℝ → ℝ := fun x ↦ ‖toEuclidean (fibreDeriv σ (x, s) 1)‖
  have hψd : ∀ x ∈ J, HasDerivAt ψ (D x) x := fun x hx ↦ by
    obtain ⟨hψI, hγψ⟩ := hψmem x hx
    obtain ⟨hcx, -, hb, hσd⟩ := hval (x, s) ⟨hx, hsU⟩
    dsimp only at hcx hb hσd
    have hpos : 0 < ℓ (CobordismLow.DimensionOne.unitField v (c x, s)) :=
      one_half_pos.trans hb.1
    have hγd : HasDerivAt γ (CobordismLow.DimensionOne.unitField v (c x, s)) (ψ x) := by
      have := (hγ _ hψI).2.hasDerivAt (hI.mem_nhds hψI)
      rwa [hγψ] at this
    have hℓd : HasDerivAt (fun t ↦ ℓ (γ t))
        (ℓ (CobordismLow.DimensionOne.unitField v (c x, s))) (ψ x) :=
      ℓ.hasFDerivAt.comp_hasDerivAt (ψ x) hγd
    have h := HasDerivAt.of_local_left_inverse (hψc x hx) hℓd hpos.ne'
      (eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun z hz ↦ by
        rw [(hψmem z hz).2, hcℓ z hz])
    have hD : fibreDeriv σ (x, s) 1 = (ℓ (CobordismLow.DimensionOne.unitField v (c x, s)))⁻¹ •
        CobordismLow.DimensionOne.unitField v (c x, s) :=
      ((hσ.hasFDerivAt (q := (x, s)) ⟨hx, hsU⟩).hasDerivAt).unique hσd
    have hDx : D x = (ℓ (CobordismLow.DimensionOne.unitField v (c x, s)))⁻¹ := by
      simp only [D, hD, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
      rw [norm_toEuclidean_unitField hv hcx, mul_one]
    rw [hDx]
    exact h
  have hψs : ContDiffOn ℝ ∞ ψ J := by
    refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).2
      ⟨fun x hx ↦ (hψd x hx).differentiableAt.differentiableWithinAt, ?_⟩
    refine ContDiffOn.congr ?_ fun x hx ↦ (hψd x hx).deriv
    refine ContDiffOn.norm ℝ ?_ fun x hx ↦ ?_
    · refine toEuclidean.contDiff.comp_contDiffOn (ContDiffOn.clm_apply ?_ contDiffOn_const)
      exact fun x hx ↦
        ((hσ.fibreDeriv ((isOpen_Ioo).prod hU)).1 (x, s) ⟨hx, hsU⟩).contDiffWithinAt
    · obtain ⟨hcx, -, hb, hσd⟩ := hval (x, s) ⟨hx, hsU⟩
      dsimp only at hcx hb hσd
      rw [((hσ.hasFDerivAt (q := (x, s)) ⟨hx, hsU⟩).hasDerivAt).unique hσd]
      simpa using ⟨(one_half_pos.trans hb.1).ne', hv.unitField.ne_zero _ hcx⟩
  refine ⟨(fun z ↦ (z, s)) ⁻¹' W ∩ ℓ ⁻¹' J, fun z ↦ ψ (ℓ z),
    (hW.preimage (Continuous.prodMk_left s)).inter (isOpen_Ioo.preimage ℓ.continuous),
    ⟨hyW, hxJ.1⟩, hψs.comp ℓ.contDiff.contDiffOn fun z hz ↦ hz.2, fun z hz hzS ↦ ?_⟩
  have hcz : c (ℓ z) = z := (huniq (z, s) hz.1 hzS).2
  exact ⟨hcz ▸ hcI (ℓ z) hz.2, congrArg inv hcz⟩

/-- In a member all whose components are noncompact there is a smooth function increasing along
the field near any compact part. -/
theorem IsTangentField.exists_smooth_parameter (hv : IsTangentField S v)
    (hopen : ∀ U : Set E, IsOpen U → IsCompact (U ∩ {y | (y, s) ∈ S}) →
      U ∩ {y | (y, s) ∈ S} = ∅)
    {K K' : Set E} (hK' : IsCompact K') (hKK' : ∀ y ∈ K, (y, s) ∈ S ∧
      K' ∈ 𝓝[{y | (y, s) ∈ S}] y) (hK'M : K' ⊆ {y | (y, s) ∈ S}) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ ∀ y ∈ K, 0 < fderiv ℝ g y (v (y, s)) := by
  classical
  set M : Set E := {y | (y, s) ∈ S} with hM
  set u := CobordismLow.DimensionOne.unitField v
  have harc : ∀ y ∈ M, ∃ (I : Set ℝ) (γ : ℝ → E), IsOpen I ∧ IsFlowPath S u s γ I ∧
      γ '' I = connectedComponentIn M y ∧ InjOn γ I ∧
      ∀ C ⊆ M, IsCompact C → IsCompact (I ∩ γ ⁻¹' C) := fun y hy ↦ by
    obtain ⟨I, γ, hI, -, h0, hγ0, hγ, himg, ⟨U, hU, hUA⟩, -, hd⟩ :=
      hv.unitField.exists_componentPath (s := s) (show (y, s) ∈ S from hy)
    refine ⟨I, γ, hI, hγ, himg, hd.resolve_left fun hc ↦ ?_⟩
    have h := hopen U hU (hUA ▸ hc)
    rw [hUA] at h
    exact h.subset (show y ∈ γ '' I from ⟨0, h0, hγ0⟩)
  choose! I γ hI hγ himg hinj hprop using harc
  let base : Set E → E := fun C ↦ if h : C.Nonempty then h.choose else 0
  let bpt : E → E := fun y ↦ base (connectedComponentIn M y)
  have hb : ∀ y ∈ M, bpt y ∈ M ∧
      connectedComponentIn M (bpt y) = connectedComponentIn M y := fun y hy ↦ by
    have h : (connectedComponentIn M y).Nonempty := ⟨y, mem_connectedComponentIn hy⟩
    have hm : bpt y ∈ connectedComponentIn M y := by
      simp only [bpt, base, dif_pos h]
      exact h.choose_spec
    exact ⟨connectedComponentIn_subset _ _ hm, (connectedComponentIn_eq hm).symm⟩
  let par : E → ℝ := fun y ↦ Function.invFunOn (γ (bpt y)) (I (bpt y)) y
  let t : E → Set ℝ := fun y ↦ if y ∈ K' then {par y} else univ
  have ht : ∀ y, Convex ℝ (t y) := fun y ↦ by
    by_cases h : y ∈ K' <;> simp [t, h, convex_univ, convex_singleton]
  have hloc : ∀ y : E, ∃ O ∈ 𝓝 y, ∃ g : E → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ g O ∧ ∀ z ∈ O, g z ∈ t z := fun y ↦ by
    by_cases hyK : y ∈ K'
    · obtain ⟨hb₁, hb₂⟩ := hb y (hK'M hyK)
      have himg' : γ (bpt y) '' I (bpt y) = connectedComponentIn M y :=
        (himg _ hb₁).trans hb₂
      obtain ⟨O, g, hO, hyO, hg, hgval⟩ := hv.exists_local_parameter (hI _ hb₁) (hγ _ hb₁)
        (hinj _ hb₁) (hprop _ hb₁) (himg' ▸ mem_connectedComponentIn (hK'M hyK)) himg'
      refine ⟨O, hO.mem_nhds hyO, g, hg.contMDiffOn, fun z hz ↦ ?_⟩
      by_cases hzK : z ∈ K'
      · obtain ⟨hzI, hgz⟩ := hgval z hz (hK'M hzK)
        have hzc : connectedComponentIn M y = connectedComponentIn M z :=
          connectedComponentIn_eq (himg' ▸ hzI)
        simp only [t, if_pos hzK, mem_singleton_iff, par, bpt, ← hzc]
        exact hgz
      · simp [t, hzK]
    · exact ⟨K'ᶜ, hK'.isClosed.isOpen_compl.mem_nhds hyK, fun _ ↦ 0, contMDiffOn_const,
        fun z hz ↦ by simp [t, show z ∉ K' from hz]⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, E) ht hloc
  refine ⟨g, contMDiff_iff_contDiff.1 g.contMDiff, fun y hy ↦ ?_⟩
  obtain ⟨hyM, hnhds⟩ := hKK' y hy
  obtain ⟨hb₁, hb₂⟩ := hb y hyM
  obtain ⟨x, hx, hxy⟩ : y ∈ γ (bpt y) '' I (bpt y) := by
    rw [himg _ hb₁, hb₂]
    exact mem_connectedComponentIn hyM
  have hpath := hγ _ hb₁
  have hev : ∀ᶠ z in 𝓝 x, g (γ (bpt y) z) = z := by
    have hI' : I (bpt y) ∈ 𝓝 x := (hI _ hb₁).mem_nhds hx
    have hmem : ∀ᶠ z in 𝓝 x, γ (bpt y) z ∈ K' := by
      have htend : Tendsto (γ (bpt y)) (𝓝 x) (𝓝[M] y) :=
        tendsto_nhdsWithin_iff.2 ⟨by
            have h := (hpath.continuousOn.continuousAt hI').tendsto
            rwa [hxy] at h,
          eventually_of_mem hI' fun z hz ↦ (hpath z hz).1⟩
      exact htend hnhds
    filter_upwards [hmem, hI'] with z hz hzI
    have hzc : connectedComponentIn M (γ (bpt y) z) = connectedComponentIn M y := by
      refine (connectedComponentIn_eq ?_).symm
      rw [← hb₂, ← himg _ hb₁]
      exact ⟨z, hzI, rfl⟩
    have hpar := hg (γ (bpt y) z)
    simp only [t, if_pos hz, mem_singleton_iff, par, bpt, hzc] at hpar
    rw [hpar]
    exact (hinj _ hb₁).leftInvOn_invFunOn hzI
  have hgd : Differentiable ℝ g :=
    (contMDiff_iff_contDiff.1 g.contMDiff).differentiable (by simp)
  have hd : HasDerivAt (fun z ↦ g (γ (bpt y) z)) (fderiv ℝ g y (u (y, s))) x := by
    have h := ((hpath x hx).2.hasDerivAt ((hI _ hb₁).mem_nhds hx))
    rw [hxy] at h
    have hg' : HasFDerivAt g (fderiv ℝ g y) (γ (bpt y) x) := by
      rw [hxy]
      exact (hgd y).hasFDerivAt
    exact hg'.comp_hasDerivAt x h
  have h1 : fderiv ℝ g y (u (y, s)) = 1 :=
    hd.unique ((hasDerivAt_id x).congr_of_eventuallyEq hev)
  have hnorm : (0 : ℝ) < ‖toEuclidean (v (y, s))‖ := by simpa using hv.ne_zero _ hyM
  have hvu : v (y, s) = ‖toEuclidean (v (y, s))‖ • u (y, s) := by
    simp only [u, CobordismLow.DimensionOne.unitField, smul_inv_smul₀ hnorm.ne']
  rw [hvu, map_smul, h1, smul_eq_mul, mul_one]
  exact hnorm

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- At each parameter of an open framed family there is, near a compact part of the box, a smooth
function increasing along the framing. -/
theorem exists_smooth_parameter {σ : BordismFamily 1 m k a.len} (φ : Framing σ.total)
    (hσ : HasNoCompactPiece σ) (s : Canon.TopologicalSimplex a.len) {T : Set ℝ} (hT : IsCompact T)
    (hbox : T ⊆ Ioo ((σ.intervals 0).lo 0 s) ((σ.intervals 0).hi (Fin.last _) s)) :
    ∃ (N : ℕ) (g : (Fin N → ℝ) × (Fin 1 → ℝ) → ℝ), ContDiff ℝ ∞ g ∧
      (∀ p ∈ σ.total, ∀ j, N ≤ j → p.1.1 j = 0) ∧
      ∀ p : σ.total, p.1.2 = s → p.1.1.2 0 ∈ T →
        0 < fderiv ℝ g (projLinear 1 N p.1.1) (projLinear 1 N (φ.vec p 0)) := by
  obtain ⟨N, hN, hS⟩ := σ.isBordismFamily_total.exists_chart
  rcases T.eq_empty_or_nonempty with rfl | hne
  · exact ⟨N, 0, contDiff_const, hN, fun p _ h ↦ absurd h (notMem_empty _)⟩
  obtain ⟨c₀, hc₀, hmin⟩ := hT.exists_isLeast hne
  obtain ⟨c₁, hc₁, hmax⟩ := hT.exists_isGreatest hne
  obtain ⟨α, hα⟩ := exists_between (hbox hc₀).1
  obtain ⟨β, hβ⟩ := exists_between (hbox hc₁).2
  set win : Set (Canon.Bordism.Ambient 1) := memberAt σ s ∩ (fun e ↦ e.2 0) ⁻¹' Icc α β
  set MN : Set ((Fin N → ℝ) × (Fin 1 → ℝ)) := {y | (y, s) ∈ inclPoint N ⁻¹' σ.total}
  have hincl : ∀ y, y ∈ MN ↔ inclLinear 1 N y ∈ memberAt σ s := fun y ↦ by
    change inclPoint N (y, s) ∈ σ.total ↔ _
    rw [inclPoint_eq]
    rfl
  have hproj : ∀ e ∈ memberAt σ s, projLinear 1 N e ∈ MN ∧
      inclLinear 1 N (projLinear 1 N e) = e := fun e he ↦
    ⟨mem_preimage_inclPoint_iff hN (show (e, s) ∈ σ.total from he),
      inclLinear_projLinear_of_mem hN (show (e, s) ∈ σ.total from he)⟩
  have hopen : ∀ U : Set ((Fin N → ℝ) × (Fin 1 → ℝ)), IsOpen U → IsCompact (U ∩ MN) →
      U ∩ MN = ∅ := fun U hU hc ↦ by
    have heq : projLinear 1 N ⁻¹' U ∩ memberAt σ s = inclLinear 1 N '' (U ∩ MN) := by
      refine Subset.antisymm (fun e he ↦ ⟨_, ⟨he.1, (hproj e he.2).1⟩, (hproj e he.2).2⟩) ?_
      rintro _ ⟨y, ⟨hyU, hy⟩, rfl⟩
      exact ⟨show projLinear 1 N (inclLinear 1 N y) ∈ U by rwa [projLinear_inclLinear],
        (hincl y).1 hy⟩
    have h := hσ s _ (hU.preimage (projLinear 1 N).continuous)
      (by rw [heq]; exact hc.image (inclLinear 1 N).continuous)
    rw [heq, image_eq_empty] at h
    exact h
  obtain ⟨g, hg, hpos⟩ := (isTangentField_coordField (φ := φ) hN hS).exists_smooth_parameter
    (s := s) hopen (K := {y | y ∈ MN ∧ y.2 0 ∈ T}) (K' := projLinear 1 N '' win)
    ((isCompact_member_window σ hα.1 hβ.2).image (projLinear 1 N).continuous)
    (fun y hy ↦ ⟨hy.1, by
      refine mem_nhdsWithin.2 ⟨(fun z ↦ z.2 0) ⁻¹' Ioo α β, isOpen_Ioo.preimage (by fun_prop),
        ⟨hα.2.trans_le (hmin hy.2), lt_of_le_of_lt (hmax hy.2) hβ.1⟩, fun z hz ↦ ?_⟩
      exact ⟨inclLinear 1 N z, ⟨(hincl z).1 hz.2, Ioo_subset_Icc_self hz.1⟩,
        projLinear_inclLinear z⟩⟩)
    (by
      rintro _ ⟨e, he, rfl⟩
      exact (hproj e he.1).1)
  refine ⟨N, g, hg, hN, fun p hps hpT ↦ ?_⟩
  obtain ⟨⟨e, s'⟩, hp⟩ := p
  obtain rfl : s' = s := hps
  have h := hpos (projLinear 1 N e) ⟨(hproj e hp).1, hpT⟩
  rw [coordField, inclPoint_projLinear (hN _ hp), framingVec_of_mem φ hp] at h
  exact h

end CobordismLow.DimensionOne
