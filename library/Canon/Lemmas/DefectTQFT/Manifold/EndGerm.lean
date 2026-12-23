/-
The germ that carries a parametrisation of a cylinder to a collar near a point of an end.
-/
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.DefectTQFT.Manifold.InverseNearCompact
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Transport
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Germs at an end of a cylinder

A map `q` of the cylinder `[0, 1] × S` into a manifold with boundary which restricts near a point
of one end to the bottom of a collar `K`, and has injective differential there, becomes equal to
the collar after precomposition with a germ of the half space which fixes the boundary plane and
goes strictly into the half space.  The germ is the inverse of the collar coordinates of `q`,
extended across the plane.

## Main results

* `DefectTQFT.exists_end_germ`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT

variable {S Y M : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- **The germ at a point of an end.** -/
theorem exists_end_germ {t₀ σ : ℝ} (ht : t₀ = 0 ∧ σ = 1 ∨ t₀ = 1 ∧ σ = -1)
    {q : Icc (0 : ℝ) 1 × S → M} {K : EuclideanHalfSpace 1 × Y → M} {γ : S → Y} {m : S}
    (hK : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ K (halfLineMk 0, γ m))
    (hγ : IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ γ m) (hq : Continuous q)
    (hqs : ∀ᶠ a in 𝓝 (projIcc (0 : ℝ) 1 zero_le_one t₀, m),
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q a)
    (hqd : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) q
      (projIcc (0 : ℝ) 1 zero_le_one t₀, m)))
    (h0 : ∀ᶠ y in 𝓝 m, q (projIcc (0 : ℝ) 1 zero_le_one t₀, y) = K (halfLineMk 0, γ y)) :
    ∃ (W : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
      (g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2)), IsOpen W ∧
      ((0 : ℝ), extChartAt (𝓡 2) m m) ∈ W ∧ ContDiffOn ℝ ∞ g W ∧
      (∀ w, ((0 : ℝ), w) ∈ W → g (0, w) = (0, w)) ∧
      0 < (fderiv ℝ g (0, extChartAt (𝓡 2) m m) (1, 0)).1 ∧
      (∀ x ∈ W, x.2 ∈ (extChartAt (𝓡 2) m).target ∧ (g x).2 ∈ (extChartAt (𝓡 2) m).target ∧
        |(g x).1| < 1) ∧
      (∀ x ∈ W, 0 ≤ x.1 → 0 ≤ (g x).1 →
        q (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * (g x).1),
          (extChartAt (𝓡 2) m).symm (g x).2) =
            K (halfLineMk x.1, γ ((extChartAt (𝓡 2) m).symm x.2))) ∧
      ∀ᶠ y in 𝓝 ((0 : ℝ), extChartAt (𝓡 2) m m), 0 ≤ y.1 → ∀ x ∈ W, 0 ≤ x.1 →
        q (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * y.1), (extChartAt (𝓡 2) m).symm y.2) =
          K (halfLineMk x.1, γ ((extChartAt (𝓡 2) m).symm x.2)) → g x = y := by
  set e := extChartAt (𝓡 2) m with he
  set w₀ := e m with hw₀
  have hσ : σ * σ = 1 := by rcases ht with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have htI : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, t₀ + σ * s ∈ Icc (0 : ℝ) 1 := fun s hs => by
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> constructor <;> linarith [hs.1, hs.2]
  have hrev : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ σ * (t - t₀) := fun t h => by
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [h.1, h.2]
  have hetgt : IsOpen e.target := isOpen_extChartAt_target m
  have hw₀t : w₀ ∈ e.target := mem_extChartAt_target m
  have hcw₀ : e.symm w₀ = m := extChartAt_to_inv m
  set a₀ : Icc (0 : ℝ) 1 × S := (projIcc (0 : ℝ) 1 zero_le_one t₀, m) with ha₀
  -- the coordinates of the collar
  let j : EuclideanHalfSpace 1 × S → M := fun u => K (Prod.map id γ u)
  have hj : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ j (halfLineMk 0, m) :=
    IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) M
      (IsLocalDiffeomorphAt.prodMap
        ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph _) hγ) hK
  have hj0 : q a₀ = j (halfLineMk 0, m) := h0.self_of_nhds
  set L := hj.localInverse with hL
  let coord : M → ℝ × EuclideanSpace ℝ (Fin 2) := fun p => (halfLineCoord (L p).1, e (L p).2)
  set A : Set M := L.source ∩ (fun p => (L p).2) ⁻¹' e.source with hA
  have hAo : IsOpen A := (continuous_snd.comp_continuousOn
    hj.contmdiffOn_localInverse.continuousOn).isOpen_inter_preimage hj.localInverse_open_source
      (isOpen_extChartAt_source m)
  have hLm : L (j (halfLineMk 0, m)) = (halfLineMk 0, m) :=
    hj.localInverse_left_inv hj.localInverse_mem_target
  have ha₀A : q a₀ ∈ A := by
    rw [hj0]
    refine ⟨hj.localInverse_mem_source, ?_⟩
    show (L (j (halfLineMk 0, m))).2 ∈ e.source
    rw [hLm]
    exact mem_extChartAt_source m
  have hcoord : ∀ p ∈ A,
      ContMDiffAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ coord p := fun p hp => by
    have hLs : ContMDiffAt (𝓡∂ (2 + 1)) ((𝓡∂ 1).prod (𝓡 2)) ∞ L p :=
      hj.contmdiffOn_localInverse.contMDiffAt (hj.localInverse_open_source.mem_nhds hp.1)
    exact (contMDiff_halfLineCoord.contMDiffAt.comp p (contMDiffAt_fst.comp p hLs)).prodMk_space
      ((contMDiffAt_extChartAt' (by simpa [he] using hp.2)).comp p (contMDiffAt_snd.comp p hLs))
  -- the parameters near the end
  let slab : ℝ × EuclideanSpace ℝ (Fin 2) → Icc (0 : ℝ) 1 × S := fun z =>
    (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * z.1), e.symm z.2)
  have hslabc : ∀ z, z.2 ∈ e.target → ContinuousAt slab z := fun z hz =>
    (((continuous_projIcc.comp (continuous_const.add
      (continuous_const.mul continuous_fst)))).continuousAt).prodMk
      (((continuousOn_extChartAt_symm m).continuousAt (hetgt.mem_nhds hz)).comp
        continuous_snd.continuousAt)
  have hslab₀ : slab (0, w₀) = a₀ := by simp [slab, a₀, hcw₀]
  set U : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := interior {z | |z.1| < 1 ∧ z.2 ∈ e.target ∧
    q (slab z) ∈ A ∧ ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q (slab z)} with hU
  have hU₀ : ((0 : ℝ), w₀) ∈ U := by
    refine mem_interior_iff_mem_nhds.2 ?_
    have hs : ContinuousAt slab (0, w₀) := hslabc _ hw₀t
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds
        (show |((0 : ℝ), w₀).1| < 1 by simp),
      continuous_snd.continuousAt.preimage_mem_nhds (hetgt.mem_nhds hw₀t),
      (hq.continuousAt.comp hs).preimage_mem_nhds (hAo.mem_nhds (by
        rw [Function.comp_apply, hslab₀]; exact ha₀A)),
      hs.eventually (by rw [hslab₀]; exact hqs)] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hUmem : ∀ z ∈ U, |z.1| < 1 ∧ z.2 ∈ e.target ∧ q (slab z) ∈ A ∧
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q (slab z) :=
    fun z hz => interior_subset (s := {z | |z.1| < 1 ∧ z.2 ∈ e.target ∧ q (slab z) ∈ A ∧
      ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ q (slab z)}) hz
  let F : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun z => coord (q (slab z))
  have hF : ContDiffOn ℝ ∞ F (U ∩ {z | 0 ≤ z.1}) := by
    intro z hz
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hUmem z hz.1
    refine contMDiffWithinAt_iff_contDiffWithinAt.1
      ((hcoord _ hz3).comp_contMDiffWithinAt z (hz4.comp_contMDiffWithinAt z ?_))
    refine ContMDiffWithinAt.prodMk ?_ ?_
    · exact (contMDiffOn_projIcc _ (hseg _ ⟨hz.2, (abs_lt.1 hz1).2.le⟩)).comp z
        ((show ContDiff ℝ ∞ fun x : ℝ × EuclideanSpace ℝ (Fin 2) => t₀ + σ * x.1 by
          fun_prop).contMDiff.contMDiffAt.contMDiffWithinAt)
        fun x (hx : x ∈ U ∩ {z | 0 ≤ z.1}) => hseg _ ⟨hx.2, (abs_lt.1 (hUmem x hx.1).1).2.le⟩
    · exact (((contMDiffOn_extChartAt_symm (n := ∞) m).contMDiffAt (hetgt.mem_nhds hz2)).comp z
        contDiff_snd.contMDiff.contMDiffAt).contMDiffWithinAt
  obtain ⟨G, O, hO, hO₀, hOU, hG, hGF⟩ := exists_contDiff_eqOn_half isOpen_interior hF
    isCompact_singleton (singleton_subset_iff.2 hU₀)
  have hO₀' : ((0 : ℝ), w₀) ∈ O := hO₀ rfl
  -- near the point the collar coordinates of a point with collar parameters are the parameters
  set B : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (univ ×ˢ e.target) ∩ (fun x => (halfLineMk x.1, e.symm x.2)) ⁻¹' L.target with hB
  have hBo : IsOpen B := ((continuous_halfLineMk.comp continuous_fst).continuousOn.prodMk
    ((continuousOn_extChartAt_symm m).comp continuous_snd.continuousOn
      fun x hx => hx.2)).isOpen_inter_preimage (isOpen_univ.prod hetgt) L.open_target
  have hB₀ : ((0 : ℝ), w₀) ∈ B := ⟨⟨mem_univ _, hw₀t⟩, by
    show (halfLineMk 0, e.symm w₀) ∈ L.target
    rw [hcw₀]
    exact hj.localInverse_mem_target⟩
  have hBeq : ∀ x ∈ B, 0 ≤ x.1 → coord (K (halfLineMk x.1, γ (e.symm x.2))) = x :=
    fun x hx hx0 => by
    have h : L (j (halfLineMk x.1, e.symm x.2)) = (halfLineMk x.1, e.symm x.2) :=
      hj.localInverse_left_inv hx.2
    show (halfLineCoord (L (j (halfLineMk x.1, e.symm x.2))).1,
      e (L (j (halfLineMk x.1, e.symm x.2))).2) = x
    rw [h, halfLineCoord_mk_of_nonneg hx0, e.right_inv hx.1.2]
  have hAeq : ∀ p ∈ A, p = K (halfLineMk (coord p).1, γ (e.symm (coord p).2)) := fun p hp => by
    show p = j (halfLineMk (halfLineCoord (L p).1), e.symm (e (L p).2))
    rw [halfLineMk_coord, e.left_inv hp.2]
    exact (hj.localInverse_right_inv hp.1).symm
  -- on the plane nothing moves
  obtain ⟨P₀, hP₀, hP₀o, hw₀P₀⟩ := eventually_nhds_iff.1
    (((continuousOn_extChartAt_symm m).continuousAt (hetgt.mem_nhds hw₀t)).eventually
      (hcw₀.symm ▸ h0))
  have hplane : ∀ w ∈ P₀, ((0 : ℝ), w) ∈ O → ((0 : ℝ), w) ∈ B → G (0, w) = (0, w) := by
    intro w hw hwO hwB
    rw [hGF _ hwO le_rfl]
    show coord (q (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * 0), e.symm w)) = _
    rw [mul_zero, add_zero, hP₀ w hw]
    exact hBeq _ hwB le_rfl
  -- the differential of the extension
  set D := fderiv ℝ G ((0 : ℝ), w₀) with hD
  have hGd : HasFDerivAt G D ((0 : ℝ), w₀) := (hG.differentiable (by simp) _).hasFDerivAt
  have hG₀ : G (0, w₀) = (0, w₀) := hplane w₀ hw₀P₀ hO₀' hB₀
  have hD0 : ∀ v, D (0, v) = (0, v) := by
    have hline : (fun w => G ((0 : ℝ), w)) =ᶠ[𝓝 w₀] fun w => ((0 : ℝ), w) := by
      filter_upwards [hP₀o.mem_nhds hw₀P₀,
        ((continuous_const.prodMk continuous_id).tendsto w₀).eventually (hO.mem_nhds hO₀'),
        ((continuous_const.prodMk continuous_id).tendsto w₀).eventually (hBo.mem_nhds hB₀)]
        with w h1 h2 h3
      exact hplane w h1 h2 h3
    exact fun v => DFunLike.congr_fun ((hGd.comp w₀ ((hasFDerivAt_const (0 : ℝ) w₀).prodMk
      (hasFDerivAt_id w₀))).unique (((hasFDerivAt_const (0 : ℝ) w₀).prodMk
        (hasFDerivAt_id w₀)).congr_of_eventuallyEq hline)) v
  have hd0 : 0 ≤ (D (1, 0)).1 := by
    have h1 : HasDerivAt (fun s : ℝ => (G (s, w₀)).1) (D (1, 0)).1 0 :=
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.comp_hasDerivAt 0
        (hGd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 w₀)))
    refine ge_of_tendsto h1.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hO.mem_nhds hO₀'))] with s (hs : 0 < s) hsO
    rw [zero_add, hG₀, hGF (s, w₀) hsO hs.le]
    simp only [smul_eq_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.2 hs.le) (halfLineCoord_nonneg _)
  have hDbij : Bijective D := by
    let θ : Icc (0 : ℝ) 1 × S → ℝ × EuclideanSpace ℝ (Fin 2) :=
      fun a => (σ * ((a.1 : ℝ) - t₀), e a.2)
    have hθ₀ : θ a₀ = (0, w₀) := by simp [θ, a₀, w₀, projIcc_of_mem zero_le_one htI]
    have hθd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) θ a₀ :=
      MDifferentiableAt.prodMk_space
        ((((show ContDiff ℝ ∞ fun t : ℝ => σ * (t - t₀) by fun_prop).contMDiff.comp
          (contMDiff_subtypeVal_Icc.comp contMDiff_fst)) a₀).mdifferentiableAt (by simp))
        ((mdifferentiableAt_extChartAt (mem_chart_source _ m)).comp a₀ mdifferentiableAt_snd)
    have heq : G ∘ θ =ᶠ[𝓝 a₀] coord ∘ q := by
      filter_upwards [hθd.continuousAt.preimage_mem_nhds (hO.mem_nhds (hθ₀.symm ▸ hO₀')),
        continuous_snd.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := 𝓡 2) m)]
        with a ha hae
      show G (θ a) = coord (q a)
      rw [hGF _ ha (hrev _ a.1.2)]
      show coord (q (projIcc (0 : ℝ) 1 zero_le_one (t₀ + σ * (σ * ((a.1 : ℝ) - t₀))),
        e.symm (e a.2))) = _
      rw [show t₀ + σ * (σ * ((a.1 : ℝ) - t₀)) = (a.1 : ℝ) by
        linear_combination ((a.1 : ℝ) - t₀) * hσ, projIcc_val, e.left_inv hae]
    -- the collar coordinates of `q` have injective differential
    have hcd : Injective (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) coord
        (q a₀)) := by
      let Λ : EuclideanHalfSpace 1 × S → ℝ × EuclideanSpace ℝ (Fin 2) :=
        fun u => (halfLineCoord u.1, e u.2)
      have hLd := hj.localInverse_isLocalDiffeomorphAt
      have hΛ := ((hasMFDerivAt_halfLineCoord (halfLineMk 0)).comp
        (halfLineMk 0, m) (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) (halfLineMk 0, m))).prodMk
        ((mdifferentiableAt_extChartAt (mem_chart_source _ m)).hasMFDerivAt.comp
          (halfLineMk 0, m) (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) (halfLineMk 0, m)))
      rw [mfderiv_extChartAt_self] at hΛ
      have hΛd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) Λ
          (halfLineMk 0, m) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact hΛ.mdifferentiableAt
      have hΛi : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) Λ
          (halfLineMk 0, m)) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        rw [show mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) Λ (halfLineMk 0, m) = _
          from hΛ.mfderiv]
        intro v v' hv
        have h1 : (v.1 : EuclideanSpace ℝ (Fin 1)) 0 = (v'.1 : EuclideanSpace ℝ (Fin 1)) 0 :=
          congrArg Prod.fst hv
        have h2 : v.2 = v'.2 := (congrArg Prod.snd hv :)
        refine Prod.ext (PiLp.ext fun i => ?_) h2
        rw [Subsingleton.elim i 0]
        exact h1
      rw [hj0]
      rw [show coord = Λ ∘ L from rfl,
        mfderiv_comp (I' := (𝓡∂ 1).prod (𝓡 2)) _ (by rw [hLm]; exact hΛd)
          (hLd.mdifferentiableAt (by simp))]
      rw [hLm]
      exact hΛi.comp (hLd.bijective_mfderiv (by simp)).injective
    have hinj : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
        (G ∘ θ) a₀) := by
      rw [heq.mfderiv_eq, mfderiv_comp a₀ ((hcoord _ ha₀A).mdifferentiableAt (by simp))
        (hqs.self_of_nhds.mdifferentiableAt (by simp))]
      exact hcd.comp hqd
    rw [mfderiv_comp a₀ (by rw [hθ₀]; exact hGd.differentiableAt.mdifferentiableAt) hθd,
      mfderiv_eq_fderiv, hθ₀] at hinj
    set T : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin 2) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) θ a₀ with hT
    have hcomp : Injective fun v => D (T v) := hinj
    have hTs : Surjective T :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := T.toLinearMap)
        (by simp)).1 (fun v v' h => hcomp (congrArg D h))
    have hDi : Injective D := fun v v' h => by
      obtain ⟨a, rfl⟩ := hTs v
      obtain ⟨b, rfl⟩ := hTs v'
      rw [hcomp h]
    exact ⟨hDi, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).1 hDi⟩
  -- the inverse
  obtain ⟨Φ, hΦ₀, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞)
    (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (J := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)))
    (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y => hG.contMDiff y) (by rw [mfderiv_eq_fderiv]; exact hDbij)
  set N₀ : Set (ℝ × EuclideanSpace ℝ (Fin 2)) := Φ.source ∩ O with hN₀
  have hN₀o : IsOpen N₀ := Φ.open_source.inter hO
  let g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ × EuclideanSpace ℝ (Fin 2) := Φ.symm
  set W : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    Φ.target ∩ g ⁻¹' O ∩ B ∩ (fun x => ((0 : ℝ), x.2)) ⁻¹' (N₀ ∩ B ∩ Prod.snd ⁻¹' P₀) with hW
  have hg : ContDiffOn ℝ ∞ g Φ.target := contMDiffOn_iff_contDiffOn.1 Φ.contMDiffOn_invFun
  have hWo : IsOpen W := ((hg.continuousOn.isOpen_inter_preimage Φ.open_target hO).inter
    hBo).inter (((hN₀o.inter hBo).inter (hP₀o.preimage continuous_snd)).preimage
      (continuous_const.prodMk continuous_snd))
  have hGΦ : ∀ y ∈ N₀, Φ y = G y := fun y hy => (hΦ hy.1).symm
  have hback : ∀ y ∈ N₀, g (G y) = y := fun y hy => by
    rw [← hGΦ y hy]
    exact Φ.left_inv hy.1
  have huniq : ∀ y ∈ N₀, 0 ≤ y.1 → ∀ x ∈ W, 0 ≤ x.1 →
      q (slab y) = K (halfLineMk x.1, γ (e.symm x.2)) → g x = y := fun y hy hy0 x hx hx0 h => by
    rw [← hback y hy, hGF y hy.2 hy0]
    show g x = g (coord (q (slab y)))
    rw [h, hBeq x hx.1.2 hx0]
  have hgfix : ∀ w, ((0 : ℝ), w) ∈ W → g (0, w) = (0, w) := fun w hw => by
    conv_lhs => rw [← hplane w hw.2.2 hw.2.1.1.2 hw.2.1.2]
    exact hback _ hw.2.1.1
  have hW₀ : ((0 : ℝ), w₀) ∈ W := by
    have hN : ((0 : ℝ), w₀) ∈ N₀ := ⟨hΦ₀, hO₀'⟩
    have h1 := hback _ hN
    rw [hG₀] at h1
    refine ⟨⟨⟨?_, by rw [mem_preimage, h1]; exact hO₀'⟩, hB₀⟩, ⟨hN, hB₀⟩, hw₀P₀⟩
    rw [← hG₀, ← hGΦ _ hN]
    exact Φ.map_source hΦ₀
  refine ⟨W, g, hWo, hW₀, hg.mono fun x hx => hx.1.1.1, hgfix, ?_,
    fun x hx => ⟨hx.1.2.1.2, (hUmem _ (hOU hx.1.1.2)).2.1, (hUmem _ (hOU hx.1.1.2)).1⟩,
    fun x hx _ hg0 => ?_, eventually_of_mem (hN₀o.mem_nhds ⟨hΦ₀, hO₀'⟩) huniq⟩
  · obtain ⟨⟨a, b⟩, hab⟩ := hDbij.2 (1, 0)
    have hgd : fderiv ℝ g (0, w₀) (D (a, b)) = (a, b) := by
      have hgG : g ∘ G =ᶠ[𝓝 ((0 : ℝ), w₀)] id :=
        eventually_of_mem (hN₀o.mem_nhds ⟨hΦ₀, hO₀'⟩) hback
      have hgd' : DifferentiableAt ℝ g (G (0, w₀)) := by
        rw [hG₀]
        exact (hg.contDiffAt (Φ.open_target.mem_nhds hW₀.1.1.1)).differentiableAt (by simp)
      have h1 := hgG.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp _ hgd' hGd.differentiableAt, fderiv_id, hG₀] at h1
      exact DFunLike.congr_fun h1 (a, b)
    have h2 : D (a, b) = a • D (1, 0) + (0, b) := by
      rw [← hD0 b, ← map_smul, ← map_add]
      simp
    rw [hab] at hgd
    rw [hgd]
    have h3 : (1 : ℝ) = a * (D (1, 0)).1 := by simpa using congrArg Prod.fst (hab.symm.trans h2)
    exact pos_of_mul_pos_left (by linarith) hd0
  · have hy : G (g x) = x := (hΦ (Φ.symm.map_source hx.1.1.1)).trans (Φ.right_inv hx.1.1.1)
    have h := hAeq _ (hUmem _ (hOU hx.1.1.2)).2.2.1
    rw [show coord (q (slab (g x))) = x from (hGF _ hx.1.1.2 hg0).symm.trans hy] at h
    exact h

end DefectTQFT

end
