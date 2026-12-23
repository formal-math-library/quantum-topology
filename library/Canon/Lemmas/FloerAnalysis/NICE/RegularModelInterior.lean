/-
The variations of a model disc over the open strip.
-/
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelFamily
import Canon.Lemmas.FloerAnalysis.NICE.RegularModelSlots
import Canon.Lemmas.FloerAnalysis.NICE.RegularPoints
import Canon.Lemmas.FloerAnalysis.NICE.RegularSlots
import Canon.Lemmas.FloerAnalysis.NICE.VariationFamily

/-!
# The variations of a model disc over the open strip

A disc whose points are the roots of the coefficients `e ζ` in a chart and constants `c k` has the
variations `W ζ z`: the roots of `e ζ + de ζ z` and the constants moved in their charts along
`exp (i θ_k ζ) τ_k`.  They are holomorphic and independent, and in the slots of the tuples near a
tuple of the model a moving slot changes by the rate times the velocity of the disc along the
time.

## Main results

* `FloerAnalysis.NICE.IsModelVariation.contMDiffAt`,
  `FloerAnalysis.NICE.IsModelVariation.injective_flatDeriv`: holomorphy and independence.
* `FloerAnalysis.NICE.IsModelVariation.fderiv_slot`: the derivatives of the slots.
-/

open Set Metric Filter Topology SymmetricProductSpace Complex
open HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis

namespace NICE

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d n : ℕ}

/-- Bookkeeping for this folder: the constant point with index `l` moved in its chart. -/
def variationSlot (c : Fin d → S) (θ : Fin d → ℝ) (τ : Fin d → ℂ) (ζ : ℂ) (l : Fin d) (z : ℂ) :
    S :=
  (chartAt ℂ (c l)).symm (chartAt ℂ (c l) (c l) + z * (cexp (Complex.I * θ l * ζ) * τ l))

/-- Moved by zero a constant point stays. -/
@[simp]
theorem variationSlot_zero (c : Fin d → S) (θ : Fin d → ℝ) (τ : Fin d → ℂ) (ζ : ℂ) (l : Fin d) :
    variationSlot c θ τ ζ l 0 = c l := by
  simp [variationSlot]

/-- The moved constant point is read in its chart for small variations. -/
theorem eventually_chart_variationSlot (c : Fin d → S) (θ : Fin d → ℝ) (τ : Fin d → ℂ) (ζ : ℂ)
    (l : Fin d) :
    (fun z : Fin d → ℂ => chartAt ℂ (c l) (variationSlot c θ τ ζ l (z l))) =ᶠ[𝓝 0]
      fun z => chartAt ℂ (c l) (c l) + z l * (cexp (Complex.I * θ l * ζ) * τ l) := by
  have hc : Continuous fun z : Fin d → ℂ =>
      chartAt ℂ (c l) (c l) + z l * (cexp (Complex.I * θ l * ζ) * τ l) := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds ((chartAt ℂ (c l)).open_target.mem_nhds
    (x := chartAt ℂ (c l) (c l) + (0 : Fin d → ℂ) l * (cexp (Complex.I * θ l * ζ) * τ l))
    (by simp))] with z hz
  exact (chartAt ℂ (c l)).right_inv hz

variable [RiemannSurface S] [Nonempty S]

omit [Nonempty S] in
/-- The moved constant point is holomorphic in the point of the strip and the variation. -/
theorem contMDiffAt_variationSlot (c : Fin d → S) (θ : Fin d → ℝ) (τ : Fin d → ℂ) (l : Fin d)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ} {g : V → ℂ} {v : V}
    (hf : AnalyticAt ℂ f v) (hg : AnalyticAt ℂ g v) (h0 : g v = 0) :
    ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ) ω (fun w => variationSlot c θ τ (f w) l (g w)) v := by
  have h1 : AnalyticAt ℂ
      (fun w => chartAt ℂ (c l) (c l) + g w * (cexp (Complex.I * θ l * f w) * τ l)) v :=
    analyticAt_const.add (hg.mul (((analyticAt_const.mul hf).cexp).mul analyticAt_const))
  have h2 : chartAt ℂ (c l) (c l) + g v * (cexp (Complex.I * θ l * f v) * τ l) ∈
      (chartAt ℂ (c l)).target := by simp [h0]
  exact ContMDiffAt.comp v
    ((contMDiffOn_chart_symm (I := 𝓘(ℂ))).contMDiffAt ((chartAt ℂ (c l)).open_target.mem_nhds h2))
    (contMDiffAt_iff_contDiffAt.2 h1.contDiffAt)

omit [Nonempty S] in
/-- A differentiable map into the surface near a point of the open chart, read by the coordinate
and in a holomorphic chart. -/
theorem DiscChart.fderiv_chart_eq (C : DiscChart S) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {h : G → S} {a : G} {m : ℂ} (hm : ‖m‖ < 1) {ψ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hh : MDifferentiableAt 𝓘(ℝ, G) 𝓘(ℝ, ℂ) h a)
    (ha : h a = C.param m) (hsrc : h a ∈ ψ.source) :
    DifferentiableAt ℝ (fun b => C.coord (h b)) a ∧ ∀ v,
      fderiv ℝ (fun b => ψ (h b)) a v =
        deriv (fun z => ψ (C.param z)) m * fderiv ℝ (fun b => C.coord (h b)) a v := by
  have hmb := mem_ball_zero_iff.2 hm
  have hU : C.param '' ball 0 1 ∈ 𝓝 (h a) :=
    C.isOpen_image.mem_nhds (ha ▸ mem_image_of_mem _ hmb)
  have hψs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) ψ.symm (ψ (h a)) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)).mdifferentiableAt
      (ψ.open_target.mem_nhds (ψ.map_source hsrc))
  have hG : DifferentiableAt ℂ (C.coord ∘ ψ.symm) (ψ (h a)) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _ ?_ hψs)
    rw [ψ.left_inv hsrc]
    exact C.mdifferentiableOn_coord.mdifferentiableAt hU
  have hP : DifferentiableAt ℂ (fun z => ψ (C.param z)) m :=
    mdifferentiableAt_iff_differentiableAt.1 ((((contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn
      (by simp)).mdifferentiableAt (ψ.open_source.mem_nhds (ha ▸ hsrc))).comp m
        (C.mdifferentiableOn_param.mdifferentiableAt (isOpen_ball.mem_nhds hmb)))
  have hψh := differentiableAt_chart_comp hψ hh hsrc
  have hρ : DifferentiableAt ℝ (fun b => C.coord (h b)) a := by
    refine ((hG.restrictScalars ℝ).comp a hψh).congr_of_eventuallyEq ?_
    filter_upwards [hh.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hsrc)] with b hb
    simp [ψ.left_inv hb]
  refine ⟨hρ, fun v => ?_⟩
  have he : C.coord (h a) = m := by rw [ha, C.coord_param m (ball_subset_closedBall hmb)]
  have hev : (fun b => ψ (h b)) =ᶠ[𝓝 a] (fun z => ψ (C.param z)) ∘ fun b => C.coord (h b) := by
    filter_upwards [hh.continuousAt.preimage_mem_nhds hU] with b hb
    obtain ⟨z, hz, hzb⟩ := hb
    simp [← hzb, C.coord_param z (ball_subset_closedBall hz)]
  rw [hev.fderiv_eq, (HasFDerivAt.comp a (he.symm ▸ hP.hasDerivAt.complexToReal_fderiv)
    hρ.hasFDerivAt).fderiv]
  simp [he]

/-- Bookkeeping for this folder: a disc `u` made of the roots of `e` and constants `c`, with its
variations `W`. -/
structure IsModelVariation (C : DiscChart S) (I : Finset (Fin d)) (c : Fin d → S)
    (e : ℂ → Fin n → ℂ) (de : ℂ → (Fin d → ℂ) →L[ℂ] (Fin n → ℂ))
    (Λ : ℂ → ℂ → (Fin d → ℂ) →L[ℂ] ℂ) (θ : Fin d → ℝ) (τ : Fin d → ℂ)
    (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
    (W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d) : Prop where
  family : IsMovingFamily I e de Λ
  injOn : InjOn c ↑Iᶜ
  notMem : ∀ k ∉ I, c k ∉ C.param '' closedBall 0 1
  tau_ne : ∀ k ∉ I, τ k ≠ 0
  points_family : ∀ ζ z, points (W ζ z) = (monicPolynomial (e ζ + de ζ z)).roots.map C.param +
    Iᶜ.val.map fun l => variationSlot c θ τ ζ l (z l)
  points_disc : ∀ q ∈ strip, points (stripForm u q) =
    (monicPolynomial (e (planePoint q))).roots.map C.param + Iᶜ.val.map c

namespace IsModelVariation

variable {C : DiscChart S} {I : Finset (Fin d)} {c p₀ : Fin d → S} {e : ℂ → Fin n → ℂ}
  {de : ℂ → (Fin d → ℂ) →L[ℂ] (Fin n → ℂ)} {Λ : ℂ → ℂ → (Fin d → ℂ) →L[ℂ] ℂ} {θ : Fin d → ℝ}
  {τ : Fin d → ℂ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {W : ℂ → (Fin d → ℂ) → SymmetricProductSpace S d}

omit [RiemannSurface S] [Nonempty S] in
/-- The value of the variations at zero. -/
theorem apply_zero (h : IsModelVariation C I c e de Λ θ τ u W) {q : ℝ × ℝ} (hq : q ∈ strip) :
    W (planePoint q) 0 = stripForm u q := by
  apply SymmetricProductSpace.ext
  rw [h.points_family, h.points_disc q hq]
  simp

omit [RiemannSurface S] [Nonempty S] in
/-- The roots of the varied coefficients lie in the open disc near an inner point. -/
theorem eventually_roots (h : IsModelVariation C I c e de Λ θ τ u W) {ζ : ℂ}
    (hζ : ζ.re ∈ Ioo (0 : ℝ) 1) :
    ∀ r ∈ (monicPolynomial (e ζ + de ζ 0)).roots, r ∈ ball (0 : ℂ) 1 := fun r hr =>
  mem_ball_zero_iff.2 (h.family.norm_lt ζ hζ r (by simpa using hr))

/-- **The variations are holomorphic.** -/
theorem contMDiffAt (h : IsModelVariation C I c e de Λ θ τ u W) {ζ : ℂ}
    (hζ : ζ.re ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℂ, ℂ × (Fin d → ℂ)) 𝓘(ℂ, Fin d → ℂ) ω (fun a => W a.1 a.2) (ζ, 0) := by
  refine contMDiffAt_of_points C (e := fun a : ℂ × (Fin d → ℂ) => e a.1 + de a.1 a.2)
    (q := fun (k : ↥(Iᶜ)) (a : ℂ × (Fin d → ℂ)) => variationSlot c θ τ a.1 (k : Fin d) (a.2 k))
    ?_ (h.eventually_roots hζ) (fun k => ?_) (Eventually.of_forall fun a => ?_)
  · refine (AnalyticAt.comp (g := e) (h.family.analyticAt ζ (Ioo_subset_Icc_self hζ))
      analyticAt_fst).fun_add ?_
    exact ((AnalyticAt.comp (g := de) (h.family.analyticAt_field ζ (Ioo_subset_Icc_self hζ))
      analyticAt_fst).contDiffAt.clm_apply analyticAt_snd.contDiffAt).analyticAt
  · exact contMDiffAt_variationSlot c θ τ k analyticAt_fst
      ((ContinuousLinearMap.proj (k : Fin d) : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _ |>.comp
        analyticAt_snd) rfl
  · rw [h.points_family, Finset.univ_eq_attach, Finset.attach_val]
    exact congrArg _
      (Multiset.attach_map_val' _ fun l => variationSlot c θ τ a.1 l (a.2 l)).symm

/-- **The variations are independent.** -/
theorem injective_flatDeriv (h : IsModelVariation C I c e de Λ θ τ u W) {ζ : ℂ}
    (hζ : ζ.re ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (GLUB.flatDeriv (W ζ) 0 : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) := by
  have hd : HasFDerivAt (fun z => e ζ + de ζ z) (de ζ) 0 := (de ζ).hasFDerivAt.const_add _
  refine injective_flatDeriv_of_points C (e := fun z => e ζ + de ζ z)
    (q := fun (k : ↥(Iᶜ)) (z : Fin d → ℂ) => variationSlot c θ τ ζ (k : Fin d) (z k))
    (analyticAt_const.add ((de ζ).analyticAt _)) (h.eventually_roots hζ) (fun k => ?_)
    (Eventually.of_forall fun z => ?_) (fun k l hkl => ?_) (fun k => ?_)
    (ψ := fun k => chartAt ℂ (c k)) (fun k => IsManifold.chart_mem_maximalAtlas (c (k : Fin d)))
    (fun k => by simp) fun v hv hk => ?_
  · exact contMDiffAt_variationSlot c θ τ k analyticAt_const
      ((ContinuousLinearMap.proj (k : Fin d) : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _) rfl
  · rw [h.points_family, Finset.univ_eq_attach, Finset.attach_val]
    exact congrArg _ (Multiset.attach_map_val' _ fun l => variationSlot c θ τ ζ l (z l)).symm
  · exact Subtype.ext (h.injOn (by exact k.2) (by exact l.2) (by simpa using hkl))
  · simpa using h.notMem k (Finset.mem_compl.1 k.2)
  · rw [hd.fderiv] at hv
    refine h.family.injective ζ hζ v hv fun k hkI => ?_
    have h1 := hk ⟨k, Finset.mem_compl.2 hkI⟩
    rw [(eventually_chart_variationSlot c θ τ ζ k).fderiv_eq,
      (((hasFDerivAt_apply (𝕜 := ℂ) k (0 : Fin d → ℂ)).mul_const _).const_add _).fderiv] at h1
    simpa [Complex.exp_ne_zero, h.tau_ne k hkI] using h1

/-- The variations are differentiable for the real structures. -/
theorem mdifferentiableAt (h : IsModelVariation C I c e de Λ θ τ u W) {ζ : ℂ}
    (hζ : ζ.re ∈ Ioo (0 : ℝ) 1) :
    MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (W ζ) 0 := by
  have h1 : ContMDiffAt 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω (W ζ) 0 :=
    (h.contMDiffAt hζ).comp 0
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))
  exact (show ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (W ζ) 0 from
    ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩).mdifferentiableAt (by simp)

open Classical in
/-- **The slots of the variations**: near zero the variations are given by the slots; a constant
slot moves along its direction and a moving one by the rate times the velocity of the disc along
the time. -/
theorem fderiv_slot (h : IsModelVariation C I c e de Λ θ τ u W)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) strip)
    {Ω : Set (SymmetricProductSpace S d)} {σ : SymmetricProductSpace S d → Fin d → S}
    (hσ : IsSlotSection C I c p₀ Ω σ) (hp₀ : ∀ k ∉ I, p₀ k = c k) {q : ℝ × ℝ}
    (hq : q ∈ openStrip) (hqΩ : stripForm u q ∈ Ω) :
    (∀ᶠ z in 𝓝 0, W (planePoint q) z ∈ Ω) ∧ ∀ k,
      MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun z => σ (W (planePoint q) z) k) 0 ∧
        ∀ v, fderiv ℝ (fun z => chartAt ℂ (p₀ k) (σ (W (planePoint q) z) k)) 0 v =
          if k ∈ I then
            fderiv ℝ (fun q' => chartAt ℂ (p₀ k) (σ (stripForm u q') k)) q (0, 1) *
              Λ (planePoint q) (C.coord (σ (stripForm u q) k)) v
          else v k * (cexp (Complex.I * θ k * planePoint q) * τ k) := by
  set ζ := planePoint q with hζdef
  have hζ : ζ.re ∈ Ioo (0 : ℝ) 1 := by simpa [hζdef] using hq.1
  have hζc := Ioo_subset_Icc_self hζ
  have hqs : q ∈ strip := ⟨Ioo_subset_Icc_self hq.1, trivial⟩
  have hW0 : W ζ 0 = stripForm u q := h.apply_zero hqs
  have hWd := h.mdifferentiableAt hζ
  have hmem : ∀ᶠ z in 𝓝 0, W ζ z ∈ Ω :=
    hWd.continuousAt.preimage_mem_nhds (hσ.isOpen.mem_nhds (hW0 ▸ hqΩ))
  have hslot : ∀ k, MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) (fun z => σ (W ζ z) k) 0 := fun k =>
    (((hσ.smooth k).mdifferentiableOn (by simp)).mdifferentiableAt
      (hσ.isOpen.mem_nhds (hW0 ▸ hqΩ))).comp 0 hWd
  obtain ⟨hnd, hcst, hmov⟩ := hσ.apply_eq hqΩ (h.family.norm_le ζ hζc) (h.points_disc q hqs)
  have hroots : ∀ᶠ z in 𝓝 0, ∀ r ∈ (monicPolynomial (e ζ + de ζ z)).roots, r ∈ ball (0 : ℂ) 1 :=
    ((continuous_const.add (de ζ).continuous).continuousAt).preimage_mem_nhds
      ((isOpen_setOf_roots_subset isOpen_ball).mem_nhds (h.eventually_roots hζ))
  have hne : ∀ k, ∀ l ∉ I, l ≠ k →
      ∀ᶠ z in 𝓝 0, σ (W ζ z) k ≠ variationSlot c θ τ ζ l (z l) := fun k l hl hlk => by
    have h2 : ContinuousAt (fun z : Fin d → ℂ => variationSlot c θ τ ζ l (z l)) 0 :=
      (contMDiffAt_variationSlot c θ τ l analyticAt_const
        ((ContinuousLinearMap.proj l : (Fin d → ℂ) →L[ℂ] ℂ).analyticAt _) rfl).continuousAt
    refine ((hslot k).continuousAt.prodMk h2).preimage_mem_nhds
      (isClosed_diagonal.isOpen_compl.mem_nhds ?_)
    simpa [hW0] using hσ.ne _ hqΩ k l hl hlk
  have hin : ∀ z, W ζ z ∈ Ω → ∀ k, σ (W ζ z) k ∈
      (monicPolynomial (e ζ + de ζ z)).roots.map C.param +
        Iᶜ.val.map fun l => variationSlot c θ τ ζ l (z l) := fun z hz k => by
    rw [← h.points_family, ← congrArg points (hσ.mk_apply _ hz)]
    exact mem_points_mk.2 ⟨k, rfl⟩
  refine ⟨hmem, fun k => ⟨hslot k, fun v => ?_⟩⟩
  by_cases hk : k ∈ I
  · rw [if_pos hk]
    obtain ⟨m, hm, hmk⟩ := hmov k hk
    have hm1 := h.family.norm_lt ζ hζ m hm
    have hψ : chartAt ℂ (p₀ k) ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S :=
      IsManifold.chart_mem_maximalAtlas _
    -- the root of the varied coefficients
    obtain ⟨hρW, hWv⟩ := C.fderiv_chart_eq hm1 hψ (hslot k) (by rw [hW0, hmk])
      (by rw [hW0]; exact hσ.mem_source _ hqΩ k)
    have hrootW : ∀ᶠ z in 𝓝 0,
        C.coord (σ (W ζ z) k) ∈ (monicPolynomial (e ζ + de ζ z)).roots := by
      filter_upwards [hmem, hroots, eventually_all.2 fun l =>
        eventually_imp_distrib_left.2 fun hl : l ∉ I =>
          hne k l hl fun hlk => hl (hlk ▸ hk)] with z hz hr hl
      rcases Multiset.mem_add.1 (hin z hz k) with h1 | h1
      · obtain ⟨r, hrr, he⟩ := Multiset.mem_map.1 h1
        rw [← he, C.coord_param r (ball_subset_closedBall (hr r hrr))]
        exact hrr
      · obtain ⟨l, hlI, he⟩ := Multiset.mem_map.1 h1
        exact absurd he.symm (hl l (Finset.mem_compl.1 (Finset.mem_def.2 hlI)))
    -- the root along the strip
    have hsN : strip ∈ 𝓝 q := mem_of_superset (isOpen_openStrip.mem_nhds hq) fun p hp =>
      ⟨Ioo_subset_Icc_self hp.1, trivial⟩
    have hud : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm u) q := hu.contMDiffAt hsN
    obtain ⟨hρs, hsv⟩ := C.fderiv_chart_eq (h := fun q' => σ (stripForm u q') k) hm1 hψ
      ((((hσ.smooth k).contMDiffAt (hσ.isOpen.mem_nhds hqΩ)).comp q hud).mdifferentiableAt
        (by simp)) hmk (hσ.mem_source _ hqΩ k)
    have hroots' : ∀ᶠ q' in 𝓝 q,
        C.coord (σ (stripForm u q') k) ∈ (monicPolynomial (e (planePoint q'))).roots := by
      filter_upwards [hsN, hud.continuousAt.preimage_mem_nhds (hσ.isOpen.mem_nhds hqΩ)] with q' hs hΩ
      have hle := h.family.norm_le (planePoint q') (by simpa using hs.1)
      obtain ⟨m', hm', he⟩ := (hσ.apply_eq hΩ hle (h.points_disc q' hs)).2.2 k hk
      rw [he, C.coord_param m' (mem_closedBall_zero_iff.2 (hle m' hm'))]
      exact hm'
    set L : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
    have hLq : ∀ q', L q' = planePoint q' := fun q' => Complex.equivRealProdCLM_symm_apply q'
    have hes : HasFDerivAt (fun q' => e (planePoint q'))
        (((fderiv ℂ e ζ).restrictScalars ℝ).comp L) q := by
      have h1 := ((h.family.analyticAt ζ hζc).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      simpa [Function.comp_def, hLq] using
        HasFDerivAt.comp q (show HasFDerivAt e _ (L q) by rw [hLq]; exact h1) L.hasFDerivAt
    have hew : HasFDerivAt (fun z => e ζ + de ζ z) ((de ζ).restrictScalars ℝ) 0 :=
      (((de ζ).hasFDerivAt (x := 0)).const_add _).restrictScalars ℝ
    have hcoord : C.coord (σ (stripForm u q) k) = m := by
      rw [hmk, C.coord_param m (mem_closedBall_zero_iff.2 hm1.le)]
    have eW := slopeValue_mul_root_deriv hew hρW.hasFDerivAt hrootW v
    have es := slopeValue_mul_root_deriv hes hρs.hasFDerivAt hroots' (0, 1)
    simp only [hW0, hcoord, map_zero, add_zero] at eW
    simp only [hcoord, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      hLq] at es
    rw [show planePoint (0, 1) = Complex.I • (1 : ℂ) by simp [planePoint], map_smul,
      fderiv_apply_one_eq_deriv, ← hζdef] at es
    simp only [ContinuousLinearMap.coe_restrictScalars', h.family.rate_eq ζ hζ m hm] at eW
    have key : fderiv ℝ (fun z => C.coord (σ (W ζ z) k)) 0 v = Λ ζ m v *
        fderiv ℝ (fun q' => C.coord (σ (stripForm u q') k)) q (0, 1) := by
      refine mul_left_cancel₀ (slopeValue_ne_zero hm hnd) ?_
      linear_combination eW - Λ ζ m v * es
    rw [hWv, hsv, hcoord, key]
    ring
  · rw [if_neg hk, hp₀ k hk]
    have hev : (fun z => chartAt ℂ (c k) (σ (W ζ z) k)) =ᶠ[𝓝 0]
        fun z => chartAt ℂ (c k) (variationSlot c θ τ ζ k (z k)) := by
      filter_upwards [hmem, hroots, eventually_all.2 fun l =>
        eventually_imp_distrib_left.2 fun hl : l ∉ I =>
          eventually_imp_distrib_left.2 (hne k l hl)] with z hz hr hl
      rcases Multiset.mem_add.1 (hin z hz k) with h1 | h1
      · obtain ⟨r, hrr, he⟩ := Multiset.mem_map.1 h1
        exact absurd ⟨r, ball_subset_closedBall (hr r hrr), he⟩ (hσ.notMem _ hz k hk)
      · obtain ⟨l, hlI, he⟩ := Multiset.mem_map.1 h1
        obtain rfl : l = k := by_contra fun hlk =>
          hl l (Finset.mem_compl.1 (Finset.mem_def.2 hlI)) hlk he.symm
        rw [he]
    rw [(hev.trans (eventually_chart_variationSlot c θ τ ζ k)).fderiv_eq,
      (((hasFDerivAt_apply (𝕜 := ℝ) k (0 : Fin d → ℂ)).mul_const _).const_add _).fderiv]
    simp [mul_comm]

end IsModelVariation

end NICE

end FloerAnalysis
