/-
The line sums of a tube theory depend only on the components of the ends.
-/
import Canon.Lemmas.BarNatan.EmbeddedLocal.ArchHandle
import Canon.Lemmas.BarNatan.EmbeddedLocal.AxisLine
import Canon.Lemmas.BarNatan.EmbeddedLocal.EasyBox
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineEnds
import Canon.Lemmas.BarNatan.EmbeddedLocal.LineParity
import Canon.Lemmas.Manifold.WindowsAlike

/-!
# The line lemma

A line crosses a surface in finitely many points.  Its line sum is the sum, over the pieces between
two crossings, of the class of the surface with a tube about the piece, minus the class of the
surface with a small handle where the piece begins.  In a convex set it depends only on the
components of the surface on which the line begins and ends.

## Main results

* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq`: the line lemma.
* `RefinedNotions.EmbeddedLocal.TubeTheory.lineSum_eq_zero`: if the line begins and ends on the same
  component, then the line sum is zero.
-/

open Set Function Filter Metric Topology Manifold FurtherNotions.AnnularCobordism
open scoped ContDiff

noncomputable section

namespace RefinedNotions.EmbeddedLocal

variable {Ω U : Set (ℂ × ℝ)} {p q : ℂ × ℝ} {f f' : ℂ × ℝ → ℂ × ℝ} {m m' : ℕ}
  {Θ : ℝ → ℂ × ℝ → ℂ × ℝ}

/-! ### Lines that go forward -/

/-- The Euclidean inner product of space. -/
def dot (p q : ℂ × ℝ) : ℝ := p.1.re * q.1.re + p.1.im * q.1.im + p.2 * q.2

theorem continuous_dot : Continuous fun x : (ℂ × ℝ) × ℂ × ℝ => dot x.1 x.2 := by
  unfold dot
  fun_prop

/-- The axis of the window `f` goes forward between the planes `re z = 1` and `re z = m + 1`. -/
def IsGentle (f : ℂ × ℝ → ℂ × ℝ) (m : ℕ) : Prop :=
  ∀ x ∈ Icc (1 : ℝ) (m + 1), 0 < dot (fderiv ℝ f (x, 0) (1, 0)) (f (m + 1, 0) - f (1, 0))

/-- Gentle windows stay gentle for a while. -/
theorem IsGentle.eventually {h : ℂ × ℝ → ℂ × ℝ} {t₀ : ℝ} (hΘ : ContDiff ℝ ∞ (uncurry Θ))
    (hh : ContDiff ℝ ∞ h) (h0 : IsGentle (Θ t₀ ∘ h) m) : ∀ᶠ t in 𝓝 t₀, IsGentle (Θ t ∘ h) m := by
  have h1 : ContDiff ℝ ∞ (uncurry fun t => Θ t ∘ h) :=
    hΘ.comp (contDiff_fst.prodMk (hh.comp contDiff_snd))
  have hc : Continuous fun x : ℝ × ℝ => dot (fderiv ℝ (Θ x.1 ∘ h) ((x.2 : ℂ), 0) (1, 0))
      ((Θ x.1 ∘ h) (m + 1, 0) - (Θ x.1 ∘ h) (1, 0)) := by
    refine continuous_dot.comp (.prodMk ?_ (.sub ?_ ?_))
    · have h2 : ContDiff ℝ 0 fun x : ℝ × ℝ => fderiv ℝ (Θ x.1 ∘ h) ((x.2 : ℂ), (0 : ℝ)) :=
        ContDiff.fderiv (f := fun (x : ℝ × ℝ) => Θ x.1 ∘ h) (g := fun x => ((x.2 : ℂ), (0 : ℝ)))
          (n := 0) (m := 1)
          ((h1.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).of_le (by simp))
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).prodMk contDiff_const) (by norm_num)
      exact h2.continuous.clm_apply continuous_const
    · exact h1.continuous.comp (continuous_fst.prodMk continuous_const)
    · exact h1.continuous.comp (continuous_fst.prodMk continuous_const)
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
  exact (hc.tendsto (t₀, x)).eventually (lt_mem_nhds (h0 x hx))

/-- The linear function `v ↦ dot v w`. -/
def dotCLM (w : ℂ × ℝ) : ℂ × ℝ →L[ℝ] ℝ :=
  w.1.re • Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
    w.1.im • Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ) +
      w.2 • ContinuousLinearMap.snd ℝ ℂ ℝ

theorem dotCLM_apply (v w : ℂ × ℝ) : dotCLM w v = dot v w := by
  simp [dotCLM, dot, mul_comm]

theorem dot_self_pos {v : ℂ × ℝ} (hv : v ≠ 0) : 0 < dot v v := by
  have h1 : dot v v = ‖v.1‖ ^ 2 + v.2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, dot]
    ring
  rw [h1]
  rcases eq_or_ne v.1 0 with h | h
  · have : v.2 ≠ 0 := fun h2 => hv (Prod.ext h h2)
    positivity
  · positivity

theorem dotCLM_lt (hpq : p ≠ q) : dotCLM (q - p) p < dotCLM (q - p) q := by
  have := dot_self_pos (sub_ne_zero.2 hpq.symm)
  rw [← dotCLM_apply, map_sub] at this
  linarith

/-- Along the axis of a window along a line the parameter increases. -/
theorem AlongOn.fderiv_pos {γ : ℝ → ℂ × ℝ} {l : ℂ × ℝ →L[ℝ] ℝ} {a b : ℝ}
    (h : AlongOn Ω U γ a b f m) (hγ : ContDiff ℝ ∞ γ) (hl : ∀ t, l (γ t) = t) {x : ℝ}
    (hx : x ∈ Icc (1 : ℝ) (m + 1)) : 0 < l (fderiv ℝ f (x, 0) (1, 0)) := by
  obtain ⟨φ, hφ, -, -, hfφ⟩ := h.exists_param
  have h1 := eventually_nhdsSet_iff_forall.1 hfφ x hx
  have h2 : HasDerivAt (fun x : ℝ => ((x : ℂ), (0 : ℝ))) ((1 : ℂ), (0 : ℝ)) x :=
    (Complex.ofRealCLM.hasDerivAt (x := x)).prodMk (hasDerivAt_const x (0 : ℝ))
  have h3 : HasDerivAt (fun x : ℝ => f ((x : ℂ), (0 : ℝ)))
      (fderiv ℝ f ((x : ℂ), (0 : ℝ)) (1, 0)) x :=
    (h.isWindow.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x h2
  have h4 : HasDerivAt φ (l (fderiv ℝ f ((x : ℂ), (0 : ℝ)) (1, 0))) x := by
    refine (l.hasFDerivAt.comp_hasDerivAt x h3).congr_of_eventuallyEq ?_
    filter_upwards [h1] with y hy
    rw [comp_apply, hy, hl]
  refine lt_of_le_of_ne ?_ fun h0 => ?_
  · rw [← h4.deriv]
    exact hφ.monotone.deriv_nonneg
  · have h5 : HasDerivAt (fun x => γ (φ x)) (0 : ℂ × ℝ) x := by
      have := (hγ.differentiable (by simp) (φ x)).hasDerivAt.scomp x h4
      rwa [← h0, zero_smul] at this
    have h6 := h3.unique (h5.congr_of_eventuallyEq h1)
    have h7 := (h.isWindow.bijective_fderiv _).1 (h6.trans (map_zero _).symm)
    exact one_ne_zero (congrArg Prod.fst h7)

namespace TubeTheory

variable {V : Type*} [AddCommGroup V] (L : TubeTheory Ω V)

/-- **Changing a line near a point.**  Every point and direction have a neighbourhood such that the
line sum stays the same when the line is changed there. -/
theorem exists_nhds_lineSum_eq (hU : L.IsSurface U) {l : ℂ × ℝ →L[ℝ] ℝ} {x v : ℂ × ℝ} (hx : x ∈ Ω)
    (hv : l v = 1) : ∃ N ∈ 𝓝 (x, v), ∀ a b p q γ γ', IsLine U Ω l a b p q γ →
      IsLine U Ω l a b p q γ' → p ∈ U → q ∈ U → ∀ c d, a ≤ c → c < d → d ≤ b →
        (∀ t ∈ Icc a b, t ∉ Ioo c d → γ t = γ' t) →
          (∀ t ∈ Icc c d, (γ t, deriv γ t) ∈ N ∧ (γ' t, deriv γ' t) ∈ N) → ∀ F m F' m',
            AlongOn Ω U γ a b F m → AlongOn Ω U γ' a b F' m' →
              L.lineSum F U m = L.lineSum F' U m' := by
  by_cases hc : x ∈ U → CrossesAt U v x
  · exact L.exists_lineSum_eq_of_crossesAt hU hx hc
  · rw [Classical.not_imp] at hc
    obtain ⟨N, hN, h⟩ := L.exists_lineSum_eq_of_sheet hU hx hc.1 hv hc.2
    exact ⟨Prod.fst ⁻¹' N, continuous_fst.continuousAt.preimage_mem_nhds hN,
      fun a b p q γ γ' hγ hγ' _ _ c d hac hcd hdb hff hjet F m F' m' hF hF' =>
        h hγ hγ' hac hcd hdb hff hjet hF hF'⟩

/-- The points of `Ω` off a surface. -/
theorem isOpen_sdiff (hU : L.IsSurface U) : IsOpen (Ω \ U) := L.isOpen.sdiff (L.isClosed hU)

/-- Two points of a surface in a convex set are joined by a line that goes forward. -/
theorem exists_isGentle (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hp : p ∈ U ∩ Ω) (hq : q ∈ U ∩ Ω)
    (hpq : p ≠ q) : ∃ f m, IsLineWindow Ω U p q f m ∧ IsGentle f m := by
  set l := dotCLM (q - p)
  have hlt : l p < l q := dotCLM_lt hpq
  have hc : 0 < l q - l p := sub_pos.2 hlt
  set g : ℝ → ℂ × ℝ := fun t => p + ((t - l p) / (l q - l p)) • (q - p)
  have hg : ContDiff ℝ ∞ g := contDiff_const.add
    (((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const)
  have hlg : ∀ t, l (g t) = t := fun t => by
    simp only [g, map_add, map_smul, map_sub, smul_eq_mul, div_mul_cancel₀ _ hc.ne']
    ring
  have hgp : g (l p) = p := by simp [g]
  have hgq : g (l q) = q := by simp [g, div_self hc.ne']
  have hgΩ : ∀ t ∈ Icc (l p) (l q), g t ∈ Ω := fun t ht => hΩ.add_smul_sub_mem hp.2 hq.2
    ⟨div_nonneg (sub_nonneg.2 ht.1) hc.le, (div_le_one hc).2 (sub_le_sub_right ht.2 _)⟩
  obtain ⟨γ, hγ, -, -⟩ := exists_isLine L.isOpen (fun x hx hxΩ => L.isSurfaceAt hU x ⟨hx, hxΩ⟩) hlt
    hg hlg hgΩ one_pos (fun (i : Empty) => i.elim) fun i => i.elim
  rw [hgp, hgq] at hγ
  obtain ⟨F, m, hF⟩ := hγ.exists_alongOn L.isOpen (L.isOpen_sdiff hU) hlt.le hp.1 hq.1
  have h1m : (1 : ℝ) ≤ m + 1 := by simp
  obtain ⟨φ, hφ, h1, hm, hFφ⟩ := hF.exists_param
  have hF1 := hFφ.self_of_nhdsSet 1 ⟨le_rfl, h1m⟩
  have hFm := hFφ.self_of_nhdsSet (m + 1) ⟨h1m, le_rfl⟩
  rw [h1, hγ.apply_left] at hF1
  rw [hm, hγ.apply_right] at hFm
  replace hF1 : F (1, 0) = p := by simpa using hF1
  replace hFm : F (m + 1, 0) = q := by simpa using hFm
  refine ⟨F, m, ⟨hF.isWindow, hF.preimage_eq, hF1, hFm⟩, fun x hx => ?_⟩
  rw [hFm, hF1, ← dotCLM_apply]
  exact hF.fderiv_pos hγ.contDiff hγ.apply_apply hx

/-- Lines between the same two points that go forward have the same line sum. -/
theorem lineSum_eq_of_isGentle (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hpq : p ≠ q)
    (hf : IsLineWindow Ω U p q f m) (hfg : IsGentle f m) (hf' : IsLineWindow Ω U p q f' m')
    (hfg' : IsGentle f' m') : L.lineSum f U m = L.lineSum f' U m' := by
  classical
  set l := dotCLM (q - p)
  have hlt : l p < l q := dotCLM_lt hpq
  have key : ∀ {f m}, IsLineWindow Ω U p q f m → IsGentle f m →
      ∃ γ, IsLine U Ω l (l p) (l q) p q γ ∧ AlongOn Ω U γ (l p) (l q) f m := fun {f m} hf hfg => by
    have h1 := exists_isLine_alongOn hf.isWindow hf.preimage_eq (l := l) fun x hx => by
      have := hfg x hx
      rwa [hf.apply_one, hf.apply_last, ← dotCLM_apply] at this
    rwa [hf.apply_one, hf.apply_last] at h1
  obtain ⟨γ, hγ, hγf⟩ := key hf hfg
  obtain ⟨γ', hγ', hγf'⟩ := key hf' hfg'
  have hp := hf.left_mem
  have hq := hf.right_mem
  let s : (ℝ → ℂ × ℝ) → V := fun γ =>
    if h : ∃ x : (ℂ × ℝ → ℂ × ℝ) × ℕ, AlongOn Ω U γ (l p) (l q) x.1 x.2 then
      L.lineSum h.choose.1 U h.choose.2 else 0
  have hs : ∀ γ, IsLine U Ω l (l p) (l q) p q γ → ∃ F m, AlongOn Ω U γ (l p) (l q) F m ∧
      s γ = L.lineSum F U m := fun γ hγ => by
    obtain ⟨F, m, hF⟩ := hγ.exists_alongOn L.isOpen (L.isOpen_sdiff hU) hlt.le hp hq
    have h : ∃ x : (ℂ × ℝ → ℂ × ℝ) × ℕ, AlongOn Ω U γ (l p) (l q) x.1 x.2 := ⟨(F, m), hF⟩
    exact ⟨_, _, h.choose_spec, dif_pos h⟩
  have hloc : IsLocal U Ω l (l p) (l q) p q s := fun x hx v hv => by
    obtain ⟨N, hN, h⟩ := L.exists_nhds_lineSum_eq hU hx hv
    refine ⟨N, hN, fun k k' hk hk' c d hac hcd hdb hkk hkN => ?_⟩
    obtain ⟨F, m, hF, hFs⟩ := hs k hk
    obtain ⟨F', m', hF', hFs'⟩ := hs k' hk'
    rw [hFs, hFs']
    exact h _ _ p q k k' hk hk' hp hq c d hac hcd hdb hkk hkN F m F' m' hF hF'
  have hone : ∀ {k}, IsLine U Ω l (l p) (l q) p q k → ∀ F m F' m', AlongOn Ω U k (l p) (l q) F m →
      AlongOn Ω U k (l p) (l q) F' m' → L.lineSum F U m = L.lineSum F' U m' :=
    fun {k} hk F m F' m' hF hF' => by
    have hkd := (hk.contDiff.differentiable (by simp) (l p)).hasDerivAt
    have hlk : l (deriv k (l p)) = 1 := (l.hasFDerivAt.comp_hasDerivAt (l p) hkd).unique
      ((hasDerivAt_id (l p)).congr_of_eventuallyEq (Eventually.of_forall hk.apply_apply))
    obtain ⟨N, hN, h⟩ := L.exists_nhds_lineSum_eq hU (hk.mem _ ⟨le_rfl, hlt.le⟩) hlk
    have hc : Continuous fun t => (k t, deriv k t) :=
      hk.contDiff.continuous.prodMk (hk.contDiff.continuous_deriv (by simp))
    obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff_ball.1 (hc.continuousAt.eventually hN)
    refine h _ _ p q k k hk hk hp hq (l p) (min (l q) (l p + δ / 2)) le_rfl
      (lt_min hlt (by linarith)) (min_le_left _ _) (fun _ _ _ => rfl) (fun t ht => ?_) F m F' m'
        hF hF'
    have h1 := hδN t (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht.1)]
      linarith [ht.2.trans (min_le_right _ _)])
    exact ⟨h1, h1⟩
  obtain ⟨F, n, hF, hFs⟩ := hs γ hγ
  obtain ⟨F', n', hF', hFs'⟩ := hs γ' hγ'
  rw [hone hγ _ _ _ _ hγf hF, hone hγ' _ _ _ _ hγf' hF', ← hFs, ← hFs']
  exact hloc.eq L.isOpen hΩ (fun x hx hxΩ => L.isSurfaceAt hU x ⟨hx, hxΩ⟩) hlt hγ hγ'

/-- Near every point of a surface there is a point from which a line with the line sum zero leads to
it. -/
theorem frequently_lineSum_eq_zero (hU : L.IsSurface U) (hq : q ∈ U ∩ Ω) :
    ∃ᶠ p in 𝓝 q, p ≠ q ∧ ∃ f m, IsLineWindow Ω U p q f m ∧ L.lineSum f U m = 0 := by
  obtain ⟨e, he, he0, heU⟩ := ComparisonTheorems.WehrliEmbedded.exists_planeWindow (L.isSurfaceAt hU q hq)
    hq.1 L.isOpen hq.2
  have ht : Tendsto (fun δ : ℝ => e (-δ * Complex.I, 0)) (𝓝[>] 0) (𝓝 q) := by
    have h1 : Continuous fun δ : ℝ => e (-δ * Complex.I, 0) :=
      he.contDiff.continuous.comp (by fun_prop)
    have h2 := h1.tendsto 0
    rw [show ((-((0 : ℝ) : ℂ) * Complex.I, 0) : ℂ × ℝ) = 0 from Prod.ext (by simp) rfl, he0] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ : 0 < δ := hδ
  -- the parabola over a line of the sheet
  let A : ℂ × ℝ → ℂ × ℝ := fun x => (x.1.im + x.1.re * Complex.I, x.2 - x.1.re * (x.1.re + δ))
  let B : ℂ × ℝ → ℂ × ℝ := fun x => (x.1.im + x.1.re * Complex.I, x.2 + x.1.im * (x.1.im + δ))
  have hre : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun q : ℂ × ℝ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  have hswap : ContDiff ℝ ∞ fun x : ℂ × ℝ => (x.1.im + x.1.re * Complex.I : ℂ) :=
    (Complex.ofRealCLM.contDiff.comp him).add
      ((Complex.ofRealCLM.contDiff.comp hre).mul contDiff_const)
  have hA : ContDiff ℝ ∞ A := hswap.prodMk (contDiff_snd.sub (hre.mul (hre.add contDiff_const)))
  have hB : ContDiff ℝ ∞ B := hswap.prodMk (contDiff_snd.add (him.mul (him.add contDiff_const)))
  have hG : IsWindow univ (e ∘ A) := by
    have h1 := he.comp_of_inverse hA hB (fun x => by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [A, B]) fun x => by
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [A, B]
    exact ⟨h1.contDiff, h1.injective, h1.bijective_fderiv, subset_univ _⟩
  have hAx : ∀ x : ℝ, A (x, 0) = (x * Complex.I, -(x * (x + δ))) := fun x => by simp [A]
  have hGU : ∀ x : ℝ, (e ∘ A) (x, 0) ∈ U ↔ x = 0 ∨ x = -δ := fun x => by
    rw [comp_apply, heU, hAx, neg_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg]
  -- the parabola crosses the sheet in its two points
  have hcr : ∀ x : ℝ, (e ∘ A) (x, 0) ∈ U →
      CrossesAt U (fderiv ℝ (e ∘ A) (x, 0) (1, 0)) ((e ∘ A) (x, 0)) := fun x hx => by
    by_contra hcon
    obtain ⟨w, hw⟩ := exists_fderiv_eq_of_not_crossesAt he heU hcon
    rw [fderiv_comp _ (he.contDiff.differentiable (by simp) _) (hA.differentiable (by simp) _),
      ContinuousLinearMap.comp_apply] at hw
    have h1 := congrArg Prod.snd ((he.bijective_fderiv _).1 hw)
    have h2 : HasDerivAt (fun x : ℝ => ((x : ℂ), (0 : ℝ))) ((1 : ℂ), (0 : ℝ)) x :=
      (Complex.ofRealCLM.hasDerivAt (x := x)).prodMk (hasDerivAt_const x (0 : ℝ))
    have h3 := (hA.differentiable (by simp) ((x : ℂ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt x h2
    have h4 : HasDerivAt (fun x : ℝ => -(x * (x + δ))) (fderiv ℝ A (x, 0) (1, 0)).2 x :=
      ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt x h3).congr_of_eventuallyEq
        (Eventually.of_forall fun y => by simp [hAx])
    have h5 := h4.unique (((hasDerivAt_id x).mul ((hasDerivAt_id x).add_const δ)).neg)
    rw [← h1] at h5
    simp only [id] at h5
    rcases (hGU x).1 hx with rfl | rfl <;> linarith
  obtain ⟨m, f, hf, hfU, φ, hφ, h1, hm, hfφ⟩ := exists_lineWindow hG L.isOpen (L.isOpen_sdiff hU)
    (neg_nonpos.2 hδ.le) (fun x _ => he.range_subset (mem_range_self _)) (fun x _ => hcr x)
    ((hGU _).2 (Or.inr (by simp))) ((hGU _).2 (Or.inl (by simp)))
  have hm1 : m = 1 := by
    rcases lt_trichotomy m 1 with h | h | h
    · rw [Nat.lt_one_iff.1 h, Nat.cast_zero, zero_add, h1] at hm
      linarith
    · exact h
    · have h2 : (((2 : ℝ) : ℂ), (0 : ℝ)) ∈ f ⁻¹' U := hfU ▸ ⟨⟨1, by omega⟩, by norm_num⟩
      rw [mem_preimage, hfφ, hGU] at h2
      have h3 : φ 1 < φ 2 := hφ one_lt_two
      have h4 : φ 2 < φ (m + 1) := hφ (by
        have : (1 : ℝ) < m := by exact_mod_cast h
        linarith)
      rw [h1] at h3
      rw [hm] at h4
      rcases h2 with h2 | h2 <;> linarith
  subst hm1
  have hp : f (1, 0) = e (-δ * Complex.I, 0) := by
    have := hfφ 1
    rw [h1, comp_apply, hAx] at this
    simpa using this
  have hq : f ((1 : ℕ) + 1, 0) = q := by
    have := hfφ ((1 : ℕ) + 1)
    rw [hm, comp_apply, hAx, show (((0 : ℝ) * Complex.I, -(0 * (0 + δ))) : ℂ × ℝ) = 0 from
      Prod.ext (by simp) (by simp), he0] at this
    simpa using this
  refine ⟨?_, f, 1, ⟨hf, hfU, hp, hq⟩, ?_⟩
  · rw [← he0]
    refine he.injective.ne fun h => ?_
    simpa [hδ.ne'] using congrArg Prod.fst h
  · rw [lineSum, Finset.sum_range_one, sub_eq_zero]
    refine L.cls_eq_of_isotopicIn (L.isSurface_implant_tubedPlanes hU hf hfU (by simp))
      (L.isSurface_implant_handledPlanes hU hf hfU (by simp)) (isotopicIn_arch he heU hf hfU
        zero_lt_one contDiff_const (contDiff_id.mul (contDiff_id.add contDiff_const)).neg
          (Eventually.of_forall fun x => ⟨φ x, ?_⟩) (a := fun _ => 0)
            (b := fun y => -(y * (y + δ))))
    rw [hfφ, comp_apply, hAx]
    simp

variable {L}

/-- **Gentle lines have the same sum after an isotopy.** -/
theorem lineSum_eq_of_isotopy (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hΘ : IsSupportedFamily Ω Θ)
    (hpq : p ≠ q) (hf : IsLineWindow Ω U p q f m) (hfg : IsGentle f m)
    (hf' : IsLineWindow Ω (Θ 1 '' U) (Θ 1 p) (Θ 1 q) f' m') (hfg' : IsGentle f' m') :
    L.lineSum f U m = L.lineSum f' (Θ 1 '' U) m' := by
  have hmem : ∀ x ∈ U ∩ Ω, ∀ t, Θ t x ∈ Θ t '' U ∩ Ω := fun x hx t =>
    ⟨mem_image_of_mem _ hx.1, hΘ.mapsTo t hx.2⟩
  choose F M hF hFg using fun t => L.exists_isGentle hΩ (L.isSurface_image hU hΘ t)
    (hmem p hf.left_mem_inter t) (hmem q hf.right_mem_inter t) ((hΘ.bijective t).1.ne hpq)
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hloc : IsLocallyConstant fun t => L.lineSum (F t) (Θ t '' U) (M t) := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun t₀ => ?_
    set h := Θ' t₀ ∘ F t₀ with hh
    have hΘh : Θ t₀ ∘ h = F t₀ := funext fun x => (hinv t₀ _).2
    have hl : IsLineWindow Ω U p q h (M t₀) := by
      have h1 := (hF t₀).move hΘ' t₀
      rwa [← image_comp, (hinv t₀ p).1, (hinv t₀ q).1,
        show Θ' t₀ ∘ Θ t₀ = id from funext fun x => (hinv t₀ x).1, image_id] at h1
    have hg : IsGentle (Θ t₀ ∘ h) (M t₀) := hΘh ▸ hFg t₀
    filter_upwards [hg.eventually hΘ.1 hl.isWindow.contDiff] with t ht
    rw [← L.lineSum_eq_of_isGentle hΩ (L.isSurface_image hU hΘ t)
      ((hΘ.bijective t).1.ne hpq) (hl.move hΘ t) ht (hF t) (hFg t),
      L.lineSum_image hU hl.isWindow hl.preimage_eq hΘ, ← hΘh,
      L.lineSum_image hU hl.isWindow hl.preimage_eq hΘ]
  have h0 : Θ 0 = id := funext hΘ.2.1
  have h1 := hloc.apply_eq_of_preconnectedSpace 0 1
  have h2 := hF 0
  rw [h0, image_id, id, id] at h2
  rw [L.lineSum_eq_of_isGentle hΩ hU hpq hf hfg h2 (hFg 0), L.lineSum_eq_of_isGentle hΩ
    (L.isSurface_image hU hΘ 1) ((hΘ.bijective 1).1.ne hpq) hf' hfg' (hF 1) (hFg 1), ← h1, h0,
    image_id]

/-- **All line windows between two points have the same sum.** -/
theorem lineSum_eq_of_ends (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hpq : p ≠ q)
    (hf : IsLineWindow Ω U p q f m) (hf' : IsLineWindow Ω U p q f' m') :
    L.lineSum f U m = L.lineSum f' U m' := by
  obtain ⟨g, n, hg, hgg⟩ := L.exists_isGentle hΩ hU hf.left_mem_inter hf.right_mem_inter hpq
  suffices key : ∀ {f m}, IsLineWindow Ω U p q f m → L.lineSum f U m = L.lineSum g U n by
    rw [key hf, key hf']
  intro f m hf
  have hm : m ≠ 0 := by
    rintro rfl
    refine hpq (hf.apply_one.symm.trans ?_)
    rw [← hf.apply_last]
    simp
  -- a straight window
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 L.isOpen p hf.left_mem_inter.2
  have hm3 : (0 : ℝ) < m + 3 := by positivity
  obtain ⟨e, he, heid⟩ : ∃ e : ℂ × ℝ → ℂ × ℝ, IsWindow (ball 0 (m + 3)) e ∧
      ∀ q ∈ closedBall 0 (m + 2), e q = q := by
    obtain ⟨e, he, h1, -⟩ := ComparisonTheorems.WehrliEmbedded.exists_squeeze (r := m + 2) (R := m + 3)
      (by positivity) (by linarith)
    exact ⟨e, he, h1⟩
  obtain ⟨c, hc1, hcd⟩ : ∃ c : ℂ ≃ₗᵢ[ℝ] ℂ, (∀ x : ℝ, c x = x) ∧
      0 < (fderiv ℝ f 0).det * LinearMap.det (c.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    have h0 : (fderiv ℝ f 0).det ≠ 0 := (LinearEquiv.ofBijective
      (fderiv ℝ f 0 : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) (hf.isWindow.bijective_fderiv 0)).isUnit_det'.ne_zero
    rcases h0.lt_or_gt with h | h
    · exact ⟨Complex.conjLIE, fun x => Complex.conj_ofReal x, by rw [Complex.det_conjLIE]; linarith⟩
    · exact ⟨.refl ℝ ℂ, fun x => rfl, by simpa using h⟩
  set ε := R / (m + 3) with hε
  have hε0 : 0 < ε := by positivity
  let A : ℂ × ℝ →L[ℝ] ℂ × ℝ := ε • (c : ℂ →L[ℝ] ℂ).prodMap (ContinuousLinearMap.id ℝ ℝ)
  have hA : ∀ x : ℝ, A ((x : ℂ), (0 : ℝ)) = (((ε * x : ℝ) : ℂ), (0 : ℝ)) := fun x => by
    simp [A, hc1]
  have hAn : ∀ q, ‖A q‖ = ε * ‖q‖ := fun q => by
    have h1 : A q = ε • (c q.1, q.2) := rfl
    rw [h1, norm_smul, Real.norm_of_nonneg hε0.le, Prod.norm_def, Prod.norm_def, c.norm_map]
  have hAi : Injective A := (injective_iff_map_eq_zero A).2 fun q hq => by
    have h1 := hAn q
    rw [hq, norm_zero, zero_eq_mul, or_iff_right hε0.ne', norm_eq_zero] at h1
    exact h1
  have hAb : Bijective A := ⟨hAi,
    (LinearMap.injective_iff_surjective (f := (A : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ))).1 hAi⟩
  have hs : IsWindow Ω ((fun q => p + A q) ∘ e) :=
    ComparisonTheorems.WehrliEmbedded.isWindow_comp he isOpen_ball
      (contDiff_const.add A.contDiff).contDiffOn
      ((add_right_injective p).comp hAb.1).injOn (fun x _ => by
        rw [fderiv_const_add, A.fderiv]
        exact hAb) fun q hq => hRΩ (by
          rw [mem_ball_zero_iff] at hq
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hAn, hε, div_mul_eq_mul_div,
            div_lt_iff₀ hm3]
          exact mul_lt_mul_of_pos_left hq hR)
  have hAd : A.det = ε ^ 3 * LinearMap.det (c.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    have h1 : (A : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ) =
      ε • (c.toLinearEquiv : ℂ →ₗ[ℝ] ℂ).prodMap LinearMap.id := rfl
    rw [ContinuousLinearMap.det, h1, LinearMap.det_smul, LinearMap.det_prodMap, LinearMap.det_id,
      mul_one, Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
  have hsd : fderiv ℝ ((fun q => p + A q) ∘ e) 0 = A := by
    have h1 : (fun q => p + A q) ∘ e =ᶠ[𝓝 0] fun q => p + A q := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ × ℝ) (show (0 : ℝ) < m + 2 by positivity)]
        with q hq
      rw [comp_apply, heid q hq]
    rw [h1.fderiv_eq, fderiv_const_add, A.fderiv]
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_isSupportedFamily_eqOn_closedBall L.isOpen hΩ.isPreconnected
    hf.isWindow.contDiff hf.isWindow.injective hf.isWindow.bijective_fderiv hf.isWindow.range_subset
    hs.contDiff hs.injective hs.bijective_fderiv hs.range_subset
    (by rwa [hsd, hAd, mul_left_comm, mul_pos_iff_of_pos_left (by positivity)]) (m + 2)
  have hΘf : ∀ q ∈ closedBall (0 : ℂ × ℝ) (m + 2), (Θ 1 ∘ f) q = p + A q := fun q hq => by
    rw [comp_apply, hΘe q hq, comp_apply, heid q hq]
  have hx : ∀ x ∈ Icc (1 : ℝ) (m + 1), ((x : ℂ), (0 : ℝ)) ∈ ball (0 : ℂ × ℝ) (m + 2) :=
      fun x hx => by
    rw [mem_ball_zero_iff, Prod.norm_def, Complex.norm_real, norm_zero, Real.norm_eq_abs,
      max_eq_left (abs_nonneg x), abs_of_pos (by linarith [hx.1])]
    linarith [hx.2]
  rw [← L.lineSum_image hU hf.isWindow hf.preimage_eq hΘ 1]
  refine (lineSum_eq_of_isotopy hΩ hU hΘ hpq hg hgg (hf.move hΘ 1) fun x hx1 => ?_).symm
  have h1 : fderiv ℝ (Θ 1 ∘ f) (x, 0) = A := by
    have h2 : Θ 1 ∘ f =ᶠ[𝓝 ((x : ℂ), (0 : ℝ))] fun q => p + A q := by
      filter_upwards [isOpen_ball.mem_nhds (hx x hx1)] with q hq
        using hΘf q (ball_subset_closedBall hq)
    rw [h2.fderiv_eq, fderiv_const_add, A.fderiv]
  have h2 := hΘf (m + 1, 0) (ball_subset_closedBall (by simpa using hx (m + 1) ⟨by simp, le_rfl⟩))
  have h3 := hΘf (1, 0) (ball_subset_closedBall (by simpa using hx 1 ⟨le_rfl, by simp⟩))
  have h4 := hA (m + 1)
  have h5 := hA 1
  push_cast at h4 h5
  rw [h1, h2, h3, h4, h5]
  have h6 : (0 : ℝ) < m := by positivity
  have h7 : 0 < ε * (ε * (m + 1) - ε) := by
    rw [show ε * (ε * (m + 1) - ε) = ε ^ 2 * m by ring]
    positivity
  simpa [dot] using h7

variable (L) in
open Classical in
/-- The common line sum of the line windows from `p` to `q`. -/
def endSum (U : Set (ℂ × ℝ)) (p q : ℂ × ℝ) : V :=
  if h : ∃ x : (ℂ × ℝ → ℂ × ℝ) × ℕ, IsLineWindow Ω U p q x.1 x.2 then
    L.lineSum h.choose.1 U h.choose.2 else 0

theorem lineSum_eq_endSum (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hpq : p ≠ q)
    (hf : IsLineWindow Ω U p q f m) : L.lineSum f U m = L.endSum U p q := by
  have h : ∃ x : (ℂ × ℝ → ℂ × ℝ) × ℕ, IsLineWindow Ω U p q x.1 x.2 := ⟨(f, m), hf⟩
  rw [endSum, dif_pos h]
  exact lineSum_eq_of_ends hΩ hU hpq hf h.choose_spec

/-- An isotopy does not change the sum. -/
theorem endSum_image (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hp : p ∈ U ∩ Ω) (hq : q ∈ U ∩ Ω)
    (hpq : p ≠ q) (hΘ : IsSupportedFamily Ω Θ) :
    L.endSum (Θ 1 '' U) (Θ 1 p) (Θ 1 q) = L.endSum U p q := by
  obtain ⟨f, m, hf, -⟩ := L.exists_isGentle hΩ hU hp hq hpq
  rw [← lineSum_eq_endSum hΩ hU hpq hf, ← lineSum_eq_endSum hΩ (L.isSurface_image hU hΘ 1)
    ((hΘ.bijective 1).1.ne hpq) (hf.move hΘ 1), L.lineSum_image hU hf.isWindow hf.preimage_eq hΘ]

/-- The sum between two points of one component is zero. -/
theorem endSum_eq_zero (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hq : q ∈ U ∩ Ω)
    (hp : p ∈ connectedComponentIn (U ∩ Ω) q) (hpq : p ≠ q) : L.endSum U p q = 0 := by
  obtain ⟨v, hv, hv'⟩ := exists_eventually_eq L.isOpen (L.isSurfaceAt hU) hq.1
    (F := fun u => L.endSum U u q) (fun Θ hΘ hΘU hΘq x hx hxq => by
      have h := endSum_image hΩ hU hx hq hxq hΘ
      rwa [hΘU, hΘq] at h) isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      (mem_connectedComponentIn hq) hp
  rw [hv'.self_of_nhds (connectedComponentIn_subset _ _ hp).1 hpq]
  obtain ⟨x, ⟨hxq, f, m, hf, h0⟩, hx⟩ := ((L.frequently_lineSum_eq_zero hU hq).and_eventually
    hv).exists
  rw [← hx hf.left_mem hxq, ← lineSum_eq_endSum hΩ hU hxq hf, h0]

/-- A window of a line between two planes of one component has line sum zero. -/
theorem lineSum_eq_zero (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (m + 1))
    (h1 : f (1, 0) ∈ connectedComponentIn (U ∩ Ω) (f (m + 1, 0))) : L.lineSum f U m = 0 := by
  have hl : IsLineWindow Ω U _ _ f m := ⟨hf, h, rfl, rfl⟩
  by_cases hpq : f (1, 0) = f (m + 1, 0)
  · have h2 : (m : ℝ) = 0 := by
      have := congrArg (fun q : ℂ × ℝ => q.1.re) (hf.injective hpq)
      simpa using this
    obtain rfl : m = 0 := by exact_mod_cast h2
    exact Finset.sum_range_zero _
  · rw [lineSum_eq_endSum hΩ hU hpq hl, endSum_eq_zero hΩ hU hl.right_mem_inter h1 hpq]

/-- **The line lemma.**  The line sum depends only on the components of the first and of the last
plane. -/
theorem lineSum_eq (hΩ : Convex ℝ Ω) (hU : L.IsSurface U) (hf : IsWindow Ω f)
    (h : f ⁻¹' U = planes (m + 1)) (hf' : IsWindow Ω f') (h' : f' ⁻¹' U = planes (m' + 1))
    (h1 : f' (1, 0) ∈ connectedComponentIn (U ∩ Ω) (f (1, 0)))
    (h2 : f' (m' + 1, 0) ∈ connectedComponentIn (U ∩ Ω) (f (m + 1, 0))) :
    L.lineSum f U m = L.lineSum f' U m' := by
  have hl : IsLineWindow Ω U _ _ f m := ⟨hf, h, rfl, rfl⟩
  have hl' : IsLineWindow Ω U _ _ f' m' := ⟨hf', h', rfl, rfl⟩
  by_cases h0 : f (1, 0) ∈ connectedComponentIn (U ∩ Ω) (f (m + 1, 0))
  · rw [lineSum_eq_zero hΩ hU hf h h0, lineSum_eq_zero hΩ hU hf' h']
    rw [← connectedComponentIn_eq h2, connectedComponentIn_eq h0]
    exact h1
  generalize f (1, 0) = p at *
  generalize f (m + 1, 0) = q at *
  generalize f' (1, 0) = p' at *
  generalize f' (m' + 1, 0) = q' at *
  have hp := hl.left_mem_inter
  have hq := hl.right_mem_inter
  have hp' := hl'.left_mem_inter
  have hq' := hl'.right_mem_inter
  have hpC := mem_connectedComponentIn hp
  have hqC := mem_connectedComponentIn hq
  have hd : ∀ x ∈ connectedComponentIn (U ∩ Ω) p, ∀ y ∈ connectedComponentIn (U ∩ Ω) q, x ≠ y := by
    rintro x hx _ hy rfl
    exact h0 (connectedComponentIn_eq hy ▸ connectedComponentIn_eq hx ▸ mem_connectedComponentIn hp)
  rw [lineSum_eq_endSum hΩ hU (hd _ hpC _ hqC) hl,
    lineSum_eq_endSum hΩ hU (hd _ h1 _ h2) hl']
  trans L.endSum U p' q
  · obtain ⟨v, hv, hv'⟩ := exists_eventually_eq L.isOpen (L.isSurfaceAt hU) hq.1
      (F := fun u => L.endSum U u q) (fun Θ hΘ hΘU hΘq x hx hxq => by
        have h := endSum_image hΩ hU hx hq hxq hΘ
        rwa [hΘU, hΘq] at h) isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        hpC h1
    exact (hv.self_of_nhds hp.1 (hd _ hpC _ hqC)).trans
      (hv'.self_of_nhds hp'.1 (hd _ h1 _ hqC)).symm
  · obtain ⟨v, hv, hv'⟩ := exists_eventually_eq L.isOpen (L.isSurfaceAt hU) hp'.1
      (F := fun u => L.endSum U p' u) (fun Θ hΘ hΘU hΘq x hx hxq => by
        have h := endSum_image hΩ hU hp' hx hxq.symm hΘ
        rwa [hΘU, hΘq] at h) isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        hqC h2
    exact (hv.self_of_nhds hq.1 (hd _ h1 _ hqC).symm).trans
      (hv'.self_of_nhds hq'.1 (hd _ h1 _ h2).symm).symm

end TubeTheory

end RefinedNotions.EmbeddedLocal
