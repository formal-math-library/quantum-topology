/-
Transfers that sum a field over the preimages of a point of the strip.
-/
import Canon.Lemmas.BorderedFloer.Strips.Index.Intertwiner
import Canon.Lemmas.BorderedFloer.Strips.Index.PushCoeff
import Canon.Lemmas.BorderedFloer.Strips.Source.Atlas

/-!
# Sums over preimages

A field on the domain of a chart with closed support in the chart extends by zero to the strip.  If
it vanishes near the branch point and does not depend on the height far up and down, then finitely
many transfers carry the maps of the domain to the maps of the strip summed over the preimages:
about a branch point they go along the branches of the root.

## Main results

* `BorderedFloer.Strips.Index.BranchedCharts.smooth_extend`: extensions by zero.
* `BorderedFloer.Strips.Index.BranchedCharts.exists_branch`: branches of the readings.
* `BorderedFloer.Strips.Index.BranchedCharts.exists_sumTransfers`: the transfers.
-/

open scoped ContDiff Topology Manifold
open Set Filter Function FloerAnalysis HeegaardFloer StripCover
open Complex (equivRealProdCLM)

noncomputable section

namespace BorderedFloer.Strips.Index

open Linear

/-- The map `f` is the same at two heights beyond `R` on the same side. -/
def IsFarConstant {E : Type*} (f : ℝ × ℝ → E) (R : ℝ) : Prop :=
  ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t' : ℝ, R ≤ t ∧ R ≤ t' ∨ t ≤ -R ∧ t' ≤ -R → f (s, t) = f (s, t')

/-- A smooth map on the strip that is far up and down independent of the height extends to the
plane, bounded with its derivative on the strip. -/
theorem exists_bounded_extension {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ × ℝ → E} (hf : ContDiffOn ℝ ∞ f strip) {R : ℝ}
    (hR : IsFarConstant f R) :
    ∃ F : ℝ × ℝ → E, ContDiff ℝ ∞ F ∧ EqOn F f strip ∧
      ∃ C, ∀ x ∈ strip, ‖F x‖ ≤ C ∧ ‖fderiv ℝ F x‖ ≤ C := by
  obtain ⟨F, hF, hFf⟩ := TR.exists_extension_strip hf
  refine ⟨F, hF, fun x hx => (hFf x hx).1, ?_⟩
  set T := |R| + 1
  have hFd : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T)).exists_bound_of_continuousOn
      (hF.continuous.prodMk hFd).continuousOn
  have hgd : ∀ c : ℝ, Continuous (fderiv ℝ fun z : ℝ × ℝ => F (z.1, c)) := fun c =>
    (hF.comp (contDiff_fst.prodMk contDiff_const)).continuous_fderiv (by simp)
  obtain ⟨N, hN⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact
    (Icc (0 : ℝ) 1 ×ˢ Icc (-T) T)).exists_bound_of_continuousOn
      ((hgd T).prodMk (hgd (-T))).continuousOn
  refine ⟨max M N, fun x hx => ?_⟩
  have hT : 0 ≤ T := by positivity
  have key : ∀ c, |c| ≤ T → (∀ᶠ z in 𝓝[strip] x, f z = f (z.1, c)) →
      ‖F x‖ ≤ max M N ∧ fderiv ℝ F x = fderiv ℝ (fun z : ℝ × ℝ => F (z.1, c)) x := by
    intro c hc hev
    refine ⟨?_, ?_⟩
    · rw [(hFf x hx).1, hev.self_of_nhdsWithin hx, ← (hFf (x.1, c) ⟨hx.1, trivial⟩).1]
      exact ((norm_fst_le _).trans (hM (x.1, c) ⟨hx.1, abs_le.1 hc⟩)).trans (le_max_left _ _)
    · have hev' : F =ᶠ[𝓝[strip] x] fun z => F (z.1, c) := by
        filter_upwards [hev, self_mem_nhdsWithin] with z hz hzs
        rw [(hFf z hzs).1, hz, ← (hFf (z.1, c) ⟨hzs.1, trivial⟩).1]
      have hu := TR.uniqueDiffOn_strip x hx
      rw [← (hF.differentiable (by simp) x).fderivWithin hu,
        hev'.fderivWithin_eq (hev'.eq_of_nhdsWithin hx)]
      exact (((hF.differentiable (by simp)).comp
        (differentiable_fst.prodMk (differentiable_const c))).differentiableAt).fderivWithin hu
  have hfst : ∀ {c : ℝ} (z : ℝ × ℝ),
      fderiv ℝ (fun z : ℝ × ℝ => F (z.1, c)) z =
        fderiv ℝ (fun z : ℝ × ℝ => F (z.1, c)) (z.1, c) := fun {c} z => by
    have hd : ∀ w : ℝ × ℝ, fderiv ℝ (fun z : ℝ × ℝ => F (z.1, c)) w = (fderiv ℝ F (w.1, c)).comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) := fun w =>
      (((hF.differentiable (by simp) (w.1, c)).hasFDerivAt).comp w
        (hasFDerivAt_fst.prodMk (hasFDerivAt_const c w))).fderiv
    rw [hd, hd]
  by_cases hxT : |x.2| ≤ T
  · exact ⟨((norm_fst_le _).trans (hM x ⟨hx.1, abs_le.1 hxT⟩)).trans (le_max_left _ _),
      ((norm_snd_le _).trans (hM x ⟨hx.1, abs_le.1 hxT⟩)).trans (le_max_left _ _)⟩
  rcases lt_abs.1 (not_le.1 hxT) with h | h
  · obtain ⟨h1, h2⟩ := key T (abs_of_nonneg hT).le (by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (continuousAt_const.eventually_lt continuous_snd.continuousAt h)] with z hz hzt
      exact hR z.1 hz.1 z.2 T (.inl ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩))
    refine ⟨h1, ?_⟩
    rw [h2, hfst x]
    exact ((norm_fst_le _).trans (hN (x.1, T) ⟨hx.1, by linarith, le_rfl⟩)).trans
      (le_max_right _ _)
  · obtain ⟨h1, h2⟩ := key (-T) (by rw [abs_neg, abs_of_nonneg hT]) (by
      filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (continuous_snd.continuousAt.eventually_lt continuousAt_const
          (show x.2 < -T by linarith))] with z hz hzt
      exact hR z.1 hz.1 z.2 (-T)
        (.inr ⟨by linarith [le_abs_self R], by linarith [le_abs_self R]⟩))
    refine ⟨h1, ?_⟩
    rw [h2, hfst x]
    exact ((norm_snd_le _).trans (hN (x.1, -T) ⟨hx.1, le_rfl, by linarith⟩)).trans
      (le_max_right _ _)

/-- A transfer along the identity by a field on the strip that is real on the edges and far up and
down independent of the height. -/
theorem exists_transfer_id {d : ℕ} {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hf : ContDiffOn ℝ ∞ f strip) {R : ℝ} (hR : IsFarConstant f R)
    (hreal : ∀ x ∈ strip, x.1 = 0 ∨ x.1 = 1 →
      ∀ v ∈ CR.realSubspace d, f x v ∈ CR.realSubspace d) :
    ∃ τ : Transfer d, τ.map = OpenPartialHomeomorph.refl ℂ ∧ EqOn τ.mult f strip := by
  obtain ⟨F, hF, hFf, C, hC⟩ := exists_bounded_extension hf hR
  refine ⟨{
    map := OpenPartialHomeomorph.refl ℂ
    differentiableOn := differentiableOn_id
    differentiableOn_symm := differentiableOn_id
    mem_open_iff := fun _ _ => Iff.rfl
    mem_closed_iff := fun _ _ => Iff.rfl
    mult := F
    smooth := hF
    support_subset := fun _ _ => mem_univ _
    real := fun x hx he v hv => by rw [hFf hx]; exact hreal x hx he v hv
    bound := max C 2
    bounded := fun x hx => ?_ }, rfl, hFf⟩
  have h := hC x hx.2
  rw [show deriv (OpenPartialHomeomorph.refl ℂ) (equivRealProdCLM.symm x) = 1 from deriv_id _,
    norm_one, mul_one]
  exact ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_left _ _),
    lt_of_lt_of_le one_lt_two (le_max_right _ _), lt_of_lt_of_le one_lt_two (le_max_right _ _)⟩

/-- A transfer along a biholomorphism between open subsets of the open strip by a field of compact
support in its source. -/
theorem exists_transfer_of_compact {d : ℕ} (e : OpenPartialHomeomorph ℂ ℂ)
    (he : DifferentiableOn ℂ e e.source) (he' : DifferentiableOn ℂ e.symm e.target)
    (hs : e.source ⊆ complexStrip) (ht : e.target ⊆ complexStrip)
    {f : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hsub : ∀ x ∈ tsupport f, equivRealProdCLM.symm x ∈ e.source) :
    ∃ τ : Transfer d, τ.map = e ∧ τ.mult = f := by
  have hne : ∀ z ∈ e.source, deriv e z ≠ 0 := fun z hz h0 => by
    have h1 := (he'.differentiableAt (e.open_target.mem_nhds (e.map_source hz))).hasDerivAt.comp z
      (he.differentiableAt (e.open_source.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (e.symm ∘ e) 1 z := (hasDerivAt_id z).congr_of_eventuallyEq
      (eventually_of_mem (e.open_source.mem_nhds hz) fun w hw => e.left_inv hw)
    have := h1.unique h2
    rw [h0, mul_zero] at this
    exact zero_ne_one this
  have hd : ContinuousOn (fun x : ℝ × ℝ => deriv e (equivRealProdCLM.symm x)) (tsupport f) :=
    (he.deriv e.open_source).continuousOn.comp equivRealProdCLM.symm.continuous.continuousOn hsub
  obtain ⟨M₁, hM₁⟩ := hc.exists_bound_of_continuousOn
    (hf.continuous.prodMk (hf.continuous_fderiv (by simp))).continuousOn
  obtain ⟨M₂, hM₂⟩ := hc.exists_bound_of_continuousOn hd
  obtain ⟨M₃, hM₃⟩ := hc.exists_bound_of_continuousOn
    (hd.inv₀ fun x hx => hne _ (hsub x hx))
  refine ⟨{
    map := e
    differentiableOn := he
    differentiableOn_symm := he'
    mem_open_iff := fun z hz => iff_of_true (ht (e.map_source hz)) (hs hz)
    mem_closed_iff := fun z hz => iff_of_true (Ioo_subset_Icc_self (ht (e.map_source hz)))
      (Ioo_subset_Icc_self (hs hz))
    mult := f
    smooth := hf
    support_subset := fun x hx => hsub x hx.1
    real := fun x hx hedge v hv => ?_
    bound := max (max M₁ M₂) M₃ + 1
    bounded := fun x hx => ?_ }, rfl, rfl⟩
  · have h0 : f x = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := hs (hsub x h)
      rcases hedge with he | he <;>
        simp [complexStrip, Complex.equivRealProdCLM_symm_apply, he] at this
    rw [h0, zero_apply]
    exact zero_mem _
  · have h1 := hM₁ x hx.1
    have h2 := hM₂ x hx.1
    have h3 := hM₃ x hx.1
    rw [Pi.inv_apply, norm_inv] at h3
    have a1 := le_max_left M₁ M₂
    have a2 := le_max_right M₁ M₂
    have a3 := le_max_left (max M₁ M₂) M₃
    have a4 := le_max_right (max M₁ M₂) M₃
    have hn : (0 : ℝ) < ‖deriv e (equivRealProdCLM.symm x)‖ :=
      norm_pos_iff.2 (hne _ (hsub x hx.1))
    refine ⟨((norm_fst_le _).trans h1).trans (by linarith),
      ((norm_snd_le _).trans h1).trans (by linarith), by linarith, ?_⟩
    rw [inv_le_iff_one_le_mul₀ hn] at h3
    calc (1 : ℝ) ≤ M₃ * _ := h3
      _ < _ := mul_lt_mul_of_pos_right (by linarith) hn

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {ι : Type*} [Fintype ι] {g : ℕ}

namespace BranchedCharts

variable (C : BranchedCharts X ι g)

open Classical in
/-- A map on the domain of a chart times a function on the surface, extended by zero. -/
def extend {E : Type*} [Zero E] [SMul ℝ E] (i : ι) (φ : X → ℝ) (G : ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  if x ∈ C.dom i then φ (C.point i x) • G x else 0

/-- In the domain. -/
theorem extend_of_mem {E : Type*} [Zero E] [SMul ℝ E] {i : ι} {φ : X → ℝ} {G : ℝ × ℝ → E}
    {x : ℝ × ℝ} (hx : x ∈ C.dom i) : C.extend i φ G x = φ (C.point i x) • G x :=
  if_pos hx

/-- Off the domain. -/
theorem extend_of_notMem {E : Type*} [Zero E] [SMul ℝ E] {i : ι} {φ : X → ℝ} {G : ℝ × ℝ → E}
    {x : ℝ × ℝ} (hx : x ∉ C.dom i) : C.extend i φ G x = 0 :=
  if_neg hx

variable [CompactSpace X]

/-- A closed set of the surface in a chart is not seen near a point off the domain. -/
theorem eventually_notMem {i : ι} {K : Set X} (hK : IsClosed K)
    (hKs : K \ (C.bot ∪ C.top) ⊆ (C.chart i).source) {x : ℝ × ℝ} (hx : x ∉ C.dom i) :
    ∀ᶠ z in 𝓝 x, z ∈ C.dom i → C.point i z ∉ K := by
  set w₀ := C.read i (equivRealProdCLM.symm x)
  set B := Metric.closedBall w₀ 1
  set P := K ∩ {q | q ∉ C.bot ∪ C.top ∧ C.proj q ∈ B}
  have hP : IsCompact P :=
    (hK.inter (C.isStripMap.isClosed_setOf_mem_of_isCompact (isCompact_closedBall _ _))).isCompact
  have hPs : P ⊆ (C.chart i).source := fun q hq => hKs ⟨hq.1, hq.2.1⟩
  have himg : IsClosed ((C.chart i).toFun '' P) :=
    (hP.image_of_continuousOn ((C.chart i).continuousOn_toFun.mono hPs)).isClosed
  have hn : equivRealProdCLM.symm x ∉ (C.chart i).toFun '' P := by
    rintro ⟨q, hq, he⟩
    exact hx (by rw [dom, mem_preimage, ← he]; exact (C.chart i).map_source' (hPs hq))
  filter_upwards [equivRealProdCLM.symm.continuous.continuousAt.eventually
      (himg.isOpen_compl.mem_nhds hn),
    ((C.differentiable_read i).continuous.comp
      equivRealProdCLM.symm.continuous).continuousAt.eventually
        (Metric.closedBall_mem_nhds w₀ one_pos)] with z h1 h2 hz hzK
  exact h1 ⟨C.point i z, ⟨hzK, C.point_notMem hz, by rw [C.proj_point hz]; exact h2⟩,
    (C.chart i).right_inv' hz⟩

/-- **Extensions by zero are smooth.** -/
theorem smooth_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {i : ι} {φ : X → ℝ}
    (hsub : tsupport φ \ (C.bot ∪ C.top) ⊆ (C.chart i).source)
    (hφ : ContDiffOn ℝ ∞ (fun x => φ (C.point i x)) (C.dom i))
    {G : ℝ × ℝ → E} (hG : ContDiffOn ℝ ∞ G (C.dom i)) :
    ContDiffOn ℝ ∞ (C.extend i φ G) strip := fun x hx => by
  obtain ⟨U, hU, hUd⟩ := C.exists_open_dom i
  by_cases hxd : x ∈ C.dom i
  · refine ((hφ.smul hG).congr fun z hz => C.extend_of_mem hz) x hxd |>.mono_of_mem_nhdsWithin ?_
    exact mem_of_superset (inter_mem_nhdsWithin strip (hU.mem_nhds (hUd.subset hxd).1))
      fun z hz => hUd.symm.subset ⟨hz.2, hz.1⟩
  · refine (contDiffWithinAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      (C.extend_of_notMem hxd)
    filter_upwards [nhdsWithin_le_nhds (C.eventually_notMem (isClosed_tsupport φ) hsub hxd)]
      with z hz
    by_cases hzd : z ∈ C.dom i
    · rw [C.extend_of_mem hzd, image_eq_zero_of_notMem_tsupport (hz hzd), zero_smul]
    · exact C.extend_of_notMem hzd

omit [CompactSpace X] in
/-- A branch of a reading at a point that is no branch point. -/
theorem exists_branch {k : ι} (hk : k ∈ C.branched) {x : ℝ × ℝ} (hx : x ∈ C.regularDom k) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, DifferentiableOn ℂ e e.source ∧
      DifferentiableOn ℂ e.symm e.target ∧ e.source ⊆ complexStrip ∧ e.target ⊆ complexStrip ∧
      e.target ⊆ (C.chart k).target ∧ equivRealProdCLM.symm x ∈ e.target ∧
      ⇑e.symm = C.read k := by
  set z₀ := equivRealProdCLM.symm x
  have hs : HasStrictDerivAt (C.read k) (deriv (C.read k) z₀) z₀ :=
    ((C.differentiable_read k).analyticAt z₀).hasStrictDerivAt
  have hne := C.deriv_read_ne_zero (k := k) (z := z₀) hx.2
  let F := (hs.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph (C.read k)
  have hF : z₀ ∈ F.source := (hs.hasStrictFDerivAt_equiv hne).mem_toOpenPartialHomeomorph_source
  have hFe : ⇑F = C.read k := (hs.hasStrictFDerivAt_equiv hne).toOpenPartialHomeomorph_coe
  set O : Set ℂ := equivRealProdCLM.symm '' C.dom k ∩ {z | deriv (C.read k) z ≠ 0}
  have hdom : equivRealProdCLM.symm '' C.dom k = (C.chart k).target := by
    rw [dom, image_preimage_eq _ equivRealProdCLM.symm.surjective]
  have hO : IsOpen O := (equivRealProdCLM.symm.toHomeomorph.isOpenMap _ (C.isOpen_dom hk)).inter
    (isOpen_ne_fun (((C.differentiable_read k).contDiff (n := 1)).continuous_deriv le_rfl)
      continuous_const)
  refine ⟨(F.restrOpen O hO).symm, fun w hw => ?_, ?_, fun w hw => ?_, fun z hz => ?_,
    fun z hz => hdom.subset hz.2.1, ⟨hF, ⟨x, hx.1, rfl⟩, hne⟩, by simp [hFe]⟩
  · have hz := (F.restrOpen O hO).map_target hw
    have hd : HasDerivAt F (deriv (C.read k) (F.symm w)) (F.symm w) := by
      rw [hFe]
      exact (C.differentiable_read k _).hasDerivAt
    exact (F.hasDerivAt_symm (show w ∈ F.target from hw.1) hz.2.2
      hd).differentiableAt.differentiableWithinAt
  · simpa [hFe] using (C.differentiable_read k).differentiableOn
  · obtain ⟨⟨x', hx', he⟩, -⟩ := ((F.restrOpen O hO).map_target hw).2
    have hw' : C.read k (F.symm w) = w := by
      rw [← congrFun hFe, F.right_inv hw.1]
    have he' : equivRealProdCLM.symm x' = F.symm w := he
    rw [← hw', ← he', ← C.proj_point hx']
    refine C.isStripMap.re_mem_Ioo ?_
    rw [(C.chart k).mem_boundary_iff _ (C.point_mem_source hx')]
    exact not_not_intro ((C.region_branched k hk).2.1
      ((C.chart k).mem_region (C.point_mem_source hx')).1)
  · exact (C.region_branched k hk).2.1 ((C.chart k).target_eq.subset (hdom.subset hz.2.1)).1

omit [CompactSpace X] in
/-- The preimages of a point in a chart are finite. -/
theorem finite_preimages (k : ι) (y : ℝ × ℝ) :
    {x | x ∈ C.dom k ∧ holoMap (C.read k) x = y}.Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (C.mult k + 1)
  have h := C.card_le_mult (k := k) (w := equivRealProdCLM.symm y)
    (s := s.image fun x => equivRealProdCLM.symm x) fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      rw [← (hs hx).2, holoMap, ContinuousLinearEquiv.symm_apply_apply]
  rw [Finset.card_image_of_injective s equivRealProdCLM.symm.injective, hcard] at h
  omega

/-- The preimages of a point in a chart. -/
def preimages (k : ι) (y : ℝ × ℝ) : Finset (ℝ × ℝ) := (C.finite_preimages k y).toFinset

omit [CompactSpace X] in
/-- Their definition. -/
theorem mem_preimages {k : ι} {y x : ℝ × ℝ} :
    x ∈ C.preimages k y ↔ x ∈ C.dom k ∧ holoMap (C.read k) x = y := by
  simp [preimages]

variable {i : ι} {φ : X → ℝ} {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)}

/-- The transfer of a chart in which the reading is the identity. -/
theorem exists_sumTransfer_id (hi : i ∉ C.branched)
    (hsub : tsupport φ \ (C.bot ∪ C.top) ⊆ (C.chart i).source)
    (hφ : ContDiffOn ℝ ∞ (fun x => φ (C.point i x)) (C.dom i))
    (hG : ContDiffOn ℝ ∞ G (C.dom i)) {R : ℝ} (hR : IsFarConstant (C.extend i φ G) R)
    (hreal : ∀ x ∈ C.dom i, x.1 = 0 ∨ x.1 = 1 →
      ∀ v ∈ CR.realSubspace g, G x v ∈ CR.realSubspace g) :
    ∃ τ : Transfer g, ∀ f : ℝ × ℝ → Fin g → ℂ, ∀ y ∈ strip,
      τ.mult y (f (holoMap τ.map y)) =
        ∑ x ∈ C.preimages i y, φ (C.point i x) • G x (f x) := by
  classical
  obtain ⟨τ, hmap, hτ⟩ := exists_transfer_id (C.smooth_extend hsub hφ hG) hR fun x hx he v hv => by
    by_cases hxd : x ∈ C.dom i
    · rw [C.extend_of_mem hxd, smul_apply]
      exact Submodule.smul_mem _ _ (hreal x hxd he v hv)
    · rw [C.extend_of_notMem hxd, zero_apply]
      exact zero_mem _
  refine ⟨τ, fun f y hy => ?_⟩
  have hT : holoMap τ.map y = y := by
    rw [hmap]
    exact equivRealProdCLM.apply_symm_apply y
  have hread : ∀ x : ℝ × ℝ, holoMap (C.read i) x = x := fun x => by
    rw [holoMap, read, if_neg hi, id, ContinuousLinearEquiv.apply_symm_apply]
  rw [hT, hτ hy]
  by_cases hyd : y ∈ C.dom i
  · have h : C.preimages i y = {y} := Finset.ext fun x => by
      simp only [mem_preimages, hread, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hyd, h⟩⟩
    rw [h, Finset.sum_singleton, C.extend_of_mem hyd, smul_apply]
  · have h : C.preimages i y = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      simp only [mem_preimages, hread] at hx
      exact hyd (hx.2 ▸ hx.1)
    rw [h, Finset.sum_empty, C.extend_of_notMem hyd, zero_apply]

/-- The transfers of a chart about a branch point. -/
theorem exists_sumTransfer_branched (hi : i ∈ C.branched) (hsub : tsupport φ ⊆ (C.chart i).source)
    (hφ : ContDiffOn ℝ ∞ (fun x => φ (C.point i x)) (C.dom i))
    (hG : ContDiffOn ℝ ∞ G (C.dom i))
    (hctr : ∀ᶠ x in 𝓝 (equivRealProdCLM (C.center i)), G x = 0) :
    ∃ (n : ℕ) (τ : Fin n → Transfer g), ∀ f : ℝ × ℝ → Fin g → ℂ, ∀ y ∈ strip,
      ∑ l, (τ l).mult y (f (holoMap (τ l).map y)) =
        ∑ x ∈ C.preimages i y, φ (C.point i x) • G x (f x) := by
  classical
  set K₀ : Set (ℝ × ℝ) :=
    equivRealProdCLM '' ((C.chart i).toFun '' tsupport φ)
  have hK₀ : IsCompact K₀ := (((isClosed_tsupport φ).isCompact).image_of_continuousOn
    ((C.chart i).continuousOn_toFun.mono hsub)).image equivRealProdCLM.continuous
  have hK₀d : K₀ ⊆ C.dom i := by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact C.coords_mem_dom (hsub hq)
  obtain ⟨N, hN, hNo, hNc⟩ := eventually_nhds_iff.1 hctr
  set K := K₀ \ N
  have hK : IsCompact K := hK₀.diff hNo
  have hKreg : K ⊆ C.regularDom i := fun x hx => ⟨hK₀d hx.1, fun _ h => hx.2 (by
    rwa [← equivRealProdCLM.apply_symm_apply x, h])⟩
  choose e he he' hes het hetd hxe hread using fun x : K => C.exists_branch hi (hKreg x.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover
    (fun x : K => equivRealProdCLM.symm ⁻¹' (e x).target)
    (fun x => (e x).open_target.preimage equivRealProdCLM.symm.continuous)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxe _⟩
  let c : Fin s.card → K := fun l => (s.equivFin.symm l).1
  have hcov : K ⊆ ⋃ l, equivRealProdCLM.symm ⁻¹' (e (c l)).target := fun x hx => by
    obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨s.equivFin ⟨a, ha⟩, by simpa [c] using hxa⟩
  obtain ⟨pu, hpu⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, ℝ × ℝ)) hK.isClosed _
    (fun l => (e (c l)).open_target.preimage equivRealProdCLM.symm.continuous) hcov
  have hpus : ∀ l, ContDiff ℝ ∞ (pu l) := fun l => contMDiff_iff_contDiff.1 (pu l).contMDiff
  -- the field of a branch
  have hext : ContDiffOn ℝ ∞ (C.extend i φ G) (C.dom i) :=
    (C.smooth_extend (fun q hq => hsub hq.1) hφ hG).mono (C.dom_subset i)
  have hzero : ∀ x ∈ C.dom i, x ∉ K → C.extend i φ G x = 0 := fun x hx hxK => by
    rw [C.extend_of_mem hx]
    by_cases h0 : φ (C.point i x) = 0
    · rw [h0]
      exact zero_smul ℝ (G x)
    · have hmem : x ∈ K₀ := ⟨_, ⟨C.point i x, subset_tsupport _ h0, rfl⟩,
        C.coords_point hx⟩
      rw [hN x (not_not.1 fun h => hxK ⟨hmem, h⟩)]
      exact ContinuousLinearMap.ext fun v => smul_zero (φ (C.point i x))
  let F : Fin s.card → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ) := fun l y =>
    if equivRealProdCLM.symm y ∈ (e (c l)).source then
      pu l (holoMap (e (c l)) y) • C.extend i φ G (holoMap (e (c l)) y)
    else 0
  have hH : ∀ l, ∀ y : ℝ × ℝ, equivRealProdCLM.symm y ∈ (e (c l)).source →
      holoMap (e (c l)) y ∈ C.dom i ∧ holoMap (C.read i) (holoMap (e (c l)) y) = y := by
    intro l y hy
    refine ⟨?_, ?_⟩
    · rw [dom, mem_preimage, holoMap, ContinuousLinearEquiv.symm_apply_apply]
      exact hetd _ ((e (c l)).map_source hy)
    · rw [holoMap, holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hread,
        (e (c l)).left_inv hy, ContinuousLinearEquiv.apply_symm_apply]
  have hsupp : ∀ l, support (F l) ⊆ holoMap (C.read i) '' (tsupport (pu l) ∩ K) := fun l y hy => by
    by_cases hys : equivRealProdCLM.symm y ∈ (e (c l)).source
    · obtain ⟨hd, hr⟩ := hH l y hys
      simp only [F, mem_support, if_pos hys] at hy
      refine ⟨holoMap (e (c l)) y, ⟨subset_tsupport _ fun h => hy ?_,
        not_not.1 fun h => hy ?_⟩, hr⟩
      · rw [h]
        exact zero_smul ℝ (C.extend i φ G _)
      · rw [hzero _ hd h]
        exact ContinuousLinearMap.ext fun v => smul_zero (pu l (holoMap (e (c l)) y))
    · exact absurd (if_neg hys) hy
  have himg : ∀ l, IsCompact (holoMap (C.read i) '' (tsupport (pu l) ∩ K)) := fun l =>
    (hK.inter_left (isClosed_tsupport _)).image (C.contDiff_holoMap_read i).continuous
  have hin : ∀ l, ∀ y ∈ holoMap (C.read i) '' (tsupport (pu l) ∩ K),
      equivRealProdCLM.symm y ∈ (e (c l)).source := by
    rintro l _ ⟨x, ⟨hx, -⟩, rfl⟩
    have hxt : equivRealProdCLM.symm x ∈ (e (c l)).target := hpu l hx
    rw [holoMap, ContinuousLinearEquiv.symm_apply_apply, ← hread]
    exact (e (c l)).map_target hxt
  have hFs : ∀ l, ContDiff ℝ ∞ (F l) := fun l => contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ holoMap (C.read i) '' (tsupport (pu l) ∩ K)
    · have hO : IsOpen (equivRealProdCLM.symm ⁻¹' (e (c l)).source) :=
        (e (c l)).open_source.preimage equivRealProdCLM.symm.continuous
      have hh : ContDiffOn ℝ ∞ (holoMap (e (c l)))
          (equivRealProdCLM.symm ⁻¹' (e (c l)).source) :=
        equivRealProdCLM.contDiff.comp_contDiffOn
          ((((he (c l)).contDiffOn (e (c l)).open_source).restrict_scalars ℝ).comp
            equivRealProdCLM.symm.contDiff.contDiffOn fun _ h => h)
      exact ((((hpus l).comp_contDiffOn hh).smul
        (hext.comp hh fun z hz => (hH l z hz).1)).congr
          fun z hz => if_pos hz).contDiffAt (hO.mem_nhds (hin l y hy))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [(himg l).isClosed.isOpen_compl.mem_nhds hy] with z hz
      exact notMem_support.1 fun h => hz (hsupp l h)
  choose τ hmap hmult using fun l => exists_transfer_of_compact (e (c l)) (he _) (he' _) (hes _)
    (het _) (hFs l) ((himg l).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal (hsupp l) (himg l).isClosed))
    fun x hx => hin l x (closure_minimal (hsupp l) (himg l).isClosed hx)
  refine ⟨s.card, τ, fun f y hy => ?_⟩
  simp only [hmap, hmult]
  calc ∑ l, F l y (f (holoMap (e (c l)) y))
      = ∑ l, ∑ x ∈ C.preimages i y, pu l x • C.extend i φ G x (f x) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases hys : equivRealProdCLM.symm y ∈ (e (c l)).source
        · obtain ⟨hd, hr⟩ := hH l y hys
          rw [Finset.sum_eq_single (holoMap (e (c l)) y) (fun x hx hne => ?_)
            fun h => absurd (C.mem_preimages.2 ⟨hd, hr⟩) h]
          · simp [F, hys]
          · have h0 : pu l x = 0 := notMem_support.1 fun h => hne (by
              have hxt : equivRealProdCLM.symm x ∈ (e (c l)).target :=
                hpu l (subset_tsupport _ h)
              rw [← (C.mem_preimages.1 hx).2, holoMap, holoMap,
                ContinuousLinearEquiv.symm_apply_apply, ← hread, (e (c l)).right_inv hxt,
                ContinuousLinearEquiv.apply_symm_apply])
            simp [h0]
        · simp only [F, if_neg hys, zero_apply]
          refine (Finset.sum_eq_zero fun x hx => ?_).symm
          have h0 : pu l x = 0 := notMem_support.1 fun h => hys (by
            have hxt : equivRealProdCLM.symm x ∈ (e (c l)).target := hpu l (subset_tsupport _ h)
            rw [← (C.mem_preimages.1 hx).2, holoMap, ContinuousLinearEquiv.symm_apply_apply,
              ← hread]
            exact (e (c l)).map_target hxt)
          simp [h0]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxd := (C.mem_preimages.1 hx).1
        rw [← Finset.sum_smul]
        by_cases hxK : x ∈ K
        · rw [← finsum_eq_sum_of_fintype, pu.sum_eq_one hxK, one_smul, C.extend_of_mem hxd,
            smul_apply]
        · rw [hzero x hxd hxK, zero_apply, smul_zero, ← smul_apply, ← C.extend_of_mem hxd,
            hzero x hxd hxK, zero_apply]

/-- **Transfers that sum fields over the preimages.** -/
theorem exists_sumTransfers (φ : ι → X → ℝ)
    (hsub : ∀ i, tsupport (φ i) \ (C.bot ∪ C.top) ⊆ (C.chart i).source)
    (hbr : ∀ i ∈ C.branched, tsupport (φ i) ⊆ (C.chart i).source)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (fun x => φ i (C.point i x)) (C.dom i))
    (G : ι → ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)) (hG : ∀ i, ContDiffOn ℝ ∞ (G i) (C.dom i))
    (hfar : ∀ i ∉ C.branched, ∃ R, IsFarConstant (C.extend i (φ i) (G i)) R)
    (hctr : ∀ i ∈ C.branched, ∀ᶠ x in 𝓝 (equivRealProdCLM (C.center i)), G i x = 0)
    (hreal : ∀ i, ∀ x ∈ C.dom i, x.1 = 0 ∨ x.1 = 1 →
      ∀ v ∈ CR.realSubspace g, G i x v ∈ CR.realSubspace g) :
    ∃ (n : ℕ) (src : Fin n → ι) (ρ : Fin n → Transfer g), ∀ f, ∀ y ∈ strip,
      push src ρ f y =
        ∑ i, ∑ x ∈ C.preimages i y, φ i (C.point i x) • G i x (pad g (f i x)) := by
  classical
  have h : ∀ i, ∃ (n : ℕ) (τ : Fin n → Transfer g), ∀ f : ℝ × ℝ → Fin g → ℂ, ∀ y ∈ strip,
      ∑ l, (τ l).mult y (f (holoMap (τ l).map y)) =
        ∑ x ∈ C.preimages i y, φ i (C.point i x) • G i x (f x) := fun i => by
    by_cases hi : i ∈ C.branched
    · exact C.exists_sumTransfer_branched hi (hbr i hi) (hφ i) (hG i) (hctr i hi)
    · obtain ⟨R, hR⟩ := hfar i hi
      obtain ⟨τ, hτ⟩ := C.exists_sumTransfer_id hi (hsub i) (hφ i) (hG i) hR (hreal i)
      exact ⟨1, fun _ => τ, fun f y hy => (Fin.sum_univ_one _).trans (hτ f y hy)⟩
  choose n τ hτ using h
  let e := (Fintype.equivFin (Σ i, Fin (n i))).symm
  refine ⟨_, fun l => (e l).1, fun l => τ (e l).1 (e l).2, fun f y hy => ?_⟩
  rw [push, e.sum_comp (fun a => (τ a.1 a.2).mult y (pad g (f a.1 (holoMap (τ a.1 a.2).map y)))),
    Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => hτ i (fun x => pad g (f i x)) y hy

end BranchedCharts

end BorderedFloer.Strips.Index
