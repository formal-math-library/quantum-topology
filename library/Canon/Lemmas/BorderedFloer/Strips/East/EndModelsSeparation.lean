/-
Late maps through a collision separate the points and the arcs.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsApart
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsLevel
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsPerturbation
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedEast

/-!
# Separation near a collision

In the discs about the punctures of a level the map is the exponential of the angle, the two
exponents times logarithms and a nearly real remainder.  For a split along sheets that do not
cross twice and keep to different arcs, two late sheets therefore separate the points and meet no
arc twice at one height.  Off the level the map is that of the model.

## Main definitions

* `BorderedFloer.Strips.East.LevelSplit.coord`, `BorderedFloer.Strips.East.LevelSplit.remainder`:
  the coordinate in a disc and the remainder there.

## Main results

* `BorderedFloer.Strips.East.LevelSplit.eventually_splitCurve_exp`: the form in a disc.
* `BorderedFloer.Strips.East.LevelSplit.separates`: the points are separated.
* `BorderedFloer.Strips.East.LevelSplit.arcs`: no arc is met twice.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture
open StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips.East

/-- Off its zeros the product of the powers is the exponential of the sum of the logarithms. -/
theorem mergedPower_eq_exp_sum {m : ℕ} {κ δ : Fin m → ℝ} {z : ℂ}
    (h : ∀ j, κ j ≠ 0 → z ≠ δ j) :
    mergedPower κ δ z = Complex.exp (∑ j, (κ j : ℂ) * upperLog (z - δ j)) := by
  rw [mergedPower, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases hj : κ j = 0
  · simp [hj]
  · exact upperPower_of_ne _ (sub_ne_zero.2 (h j hj))

namespace LevelSplit

open Linear EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} {S : LevelSplit M t₀}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hfin : E.Finite) (hp : 2 < p) (hp' : p ≠ ⊤)
  {η₀ : Fin M.cover.size → TR.StripSections 1 p}
  (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ < M.radius)
  {δ : ℕ → Fin 2 → ℝ} {η : ℕ → Fin M.cover.size → TR.StripSections 1 p}
  (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 η₀))

variable (S) in
/-- The coordinate in a disc. -/
def coord (q z : X) : ℂ :=
  edgeCoord t₀ (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z))

variable (S) in
/-- What the logarithm of the map in a disc has beyond the angle and the powers. -/
def remainder (η : Fin M.cover.size → TR.StripSections 1 p) (q z : X) : ℂ :=
  S.holo q (S.coord q z) +
    scalarEquiv (M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z)

omit [CompactSpace X] in
include hp hp' hv hbd in
/-- The remainder is continuous in a disc. -/
theorem continuousAt_remainder (η : Fin M.cover.size → TR.StripSections 1 p) {q z : X}
    (hq : q ∈ S.level) (hz : z ∈ S.disc q) :
    ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      S.remainder a.1 q a.2) (η, z) := by
  set C := M.cover.chart (S.chart q)
  have hco : ContinuousAt (S.coord q) z :=
    (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.continuousAt.comp
      (Complex.equivRealProdCLM.continuous.continuousAt.comp
        (C.continuousOn_toFun.continuousAt (C.open_source.mem_nhds hz.1)))
  refine ContinuousAt.add ?_ (scalarEquiv.continuous.continuousAt.comp'
    ((M.cover.continuousOn_patch (M.isFrame hbd hv) hp hp' (S.chart q)).continuousAt
      ((isOpen_univ.prod C.open_source).mem_nhds ⟨mem_univ _, hz.1⟩)))
  exact ContinuousAt.comp (x := (η, z)) (g := S.holo q)
    (f := fun a : (Fin M.cover.size → TR.StripSections 1 p) × X => S.coord q a.2)
    ((S.isMergeDisc hq).holomorphic.1.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz.2.2)))
    (hco.comp' continuousAt_snd)

include hp' hv hbd in
/-- The remainder is real on the edge. -/
theorem remainder_im_eq_zero (η : Fin M.cover.size → TR.StripSections 1 p) {q z : X}
    (hq : q ∈ S.level) (hz : z ∈ S.disc q) (hzb : z ∈ (𝓡∂ 2).boundary X) :
    (S.remainder η q z).im = 0 := by
  set x := Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z) with hx
  have hx1 : ((1 : ℝ), x.2) = x := Prod.ext ((S.mem_boundary_iff_edge hq hz).1 hzb).symm rfl
  have he : (S.coord q z).im = 0 := by
    show (edgeCoord t₀ x).im = 0
    rw [← hx1, edgeCoord_one, Complex.ofReal_im]
  have h1 := (S.isMergeDisc hq).holomorphic.2 _ (mem_ball_zero_iff.2 hz.2.2) he
  have h2 := CR.rep_mem_right (F₁ := fun _ => CR.realSubspace 1)
    (combine (M.cover.reading hv (M.isFrame hbd hv)) p η (S.chart q)) x.2
  rw [hx1, hx, M.patch_eq_rep hv hp' (M.isFrame hbd hv) η hz.1 (subset_tsupport _
    (show M.cover.psi (S.chart q) z ≠ 0 from (S.psi_ne_zero_iff hq hz _).2 rfl))] at h2
  rw [remainder, Complex.add_im, coord, h1, zero_add, scalarEquiv_apply]
  exact CR.mem_realSubspace.1 h2 0

include hfin hp hp' hη₀ hδ hη in
/-- Late terms near a puncture of the level are in its disc and small there. -/
theorem eventually_small {q : X} (hq : q ∈ S.level) :
    ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, a.2 ∈ S.disc q ∧ S.IsSmallOffset (δ a.1) ∧
      ‖M.cover.patch (M.cover.frameChange M.centre) (η a.1) (S.chart q) a.2‖ < M.radius := by
  set L := fun z : (Fin M.cover.size → TR.StripSections 1 p) × X =>
    M.cover.patch (M.cover.frameChange M.centre) z.1 (S.chart q) z.2
  have hL : ContinuousAt L (η₀, q) :=
    (M.cover.continuousOn_patch (M.isFrame hbd hv) hp hp' (S.chart q)).continuousAt
      ((isOpen_univ.prod (M.cover.chart _).open_source).mem_nhds
        ⟨mem_univ _, (S.mem_disc_self hq).1⟩)
  have h0 : ‖L (η₀, q)‖ < M.radius := by
    simp only [L]
    rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) η₀ (S.mem_disc_self hq).1 (subset_tsupport _
      (show M.cover.psi (S.chart q) q ≠ 0 from
        (S.psi_ne_zero_iff hq (S.mem_disc_self hq) _).2 rfl))]
    exact hη₀ _ _
  have hlim : Tendsto (fun a : ℕ × X => (η a.1, a.2)) (atTop ×ˢ 𝓝 q) (𝓝 (η₀, q)) :=
    (hη.comp tendsto_fst).prodMk_nhds tendsto_snd
  filter_upwards [tendsto_snd.eventually ((S.isOpen_disc q).mem_nhds (S.mem_disc_self hq)),
    tendsto_fst.eventually (hδ.eventually (S.eventually_isSmallOffset hfin)),
    (hL.norm.tendsto.comp hlim).eventually (gt_mem_nhds h0)] with a h1 h2 h3 using ⟨h1, h2, h3⟩

include hfin hp hp' hη₀ hδ hη in
/-- **The form in a disc.**  Off the punctures a late term is the exponential of the angle, the
exponents times the logarithms, and a bounded remainder with small imaginary part. -/
theorem eventually_splitCurve_exp {q : X} (hq : q ∈ S.level) :
    ∃ K : ℝ, ∀ c > (0 : ℝ), ∀ R > (0 : ℝ), ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, a.2 ∈ S.disc q ∧
      0 ≤ (S.coord q a.2).im ∧ ‖S.coord q a.2‖ < R ∧ v a.2 = eastPoint t₀ (S.coord q a.2) ∧
      ‖S.remainder (η a.1) q a.2‖ ≤ K ∧ |(S.remainder (η a.1) q a.2).im| < c ∧
        (a.2 ∉ S.splitEast (δ a.1) →
          (∀ j, S.exps q j ≠ 0 → S.coord q a.2 ≠ δ a.1 j) ∧
          H.endChart (S.splitCurve (δ a.1) (η a.1) a.2) = Complex.exp ((S.angle q : ℂ) * Complex.I +
            ∑ j, (S.exps q j : ℂ) * upperLog (S.coord q a.2 - δ a.1 j) +
              S.remainder (η a.1) q a.2)) := by
  have hd := S.isMergeDisc hq
  set C := M.cover.chart (S.chart q)
  have hqd := S.mem_disc_self hq
  have hqb : q ∈ (𝓡∂ 2).boundary X := by
    by_contra h
    have h' := (hv.re_mem_Ioo h).2.ne
    simp [hq.2] at h'
  have hx₀ : Complex.equivRealProdCLM (C.toFun q) = (1, t₀) := by
    have h := (hd.part _ hqd.2).2
    rw [M.chartPoint_coord hqd.1, hq.2] at h
    rw [← ContinuousLinearEquiv.apply_symm_apply Complex.equivRealProdCLM
      (Complex.equivRealProdCLM (C.toFun q)), ← h]
    simp [Complex.equivRealProdCLM_apply]
  have he₀ : S.coord q q = 0 := by
    rw [coord, hx₀, edgeCoord_one]
    simp
  have hE₀ : ContinuousAt (S.coord q) q :=
    (contDiff_edgeCoord (n := (∞ : ℕ∞ω))).continuous.continuousAt.comp
      (Complex.equivRealProdCLM.continuous.continuousAt.comp
        (C.continuousOn_toFun.continuousAt (C.open_source.mem_nhds hqd.1)))
  have hreal := remainder_im_eq_zero hv hbd hp' η₀ hq hqd hqb
  refine ⟨‖S.remainder η₀ q q‖ + 1, fun c hc R hR => ?_⟩
  have hlim : Tendsto (fun a : ℕ × X => (η a.1, a.2)) (atTop ×ˢ 𝓝 q) (𝓝 (η₀, q)) :=
    (hη.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hFlim := (continuousAt_remainder hv hbd hp hp' η₀ hq hqd).tendsto.comp hlim
  have hi : 0 < S.innerRadius := S.innerRadius_spec.1
  have hnorm : ∀ᶠ z in 𝓝 q, ‖S.coord q z‖ < min R S.innerRadius :=
    hE₀.norm.eventually_lt continuousAt_const (by simpa [he₀] using lt_min hR hi)
  filter_upwards [eventually_small hv hbd hfin hp hp' hη₀ hδ hη hq,
    hFlim.norm.eventually (gt_mem_nhds (lt_add_one _)),
    ((Complex.continuous_im.tendsto _).comp hFlim).abs.eventually
      (gt_mem_nhds (show |(S.remainder η₀ q q).im| < c by simpa [hreal])),
    tendsto_snd.eventually hnorm] with a ⟨hz, hsm, hw⟩ hK him hlt
  refine ⟨hz, edgeCoord_im_nonneg hz.2.1, hlt.trans_le (min_le_left _ _), ?_,
    hK.le, him, fun hzE => ?_⟩
  · have h := (hd.part _ hz.2).2
    rw [M.chartPoint_coord hz.1] at h
    rw [h]
    exact toC_eq_eastPoint t₀ _
  obtain ⟨-, h2, -⟩ := splitCurve_mem hsm hq hz hw
  have hne : ∀ j, S.exps q j ≠ 0 → S.coord q a.2 ≠ δ a.1 j := fun j hj e =>
    hzE ((S.mem_splitEast_iff hsm.1 hq hz).2 ((S.value_eq_zero_iff hsm.1 q _).2 ⟨j, hj, e⟩))
  refine ⟨hne, ?_⟩
  have hlt' : ‖S.coord q a.2‖ < S.innerRadius := hlt.trans_le (min_le_right _ _)
  rw [coord] at hne hlt'
  rw [h2, value, mergedFactor_eq_inner S.bump_spec.2.1 hz.2.1 hsm.1 (by linarith),
    mergedPower_eq_exp_sum hne, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [remainder, coord]
  ring

omit [CompactSpace X] in
/-- Late deformed heights of points near boundary points are apart where those of the source are. -/
theorem eventually_eq_of_deform_eq {b : ℕ → M.data.Parameter} (hb : Tendsto b atTop (𝓝 0))
    {q q' : X} (hq : q ∈ (𝓡∂ 2).boundary X) (hq' : q' ∈ (𝓡∂ 2).boundary X) :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'),
      M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 → v a.2.1 = v a.2.2 := by
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hcore : ∀ {r}, r ∈ (𝓡∂ 2).boundary X → ∀ᶠ z in 𝓝 r, ∀ i, z ∉ M.data.core i := fun {r} hr =>
    by
    filter_upwards [M.data.isClosed_iUnion_core.isOpen_compl.mem_nhds
      (show r ∈ (⋃ i, M.data.core i)ᶜ from fun h => let ⟨i, hi⟩ := mem_iUnion.1 h
        M.data.inside i r (M.data.core_subset i hi) hr)] with z hz i hi
    exact hz (mem_iUnion.2 ⟨i, hi⟩)
  filter_upwards [tendsto_fst.eventually (hb.eventually
      (((continuous_snd).tendsto' (0 : M.data.Parameter) 0 rfl).eventually
        (eventually_isHomeomorph_heightShift M.data.bump))),
    tendsto_snd.eventually (((hcore hq).prod_inl_nhds q').and ((hcore hq').prod_inr_nhds q))]
    with a hhom hcores hd
  rw [M.data.deform_of_notMem_core _ hcores.1, M.data.deform_of_notMem_core _ hcores.2] at hd
  exact hhom.injective hd

variable {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
  (hS : S.IsSplitAlong ρ σ pt md tp) (hord : ∀ n, δ n 0 < δ n 1)
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {Pn : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {b : ℕ → M.data.Parameter}
  (hU : IsPerturbation H M.data V P₀ u Pm Pp (fun n => S.splitEast (δ n)) Pn b
    (fun n => S.splitCurve (δ n) (η n)))
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u)

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- Two late sheets of the level separate the points. -/
theorem separates_level {q q' : X} (hq : q ∈ S.level) (hq' : q' ∈ S.level) (hne : q ≠ q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ≠ S.splitCurve (δ a.1) (η a.1) a.2.2 := by
  have hπ := Real.pi_pos
  obtain ⟨ha, hb₁, hb₀⟩ := hS.angles q hq
  obtain ⟨ha', hb₁', hb₀'⟩ := hS.angles q' hq'
  set d : Fin 2 → ℝ := fun j => S.exps q j - S.exps q' j
  have hA1 : S.angle q - S.angle q' + π * d 1 = H.angle (md q) - H.angle (md q') := by
    simp only [d, mul_sub]; linarith
  have hA0 : S.angle q - S.angle q' + π * (d 0 + d 1) = H.angle (pt q) - H.angle (pt q') := by
    simp only [d, mul_add, mul_sub]; linarith
  have hdiff : ∀ {f : X → Fin (4 * k)}, InjOn (Z.matching ∘ f) S.level →
      H.angle (f q) - H.angle (f q') ≠ 0 ∧ |H.angle (f q) - H.angle (f q')| < 2 * π := fun {f} hf
        => by
    obtain ⟨h1, h2⟩ := H.angle_spec.2 (f q)
    obtain ⟨h3, h4⟩ := H.angle_spec.2 (f q')
    exact ⟨sub_ne_zero.2 fun e => hne (hf hq hq' (congrArg Z.matching (H.angle_spec.1.injective
      e))),
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨c, hc, R, hR', hapart⟩ := exp_sum_log_ne_one (A := S.angle q - S.angle q') (d := d)
    (by rw [ha, ha']; exact hdiff hS.apart.2.2) (hA1 ▸ hdiff hS.apart.2.1)
    (hA0 ▸ hdiff hS.apart.1)
    (fun ⟨h1, h2, h3⟩ => by
      rw [hA1] at h2; rw [hA0] at h3; rw [ha, ha'] at h1
      exact hS.uncrossed q hq q' hq' ⟨H.angle_spec.1.lt_iff_gt.1 (by linarith),
        H.angle_spec.1.lt_iff_gt.1 (by linarith), H.angle_spec.1.lt_iff_gt.1 (by linarith)⟩)
    (fun ⟨h1, h2, h3⟩ => by
      rw [hA1] at h2; rw [hA0] at h3; rw [ha, ha'] at h1
      exact hS.uncrossed q' hq' q hq ⟨H.angle_spec.1.lt_iff_gt.1 (by linarith),
        H.angle_spec.1.lt_iff_gt.1 (by linarith), H.angle_spec.1.lt_iff_gt.1 (by linarith)⟩)
    ((eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq).choose +
      (eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq').choose)
  have h₁ := (eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq).choose_spec (c / 2)
    (half_pos hc) R hR'
  have h₂ := (eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq').choose_spec (c / 2)
    (half_pos hc) R hR'
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  filter_upwards [hfst.eventually h₁, hsnd.eventually h₂,
    eventually_eq_of_deform_eq hU.tendsto_param (hR.punctures.2.1 (.inr hq.1))
      (hR.punctures.2.1 (.inr hq'.1)),
    tendsto_fst.eventually (hδ.eventually (ball_mem_nhds (0 : Fin 2 → ℝ) hR'))]
    with a ⟨_, hei, heR, hve, hWK, hWc, hform⟩ ⟨_, _, _, hve', hWK', hWc', hform'⟩ hveq
      hδR hz hz' hd heq
  set e := S.coord q a.2.1
  set W := S.remainder (η a.1) q a.2.1
  set W' := S.remainder (η a.1) q' a.2.2
  rw [← eastPoint_injective t₀ (hve.symm.trans ((hveq hd).trans hve'))] at hform'
  obtain ⟨hne₁, hf⟩ := hform hz
  obtain ⟨hne₂, hf'⟩ := hform' hz'
  refine hapart (δ a.1) e (W - W') (hord _)
    (fun j => (norm_le_pi_norm (δ a.1) j).trans_lt (mem_ball_zero_iff.1 hδR)) hei heR
    (fun j hj => ?_) ((norm_sub_le _ _).trans (add_le_add hWK hWK'))
    (by
      rw [Complex.sub_im]
      exact (abs_sub _ _).trans_lt (by linarith)) ?_
  · by_cases h : S.exps q j = 0
    · exact hne₂ j fun h' => hj (by simp [d, h, h'])
    · exact hne₁ j h
  have h := congrArg H.endChart heq
  rw [hf, hf'] at h
  have h' := congrArg (fun z => z / Complex.exp ((S.angle q' : ℂ) * Complex.I +
    ∑ j, (S.exps q' j : ℂ) * upperLog (e - δ a.1 j) + W')) h
  simp only [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub] at h'
  rw [← h']
  congr 1
  simp only [Fin.sum_univ_two, d]
  push_cast
  ring

include hv hbd hp' hS hord in
/-- On the edge of a disc the arc is that of the end of the sheet at the height. -/
theorem arc_of_mem_disc {a : ℕ} {η' : Fin M.cover.size → TR.StripSections 1 p}
    (hsm : S.IsSmallOffset (δ a)) {q z : X} (hq : q ∈ S.level) (hz : z ∈ S.disc q)
    (hzb : z ∈ (𝓡∂ 2).boundary X) (hzE : z ∉ S.splitEast (δ a))
    (hη' : ‖M.cover.patch (M.cover.frameChange M.centre) η' (S.chart q) z‖ < M.radius)
    {i : Fin (2 * k)} (hi : S.splitCurve (δ a) η' z ∈ range (H.arc i)) :
    let s := (v z).im - t₀
    i = Z.matching (if s < δ a 0 then pt q else if s < δ a 1 then md q else tp q) := by
  intro s
  obtain ⟨-, -, hsrc, hne, hpol⟩ := S.splitCurve_polar hv hbd hp' hsm hq hz hzb hzE hη'
  have hs : (Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun z)).2 - t₀ = s := by
    have h := ((S.isMergeDisc hq).part _ hz.2).2
    rw [M.chartPoint_coord hz.1] at h
    simp [s, h]
  rw [hs] at hpol
  rw [hS.angle_eq hq (hord a) s] at hpol
  by_contra hne'
  exact hne (((H.arc_spec.2 i _ hne').le ⟨hi, CurveOccupancy.mem_arc_of_polar hsrc hpol⟩ :
    S.splitCurve (δ a) η' z = H.puncture) ▸ H.endChart_spec.2.1)

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- Near a puncture of the level no late sheet meets an arc that another meets at that height. -/
theorem arcs_level (i : Fin (2 * k)) {q q' : X} (hq : q ∈ S.level) (hq' : q' ∉ Pm ∪ Pp)
    (hne : q ≠ q') (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → (v a.2.1).re = 1 →
      M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ∈ range (H.arc i) →
          S.splitCurve (δ a.1) (η a.1) a.2.2 ∉ range (H.arc i) := by
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  have hb : ∀ {r : X}, (v r).re = 1 → r ∈ (𝓡∂ 2).boundary X := fun {r} h => by
    by_contra hr
    exact (hR.isStripMap.re_mem_Ioo hr).2.ne h
  have hq'b : q' ∈ (𝓡∂ 2).boundary X := hb (by rw [← hvv, hq.2]; simp)
  have hveq := eventually_eq_of_deform_eq (M := M) hU.tendsto_param
    (hR.punctures.2.1 (.inr hq.1)) hq'b
  have hsmall := eventually_small hv hbd hfin hp hp' hη₀ hδ hη hq
  by_cases hq'E : q' ∈ E
  · have hq'l : q' ∈ S.level := ⟨hq'E, hvv ▸ hq.2⟩
    filter_upwards [hfst.eventually hsmall,
      hsnd.eventually (eventually_small hv hbd hfin hp hp' hη₀ hδ hη hq'l), hveq]
      with a ⟨hz, hsm, hw⟩ ⟨hz', _, hw'⟩ hveq hzE hzE' hre hd hi hi'
    have e1 := arc_of_mem_disc hv hbd hp' hS hord hsm hq hz (hb hre) hzE hw hi
    have e2 := arc_of_mem_disc hv hbd hp' hS hord hsm hq'l hz'
      (hb (by rw [← hveq hd]; exact hre)) hzE' hw' hi'
    simp only [← hveq hd] at e2
    have e := e1.symm.trans e2
    split_ifs at e
    exacts [hne (hS.apart.1 hq hq'l e), hne (hS.apart.2.1 hq hq'l e),
      hne (hS.apart.2.2 hq hq'l e)]
  have hu : u q' ≠ H.puncture := fun h => hq'E ((hR.eq_puncture_iff q').1 h)
  have hP : ∀ᶠ r in 𝓝 q', r ∉ Pm ∪ Pp :=
    hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hq'
  have hclosed : ∀ᶠ r in 𝓝 q', u r ∈ range (H.arc i) → u q' ∈ range (H.arc i) := by
    by_cases h : u q' ∈ range (H.arc i)
    · exact .of_forall fun _ _ => h
    · filter_upwards [hR.continuous.continuousAt.preimage_mem_nhds
        ((isCompact_range (H.arc_spec.1 i).1.continuous).isClosed.isOpen_compl.mem_nhds h)]
        with r hr h' using absurd h' hr
  filter_upwards [hfst.eventually hsmall, hsnd.eventually (hU.eventually_label hR hu),
    tendsto_snd.eventually ((hP.and hclosed).prod_inr_nhds q), hveq]
    with a ⟨hz, hsm, hw⟩ hlab ⟨hP', hcl⟩ hveq hzE _ hre hd hi hi'
  have hre' : (v a.2.2).re = 1 := hveq hd ▸ hre
  have hiu := hcl (((hlab (hb hre') hP' hre').2.2.2 i).1 hi')
  obtain ⟨n₀, n₁, n₂⟩ := hS.free q' (fun h => h.elim hq' hq'E) (hvv ▸ hq.2) i hiu q hq
  have e := arc_of_mem_disc hv hbd hp' hS hord hsm hq hz (hb hre) hzE hw hi
  simp only at e
  split_ifs at e
  exacts [n₀ e, n₁ e, n₂ e]

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- **The points are separated**, if off the level the maps are exponentially near the curve. -/
theorem separates (hexp : IsExpNear H (E \ S.level) u fun n => S.splitCurve (δ n) (η n))
    {q q' : X} (hq : q ∈ E) (hq' : q' ∈ E) (hne : q ≠ q') (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ≠ S.splitCurve (δ a.1) (η a.1) a.2.2 := by
  by_cases hl : q ∈ S.level
  · exact separates_level hv hbd hfin hp hp' hη₀ hδ hη hS hord hU hR hl ⟨hq', hvv ▸ hl.2⟩ hne
  have hl' : q' ∉ S.level := fun h => hl ⟨hq, hvv.symm ▸ h.2⟩
  have hfar : ∀ {r}, r ∈ E → r ∉ S.level → ∀ᶠ z in 𝓝 r, ∀ n, z ∈ E → z ∈ S.splitEast (δ n) := by
    intro r hr hrl
    filter_upwards [((hfin.subset (sdiff_subset : E \ {r} ⊆ E)).isClosed.isOpen_compl).mem_nhds
      fun h => h.2 rfl] with z hz n hzE
    refine .inl ⟨hzE, fun h => hrl ?_⟩
    by_cases e : z = r
    · exact e ▸ h
    · exact absurd ⟨hzE, e⟩ hz
  filter_upwards [hU.separates_of_isExpNear hR hexp hq hq' ⟨hq, hl⟩ ⟨hq', hl'⟩ hne hvv,
    tendsto_snd.eventually (((hfar hq hl).prod_inl_nhds q').and ((hfar hq' hl').prod_inr_nhds q))]
    with a ha hf h1 h2 hd
  exact ha (fun h => h1 (hf.1 a.1 h)) (fun h => h2 (hf.2 a.1 h)) hd

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- **No arc is met twice**, if off the level the maps are exponentially near the curve. -/
theorem arcs (hexp : IsExpNear H (E \ S.level) u fun n => S.splitCurve (δ n) (η n))
    (i : Fin (2 * k)) {q q' : X} (hq : q ∈ E) (hq' : q' ∉ Pm ∪ Pp) (hne : q ≠ q')
    (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → (v a.2.1).re = 1 →
      M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ∈ range (H.arc i) →
          S.splitCurve (δ a.1) (η a.1) a.2.2 ∉ range (H.arc i) := by
  by_cases hl : q ∈ S.level
  · exact arcs_level hv hbd hfin hp hp' hη₀ hδ hη hS hord hU hR i hl hq' hne hvv
  have hl' : q' ∉ S.level := fun h => hl ⟨hq, hvv.symm ▸ h.2⟩
  have hnear : ∀ {r}, r ∉ S.level → ∀ᶠ z in 𝓝 r, ∀ n, z ∈ E → z ∈ S.splitEast (δ n) := by
    intro r hrl
    filter_upwards [((hfin.subset fun z (hz : z ∈ S.level) => hz.1).isClosed.isOpen_compl).mem_nhds
      hrl] with z hz n hzE using .inl ⟨hzE, hz⟩
  filter_upwards [hU.arcs_of_isExpNear hR hexp i hq hq' ⟨hq, hl⟩ (fun h => ⟨h, hl'⟩) hne,
    tendsto_snd.eventually (((hnear hl).prod_inl_nhds q').and ((hnear hl').prod_inr_nhds q))]
    with a ha hf h1 h2 hre hd
  exact ha (fun h => h1 (hf.1 a.1 h)) (fun h => h2 (hf.2 a.1 h)) hre hd

end LevelSplit

end BorderedFloer.Strips.East
