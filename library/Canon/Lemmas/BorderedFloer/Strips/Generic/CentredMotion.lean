/-
Values of one model compared with translates seen in another.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.ModelMotion
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.CurveContinuity
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ModelFibre
import Canon.Lemmas.BorderedFloer.Strips.Source.Matching
import Canon.Lemmas.BorderedFloer.Strips.Source.Completion

/-!
# Values of nearby families against translates

Let families in a model pass near families whose maps lie on translates of an embedded curve, at
a distance of less order than the time, and let values at a moving point over the strip be values
of the first.  Then these are the values of the translates up to less than the time.

## Main results

* `BorderedFloer.Strips.DeformationData.exists_norm_deform_sub_le`: deformations are Lipschitz in
  the parameters, uniformly in the point.
* `BorderedFloer.Strips.CurveModel.exists_lipschitz_curve`: so are values inside in the families.
* `BorderedFloer.Strips.CurveModel.isLittleO_values_of_translates`: **the comparison**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Asymptotics HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Strips

namespace DeformationData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
  {ι κ : Type*} [Fintype ι] [Fintype κ] (D : DeformationData v ι κ)

/-- **Deformations are Lipschitz in the parameters**, uniformly in the point. -/
theorem exists_norm_deform_sub_le :
    ∃ C : ℝ, ∀ b b' : D.Parameter, ∀ p, ‖D.deform b p - D.deform b' p‖ ≤ C * ‖b - b'‖ := by
  let C : ℝ := (∑ i, ∑ j : Fin (D.order i - 1), (D.cut i).rOut ^ (j : ℕ)) + Fintype.card κ
  have hCi : ∀ i, 0 ≤ ∑ j : Fin (D.order i - 1), (D.cut i).rOut ^ (j : ℕ) := fun i =>
    Finset.sum_nonneg fun j _ => pow_nonneg (D.cut i).rOut_pos.le _
  -- the affine map is bounded
  have hbd : ∀ b p, ‖D.deform b p - v p‖ ≤ C * ‖b‖ := by
    intro b p
    by_cases hex : ∃ i, p ∈ (D.disc i).source
    · obtain ⟨i, hi⟩ := hex
      rw [D.deform_of_mem b hi, D.eq_pow i p hi, unfolding]
      let z := D.disc i p
      rw [show D.value i + (z ^ D.order i + ((D.cut i z : ℝ) : ℂ) * ∑ j, b.1 i j * z ^ (j : ℕ)) -
        (D.value i + z ^ D.order i) = ((D.cut i z : ℝ) : ℂ) * ∑ j, b.1 i j * z ^ (j : ℕ) by ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (D.cut i).nonneg]
      rcases le_or_gt (D.cut i).rOut ‖z‖ with hz | hz
      · rw [(D.cut i).zero_of_le_dist (x := z) (by simpa using hz), zero_mul]
        exact mul_nonneg (add_nonneg (Finset.sum_nonneg fun i _ => hCi i) (Nat.cast_nonneg _))
          (norm_nonneg _)
      refine (mul_le_mul (D.cut i).le_one (norm_sum_le _ _) (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        ((Finset.single_le_sum (fun i _ => hCi i) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right (Nat.cast_nonneg _))) (norm_nonneg b))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_pow, mul_comm]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le _) ?_ (norm_nonneg _)
        (pow_nonneg (D.cut i).rOut_pos.le _)
      exact (norm_le_pi_norm (b.1 i) j).trans ((norm_le_pi_norm b.1 i).trans (norm_fst_le b))
    · rw [D.deform_of_notMem_core b fun i h => hex ⟨i, D.core_subset i h⟩, heightShift,
        add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hCi i)) (norm_nonneg b)))
      refine (Finset.sum_le_card_nsmul _ _ ‖b‖ fun l _ => ?_).trans (le_of_eq (by simp))
      rw [norm_mul, Real.norm_eq_abs (D.bump l (v p)), abs_of_nonneg (D.bump l).nonneg]
      calc ‖b.2 l‖ * D.bump l (v p) ≤ ‖b.2 l‖ * 1 :=
            mul_le_mul_of_nonneg_left (D.bump l).le_one (norm_nonneg _)
        _ ≤ ‖b‖ := by rw [mul_one]; exact (norm_le_pi_norm b.2 l).trans (norm_snd_le b)
  refine ⟨C, fun b b' p => le_trans (le_of_eq (congrArg norm ?_)) (hbd (b - b') p)⟩
  by_cases hex : ∃ i, p ∈ (D.disc i).source
  · obtain ⟨i, hi⟩ := hex
    simp only [D.deform_of_mem _ hi, D.eq_pow i p hi, unfolding, Prod.fst_sub, Pi.sub_apply,
      sub_mul, Finset.sum_sub_distrib]
    ring
  · have hp : ∀ i, p ∉ D.core i := fun i h => hex ⟨i, D.core_subset i h⟩
    simp only [D.deform_of_notMem_core _ hp, heightShift, Prod.snd_sub, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
    push_cast
    ring

end DeformationData

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

namespace CurveModel

open Linear

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hp : 2 < p) (hp' : p ≠ ⊤) {δ δ' : ℝ} (hδ : M.IsChangeRadius δ) (hδ' : 0 ≤ δ') (hlt : δ' < δ)
  {η₀ : Fin M.cover.size → TR.StripSections 1 p}
  (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ δ')
omit [CompactSpace X] in
include hv hbd hp hp' in
/-- The values near a point of a chart are bounded by a multiple of the family. -/
theorem exists_patch_bound {i : Fin M.cover.size} {q₀ : X}
    (hqi : q₀ ∈ (M.cover.chart i).source) : ∃ B ≥ (0 : ℝ), ∀ᶠ q in 𝓝 q₀,
      ∀ η : Fin M.cover.size → TR.StripSections 1 p,
        ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ ≤ B * ‖η‖ := by
  obtain ⟨T₀, hT₀⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' hqi
  have hpatch : ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X =>
      M.cover.patch (M.cover.frameChange M.centre) a.1 i a.2) (0, q₀) :=
    (M.cover.continuousOn_patch (M.isFrame hbd hv) hp hp' i).continuousAt
      ((isOpen_univ.prod (M.cover.chart i).open_source).mem_nhds ⟨mem_univ _, hqi⟩)
  obtain ⟨W, hW, N, hN, hWN⟩ := mem_nhds_prod_iff.1 (hpatch.preimage_mem_nhds
    (closedBall_mem_nhds _ one_pos))
  obtain ⟨e, he, heW⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hW
  refine ⟨e⁻¹, inv_nonneg.2 he.le, ?_⟩
  filter_upwards [hN, (M.cover.chart i).open_source.mem_nhds hqi] with q hqN hq η
  obtain ⟨T, hT⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' hq
  rw [← hT]
  rcases eq_or_ne η 0 with hf | hf
  · simp [hf]
  have hsm : ‖(e / ‖η‖) • η‖ = e := by
    rw [norm_smul, norm_div, Real.norm_of_nonneg he.le, norm_norm,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hf)]
  have h1 := hWN (mk_mem_prod (heW (mem_closedBall_zero_iff.2 hsm.le)) hqN)
  simp only [mem_preimage, mem_closedBall, dist_eq_norm, ← hT, ← hT₀, map_zero, sub_zero,
    map_smul, norm_smul, norm_div, Real.norm_of_nonneg he.le, norm_norm] at h1
  rw [div_mul_eq_mul_div, div_le_one (norm_pos_iff.2 hf)] at h1
  rwa [← div_eq_inv_mul, le_div_iff₀' he]

omit [CompactSpace X] [BorderedRiemannSurface X] in
/-- The points of small vectors at a point inside are Lipschitz in the vector, in every
reading. -/
theorem exists_lipschitz_point {i : Fin M.cover.size} {q₀ : X} {w₀ : Fin 1 → ℂ}
    (hqi : q₀ ∈ (M.cover.chart i).source) (hqb : q₀ ∉ (𝓡∂ 2).boundary X) (hqE : q₀ ∉ E)
    (hw₀ : ‖w₀‖ < M.radius) {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hψq : M.point i q₀ w₀ ∈ ψ.source) :
    ∃ K ≥ (0 : ℝ), ∀ᶠ a : X × ((Fin 1 → ℂ) × (Fin 1 → ℂ)) in 𝓝 (q₀, w₀, w₀),
      ‖ψ (M.point i a.1 a.2.1) - ψ (M.point i a.1 a.2.2)‖ ≤ K * ‖a.2.1 - a.2.2‖ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  let c := M.cover.chart i
  let x₀ := Complex.equivRealProdCLM (c.toFun q₀)
  have hre : (c.toFun q₀).re ∈ Ioo (0 : ℝ) 1 :=
    not_not.1 fun h' => hqb ((c.mem_boundary_iff q₀ hqi).2 h')
  have hcp : chartPoint c x₀ = q₀ := M.chartPoint_coord hqi
  have hx₀ : x₀ ∈ M.offEast i := by
    refine ⟨⟨?_, (M.coord_mem hqi).2⟩, by show chartPoint c x₀ ∉ E; rwa [hcp]⟩
    rw [mem_interior_iff_mem_nhds]
    exact mem_of_superset (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage continuous_fst).mem_nhds
      hre) fun a ha => ⟨Ioo_subset_Icc_self ha, mem_univ _⟩
  let r := M.cover.readingChart i
  have hr : r ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface :=
    r.mem_maximalAtlas_of_contMDiffOn (M.cover.contMDiffOn_readingChart i).1
      (M.cover.contMDiffOn_readingChart i).2
  let G : (ℝ × ℝ) × (Fin 1 → ℂ) → ℂ := fun b => ψ (r.symm (scalarEquiv (M.fibre i b.1 b.2)))
  have hG : ∀ q w, q ∈ c.source → ‖w‖ < M.radius →
      G (Complex.equivRealProdCLM (c.toFun q), w) = ψ (M.point i q w) := by
    intro q w hq hw
    show ψ (r.symm (scalarEquiv (M.fibre i (Complex.equivRealProdCLM (c.toFun q)) w))) = _
    rw [M.scalarEquiv_fibre, show chartPoint (M.cover.chart i) _ = q from M.chartPoint_coord hq]
    exact congrArg ψ (r.left_inv (M.point_mem hq hw))
  have hmem₀ : M.point i q₀ w₀ ∈ r.source := M.point_mem hqi hw₀
  have hbase : scalarEquiv (M.fibre i x₀ w₀) = r (M.point i q₀ w₀) := by
    rw [M.scalarEquiv_fibre, hcp]
  have hG1 : ContDiffAt ℝ 1 G (x₀, w₀) := by
    have hfib : ContDiffAt ℝ ∞ (fun b : (ℝ × ℝ) × (Fin 1 → ℂ) =>
        scalarEquiv (M.fibre i b.1 b.2)) (x₀, w₀) :=
      scalarEquiv.contDiff.contDiffAt.comp _ ((M.fibre_facts i).1.contDiffAt
        (((M.isOpen_offEast i).prod isOpen_ball).mem_nhds ⟨hx₀, mem_ball_zero_iff.2 hw₀⟩))
    have h1 : ContDiffAt ℝ ∞ (fun z => ψ (r.symm z)) (r (M.point i q₀ w₀)) :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_mem_maximalAtlas hψ
        (by rw [r.left_inv hmem₀]; exact hψq)).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas hr).contMDiffAt
            (r.open_target.mem_nhds (r.map_source hmem₀))))
    rw [← hbase] at h1
    exact (h1.comp (x₀, w₀) hfib).of_le (m := 1) (by exact_mod_cast le_top)
  obtain ⟨K, t, ht, hK⟩ := hG1.exists_lipschitzOnWith
  refine ⟨K, K.coe_nonneg, ?_⟩
  have hlim : ∀ π : (Fin 1 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ), Continuous π → π (w₀, w₀) = w₀ →
      ∀ᶠ a : X × ((Fin 1 → ℂ) × (Fin 1 → ℂ)) in 𝓝 (q₀, w₀, w₀), ‖π a.2‖ < M.radius ∧
        (Complex.equivRealProdCLM (c.toFun a.1), π a.2) ∈ t := by
    intro π hπ hπ0
    have h1 : ContinuousAt (fun a : X × ((Fin 1 → ℂ) × (Fin 1 → ℂ)) => π a.2) (q₀, w₀, w₀) :=
      (hπ.comp continuous_snd).continuousAt
    have h2 : ContinuousAt (fun q => Complex.equivRealProdCLM (c.toFun q)) q₀ :=
      Complex.equivRealProdCLM.continuous.continuousAt.comp
        (c.continuousOn_toFun.continuousAt (c.open_source.mem_nhds hqi))
    have h2' : ContinuousAt (fun a : X × ((Fin 1 → ℂ) × (Fin 1 → ℂ)) =>
        Complex.equivRealProdCLM (c.toFun a.1)) (q₀, w₀, w₀) :=
      ContinuousAt.comp (f := Prod.fst) (x := (q₀, w₀, w₀)) h2 continuousAt_fst
    have h3 := h1.norm.eventually (eventually_lt_nhds (show ‖π (w₀, w₀)‖ < M.radius by rwa [hπ0]))
    have h4 := (h2'.prodMk h1).eventually_mem (s := t) (by rw [hπ0]; exact ht)
    exact h3.and h4
  filter_upwards [hlim Prod.fst continuous_fst rfl, hlim Prod.snd continuous_snd rfl,
    continuousAt_fst.eventually_mem (c.open_source.mem_nhds hqi)] with a ⟨r1, t1⟩ ⟨r2, t2⟩ hq
  rw [← hG _ _ hq r1, ← hG _ _ hq r2]
  refine (lipschitzOnWith_iff_norm_sub_le.1 hK t1 t2).trans
    (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  simp [Prod.norm_def]

include hp hp' hδ hδ' hlt hη₀

/-- Near a small family the map is in every chart the point of the value, which is small where the
cut-off of the chart does not vanish. -/
theorem eventually_curve_eq : ∀ᶠ η in 𝓝 η₀, ∀ i, ∀ q ∈ (M.cover.chart i).source,
    M.curve η q = M.point i q (M.cover.patch (M.cover.frameChange M.centre) η i q) ∧
      (M.cover.psi i q ≠ 0 →
        ‖M.cover.patch (M.cover.frameChange M.centre) η i q‖ < δ) := by
  obtain ⟨d, hd, hdδ⟩ := exists_between hlt
  filter_upwards [M.eventually_rep_le hv hbd hp hp' hδ' hd hη₀] with η hη i q hq
  have hle : ∀ l, ∀ a ∈ (M.cover.chart l).source, M.cover.psi l a ≠ 0 →
      ‖M.cover.patch (M.cover.frameChange M.centre) η l a‖ < δ := fun l a ha hψ => by
    rw [← M.patch_eq_rep hv hp' (M.isFrame hbd hv) η ha (subset_tsupport _ hψ)]
    exact (hη l _).trans_lt hdδ
  exact ⟨hδ.curve_eq hv hbd hle i hq, hle i q hq⟩

/-- **Values inside are Lipschitz in the families**, in every reading. -/
theorem exists_lipschitz_curve {q₀ : X} (hqb : q₀ ∉ (𝓡∂ 2).boundary X) (hqE : q₀ ∉ E) :
    ContinuousAt (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X => M.curve a.1 a.2)
        (η₀, q₀) ∧
      ∀ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface, M.curve η₀ q₀ ∈ ψ.source →
        ∃ C : ℝ, ∀ᶠ a : ((Fin M.cover.size → TR.StripSections 1 p) ×
            (Fin M.cover.size → TR.StripSections 1 p)) × X in 𝓝 ((η₀, η₀), q₀),
          ‖ψ (M.curve a.1.1 a.2) - ψ (M.curve a.1.2 a.2)‖ ≤ C * ‖a.1.1 - a.1.2‖ := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := IsManifold.real_of_complex _
  have hqP : q₀ ∉ Pm ∪ Pp := fun h => hqb (hv.subset_boundary h)
  obtain ⟨i, hqi, hψi⟩ := M.exists_psi_ne_zero hqP
  let c := M.cover.chart i
  let P' := fun (η : Fin M.cover.size → TR.StripSections 1 p) q =>
    M.cover.patch (M.cover.frameChange M.centre) η i q
  have hev := M.eventually_curve_eq hv hbd hp hp' hδ hδ' hlt hη₀
  have hw₀ : ‖P' η₀ q₀‖ < M.radius :=
    ((hev.self_of_nhds i q₀ hqi).2 hψi).trans_le hδ.le_radius
  have hpatch : ∀ η : Fin M.cover.size → TR.StripSections 1 p, ContinuousAt
      (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X => P' a.1 a.2) (η, q₀) := fun η =>
    (M.cover.continuousOn_patch (M.isFrame hbd hv) hp hp' i).continuousAt
      ((isOpen_univ.prod c.open_source).mem_nhds ⟨mem_univ _, hqi⟩)
  have hcurve : ∀ᶠ a in 𝓝 (η₀, q₀), M.curve a.1 a.2 = M.point i a.2 (P' a.1 a.2) := by
    filter_upwards [continuousAt_fst.eventually hev,
      continuousAt_snd.eventually_mem (c.open_source.mem_nhds hqi)] with a ha has
    exact (ha i a.2 has).1
  have hcont : ContinuousAt
      (fun a : (Fin M.cover.size → TR.StripSections 1 p) × X => M.curve a.1 a.2) (η₀, q₀) :=
    ((M.continuousAt_point hqi hw₀).comp_of_eq (continuousAt_snd.prodMk (hpatch η₀)) rfl).congr
      (hcurve.mono fun a ha => ha.symm)
  refine ⟨hcont, fun ψ hψ hψq => ?_⟩
  obtain ⟨K, hK0, hK⟩ := M.exists_lipschitz_point hqi hqb hqE hw₀ hψ
    (by rw [← show M.curve η₀ q₀ = M.point i q₀ (P' η₀ q₀) from hcurve.self_of_nhds]; exact hψq)
  obtain ⟨B, -, hB⟩ := M.exists_patch_bound hv hbd hp hp' (p := p) hqi
  refine ⟨K * B, ?_⟩
  have hlim : ∀ π : (Fin M.cover.size → TR.StripSections 1 p) ×
      (Fin M.cover.size → TR.StripSections 1 p) → (Fin M.cover.size → TR.StripSections 1 p),
      Continuous π → π (η₀, η₀) = η₀ →
      Tendsto (fun a : ((Fin M.cover.size → TR.StripSections 1 p) ×
        (Fin M.cover.size → TR.StripSections 1 p)) × X => (π a.1, a.2)) (𝓝 ((η₀, η₀), q₀))
        (𝓝 (η₀, q₀)) := fun π hπ hπ0 =>
    ((hπ.comp continuous_fst).prodMk continuous_snd).tendsto' _ _ (by simp [hπ0])
  have h1 := hlim Prod.fst continuous_fst rfl
  have h2 := hlim Prod.snd continuous_snd rfl
  filter_upwards [h1.eventually hcurve, h2.eventually hcurve, continuousAt_snd.eventually hB,
    (continuousAt_snd.tendsto.prodMk_nhds (((hpatch η₀).tendsto.comp h1).prodMk_nhds
      ((hpatch η₀).tendsto.comp h2))).eventually hK, continuousAt_snd.eventually_mem
        (c.open_source.mem_nhds hqi)] with a e1 e2 hb hl hq
  rw [e1, e2, mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ hK0)
  obtain ⟨T, hT⟩ := M.cover.exists_patchEval (M.cover.frameChange M.centre) hp hp' hq
  have hb' := hb (a.1.1 - a.1.2)
  rw [← hT, map_sub, hT, hT] at hb'
  exact hb'

/-- **The comparison.**  Values at a moving point over the strip that are values of families
nearer than the time to families on translates of an embedded curve are, up to less than the
time, those of the translates. -/
theorem isLittleO_values_of_translates {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Qm Qp F : Set Y} {f : Y → H.Surface}
    {g : Y → ℂ} (hJs : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : H.IsEmbeddedCurve Js x y ρs Qm Qp F f g) {c : StripChart g}
    (hc : Disjoint c.source (Qm ∪ Qp)) (hcv : EqOn c.toFun g c.source) {r : Y} (hr : r ∈ c.source)
    (hrb : r ∉ (𝓡∂ 2).boundary Y) {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hψr : f r ∈ ψ.source) {τ : ℝ → ℝ}
    (hτ : Tendsto τ (𝓝 0) (𝓝 0)) {d : ℝ → ℂ} (hd : Tendsto d (𝓝 0) (𝓝 (g r)))
    {a : ℝ → H.Surface} (ha : Tendsto a (𝓝 0) (𝓝 (f r))) {b₀ : M.data.Parameter}
    (hb₀ : let w := M.data.deform b₀
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp)
    (hEb : E ⊆ (𝓡∂ 2).boundary X)
    {z z' : ℝ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : Tendsto z (𝓝 0) (𝓝 (b₀, η₀)))
    (hrate : (fun s => z s - z' s) =o[𝓝 0] fun s : ℝ => s)
    (hhit : ∀ᶠ s in 𝓝 0, ∃ q, completion (M.data.deform (z s).1) Pm Pp q = toDisc (d s) ∧
      M.curve (z s).2 q = a s)
    (hback : ∀ᶠ s in 𝓝 0, ∀ q ∉ Pm ∪ Pp, (M.data.deform (z' s).1 q).re ∈ Icc (0 : ℝ) 1 →
      ∃ o ∉ Qm ∪ Qp, g o = M.data.deform (z' s).1 q + τ s * Complex.I ∧
        f o = M.curve (z' s).2 q) :
    (fun s => ψ (a s) - ψ (f (c.invFun (d s + τ s * Complex.I)))) =o[𝓝 0] fun s : ℝ => s := by
  classical
  have hs := isSimpleCurve_of_isCurve h
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hgs := hs.isStripMap
  have hrQ : r ∉ Qm ∪ Qp := disjoint_left.1 hc hr
  have hrF : r ∉ F := fun hE => hrb (h.punctures.2.1 (.inr hE))
  have hre : (g r).re ∈ Ioo (0 : ℝ) 1 := by
    rw [← hcv hr]
    exact not_not.1 fun h' => hrb ((c.mem_boundary_iff r hr).2 h')
  obtain ⟨Cd, hCd⟩ := M.data.exists_norm_deform_sub_le
  obtain ⟨hstrip, hcont₀⟩ : (∀ q ∉ Pm ∪ Pp, (M.data.deform b₀ q).re ∈ Icc (0 : ℝ) 1) ∧
      ContinuousOn (M.data.deform b₀) (Pm ∪ Pp)ᶜ := by
    obtain ⟨C, -, hC⟩ := hb₀
    exact ⟨@IsStripMap.strip X _ C _ _ _ hC, @IsStripMap.continuousOn X _ C _ _ _ hC⟩
  let dz := fun s => ‖z s - z' s‖
  have hz' : Tendsto z' (𝓝 0) (𝓝 (b₀, η₀)) := by
    have h0 : Tendsto (fun s => z s - z' s) (𝓝 0) (𝓝 0) :=
      hrate.trans_tendsto (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0))
    simpa using hz.sub h0
  -- the reading of the curve is Lipschitz
  let G := fun w : ℂ => ψ (f (c.invFun w))
  have hGr : c.invFun (g r) = r := by rw [← hcv hr]; exact c.left_inv' hr
  obtain ⟨Kg, tg, htg, hKg⟩ : ∃ K : NNReal, ∃ t ∈ 𝓝 (g r), LipschitzOnWith K G t := by
    have hsm := contDiffAt_reading hJs hs hc hr hrb hψ hψr
    rw [hcv hr] at hsm
    exact (hsm.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  -- near a point of the source the bound holds
  suffices hmain : ∃ C : ℝ, ∀ᶠ s in 𝓝 0, ∀ q ∈ (univ : Set X),
      completion (M.data.deform (z s).1) Pm Pp q = toDisc (d s) → M.curve (z s).2 q = a s →
        ‖ψ (a s) - G (d s + τ s * Complex.I)‖ ≤ C * dz s by
    obtain ⟨C, hC⟩ := hmain
    refine (IsBigO.of_bound C ?_).trans_isLittleO hrate.norm_left
    filter_upwards [hC, hhit] with s hs' ⟨q, hq, hqa⟩
    rw [norm_norm]
    exact hs' q (mem_univ q) hq hqa
  refine isCompact_univ.induction_on (p := fun S => ∃ C : ℝ, ∀ᶠ s in 𝓝 0, ∀ q ∈ S,
      completion (M.data.deform (z s).1) Pm Pp q = toDisc (d s) → M.curve (z s).2 q = a s →
        ‖ψ (a s) - G (d s + τ s * Complex.I)‖ ≤ C * dz s) ⟨0, by simp⟩
    (fun S T hST hT => hT.imp fun C hC => hC.mono fun s hs q hq => hs q (hST hq))
    (fun S T ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', ?_⟩) fun q₀ _ => ?_
  · filter_upwards [hC, hC'] with s h1 h2 q hq e1 e2
    rcases hq with hq | hq
    · exact (h1 q hq e1 e2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h2 q hq e1 e2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  suffices hloc : ∃ C : ℝ, ∀ᶠ t : ℝ × X in 𝓝 0 ×ˢ 𝓝 q₀,
      completion (M.data.deform (z t.1).1) Pm Pp t.2 = toDisc (d t.1) →
        M.curve (z t.1).2 t.2 = a t.1 → ‖ψ (a t.1) - G (d t.1 + τ t.1 * Complex.I)‖ ≤ C * dz t.1 by
    obtain ⟨C, hC⟩ := hloc
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hC
    exact ⟨{q | pb q}, mem_nhdsWithin_of_mem_nhds hpb, C, hpa.mono fun s hs' q hq => hab hs' hq⟩
  have hz1 : Tendsto (fun t : ℝ × X => ((z t.1).1, t.2)) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (b₀, q₀)) :=
    (((continuous_fst.tendsto _).comp hz).comp tendsto_fst).prodMk_nhds tendsto_snd
  have hcomp := (M.data.tendsto_completion_deform_at hv
    hstrip q₀).comp hz1
  have hdisc : Tendsto (fun t : ℝ × X => toDisc (d t.1)) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (toDisc (g r))) := by
    refine ((ContinuousAt.tendsto ?_).comp hd).comp tendsto_fst
    refine ContinuousAt.div ?_ ?_ (exp_add_I_ne_zero (Ioo_subset_Icc_self hre)) <;> fun_prop
  by_cases hcand : completion (M.data.deform b₀) Pm Pp q₀ = toDisc (g r)
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [(hcomp.prodMk_nhds hdisc).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hcand)] with t ht e1
    exact absurd e1 ht
  -- candidates are inside
  have hq₀P : q₀ ∉ Pm ∪ Pp := by
    rintro (h' | h')
    · rw [IsStripMap.completion_of_mem_bot h'] at hcand
      exact (toDisc_ne (Ioo_subset_Icc_self hre)).1 hcand.symm
    · rw [completion, if_neg (disjoint_right.1 hv.disjoint h'), if_pos h'] at hcand
      exact (toDisc_ne (Ioo_subset_Icc_self hre)).2 hcand.symm
  rw [IsStripMap.completion_of_notMem hq₀P] at hcand
  have hq₀v : M.data.deform b₀ q₀ = g r :=
    toDisc_inj (hstrip _ hq₀P) (Ioo_subset_Icc_self hre) hcand
  have hqb : q₀ ∉ (𝓡∂ 2).boundary X := fun hb => by
    have h1 := M.data.deform_of_mem_boundary b₀ hb
    rw [hq₀v] at h1
    have h2 := hv.boundary q₀ hb hq₀P
    rw [← re_heightShift M.data.bump b₀.2 (v q₀), ← h1] at h2
    rcases h2 with h2 | h2 <;> simp [h2] at hre
  obtain ⟨hcont, hlip⟩ := M.exists_lipschitz_curve hv hbd hp hp' hδ hδ' hlt hη₀ hqb
    fun hE => hqb (hEb hE)
  have hz2 : ∀ y : ℝ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p),
      Tendsto y (𝓝 0) (𝓝 (b₀, η₀)) →
      Tendsto (fun t : ℝ × X => ((y t.1).2, t.2)) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (η₀, q₀)) := fun y hy =>
    (((continuous_snd.tendsto _).comp hy).comp tendsto_fst).prodMk_nhds tendsto_snd
  by_cases hval : M.curve η₀ q₀ = f r
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [((hcont.tendsto.comp (hz2 z hz)).prodMk_nhds (ha.comp tendsto_fst)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hval)] with t ht _ e2
    exact absurd e2 ht
  obtain ⟨Cl, hCl⟩ := hlip ψ hψ (by rw [hval]; exact hψr)
  -- the deformed projections tend to the height of the point
  have hdef : ∀ y : ℝ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p),
      Tendsto y (𝓝 0) (𝓝 (b₀, η₀)) →
      Tendsto (fun t : ℝ × X => M.data.deform (y t.1).1 t.2) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) := by
    intro y hy
    have h1 : ContinuousAt (M.data.deform b₀) q₀ :=
      hcont₀.continuousAt
        (hv.finite.isClosed.isOpen_compl.mem_nhds hq₀P)
    have h2 : Tendsto (fun t : ℝ × X => M.data.deform (y t.1).1 t.2 - M.data.deform b₀ t.2)
        (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 0) := by
      refine squeeze_zero_norm (fun t => hCd _ _ _) ?_
      simpa [Function.comp_def] using ((((continuous_fst.tendsto _).comp hy).sub_const
        b₀).norm.const_mul Cd).comp tendsto_fst
    simpa [hq₀v] using h2.add (h1.tendsto.comp tendsto_snd)
  -- the companion point
  let π := fun o => (completion g Qm Qp o, f o)
  have hπ : IsClosed (π '' c.sourceᶜ) :=
    (c.open_source.isClosed_compl.isCompact.image
      (hgs.continuous_completion.prodMk hs.continuous.1)).isClosed
  have hnot : (toDisc (g r), f r) ∉ π '' c.sourceᶜ := by
    rintro ⟨o, ho, he⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact ho (eq_of_completion_eq h h2.symm (show completion g Qm Qp r = completion g Qm Qp o by
      rw [IsStripMap.completion_of_notMem hrQ]; exact h1.symm) hrF ▸ hr)
  let ζ := fun t : ℝ × X => M.data.deform (z' t.1).1 t.2 + τ t.1 * Complex.I
  have hshift : ∀ {w : ℝ × X → ℂ}, Tendsto w (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) →
      Tendsto (fun t => w t + τ t.1 * Complex.I) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) := fun hw => by
    simpa using hw.add ((((Complex.continuous_ofReal.tendsto 0).comp hτ).comp
      tendsto_fst).mul_const Complex.I)
  have hζ : Tendsto ζ (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) := hshift (hdef z' hz')
  have hfar : ∀ᶠ t in 𝓝 0 ×ˢ 𝓝 q₀,
      (toDisc (ζ t), M.curve (z' t.1).2 t.2) ∈ (π '' c.sourceᶜ)ᶜ := by
    refine (Tendsto.prodMk_nhds ?_ ?_).eventually (hπ.isOpen_compl.mem_nhds hnot)
    · refine (ContinuousAt.tendsto ?_).comp hζ
      refine ContinuousAt.div ?_ ?_ (exp_add_I_ne_zero (Ioo_subset_Icc_self hre)) <;> fun_prop
    · exact hval ▸ hcont.tendsto.comp (hz2 z' hz')
  have hd1 : Tendsto (fun t : ℝ × X => d t.1 + τ t.1 * Complex.I) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) :=
    hshift (hd.comp tendsto_fst)
  have hin : ∀ {w : ℝ × X → ℂ}, Tendsto w (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) →
      ∀ᶠ t in 𝓝 0 ×ˢ 𝓝 q₀, (w t).re ∈ Icc (0 : ℝ) 1 := fun hw =>
    hw.eventually (mem_of_superset (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
      Complex.continuous_re).mem_nhds hre) fun w hw =>
        show w.re ∈ Icc (0 : ℝ) 1 from Ioo_subset_Icc_self hw)
  have hpair : Tendsto (fun t : ℝ × X => (((z t.1).2, (z' t.1).2), t.2)) (𝓝 0 ×ˢ 𝓝 q₀)
      (𝓝 ((η₀, η₀), q₀)) :=
    (((((continuous_snd.tendsto _).comp hz).prodMk_nhds
      ((continuous_snd.tendsto _).comp hz')).comp tendsto_fst)).prodMk_nhds tendsto_snd
  refine ⟨|Cl| + Kg * |Cd|, ?_⟩
  filter_upwards [hpair.eventually hCl, hfar, hin (hdef z hz), hin (hdef z' hz'),
    hin (hd.comp tendsto_fst), hd1.eventually htg, hζ.eventually htg, tendsto_fst.eventually hback,
    tendsto_snd.eventually (hv.finite.isClosed.isOpen_compl.mem_nhds hq₀P)]
    with t hl hf hi hi' hid hg1 hg2 hb hP e1 e2
  rw [IsStripMap.completion_of_notMem hP] at e1
  have hdt : M.data.deform (z t.1).1 t.2 = d t.1 := toDisc_inj hi hid e1
  obtain ⟨o, ho, hgo, hfo⟩ := hb t.2 hP hi'
  have hoc : o ∈ c.source := by
    by_contra hoc
    refine hf ⟨o, hoc, ?_⟩
    simp only [π, ζ, IsStripMap.completion_of_notMem ho, hgo, hfo]
  have hGo : G (ζ t) = ψ (M.curve (z' t.1).2 t.2) := by
    show ψ (f (c.invFun _)) = _
    rw [show ζ t = c.toFun o by rw [hcv hoc, hgo], c.left_inv' hoc, hfo]
  have hn : ‖(z t.1).2 - (z' t.1).2‖ ≤ dz t.1 := norm_snd_le (z t.1 - z' t.1)
  have hn' : ‖(z t.1).1 - (z' t.1).1‖ ≤ dz t.1 := norm_fst_le (z t.1 - z' t.1)
  rw [← e2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ψ (M.curve (z' t.1).2 t.2)) _).trans ?_
  rw [add_mul]
  refine add_le_add (hl.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hn (abs_nonneg _)))) ?_
  rw [← hGo, mul_assoc]
  refine (lipschitzOnWith_iff_norm_sub_le.1 hKg hg2 hg1).trans
    (mul_le_mul_of_nonneg_left ?_ Kg.coe_nonneg)
  rw [show ζ t - (d t.1 + τ t.1 * Complex.I) =
    M.data.deform (z' t.1).1 t.2 - M.data.deform (z t.1).1 t.2 by simp only [ζ, ← hdt]; ring,
    norm_sub_rev]
  exact (hCd _ _ _).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hn' (abs_nonneg _)))

end CurveModel

end BorderedFloer.Strips
