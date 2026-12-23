/-
Gluing cobordisms carry the rays at the marked points through the gluing map.
-/
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapQuotient.Charts
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.GluingParametrisation
import Canon.Lemmas.RibbonGraph.NearFace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The gluing map at the marked points

Off the closed caps the gluing map of a gluing cobordism is smooth with injective differential.
The ribbons over a marked point there reach the outgoing end at the marked point below, so the
differential carries the framing to a positive multiple of the framing.

## Main results

* `DefectTQFT.FRS.IsFoldedCobordism.glue_germ`: smoothness and injectivity of the differential.
* `DefectTQFT.FRS.IsFoldedCobordism.exists_pos_vec`: the rays.
-/

open CategoryTheory BordismB DGGPR RibbonGraphB RibbonGraphB.Diagram Set Filter
  Topology Manifold
open scoped ContDiff

noncomputable section

universe v u

namespace DefectTQFT.FRS

/-- Near a point of the outgoing end the collar has a smooth projection to the end. -/
theorem exists_outCollar_projection {m : ℕ} {F F' : ClosedOrientedManifold m} (W : BordismB F F')
    (t : F'.carrier) : ∃ (O : Set W.carrier) (π : W.carrier → F'.carrier), IsOpen O ∧
      W.outEnd t ∈ O ∧ ContMDiffOn (𝓡∂ (m + 1)) (𝓡 m) ∞ π O ∧
      ∀ w, W.outCollar w ∈ O → π (W.outCollar w) = w.2 := by
  have hl := W.isLocalDiffeomorph_outCollar (halfLineMk 0, t)
  exact ⟨_, fun z => (hl.localInverse z).2, hl.localInverse_open_source, hl.localInverse_mem_source,
    contMDiff_snd.comp_contMDiffOn hl.localInverse_contMDiffOn,
    fun w hw => congrArg Prod.snd (W.injective_outCollar (hl.localInverse_right_inv hw))⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S T : DecoratedSurface C} {P : ArcPairs S} {glue : S.surface.carrier → T.surface.carrier}
  {N : DecoratedCobordism S T}

/-- The caps with their rims make a closed set. -/
theorem ArcPairs.isClosed_closedCaps (P : ArcPairs S) : IsClosed P.closedCaps :=
  P.isCompact_closedCaps.isClosed

section

variable {q : Icc (0 : ℝ) 1 × S.surface.carrier → N.toBordismB.carrier} {δ : ℝ}
  (h : IsGluingParam P glue N q δ) {s : S.surface.carrier} (hs : s ∉ P.closedCaps)
  {O : Set N.toBordismB.carrier} {π : N.toBordismB.carrier → T.surface.carrier} (hO : IsOpen O)
  (hsO : N.toBordismB.outEnd (glue s) ∈ O) (hπ : ContMDiffOn (𝓡∂ (2 + 1)) (𝓡 2) ∞ π O)
  (hπc : ∀ w, N.toBordismB.outCollar w ∈ O → π (N.toBordismB.outCollar w) = w.2)

include h hs

/-- On top the parametrisation is the gluing map near a point off the closed caps. -/
theorem IsGluingParam.outEnd_eventuallyEq :
    (fun y => N.toBordismB.outEnd (glue y)) =ᶠ[𝓝 s]
      fun y => q (⟨1, right_mem_Icc.2 zero_le_one⟩, y) :=
  eventually_of_mem (P.isClosed_closedCaps.isOpen_compl.mem_nhds hs) fun y hy =>
    (h.outEnd y fun hy' => hy (P.openCaps_subset_closedCaps hy')).symm

include hO hsO hπ in
/-- The parametrisation, projected to the end, is smooth near the point. -/
theorem IsGluingParam.contMDiffAt_projection :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞ (π ∘ q) (⟨1, right_mem_Icc.2 zero_le_one⟩, s) := by
  have hq : ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), s) ∉ P.seam := fun hm => hs (by
    obtain ⟨i, b, p, hp, e⟩ : ∃ i b p, p ∈ {p ∈ hemisphere b | p.2.2 = 0} ∧ P.cap i b p = s := by
      simpa [ArcPairs.rims] using hm.2
    exact mem_iUnion₂.2 ⟨i, b, p, hp.1, e⟩)
  refine (hπ.contMDiffAt (hO.mem_nhds ?_)).comp _ (h.smooth _ hq).1
  rwa [h.outEnd s fun h' => hs (P.openCaps_subset_closedCaps h')]

include hO hsO hπc in
/-- Projected to the end, the parametrisation on top is the gluing map. -/
theorem IsGluingParam.glue_eventuallyEq :
    glue =ᶠ[𝓝 s] fun y => π (q (⟨1, right_mem_Icc.2 zero_le_one⟩, y)) := by
  have hev := h.outEnd_eventuallyEq hs
  have hc : ContinuousAt (fun y => q ((⟨1, right_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1), y)) s :=
    (h.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
  filter_upwards [hev, hc.eventually_mem
    (hO.mem_nhds (Set.mem_of_eq_of_mem hev.self_of_nhds.symm hsO))] with y hy hyO
  rw [← hy] at hyO
  rw [← hy]
  exact (hπc (halfLineMk 0, glue y) hyO).symm

end

/-- **Off the closed caps the gluing map is smooth with injective differential.** -/
theorem IsFoldedCobordism.glue_germ (h : IsFoldedCobordism P glue N) {s : S.surface.carrier}
    (hs : s ∉ P.closedCaps) :
    ContMDiffAt (𝓡 2) (𝓡 2) ∞ glue s ∧
      Function.Injective (mfderiv (𝓡 2) (𝓡 2) glue s) := by
  obtain ⟨-, q, δ, hq⟩ := h.exists_param
  obtain ⟨O, π, hO, hsO, hπ, hπc⟩ := exists_outCollar_projection N.toBordismB (glue s)
  set one : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  have hsm : ContMDiffAt (𝓡 2) (𝓡 2) ∞ glue s :=
    (((hq.contMDiffAt_projection hs hO hsO hπ).comp s
      (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq
        (hq.glue_eventuallyEq hs hO hsO hπc))
  refine ⟨hsm, ?_⟩
  -- the top of the cylinder is embedded
  have hseam : (one, s) ∉ P.seam := fun hm => hs (by
    obtain ⟨i, b, p, hp, e⟩ : ∃ i b p, p ∈ {p ∈ hemisphere b | p.2.2 = 0} ∧ P.cap i b p = s := by
      simpa [ArcPairs.rims] using hm.2
    exact mem_iUnion₂.2 ⟨i, b, p, hp.1, e⟩)
  obtain ⟨hqs, L, hL, -⟩ := hq.smooth _ hseam
  intro v v' e
  have hd : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) N.toBordismB.outEnd (glue s) :=
    N.toBordismB.contMDiff_outEnd.mdifferentiableAt (by simp)
  have key : ∀ v : TangentSpace (𝓡 2) s,
      (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) N.toBordismB.outEnd (glue s)
          (mfderiv (𝓡 2) (𝓡 2) glue s v) : EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) q (one, s)
          (mfderiv (𝓡 2) ((𝓡∂ 1).prod (𝓡 2)) (fun y => (one, y)) s v) := fun v => by
    refine (mfderiv_comp_apply s hd (hsm.mdifferentiableAt (by simp)) v).symm.trans ?_
    rw [show (N.toBordismB.outEnd ∘ glue) = fun y => N.toBordismB.outEnd (glue y) from rfl,
      (hq.outEnd_eventuallyEq hs).mfderiv_eq]
    exact mfderiv_comp_apply s (hqs.mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id) v
  have e' := (key v).symm.trans ((congrArg _ e).trans (key v'))
  have e'' := L.injective ((hL _).trans (e'.trans (hL _).symm))
  have hpr : ∀ w : TangentSpace (𝓡 2) s,
      (mfderiv (𝓡 2) ((𝓡∂ 1).prod (𝓡 2)) (fun y => (one, y)) s w :
        EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)).2 = w := fun w => by
    have := congrArg (fun M => M w) ((hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 2) (one, s)).comp s
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id).hasMFDerivAt).mfderiv
    exact this.symm.trans (congrArg (fun M => M w) mfderiv_id)
  exact (hpr v).symm.trans ((congrArg Prod.snd e'').trans (hpr v'))

/-- **The gluing map carries rays.**  At a marked point off the closed caps the differential of the
gluing map carries the framing to a positive multiple of that of the marked point below. -/
theorem IsFoldedCobordism.exists_pos_vec (h : IsFoldedCobordism P glue N)
    {m : MarkedPoint C S.surface} (hm : m ∈ S.marks) (hs : m.pt ∉ P.closedCaps)
    {p : MarkedPoint C T.surface} (hp : p ∈ T.marks) (hpm : p.pt = glue m.pt) :
    ∃ c > (0 : ℝ), (p.vec : EuclideanSpace ℝ (Fin 2)) =
      c • (mfderiv (𝓡 2) (𝓡 2) glue m.pt m.vec : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨hgl, hinj⟩ := h.glue_germ hs
  obtain ⟨-, q, δ, hq⟩ := h.exists_param
  obtain ⟨O, π, hO, hsO, hπ, hπc⟩ := exists_outCollar_projection N.toBordismB (glue m.pt)
  set one : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.2 zero_le_one⟩
  let F : Icc (0 : ℝ) 1 → S.surface.carrier → T.surface.carrier := fun t y => π (q (t, y))
  have hFs : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2) ∞ (Function.uncurry F) (one, m.pt) :=
    hq.contMDiffAt_projection hs hO hsO hπ
  let w : Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) := fun t =>
    inTangentCoordinates (𝓡 2) (𝓡 2) (fun _ => m.pt) (fun t => F t m.pt)
      (fun t => mfderiv (𝓡 2) (𝓡 2) (F t) m.pt) one t m.vec
  have hF1 : F one m.pt = glue m.pt :=
    (hq.glue_eventuallyEq hs hO hsO hπc).self_of_nhds.symm
  have hwc : ContinuousAt w one :=
    ((ContMDiffAt.mfderiv (m := 0) F (fun _ => m.pt) hFs contMDiffAt_const
      (by simp)).continuousAt.clm_apply continuousAt_const)
  have hweq : ∀ t, F t m.pt = F one m.pt →
      w t = (mfderiv (𝓡 2) (𝓡 2) (F t) m.pt m.vec : EuclideanSpace ℝ (Fin 2)) := fun t ht => by
    refine (congrArg (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) => A m.vec)
      (inTangentCoordinates_eq (I := 𝓡 2) (I' := 𝓡 2) (fun _ => m.pt) (fun t => F t m.pt)
        (fun t => mfderiv (𝓡 2) (𝓡 2) (F t) m.pt) (x₀ := one) (x := t) (mem_chart_source _ _)
        (ht ▸ mem_chart_source _ _))).trans ?_
    simp only [ht]
    refine ((tangentBundleCore (𝓡 2) T.surface.carrier).coordChange_self _ _
      (mem_chart_source _ _) _).trans ?_
    exact congrArg (mfderiv (𝓡 2) (𝓡 2) (F t) m.pt)
      ((tangentBundleCore (𝓡 2) S.surface.carrier).coordChange_self _ _
        (mem_chart_source _ _) _)
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun r : ℝ => r • (p.vec : EuclideanSpace ℝ (Fin 2))) '' Ici 0
  have hRc : IsClosed R :=
    let pv : EuclideanSpace ℝ (Fin 2) := p.vec
    (isClosedMap_smul_left (𝕜 := ℝ) pv) _ isClosed_Ici
  -- near the top the framings of the ribbons lie in the ray
  have hfreq : ∃ᶠ t in 𝓝 one, w t ∈ R := by
    refine frequently_iff.2 fun {V} hV => ?_
    obtain ⟨a, ha, hn, hcol, hpos, g, kf, U, η₀, hU, haU, hη₀, hk, hk01, hlim, hg, hdg, hprod⟩ :=
      N.graph.marks_top p hp
    set φ := N.graph.chart hn with hφ
    obtain ⟨η, hη, hvert, -, hex⟩ := N.graph.diagram.exists_nearFace true
    obtain ⟨η', hη', hcov⟩ := CGP.exists_eq_height_near_face hη₀ hk hk01 true hlim
    -- a neighbourhood of the point of the cylinder
    let Us : Set S.surface.carrier := (MarkedPoint.pt '' (S.marks \ {m}))ᶜ
    have hUs : Us ∈ 𝓝 m.pt := ((S.finite_marks.sdiff).image _).isClosed.isOpen_compl.mem_nhds
      fun ⟨m', ⟨hm', hne⟩, e⟩ => hne (S.injOn_pt hm' hm e)
    obtain ⟨W, hW, hWo, hWm⟩ := mem_nhds_iff.1
      (prod_mem_nhds hV hUs : V ×ˢ Us ∈ 𝓝 (one, m.pt))
    have hbad : IsClosed (q '' Wᶜ) := (hWo.isClosed_compl.isCompact.image hq.continuous).isClosed
    have htop : N.toBordismB.outEnd p.pt = q (one, m.pt) := by
      rw [hpm, hq.outEnd _ fun h' => hs (P.openCaps_subset_closedCaps h')]
    have hnb : N.toBordismB.outEnd p.pt ∉ q '' Wᶜ := by
      rintro ⟨a', ha', e⟩
      rw [htop] at e
      rcases (hq.eq_iff _ _).1 e with e' | ⟨-, -, e'⟩
      · exact ha' (e' ▸ hWm)
      · obtain ⟨i, x, hx, e''⟩ := e'
        exact hs (ArcPairs.Identified.mem_closedCaps ⟨i, x, hx, e''.symm⟩)
    have hcoll : Tendsto (fun u => N.toBordismB.outCollar (halfLineMk u, p.pt)) (𝓝[>] (0 : ℝ))
        (𝓝 (N.toBordismB.outEnd p.pt)) :=
      ((N.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨u, hu, hku, huW, huO⟩ := ((show ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) η₀ from
        Ioo_mem_nhdsGT hη₀).and
      ((hlim.eventually (lt_mem_nhds (show 1 - min η η' < RibbonGraphB.level true by
        simp [RibbonGraphB.level, hη.1, hη'.1]))).and
      ((hcoll.eventually_mem (hbad.isOpen_compl.mem_nhds hnb)).and
        (hcoll.eventually_mem (hO.mem_nhds (hpm ▸ hsO)))))).exists
    have hh : 1 - kf u ∈ Ioo (0 : ℝ) (min η η') := ⟨by linarith [(hk01 u hu).2], by linarith⟩
    obtain ⟨ρ, σ, hσ, hρσ⟩ := hex a ha (1 - kf u) ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩
    have hpos' : N.graph.diagram.strand ρ σ = (a.1.1, a.1.2, kf u) := by
      rw [hρσ]
      simp [RibbonGraphB.level, RibbonGraphB.outward]
    have hcube : N.graph.diagram.strand ρ σ ∈ openCube :=
      N.graph.diagram.strand_mem_openCube ρ σ (Ioo_subset_Icc_self hσ) fun e _ he => by
        cases e <;> simp [RibbonGraphB.level] at he <;> linarith [hσ.1, hσ.2]
    have hdepth : depth true (N.graph.diagram.strand ρ σ) < η := by
      rw [hpos']
      simpa [depth, RibbonGraphB.level, RibbonGraphB.outward] using
        hh.2.trans_le (min_le_left _ _)
    obtain ⟨a', ha', h1, h2, hfr, hcolρ, κ, hder, -⟩ :=
      hvert ρ σ (Ioo_subset_Icc_self hσ) hcube hdepth
    obtain rfl : a' = a := N.graph.top.position_injective a' ha' a ha
      (Prod.ext (h1.symm.trans (congrArg Prod.fst hpos'))
        (h2.symm.trans (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpos')))
    set x : ℝ × ℝ × ℝ := (a'.1.1, a'.1.2, kf u) with hx
    have hxn : x ∈ N.graph.nhd := hpos' ▸ N.graph.support_subset_nhd
      ⟨Or.inl (mem_iUnion.2 ⟨ρ, σ, Ioo_subset_Icc_self hσ, rfl⟩), hcube⟩
    set κ' := outward (N.graph.diagram.graph.dir ρ) * κ
    have hmem : (⟨φ x, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x (0, 0, κ'),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x (a'.2.1.1, a'.2.1.2, 0), a'.2.2.1⟩ :
          Σ z : N.toBordismB.carrier,
            TangentSpace (𝓡∂ (2 + 1)) z × TangentSpace (𝓡∂ (2 + 1)) z × C) ∈
        N.graph.figure.1 := by
      refine (CobordismGraph.mem_figure_fst_iff _ _).2 ⟨hn, (x,
        (0, 0, κ'), (a'.2.1.1, a'.2.1.2, 0), a'.2.2.1),
        ⟨ρ, σ, Ioo_subset_Icc_self hσ, 1, one_pos, 1, one_pos, 0, ?_⟩, hpos' ▸ hcube, rfl⟩
      rw [hder, hfr, hcolρ, hpos']
      simp [κ']
    rw [hq.figure_fst_eq] at hmem
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨m', hm', v, hv, hz⟩ := hmem
    -- it is over `m`, high up
    have hcollar : φ x = N.toBordismB.outCollar (halfLineMk u, p.pt) := by
      rw [(hprod a'.1 haU u hu).2, hg]
    have hpt : q (projIcc (0 : ℝ) 1 zero_le_one v, m'.pt) = φ x :=
      (fst_of_mem_coreFigure hz).symm
    have hvW : (projIcc (0 : ℝ) 1 zero_le_one v, m'.pt) ∈ W := by
      by_contra hc
      exact huW ⟨_, hc, hpt.trans hcollar⟩
    obtain rfl : m' = m := by
      by_contra hne
      exact (hW hvW).2 ⟨m', ⟨hm', hne⟩, rfl⟩
    refine ⟨_, (hW hvW).1, ?_⟩
    set t : Icc (0 : ℝ) 1 := projIcc (0 : ℝ) 1 zero_le_one v
    have hOx : φ x ∈ O := hcollar ▸ huO
    have hFt : F t m'.pt = p.pt := by
      show π (q (t, m'.pt)) = _
      rw [hpt, hcollar, hπc _ (hcollar ▸ hOx)]
    rw [hweq t (hFt.trans (hpm.trans hF1.symm))]
    obtain ⟨α, hα, β, hβ, c, hzeq⟩ := hz
    have hπd : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) π (φ x) :=
      (hπ.contMDiffAt (hO.mem_nhds hOx)).mdifferentiableAt (by simp)
    have hφd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x :=
      ((N.graph.contMDiffOn_chart hn).contMDiffAt
        (N.graph.isOpen_nhd.mem_nhds hxn)).mdifferentiableAt (by simp)
    let A : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡∂ (2 + 1)) (𝓡 2) π (φ x)
    have hOev : ∀ {Y : Type} [TopologicalSpace Y] (ι : Y → ℝ × ℝ × ℝ) (y₀ : Y),
        ContinuousAt ι y₀ → ι y₀ = x → ∀ᶠ y in 𝓝 y₀, φ (ι y) ∈ O := fun ι y₀ hι e => by
      refine (ContinuousAt.comp ?_ hι).eventually_mem
        (hO.mem_nhds (Set.mem_of_eq_of_mem (congrArg φ e) hOx))
      rw [e]
      exact hφd.continuousAt
    -- the line goes to the point, the framing to that of the point
    have hvertical : A (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x (0, 0, κ')) = 0 := by
      let ι : ℝ → ℝ × ℝ × ℝ := fun s' => (a'.1.1, a'.1.2, s')
      have hι : HasFDerivAt ι ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod
          (ContinuousLinearMap.id ℝ ℝ))) (kf u) :=
        (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
      have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (π ∘ φ) (ι (kf u)) := hπd.comp _ hφd
      have heq : (π ∘ φ) ∘ ι =ᶠ[𝓝 (kf u)] fun _ => p.pt := by
        filter_upwards [hOev ι (kf u) hι.continuousAt rfl,
          Ioo_mem_nhds (show 1 - η' < kf u by linarith [hh.2, min_le_right η η']) (hk01 u hu).2]
          with s' hs' hsI
        obtain ⟨u', hu', hku'⟩ := hcov (1 - s') ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
        have hs'' : kf u' = s' := hku'.trans (by simp [RibbonGraphB.level, RibbonGraphB.outward])
        have e : φ (ι s') = N.toBordismB.outCollar (halfLineMk u', p.pt) := by
          rw [← hg, ← (hprod a'.1 haU u' hu').2, hs'']
        show π (φ (ι s')) = p.pt
        rw [e, hπc _ (e ▸ hs')]
      have h3 := (mfderiv_comp_apply (kf u) hG hι.differentiableAt.mdifferentiableAt
        κ').symm.trans (congrArg (fun L => L κ')
          ((heq.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2)).trans mfderiv_const))
      rw [mfderiv_eq_fderiv (f := ι), hι.fderiv] at h3
      exact (mfderiv_comp_apply x hπd hφd _).symm.trans h3
    have hhor : A (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x (a'.2.1.1, a'.2.1.2, 0)) =
        (p.vec : EuclideanSpace ℝ (Fin 2)) := by
      let ι : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => (z.1, z.2, kf u)
      have hι : HasFDerivAt ι ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) a'.1 :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
      have hG : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (π ∘ φ) (ι a'.1) := hπd.comp _ hφd
      have heq : (π ∘ φ) ∘ ι =ᶠ[𝓝 a'.1] g := by
        filter_upwards [hU.mem_nhds haU, hOev ι a'.1 hι.continuousAt rfl] with z hz hzO
        show π (φ (ι z)) = g z
        rw [(hprod z hz u hu).2] at hzO ⊢
        exact hπc _ hzO
      have h3 := (mfderiv_comp_apply a'.1 hG hι.differentiableAt.mdifferentiableAt
        a'.2.1).symm.trans
          (congrArg (fun L => L a'.2.1) (heq.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 2)))
      rw [mfderiv_eq_fderiv (f := ι), hι.fderiv] at h3
      exact (mfderiv_comp_apply x hπd hφd _).symm.trans (h3.trans hdg)
    set D : EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t' => cylinderLift q (t', m'.pt)) v 1
    set Sv : EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift q (v, y)) m'.pt m'.vec
    have hzv : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x (0, 0, κ') :
        EuclideanSpace ℝ (Fin (2 + 1))) = (α * outward m'.positive) • D :=
      congrArg (fun z : Σ z : N.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) z ×
        TangentSpace (𝓡∂ (2 + 1)) z × C => (z.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) hzeq
    have hzh : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) φ x (a'.2.1.1, a'.2.1.2, 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) = β • Sv + c • D :=
      congrArg (fun z : Σ z : N.toBordismB.carrier, TangentSpace (𝓡∂ (2 + 1)) z ×
        TangentSpace (𝓡∂ (2 + 1)) z × C => (z.2.2.1 : EuclideanSpace ℝ (Fin (2 + 1)))) hzeq
    rw [hzv, map_smul] at hvertical
    have hAD : A D = 0 := (smul_eq_zero.1 hvertical).resolve_left
      (mul_ne_zero hα.ne' (by cases m'.positive <;> simp [RibbonGraphB.outward]))
    rw [hzh, map_add, map_smul, map_smul, hAD, smul_zero, add_zero] at hhor
    have hFd : A Sv = (mfderiv (𝓡 2) (𝓡 2) (F t) m'.pt m'.vec : EuclideanSpace ℝ (Fin 2)) := by
      have hlift : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun y => cylinderLift q (v, y)) m'.pt :=
        (hq.mdifferentiableAt_lift hv.1 m'.pt).comp m'.pt
          (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
      have := mfderiv_comp_apply (g := π) m'.pt
        (show MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) π (cylinderLift q (v, m'.pt)) by
          show MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) π (q (t, m'.pt))
          rwa [hpt]) hlift m'.vec
      refine Eq.trans ?_ this.symm
      show A Sv = (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) π (q (t, m'.pt)) Sv : EuclideanSpace ℝ (Fin 2))
      rw [hpt]
      rfl
    rw [hFd] at hhor
    exact ⟨β⁻¹, inv_nonneg.2 hβ.le,
      ((congrArg (β⁻¹ • ·) hhor.symm).trans (inv_smul_smul₀ hβ.ne' _))⟩
  obtain ⟨r, hr, e⟩ : w one ∈ R :=
    hRc.mem_of_frequently_of_tendsto hfreq hwc.tendsto
  rw [hweq one rfl, ← (hq.glue_eventuallyEq hs hO hsO hπc).mfderiv_eq] at e
  have hne : (mfderiv (𝓡 2) (𝓡 2) glue m.pt m.vec : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 =>
    m.vec_ne_zero (hinj (h0.trans (map_zero _).symm))
  have hr0 : r ≠ 0 := fun h0 => hne (e.symm.trans ((congrArg (· • _) h0).trans (zero_smul ℝ _)))
  exact ⟨r⁻¹, inv_pos.2 (lt_of_le_of_ne hr (Ne.symm hr0)),
    ((congrArg (r⁻¹ • ·) e.symm).trans (inv_smul_smul₀ hr0 _)).symm⟩

end DefectTQFT.FRS

end
