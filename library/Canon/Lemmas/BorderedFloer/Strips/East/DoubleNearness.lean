/-
Maps near a join or shuffle end are those of matched zeros.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbyBranch
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearbySource
import Canon.Lemmas.BorderedFloer.Strips.East.DoubleNearby
import Canon.Lemmas.BorderedFloer.Strips.Generic.ModelPiece
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.StructureZeros

/-!
# Maps near a join or an odd shuffle

A curve whose source is a glued surface and whose values are those of a family off the seam and in
the piece has the tautological map of the glued curve of that family: over the open strip the
points on the axis of the piece do not matter.  Hence embedded curves with the old chords whose
tautological maps are near that of a curve with a splitting or shuffle in the place of one set
have the maps of glued curves of matched zeros near the zero of that curve.

## Main results

* `BorderedFloer.Strips.East.DoublePair.IsGlued.isTautological_gluedCurve`: one tautological map.
* `BorderedFloer.Strips.East.exists_nearby_matched`: nearby maps are those of matched zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

section Glued

variable {κ : Type} [Fintype κ] {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}
  {D : DoublePair M t₀} {b : M.data.Parameter} {β : ℝ} {s : ℝ × ℝ}
  {η : Fin M.cover.size → TR.StripSections 1 p}

namespace DoublePair.IsGlued

variable {X' : Type} [TopologicalSpace X'] [ChartedSpace (EuclideanHalfSpace 2) X']
  {i : X → X'} {j : ℂ → X'} {u' : X' → H.Surface} {v' : X' → ℂ} {P' Q' : Set X'}

/-- **One tautological map.**  A curve on a glued surface with the values of a family off the
seam, and inside the piece, has the tautological map of the glued curve of the family. -/
theorem isTautological_gluedCurve (h : D.IsGlued b β s (completion v' P' Q') i j)
    (hv' : IsStripMap v' P' Q')
    (hmatch : (D.left - D.lower) * Real.log s.1 + (D.right - D.lower) * Real.log s.2 =
      D.matchValue η)
    (hP : i '' Pm = P') (hQ : i '' Pp = Q')
    (hout : ∀ a ∈ D.outer, (∀ l, a ∉ D.sheet l ''
      (closedBall 0 D.gluingRadius ∩ {w | 0 ≤ w.im})) → D.outerCurve s η a = u' (i a))
    (hin : ∀ z ∈ D.piece s, 0 < z.im →
      u' (j z) ∈ H.endChart.source ∧ H.endChart (u' (j z)) = D.innerValue s η z)
    {T : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H P' Q' u' v' T) :
    IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve s η i j)
      (gluedProj (completion v' P' Q')) T := by
  classical
  have hproj : ∀ q, q ∉ P' ∪ Q' → gluedProj (completion v' P' Q') q = v' q := fun q hq => by
    rw [gluedProj, IsStripMap.completion_of_notMem hq,
      stripInv_neg_I_mul_toDisc (hv'.strip q hq)]
  have hpiece : ∀ z ∈ D.piece s, j z ∉ P' ∪ Q' → (v' (j z)).re < 1 →
      D.gluedCurve s η i j (j z) = u' (j z) := fun z hz hq hre => by
    rw [← hproj _ hq, h.gluedProj_right hz, eastPoint_re] at hre
    have him : 0 < z.im := (hz.1 : 0 ≤ z.im).lt_of_ne' fun h0 => by
      have := (doubleCover_im_eq_zero_iff (z := z) h.small.1.le h.small.2.1.le).2 h0
      linarith
    obtain ⟨hs, he⟩ := hin z hz him
    rw [h.gluedCurve_right hmatch hz, innerCurve, ← he, H.endChart.left_inv hs]
  have hval : ∀ q, q ∉ P' ∪ Q' → (v' q).re < 1 → D.gluedCurve s η i j q = u' q := fun q hq hre => by
    rcases h.covers q with ⟨a, ha, rfl⟩ | ⟨z, hz, rfl⟩
    · by_cases hfar : ∀ l, a ∉ D.sheet l '' (closedBall 0 D.gluingRadius ∩ {w | 0 ≤ w.im})
      · rw [h.gluedCurve_left η ha, hout a ha hfar]
      · simp only [not_forall, not_not] at hfar
        obtain ⟨l, w, hw, rfl⟩ := hfar
        obtain ⟨hp, hq', hpr, hqr⟩ := h.small
        obtain ⟨hr, hr3, hlt⟩ := D.gluingRadius_spec
        have hwr : ‖w‖ = D.gluingRadius := le_antisymm (mem_closedBall_zero_iff.1 hw.1)
          (not_lt.1 fun hlt' => ha l ⟨w, ⟨mem_ball_zero_iff.2 hlt', hw.2⟩, rfl⟩)
        obtain ⟨h1, h2, h3, h4⟩ := sheetRoot_spec hp hq' (w := w) (by rw [hwr]; linarith)
          (by rw [hwr]; linarith) hw.2 l
        have hz : sheetRoot s.1 s.2 l w ∈ D.piece s := ⟨h1, h2, by rw [h3, hwr]; linarith⟩
        have he : i (D.sheet l w) = j (sheetRoot s.1 s.2 l w) :=
          (h.eq_iff _ ha _ hz).2 ⟨by rw [h3, hwr], by rw [h3, h4]⟩
        rw [he] at hq hre ⊢
        exact hpiece _ hz hq hre
    · exact hpiece z hz hq hre
  rw [hP, hQ]
  obtain ⟨B, hB, hBT⟩ := hT
  refine ⟨B, hB, fun c hc hc1 => ?_⟩
  obtain ⟨S, hS, hST⟩ := hBT c hc hc1
  refine ⟨S, fun q => (hS q).trans ⟨fun hq => ⟨hq.1, (hproj q hq.1).trans hq.2⟩,
    fun hq => ⟨hq.1, (hproj q hq.1).symm.trans hq.2⟩⟩, hST.trans ?_⟩
  refine Multiset.map_congr rfl fun q hq => ?_
  obtain ⟨hqP, hqv⟩ := (hS q).1 hq
  refine (hval q hqP ?_).symm
  rw [hqv]
  simpa using hc1.2

end DoublePair.IsGlued

end Glued

section Nearby

open Linear

/-- At the structure of the model the glued equation is that of the structure. -/
private theorem gluedMap_fixed {κ : Type} [Fintype κ]
    (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
    (hK : J p₀ = K) (r G : Fin M.cover.size → Fin M.cover.size → Transfer 1)
    (z : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) :
    gluedMap r G M.lead M.zero ((p₀, z.1), z.2) = gluedMap r G (M.pathLead K) (M.pathZero K) z := by
  subst hK
  show combineValue _ p _ = combineValue _ p _
  refine congrArg _ (funext fun j => ?_)
  rw [M.lead_eq_pathLead, M.zero_eq_pathZero]
  rfl

variable [CompactSpace X] [BorderedRiemannSurface X] [FiniteDimensional ℝ P]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {τ : Finset (Fin (4 * k) × Fin (4 * k))} {nd : H.Surface → ℤ}

/-- **Nearby maps are those of matched zeros.**  For a small pair, embedded curves with the old
chords and tautological maps near that of the curve with `τ` in the place of the set at `l` have
the maps of glued curves of matched zeros as near the zero of that curve as wanted, where the
derivative in the sections there has finite-dimensional kernel and closed range. -/
theorem exists_nearby_matched {l : ℕ} (hl : l < ρs.length) (hlt : l < (ρs.set l τ).length)
    (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin (ρs.set l τ).length))
    (hc : H.IsEmbeddedCurve Js x y (ρs.set l τ) Pm Pp E u v) (hn : H.IsDomain u nd)
    {v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H Pm Pp u v v₀) (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    {Va : H.Surface → ℂ} (hVa : IsAngularField H Va)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (hJp : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) = J p₀)
    (hτ : IsWeakSplitting ρs[l] τ ∨ IsWeakShuffle ρs[l] τ)
    (h2 : H.embeddedIndex x y nd ρs = 2) (h1 : H.embeddedIndex x y nd (ρs.set l τ) = 1)
    (hord : ∀ i, 2 ≤ M.data.order i) {t : Fin (ρs.set l τ).length → ℝ} (ht : StrictMono t)
    (hcentre : ∀ i, M.data.centre i = 1 + t i * Complex.I)
    (hsep : Pairwise fun i i' => Disjoint (closedBall (M.data.centre i) (M.data.bump i).rOut)
      (closedBall (M.data.centre i') (M.data.bump i').rOut))
    (hcov : ∀ q ∈ E, ∃ i, v q = 1 + t i * Complex.I)
    (hiff : ∀ (i : Fin (ρs.set l τ).length) c, c ∈ (ρs.set l τ)[(i : ℕ)] ↔
      ∃ q ∈ E, v q = 1 + t i * Complex.I ∧ H.HasChord u q c) :
    ∃ R₀ > 0, ∀ (D : DoublePair M (t ⟨l, hlt⟩)) {cs : Bool → Fin (4 * k) × Fin (4 * k)},
      D.radius ≤ R₀ → D.HasChords ρs[l] τ cs → (∀ b, H.HasChord u (D.puncture b) (cs b)) →
      ∀ (hv : IsStripMap v Pm Pp)
        (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
          ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
        {δ η₀ : ℝ}, 0 < δ → 0 < η₀ →
      (∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
        let c := M.cover.readingChart i
        u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
          z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
            ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
            M.expMap i (c (M.centre q))
              (flatDifference M.system c (M.centre q) (c.symm z)) = z) →
      ∀ (_ : 2 < p) (hp' : p ≠ ⊤)
        {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
        (hL' : M.cover.IsFrame L') (ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p) {c : ℝ},
      (∀ i, ∀ q ∈ (M.cover.chart i).source,
        M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
          M.cover.fibreReading M.system M.centre i q (u q)) →
      c < M.radius →
      (∀ i a, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ξ.1 i) a‖ ≤ c) →
      M.structureEquation hv (M.isFrame hbd hv) hL' hp' (.id ℝ M.data.Parameter) ⟨_, hJ⟩
        (0, ξ) = 0 →
      ContinuousLinearMap.IsFredholm ((M.structureDeriv hv (M.isFrame hbd hv) hL' hp'
        (.id ℝ M.data.Parameter) ⟨_, hJ⟩
        (0, ξ)).comp (ContinuousLinearMap.inr ℝ M.data.Parameter _)) →
      ∀ U ∈ 𝓝 ((0 : ℝ × ℝ), ((0 : M.data.Parameter), ξ)),
        ∀ᶠ w' in 𝓝 v₀, w' ∈ tautMaps H Js x y nd ρs →
          ∃ a ∈ U, D.IsMatchedZero hv hbd a.1 ((p₀, a.2.1), a.2.2.1) ∧
            ∃ (β : ℝ) (X' : Type) (_ : TopologicalSpace X')
              (_ : ChartedSpace (EuclideanHalfSpace 2) X') (f : X' → ℂ) (i : X → X') (j : ℂ → X'),
              D.IsGlued a.2.1 β a.1 f i j ∧
              IsTautological H (i '' Pm) (i '' Pp) (D.gluedCurve a.1 a.2.2.1 i j)
                (DoublePair.gluedProj f) w' := by
  have hlen : (ρs.set l τ).length = ρs.length := List.length_set
  have hV : V ∈ 𝓝 H.puncture := hVo.mem_nhds hpV
  have h := isSimpleCurve_of_isCurve hc
  have hEt : ∀ q ∈ E, ∃ i, v q = M.data.centre i := fun q hq =>
    (hcov q hq).imp fun i hi => hi.trans (hcentre i).symm
  have hex := exists_nearby_transfer M hc hV hJ hord ht hcentre hsep hEt ⟨l, hlt⟩
  obtain ⟨R₀, hR₀, hsource⟩ := hex
  refine ⟨R₀, hR₀, fun D cs hDR hD hch hv hbd δ η₀ hδ hη₀ hclose hp2 hp L' hL' ξ c hξ hcr hξc
    heq hF U hU => ?_⟩
  have := secondCountableTopology_symmetricProduct (H := H)
  by_contra hnot
  obtain ⟨wn, hwlim, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [Classical.not_imp] at hbad
  choose Xn tX cX Pmn Ppn En un vn hcn hnn hwn using fun j => (hbad j).1
  obtain ⟨R, ts, b, hR, -, hts, htend, hb, hlate⟩ := exists_nearby_branch hVo hpV hJ hVa hl hτ hc
    hn hw ht hcov hiff h2 h1 hcn hnn hwn hwlim
  -- the sources
  have hA : IsEmbeddedApproximationOn H (closedBall 0 1) Js (fun _ => Js) x y (ρs.set l τ) x y ρs
      Pm Pp E u v v₀ Pmn Ppn En un vn :=
    ⟨⟨h, hw, fun j => isSimpleCurve_of_isCurve (hcn j), wn, hwn, fun ζ hζ =>
      tendsto_fibreValues (hwlim.comp tendsto_fst) (tendsto_snd.mono_right nhdsWithin_le_nhds)
        (mem_closedBall_zero_iff.1 hζ) ((tendsto_snd.eventually eventually_mem_nhdsWithin).mono
          fun a ha => mem_closedBall_zero_iff.1 ha)⟩, hc, hcn, tendsto_const_nhds⟩
  have htn : ∀ i : Fin (ρs.set l τ).length,
      Tendsto (fun j => ts j (i.cast hlen)) atTop (𝓝 (t i)) := fun i => by
    simpa using htend (i.cast hlen)
  obtain ⟨bb, β, s, Φ, τ', hbb, -, hs, hev, houtlim⟩ := hsource D hDR hD hch hA
    (tn := fun j i => ts j (i.cast hlen)) htn hb hR (hlate.mono fun j hj => by
      refine ⟨fun q hq => ?_, fun q hq hvq c hcq => ((hts j).2.2 ⟨l, hl⟩ c).2 ⟨q, hq, hvq, hcq⟩,
        hj.2.1, hj.2.2.2.1, fun i ζ hζ him hne => ?_⟩
      · obtain ⟨i, hi⟩ := (hts j).2.1 q hq
        exact ⟨i.cast hlen.symm, by simpa using hi⟩
      · by_cases hi : i = ⟨l, hlt⟩
        · subst hi
          exact hj.2.2.2.2.1 ζ hζ him (hne rfl)
        · exact hj.2.2.2.2.2 (i.cast hlen)
            (fun he => hi (Fin.ext (by simpa using congrArg Fin.val he))) ζ hζ him)
  obtain ⟨η, hη⟩ := (hev.mono fun j hj => hj.2.2.2.2).choice
  obtain ⟨hr, hr3, hrR⟩ := D.gluingRadius_spec
  -- the equation in the sections
  let hL := M.isFrame hbd hv
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hdom : (M.base, ξ.1) ∈ gluedDomain (M.cover.reading hv hL) M.domain fun _ => M.radius :=
    mem_gluedDomain_of_bound M.isOpen_domain.2 (fun _ => hcr) hξc
  have hdomS : ((0 : M.data.Parameter), ξ) ∈
      M.structureDomain (p := p) hv hL (ContinuousLinearMap.id ℝ M.data.Parameter) :=
    mem_gluedDomain_of_bound M.isOpen_params.2.2.2 (fun _ => hcr) hξc
  have hzero : gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL') M.lead M.zero
      (M.base, ξ.1) = 0 :=
    (gluedMap_fixed M hJp.symm _ _ (0, ξ.1)).trans ((M.coe_structureEquation (hv := hv) (hL := hL)
      (hL' := hL') (hp' := hp) (ℓ := ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩
      (0, ξ)).symm.trans (congrArg Subtype.val heq))
  let T := (M.structureDeriv hv hL hL' hp (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩
    (0, ξ)).comp (ContinuousLinearMap.inr ℝ M.data.Parameter ((M.cover.system hv hL).sections p))
  have hT : ∀ θ, (T θ).1 = fderiv ℝ (gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL')
      M.lead M.zero) (M.base, ξ.1) (0, θ.1) := fun θ => by
    refine (M.coe_structureDeriv (hp' := hp) hp2 ⟨_, hJ⟩ hdomS (0, θ)).trans ?_
    let e : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) →
        (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p) :=
      fun z => ((p₀, z.1), z.2)
    have he : HasFDerivAt e
        ((((0 : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p) →L[ℝ] P)).prod
          (ContinuousLinearMap.fst ℝ M.data.Parameter _)).prod (ContinuousLinearMap.snd ℝ _ _))
        (0, ξ.1) :=
      ((hasFDerivAt_const p₀ _).prodMk hasFDerivAt_fst).prodMk hasFDerivAt_snd
    have hg : DifferentiableAt ℝ (gluedMap (M.cover.reading hv hL) (M.cover.gluing hv hL')
        M.lead M.zero) (e (0, ξ.1)) :=
      ((contDiffOn_gluedMap hp2 hp fun i => M.isSmoothStripCoeff i).contDiffAt
        ((isOpen_gluedDomain hp2 hp _ M.isOpen_domain.1 _).mem_nhds hdom)).differentiableAt
          (by simp)
    have hcomp := (hg.hasFDerivAt.comp _ he).congr_of_eventuallyEq
      (Eventually.of_forall fun z => (gluedMap_fixed M hJp.symm _ _ z).symm)
    simp [sectionIncl_apply, hcomp.fderiv, e]
    rfl
  have : FiniteDimensional ℝ T.ker := hF.finite_ker
  -- the zeros
  have hex := DoublePair.exists_nearby_matchedZeros (p := p) h hV hJ hsep
    (fun q hq => (hEt q hq).imp fun _ hi => hi.symm) (fun _ => hJ)
    (fun j => isSimpleCurve_of_isCurve (hcn j)) (tendsto_const_nhds (x := p₀)) (fun _ => hJp) hbb hs
    (hη.mono fun j hj => hj.1) houtlim hδ hη₀ hclose hp2 hp hL' ξ hξ hdom hzero T hT
    hF.isClosed_range
  obtain ⟨θ, hθ, hlim⟩ := hex
  have hnear := ((continuous_fst.prodMk ((continuous_snd.comp (continuous_fst.comp
    continuous_snd)).prodMk (continuous_snd.comp continuous_snd))).tendsto' _ _ rfl).comp hlim
      |>.eventually hU
  obtain ⟨j, hjU, ⟨hmz, hout, hin⟩, ⟨hg, -, hP, hQ, -⟩, -, hform⟩ :=
    (hnear.and (hθ.and (hev.and hη))).exists
  refine (hbad j).2 ⟨_, hjU, hmz, β j, Xn j, tX j, cX j, _, Φ j, τ' j, hg,
    hg.isTautological_gluedCurve (isSimpleCurve_of_isCurve (hcn j)).isStripMap hmz.matched hP hQ
      (fun a _ hfar => hout a hfar) (fun z hz him => ?_) (hwn j)⟩
  have hzp : z ≠ (s j).1 := fun he => by simp [he] at him
  have hzq : z ≠ -((s j).2 : ℂ) := fun he => by simp [he] at him
  obtain ⟨hsrc, hval⟩ := hform z hz.1 hz.2.1 (hz.2.2.trans_lt (by linarith))
  exact ⟨hsrc, (hval hzp hzq).trans (hin z hz hzp hzq).symm⟩

end Nearby

end BorderedFloer.Strips.East
