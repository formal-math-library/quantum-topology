/-
The picture of the nice model on the surface, inside the disc of the pair of pants.
-/
import Canon.Lemmas.FloerAnalysis.HS.LocalPicture
import Canon.Lemmas.FloerAnalysis.HS.NicePantsPlane
import Canon.Lemmas.FloerAnalysis.HS.StraighteningCoordinates

/-!
# The nice model in the pair of pants on the surface

A disc carries the plane picture of the nice model to the surface: where the two families meet
the image of the thickened pants in the four round circles, the images of the plane regions are
regions of the surface, and the coordinates of a crossing give its straightening chart, with the
quarters of the table of the model.

## Main results

* `FloerAnalysis.HS.nonempty_homeomorph_disc_image`: images of open sets under a disc.
* `FloerAnalysis.HS.PantsShape.IsPictureSmall.exists_pantsPicture`: the piece.
-/

open Set Filter Topology Metric Complex FloerAnalysis.NiceModel
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {ψ : ℂ → S} {O : Set ℂ}

/-- An open subset of the domain of a disc is homeomorphic to its image. -/
theorem nonempty_homeomorph_disc_image (h : BP.IsDisc ψ O) {R : Set ℂ} (hR : IsOpen R)
    (hRO : R ⊆ O) : Nonempty (R ≃ₜ ψ '' R) := by
  refine ⟨(Equiv.Set.imageOfInjOn ψ R (h.injOn.mono hRO)).toHomeomorphOfContinuousOpen ?_ ?_⟩
  · exact ((h.contMDiffOn.continuousOn.mono hRO).comp_continuous continuous_subtype_val
      fun z => z.2).subtype_mk _
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    refine isOpen_induced_iff.2 ⟨ψ '' (t ∩ R),
      h.isOpen_image (ht.inter hR) (inter_subset_right.trans hRO), ?_⟩
    ext ⟨y, hy⟩
    constructor
    · rintro ⟨z, ⟨hz, hzR⟩, hzy⟩
      exact ⟨⟨z, hzR⟩, hz, Subtype.ext hzy⟩
    · rintro ⟨⟨z, hzR⟩, hz, he⟩
      exact ⟨z, ⟨hz, hzR⟩, congrArg Subtype.val he⟩

namespace PantsShape.IsPictureSmall

variable {p : PantsShape} {e ε : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] in
/-- The coordinates of a crossing are smooth, and positive at the crossing. -/
theorem det_crossingCoordinates (h : p.IsPictureSmall e ε) (c : Kind × Bool) {P : ℂ}
    (hP : if c.2 then P.im < 0 else 0 < P.im) :
    ContDiff ℝ ∞ (p.crossingCoordinates e c) ∧
      0 < (fderiv ℝ (p.crossingCoordinates e c) P).det := by
  have := h.pos; have := h.old; have := h.kept; have := h.gap
  have := p.old_lt; have := p.oldRight_lt; have := p.kept_lt
  obtain ⟨k, s⟩ := c
  set σ : ℝ := if k = .p ∨ k = .e then -1 else 1 with hσ
  set τ : ℝ := if s then 1 else -1 with hτ
  set x := (p.upperEnds e k).1
  set y := (p.upperEnds e k).2
  set x' := (p.lowerEnds k).1
  set y' := (p.lowerEnds k).2
  have hF : p.crossingCoordinates e (k, s) = fun z : ℂ =>
      ((σ * ((z.re - x) * (z.re - y) + z.im ^ 2) : ℝ) : ℂ) +
        ((τ * ((z.re - x') * (z.re - y') + z.im ^ 2) : ℝ) : ℂ) * I := by
    funext z
    rw [← roundForm_eq, ← roundForm_eq]
    exact (mk_eq_add_mul_I _ _)
  have hre := (Complex.reCLM.hasFDerivAt (x := P))
  have him := (Complex.imCLM.hasFDerivAt (x := P))
  have hd : HasFDerivAt (p.crossingCoordinates e (k, s))
      (reCLM.smulRight (((σ * (2 * P.re - x - y) : ℝ) : ℂ) +
          ((τ * (2 * P.re - x' - y') : ℝ) : ℂ) * I) +
        imCLM.smulRight (((σ * (2 * P.im) : ℝ) : ℂ) + ((τ * (2 * P.im) : ℝ) : ℂ) * I)) P := by
    rw [hF]
    have hU := (((hre.sub_const x).mul (hre.sub_const y)).add (him.pow 2)).const_mul σ
    have hL := (((hre.sub_const x').mul (hre.sub_const y')).add (him.pow 2)).const_mul τ
    refine ((Complex.ofRealCLM.hasFDerivAt.comp P hU).add
      ((Complex.ofRealCLM.hasFDerivAt.comp P hL).mul_const I)).congr_fderiv ?_
    ext v
    simp [Complex.real_smul]
    ring
  refine ⟨?_, ?_⟩
  · rw [hF]
    have h1 : ∀ a b t : ℝ, ContDiff ℝ ∞ fun z : ℂ =>
        ((t * ((z.re - a) * (z.re - b) + z.im ^ 2) : ℝ) : ℂ) := fun a b t =>
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
        (((Complex.reCLM.contDiff.sub contDiff_const).mul
          (Complex.reCLM.contDiff.sub contDiff_const)).add (Complex.imCLM.contDiff.pow 2)))
    exact (h1 x y σ).add ((h1 x' y' τ).mul contDiff_const)
  · rw [hd.fderiv, det_reCLM_smulRight_add]
    simp only [map_add, map_mul, conj_ofReal, conj_I, mul_im, add_im, add_re, mul_re, ofReal_re,
      ofReal_im, I_re, I_im, neg_re, neg_im]
    cases k <;> cases s <;>
      simp [σ, τ, x, y, x', y', lowerEnds, upperEnds] at hP ⊢ <;> nlinarith

variable (h : p.IsPictureSmall e ε) {d : ℕ} {a b : Fin d → Set S}

include h in
/-- **The pants piece.**  Where the curves meet the image of the thickened pants in the four
round circles of the nice model, they have the seven discs of the model, the images of its plane
regions, and at its eight crossings the quarters of the model. -/
theorem exists_pantsPicture (hψ : BP.IsDisc ψ O) (hth : p.thickened ε ⊆ O)
    (ha : ∀ z ∈ p.thickened ε,
      ψ z ∈ curveUnion a ↔ p.keptForm z = 0 ∨ p.oldForm z = 0)
    (hb : ∀ z ∈ p.thickened ε,
      ψ z ∈ curveUnion b ↔ p.outerForm e z = 0 ∨ p.innerForm e z = 0) :
    ∃ P : LocalPicture a b Region (Kind × Bool) (Option Bool),
      P.support = ψ '' p.thickened ε ∧ (∀ r, P.region r = ψ '' p.planeRegion e r) ∧
      (∀ c j, P.quarter c j = coreQuarter c j) ∧
      ∀ c, ∃ z ∈ p.thickened ε, P.crossing c = ψ z ∧
        roundForm (p.lowerEnds c.1).1 (p.lowerEnds c.1).2 z = 0 ∧
        roundForm (p.upperEnds e c.1).1 (p.upperEnds e c.1).2 z = 0 ∧
        if c.2 then z.im < 0 else 0 < z.im := by
  classical
  have hmargin := h.margin
  have hεpos : 0 < ε := by nlinarith [h.pos, p.old_lt, p.oldRight_lt, p.kept_lt]
  obtain ⟨hA, hB, hG, hK⟩ := p.continuous_forms e
  have hcl : IsClosed (p.thickened ε) := by
    have hC : Continuous (roundForm p.outLeft p.outRight) := by unfold roundForm; fun_prop
    exact (isClosed_le hC continuous_const).inter
      ((isClosed_le continuous_const hB).inter (isClosed_le continuous_const hA))
  have hcompact : IsCompact (p.thickened ε) := by
    refine Metric.isCompact_of_isClosed_isBounded hcl (Bornology.IsBounded.subset
      (Metric.isBounded_closedBall (x := (((p.outLeft + p.outRight) / 2 : ℝ) : ℂ))
        (r := Real.sqrt (ε + ((p.outRight - p.outLeft) / 2) ^ 2))) fun z hz => ?_)
    have h1 := hz.1
    rw [roundForm_eq_norm] at h1
    rw [mem_closedBall_iff_norm]
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hinj : ∀ {z w : ℂ}, z ∈ p.thickened ε → w ∈ p.thickened ε → ψ z = ψ w → z = w :=
    fun hz hw e => hψ.injOn (hth hz) (hth hw) e
  have hzero : ∀ {z}, z ∈ p.thickened ε → (ψ z ∈ offCurves a b ↔
      p.keptForm z ≠ 0 ∧ p.oldForm z ≠ 0 ∧ p.outerForm e z ≠ 0 ∧ p.innerForm e z ≠ 0) := by
    intro z hz
    show ¬ (ψ z ∈ curveUnion a ∨ ψ z ∈ curveUnion b) ↔ _
    rw [ha z hz, hb z hz]
    tauto
  have hregth : ∀ r, p.planeRegion e r ⊆ p.thickened ε := fun r z hz =>
    (h.closure_planeRegion r (subset_closure hz)).1
  have hmemreg : ∀ {z r}, z ∈ p.thickened ε →
      (ψ z ∈ ψ '' p.planeRegion e r ↔ z ∈ p.planeRegion e r) := fun hz =>
    ⟨fun ⟨w, hw, hwz⟩ => hinj (hregth _ hw) hz hwz ▸ hw, mem_image_of_mem ψ⟩
  have hzoneth : ∀ i, p.planeZone ε i ⊆ p.thickened ε := by
    rintro (_ | _ | _) z hz
    · exact ⟨hz.1.le.trans hεpos.le, le_trans (by linarith) hz.2.2.le,
        le_trans (by linarith) hz.2.1.le⟩
    · exact ⟨(h.out_neg (Or.inr (Or.inr (Or.inr hz.2.le)))).le.trans hεpos.le, hz.1.le,
        le_trans (by linarith) (keptForm_pos hz.2.le).le⟩
    · refine ⟨(h.out_neg (Or.inr (Or.inr (Or.inl hz.2.le)))).le.trans hεpos.le, ?_, hz.1.le⟩
      exact le_trans (by linarith) (not_le.1 fun hb => (keptForm_pos hb).not_gt hz.2).le
  obtain ⟨P, hPinj, hP, hPall⟩ := h.exists_planeCrossings
  have hPzero : ∀ c, (p.keptForm (P c) = 0 ∨ p.oldForm (P c) = 0) ∧
      (p.outerForm e (P c) = 0 ∨ p.innerForm e (P c) = 0) := by
    rintro ⟨k, s⟩
    obtain ⟨-, hl, hu⟩ := hP (k, s)
    cases k
    exacts [⟨Or.inl hl, Or.inl hu⟩, ⟨Or.inr hl, Or.inl hu⟩, ⟨Or.inl hl, Or.inr hu⟩,
      ⟨Or.inr hl, Or.inr hu⟩]
  have hPth : ∀ c, P c ∈ p.thickened ε := fun c => (h.mem_planeZone (hPzero c).2).1
  -- a neighbourhood of each crossing with the signs of the other forms
  have hnhd : ∀ c : Kind × Bool, ∀ᶠ z in 𝓝 (P c), z ∈ p.thickened ε ∧
      (if c.2 then z.im < 0 else 0 < z.im) ∧
      ∀ f ∈ ({p.keptForm, p.oldForm, p.outerForm e, p.innerForm e} : Set (ℂ → ℝ)),
        (f (P c) < 0 → f z < 0) ∧ (0 < f (P c) → 0 < f z) := by
    intro c
    have hstrict : ∀ᶠ z in 𝓝 (P c), z ∈ p.thickened ε := by
      have hC : Continuous (roundForm p.outLeft p.outRight) := by unfold roundForm; fun_prop
      have hu := (hPzero c).2
      filter_upwards [hC.continuousAt.eventually (eventually_lt_nhds
          ((h.out_neg (hu.imp (fun g => g.le) fun k => Or.inl k.le)).trans hεpos)),
        hB.continuousAt.eventually (eventually_gt_nhds
          (h.neg_lt_oldForm (hu.imp (fun g => g.ge) fun k => k.le))),
        hA.continuousAt.eventually (eventually_gt_nhds
          (h.neg_lt_keptForm (hu.imp (fun g => g.ge) fun k => k.ge)))] with z z1 z2 z3
      exact ⟨z1.le, z2.le, z3.le⟩
    have hside : ∀ᶠ z in 𝓝 (P c), if c.2 then z.im < 0 else 0 < z.im := by
      have h0 := (hP c).1
      rcases c with ⟨k, _ | _⟩
      · exact Complex.continuous_im.continuousAt.eventually (eventually_gt_nhds h0)
      · exact Complex.continuous_im.continuousAt.eventually (eventually_lt_nhds h0)
    have hsign : ∀ f : ℂ → ℝ, Continuous f →
        ∀ᶠ z in 𝓝 (P c), (f (P c) < 0 → f z < 0) ∧ (0 < f (P c) → 0 < f z) := by
      intro f hf
      rcases lt_trichotomy (f (P c)) 0 with hlt | heq | hgt
      · filter_upwards [hf.continuousAt.eventually (eventually_lt_nhds hlt)] with z hz
        exact ⟨fun _ => hz, fun h' => absurd h' hlt.not_gt⟩
      · exact Eventually.of_forall fun z => ⟨fun h' => absurd h' heq.not_lt,
          fun h' => absurd h' heq.not_gt⟩
      · filter_upwards [hf.continuousAt.eventually (eventually_gt_nhds hgt)] with z hz
        exact ⟨fun h' => absurd h' hgt.not_gt, fun _ => hz⟩
    filter_upwards [hstrict, hside, hsign _ hA, hsign _ hB, hsign _ hG, hsign _ hK] with
      z z1 z2 a1 a2 a3 a4
    refine ⟨z1, z2, ?_⟩
    rintro f (rfl | rfl | rfl | rfl) <;> assumption
  have hchart : ∀ c : Kind × Bool, ∃ (Ψ : OpenPartialHomeomorph S ℂ) (r : ℝ), 0 < r ∧
      IsStraightening 1 (ψ (P c)) Ψ ∧
      ∀ x ∈ Ψ.source, ∃ z ∈ O, z ∈ {z | z ∈ p.thickened ε ∧
          (if c.2 then z.im < 0 else 0 < z.im) ∧
          ∀ f ∈ ({p.keptForm, p.oldForm, p.outerForm e, p.innerForm e} : Set (ℂ → ℝ)),
            (f (P c) < 0 → f z < 0) ∧ (0 < f (P c) → 0 < f z)} ∧
        ψ z = x ∧ Ψ x = (r⁻¹ : ℝ) • p.crossingCoordinates e c z := by
    intro c
    obtain ⟨hsm, hdet⟩ := h.det_crossingCoordinates c (hP c).1
    refine exists_straightening_coordinates hψ.isOpen hψ.contMDiffOn hψ.injOn (hth (hPth c)) hsm
      ?_ (mul_pos (hψ.det_pos _ (hth (hPth c))) hdet) (hnhd c)
    simp only [crossingCoordinates, (hP c).2.1, (hP c).2.2, mul_zero]
    rfl
  choose Ψ r hr hΨ hsrc using hchart
  -- which of the forms vanish near a crossing
  have haxes : ∀ c, ∀ x ∈ (Ψ c).source,
      (x ∈ curveUnion a ↔ (Ψ c x).im = 0) ∧ (x ∈ curveUnion b ↔ (Ψ c x).re = 0) := by
    intro c x hx
    obtain ⟨z, -, ⟨hz, -, hs⟩, rfl, hval⟩ := hsrc c x hx
    rw [ha z hz, hb z hz, hval, smul_re, smul_im]
    have sA := hs p.keptForm (by simp)
    have sB := hs p.oldForm (by simp)
    have sG := hs (p.outerForm e) (by simp)
    have sK := hs (p.innerForm e) (by simp)
    have hAB : p.keptForm (P c) ≤ 0 → p.oldForm z ≠ 0 := fun hle =>
      (sB.2 (not_le.1 fun hb => (keptForm_pos hb).not_ge hle)).ne'
    have hBA : p.oldForm (P c) ≤ 0 → p.keptForm z ≠ 0 := fun hle => (sA.2 (keptForm_pos hle)).ne'
    have hKG : p.innerForm e (P c) ≤ 0 → p.outerForm e z ≠ 0 := fun hle =>
      (sG.1 (h.outerForm_neg hle)).ne
    have hGK : 0 ≤ p.outerForm e (P c) → p.innerForm e z ≠ 0 := fun hle =>
      (sK.2 (not_le.1 fun hk => (h.outerForm_neg hk).not_ge hle)).ne'
    obtain ⟨-, hl, hu⟩ := hP c
    have hr0 : (r c)⁻¹ ≠ 0 := inv_ne_zero (hr c).ne'
    obtain ⟨k, s⟩ := c
    cases k <;>
      simp only [crossingCoordinates, lowerEnds, upperEnds,
        ← show p.keptForm = roundForm _ _ from rfl, ← show p.oldForm = roundForm _ _ from rfl,
        ← show p.outerForm e = roundForm _ _ from rfl,
        ← show p.innerForm e = roundForm _ _ from rfl] at hl hu ⊢ <;>
      first
        | (have h1 := hAB hl.le
           first
             | (have h2 := hGK hu.ge
                cases s <;> simp [h1, h2, hr0])
             | (have h2 := hKG hu.le
                cases s <;> simp [h1, h2, hr0]))
        | (have h1 := hBA hl.le
           first
             | (have h2 := hGK hu.ge
                cases s <;> simp [h1, h2, hr0])
             | (have h2 := hKG hu.le
                cases s <;> simp [h1, h2, hr0]))
  refine ⟨{
    support := ψ '' p.thickened ε
    region := fun r => ψ '' p.planeRegion e r
    region_mem := fun r => ?_
    region_injective := fun r r' he => ?_
    disc := fun r => ?_
    zone := fun i => ψ '' p.planeZone ε i
    isOpen_zone := fun i => hψ.isOpen_image (p.isOpen_planeZone ε i) ((hzoneth i).trans hth)
    zone_subset := fun i => image_mono (hzoneth i)
    zone_eq := ?_
    region_subset := ?_
    exists_zone := ?_
    host := fun i => ψ '' p.planeHost e ε i
    isPreconnected_host := fun i => ?_
    host_subset := ?_
    mem_host := ?_
    crossing := fun c => ψ (P c)
    crossing_injective := fun c c' he => hPinj (hinj (hPth c) (hPth c') he)
    crossing_mem := fun c => ⟨mem_image_of_mem _ (hPth c), (ha _ (hPth c)).2 (hPzero c).1,
      (hb _ (hPth c)).2 (hPzero c).2⟩
    exists_crossing := ?_
    chart := Ψ
    straightening := hΨ
    source_subset := fun c x hx => ?_
    axes := haxes
    quarter := fun c j => coreQuarter c j
    quarter_iff := ?_ }, rfl, fun r => rfl, fun c j => rfl,
    fun c => ⟨P c, hPth c, rfl, (hP c).2.1, (hP c).2.2, (hP c).1⟩⟩
  · obtain ⟨φ⟩ := h.nonempty_homeomorph_planeRegion r
    have hR := p.isOpen_planeRegion e r
    have : PreconnectedSpace (p.planeRegion e r) := by
      have : PreconnectedSpace (ball (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_ball _ _).isPreconnected
      exact φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous
    have hc : IsPreconnected (p.planeRegion e r) := isPreconnected_iff_preconnectedSpace.2 this
    have hne : (p.planeRegion e r).Nonempty :=
      ⟨_, (φ.symm ⟨0, mem_ball_self one_pos⟩).2⟩
    refine mem_regions_of_closure_subset (hψ.isOpen_image hR ((hregth r).trans hth))
      (hc.image _ (hψ.contMDiffOn.continuousOn.mono ((hregth r).trans hth))) (hne.image _) ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact (hzero (hregth r hz)).2 (h.planeRegion_ne_zero r hz)
    · have hcK : IsCompact (closure (p.planeRegion e r)) :=
        hcompact.of_isClosed_subset isClosed_closure fun z hz => (h.closure_planeRegion r hz).1
      have hsub : closure (ψ '' p.planeRegion e r) ⊆ ψ '' closure (p.planeRegion e r) :=
        closure_minimal (image_mono subset_closure)
          (hcK.image_of_continuousOn (hψ.contMDiffOn.continuousOn.mono
            fun z hz => hth (h.closure_planeRegion r hz).1)).isClosed
      rintro _ hy
      obtain ⟨z, hz, rfl⟩ := hsub hy
      obtain ⟨hzth, hz'⟩ := h.closure_planeRegion r hz
      refine hz'.imp (mem_image_of_mem _) fun hz0 hoff => ?_
      obtain ⟨n1, n2, n3, n4⟩ := (hzero hzth).1 hoff
      tauto
  · obtain ⟨φ⟩ := h.nonempty_homeomorph_planeRegion r
    set z : ℂ := ↑(φ.symm ⟨0, mem_ball_self one_pos⟩) with hzdef
    have hz : z ∈ p.planeRegion e r := (φ.symm ⟨0, mem_ball_self one_pos⟩).2
    have hz' : ψ z ∈ ψ '' p.planeRegion e r' :=
      (Set.ext_iff.1 he (ψ z)).1 (mem_image_of_mem ψ hz)
    exact h.planeRegion_eq hz ((hmemreg (hregth r hz)).1 hz')
  · obtain ⟨φ⟩ := nonempty_homeomorph_disc_image hψ (p.isOpen_planeRegion e r)
      ((hregth r).trans hth)
    obtain ⟨φ'⟩ := h.nonempty_homeomorph_planeRegion r
    exact ⟨φ.symm.trans φ'⟩
  · rintro i i' _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    obtain rfl := hinj (hzoneth i' hw) (hzoneth i hz) hwz
    have hAB : p.oldForm w < 0 → 0 < p.keptForm w := fun hb => keptForm_pos hb.le
    rcases i with _ | _ | _ <;> rcases i' with _ | _ | _ <;> first
      | rfl
      | (simp only [planeZone, mem_ofPred_eq] at hz hw
         exfalso
         first | linarith | linarith [hAB (by linarith)])
  · rintro n _ ⟨z, hz, rfl⟩
    have hA0 : p.oldForm z ≤ 0 → 0 < p.keptForm z := keptForm_pos
    obtain ⟨hth', -⟩ := h.closure_planeRegion n (subset_closure hz)
    have hne := h.planeRegion_ne_zero n hz
    cases n
    case capA =>
      exact ⟨some true, z, ⟨h.neg_lt_keptForm (Or.inl hz.2.le), hz.1⟩, rfl⟩
    case capB =>
      exact ⟨some false, z, ⟨h.neg_lt_oldForm (Or.inl hz.2.le), hz.1⟩, rfl⟩
    case capK =>
      exact ⟨some false, z, ⟨h.neg_lt_oldForm (Or.inr hz.2.le), hz.1⟩, rfl⟩
    case stripA =>
      exact ⟨some true, z, ⟨h.neg_lt_keptForm (Or.inr hz.2.2.le), hz.1⟩, rfl⟩
    case stripK =>
      exact ⟨none, z, ⟨h.out_neg (Or.inr (Or.inl hz.2.1.le)), hz.1, hz.2.2⟩, rfl⟩
    case upper =>
      exact ⟨none, z, ⟨h.out_neg (Or.inl hz.2.1.le), hz.2.2.2.1, hz.2.2.2.2⟩, rfl⟩
    case lower =>
      exact ⟨none, z, ⟨h.out_neg (Or.inl hz.2.1.le), hz.2.2.2.1, hz.2.2.2.2⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ hzb hza
    obtain ⟨-, hcases⟩ := h.mem_planeZone ((hb z hz).1 hzb)
    rw [ha z hz] at hza
    rcases hcases with hA0 | hB0 | ⟨i, hi⟩
    exacts [absurd (Or.inl hA0) hza, absurd (Or.inr hB0) hza, ⟨i, z, hi, rfl⟩]
  · exact (h.isPreconnected_planeHost i).2.image _
      (hψ.contMDiffOn.continuousOn.mono fun z hz => hth (hzoneth i (h.planeHost_subset hz).1))
  · rintro i _ ⟨z, hz, rfl⟩
    obtain ⟨hzone, hne⟩ := h.planeHost_subset hz
    exact (hzero (hzoneth i hzone)).2 hne
  · rintro i _ ⟨z, hz, rfl⟩ hoff hn
    obtain ⟨-, -, n3, n4⟩ := (hzero (hzoneth i hz)).1 hoff
    exact mem_image_of_mem _
      (h.mem_planeHost hz ⟨n3, n4⟩ fun r hr => hn r (mem_image_of_mem _ hr))
  · rintro _ ⟨z, hz, rfl⟩ ⟨hza, hzb⟩
    exact (hPall z ((ha z hz).1 hza) ((hb z hz).1 hzb)).imp fun c hc => congrArg ψ hc
  · obtain ⟨z, -, ⟨hz, -⟩, rfl, -⟩ := hsrc c x hx
    exact mem_image_of_mem _ hz
  · intro c j n
    set q : ℂ := (1 + Complex.I) / 2 * Complex.I ^ j.val
    have h1 : (1 : ZMod 4).val = 1 := rfl
    have h2 : (2 : ZMod 4).val = 2 := rfl
    have h3 : (3 : ZMod 4).val = 3 := rfl
    have hq : q ∈ (Ψ c).target := by
      rw [(hΨ c).target_eq, mem_ball_zero_iff]
      refine (abs_lt_of_sq_lt_sq' ?_ zero_le_one).2
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        rw [Complex.sq_norm, Complex.normSq_apply] <;>
        simp [q, h1, h2, h3, pow_succ, Complex.div_ofNat_re, Complex.div_ofNat_im] <;> norm_num
    obtain ⟨z, -, ⟨hz, him, hs⟩, hx, hval⟩ := hsrc c _ ((Ψ c).map_target hq)
    rw [(Ψ c).right_inv hq] at hval
    show (Ψ c).symm q ∈ ψ '' p.planeRegion e n ↔ _
    rw [← hx, hmemreg hz]
    have hF : p.crossingCoordinates e c z = r c • q := by
      rw [hval, smul_smul, mul_inv_cancel₀ (hr c).ne', one_smul]
    refine h.mem_planeRegion_iff_of_quarter ⟨(hP c).2.1, (hP c).2.2⟩ him (hs _ (by simp))
      (hs _ (by simp)) (hs _ (by simp)) (hs _ (by simp)) j ?_ ?_ n
    all_goals
      rw [hF]
      rcases Manifold3.quarter_cases j with rfl | rfl | rfl | rfl <;>
        simp [q, h1, h2, h3, pow_succ, Complex.div_ofNat_re, Complex.div_ofNat_im, hr c]

end PantsShape.IsPictureSmall

end FloerAnalysis.HS

end
