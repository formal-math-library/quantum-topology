/-
The constant disc at a generator is regular for every family of nearly symmetric paths.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ConstantChart
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.NormalForm
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Diagram
import Canon.Lemmas.FloerAnalysis.TR.LinearisationOperator
import Canon.Lemmas.FloerAnalysis.TR.TurnedBijective

/-!
# The constant disc at a generator is regular

At a generator there are coordinates in which the tori are the real and the imaginary vectors and
the standard form tames every nearly symmetric path at the centre.  In the turned chart they give
along the constant strip, the linearisation of the equation of a family of paths at the zero
section is `∂_s + K ∂_t - i π / 2` with turned tame structures `K`, hence bijective.

## Main results

* `FloerAnalysis.Continuation.exists_tamedCoordinates`: the coordinates.
* `FloerAnalysis.Continuation.isRegularZero_turnedChart`: the linearisation is bijective.
* `FloerAnalysis.Continuation.exists_constantChart`: the chart, with a bijective linearisation.
* `FloerAnalysis.Continuation.isRegularMember_const`: the constant disc is regular.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients
  FloerAnalysis.TorusChart

noncomputable section

namespace FloerAnalysis.Continuation

open TR

/-- At a generator there are coordinates in which the tori are the real and the imaginary vectors
and in which the standard form tames every path of the data at the centre. -/
theorem exists_tamedCoordinates {D : PointedDiagram} (A : NearlySymmetricData D) (x : D.Generator)
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) :
    ∃ G : OpenPartialHomeomorph (Fin D.d → ℂ) (Fin D.d → ℂ),
      (0 : Fin D.d → ℂ) ∈ G.source ∧ G 0 = extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1 x.1 ∧
      G.target ⊆ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1).target ∧
      ContDiffOn ℝ ∞ G G.source ∧ ContDiffOn ℝ ∞ G.symm G.target ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1).symm (G z) ∈
        torus (range ∘ D.lower) ↔ coordIm D.d z = 0) ∧
      (∀ z ∈ G.source, (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x.1).symm (G z) ∈
        torus (range ∘ D.upper) ↔ coordRe D.d z = 0) ∧
      ∀ J, A.IsPath J → ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin D.d → ℂ, v ≠ 0 →
        0 < standardForm D.d v (changeCoords (coefficients J x.1) G (s, 0) v) := by
  obtain ⟨G₀, form, h0, hG0, hGt, hG, hG', hα, hβ, hself, hfa, hfb, htame⟩ :=
    exists_generatorCoordinates (isCurveFamily D.lower_isSmoothEmbedding D.lower_disjoint)
      (isCurveFamily D.upper_isSmoothEmbedding D.upper_disjoint)
      (fun k => (circle_facts (D.lower_isSmoothEmbedding k)).2.1)
      (fun k => (circle_facts (D.upper_isSmoothEmbedding k)).2.1) D.transverse (metric_smul_I A)
      x.2.1 x.2.2 (notMem_nearDiagonal A (Or.inl x.2.1))
  have hskew : ∀ v w, form v w = -form w v := fun v w => by
    have h := hself (v + w)
    simp only [map_add, add_apply, hself v, hself w] at h
    linarith
  have hnd : ∀ w, w ≠ 0 → ∃ v, form v w ≠ 0 := fun w hw =>
    ⟨changeCoords (coefficients J₀ x.1) G₀ (0, 0) w, fun h => by
      have h' := htame J₀ hJ₀ 0 (left_mem_Icc.2 zero_le_one) w hw
      rw [hskew, h, neg_zero] at h'
      exact lt_irrefl _ h'⟩
  obtain ⟨P, hPa, hPb, hPf⟩ := exists_normalForm hskew hfa hfb hnd
  set G := P.toHomeomorph.toOpenPartialHomeomorph.trans G₀
  have hsrc : ∀ z, z ∈ G.source ↔ P z ∈ G₀.source := fun z => by simp [G]
  have htgt : ∀ z ∈ G.target, z ∈ G₀.target := fun z hz => hz.1
  have happ : ∀ z, G z = G₀ (P z) := fun z => rfl
  have hsymm : ∀ z, G.symm z = P.symm (G₀.symm z) := fun z => rfl
  refine ⟨G, (hsrc 0).2 (by simpa using h0), by simp [happ, hG0],
    fun y hy => hGt (htgt y hy),
    (hG.comp P.contDiff.contDiffOn fun z hz => (hsrc z).1 hz).congr fun z _ => happ z,
    (P.symm.contDiff.comp_contDiffOn (hG'.mono htgt)).congr fun z _ => hsymm z,
    fun z hz => (happ z) ▸ (hα _ ((hsrc z).1 hz)).trans (hPa z),
    fun z hz => (happ z) ▸ (hβ _ ((hsrc z).1 hz)).trans (hPb z), fun J hJ s hs v hv => ?_⟩
  have h0' : P 0 ∈ G₀.source := by simpa using h0
  have hd : fderiv ℝ G 0 = (fderiv ℝ G₀ 0).comp (P : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) := by
    rw [show (G : (Fin D.d → ℂ) → (Fin D.d → ℂ)) = G₀ ∘ P from funext happ]
    have h := ((hG.contDiffAt (G₀.open_source.mem_nhds h0')).differentiableAt
      (by simp)).hasFDerivAt.comp (0 : Fin D.d → ℂ) (P.hasFDerivAt (x := 0))
    rw [map_zero] at h
    exact h.fderiv
  have hd' : fderiv ℝ G.symm (G 0) =
      (P.symm : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)).comp (fderiv ℝ G₀.symm (G₀ 0)) := by
    rw [show (G.symm : (Fin D.d → ℂ) → (Fin D.d → ℂ)) = P.symm ∘ G₀.symm from funext hsymm,
      happ, map_zero]
    exact (P.symm.hasFDerivAt.comp (G₀ 0) ((hG'.contDiffAt
      (G₀.open_target.mem_nhds (G₀.map_source h0))).differentiableAt
      (by simp)).hasFDerivAt).fderiv
  have he : changeCoords (coefficients J x.1) G (s, 0) v =
      P.symm (changeCoords (coefficients J x.1) G₀ (s, 0) (P v)) := by
    simp only [changeCoords, ContinuousLinearMap.comp_apply]
    rw [hd, hd']
    simp only [ContinuousLinearMap.comp_apply, happ, map_zero, ContinuousLinearEquiv.coe_coe]
  rw [he, ← hPf, P.apply_symm_apply]
  exact htame J hJ s hs _ fun h => hv (P.map_eq_zero_iff.1 h)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {x : X} {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  (h0 : (0 : Fin d → ℂ) ∈ G.source)
  (hGt : G.target ⊆ (extChartAt 𝓘(ℝ, Fin d → ℂ) x).target)
  (hG : ContDiffOn ℝ ∞ G G.source) (hG' : ContDiffOn ℝ ∞ G.symm G.target)

include h0 hGt hG hG' in
/-- At the zero section of the turned chart the coefficients of the linearised equation are the
turned structures and the diagonal term, and the equation holds. -/
theorem turnedChart_linearisation {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ × ℝ) :
    familyZero (turnedChart x G) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, 0) = 0 ∧
      linZero (familyLead (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (0, (0 : StripSections d p)) (fun _ => 0) q =
        CR.diagTerm (fun k _ => halfAngles d k) (0, 0) ∧
      ∀ v, Complex.I • endRotation (halfAngles d) q.1
          (familyLead (turnedChart x G) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, 0) v) =
        changeCoords (coefficients (K q.2) x) G (q.1, 0)
          (Complex.I • endRotation (halfAngles d) q.1 v) := by
  have hz : quarterTurn d q.1 0 ∈ G.source := by simpa using h0
  obtain ⟨hB, hA⟩ := turnedChart_coefficients hGt hG hG' (J := K q.2)
    (q := (q, (0 : Fin d → ℂ))) hz
  have hev : familyZero (turnedChart x G) (fun _ : EuclideanSpace ℝ (Fin 0) => K) q =ᶠ[
      𝓝 ((0 : EuclideanSpace ℝ (Fin 0)), (0 : Fin d → ℂ))] fun z =>
        ((CR.diagTerm (fun k _ => halfAngles d k) (0, 0)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 0)) (Fin d → ℂ))) z := by
    filter_upwards [((G.open_source.preimage (quarterTurn d q.1).continuous).preimage
      continuous_snd).mem_nhds (x := ((0 : EuclideanSpace ℝ (Fin 0)), (0 : Fin d → ℂ))) hz]
      with z hz'
    exact (turnedChart_coefficients hGt hG hG' (J := K q.2) (q := (q, z.2)) hz').1
  refine ⟨hB.trans (map_zero _), ?_, fun v => ?_⟩
  · have hd := hev.fderiv_eq.trans (ContinuousLinearMap.fderiv _)
    ext1 v
    simp only [linZero, map_zero, Pi.zero_apply, hd, ContinuousLinearMap.zero_comp, zero_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ContinuousLinearMap.coe_snd']
  · have h := hA v
    simp only [map_zero] at h
    exact h

/-- The standard form vanishes on the real vectors and on their rotations at time one. -/
theorem standardForm_real (v w : Fin d → ℂ) (hv : ∀ k, (v k).im = 0) (hw : ∀ k, (w k).im = 0) :
    standardForm d v w = 0 ∧
      standardForm d (endRotation (halfAngles d) 1 v) (endRotation (halfAngles d) 1 w) = 0 := by
  have he : ∀ u : Fin d → ℂ, (∀ k, (u k).im = 0) →
      coordRe d (endRotation (halfAngles d) 1 u) = 0 := fun u hu =>
    coordRe_eq_zero_iff.2 fun k => by
      have h1 := congrArg Complex.im (congrFun (quarterTurn_edges u).2 k)
      simp only [quarterTurn, ContinuousLinearMap.comp_apply, Gauge.mulI_apply, Pi.smul_apply,
        smul_eq_mul, Complex.I_mul_im] at h1
      rw [h1, hu k]
  exact ⟨standardForm_eq_zero (Or.inl ⟨coordIm_eq_zero_iff.2 hv, coordIm_eq_zero_iff.2 hw⟩),
    standardForm_eq_zero (Or.inr ⟨he v hv, he w hw⟩)⟩

include h0 hGt hG hG' in
/-- Where the standard form tames a family of paths in the coordinates `G`, its linearised
equation at the zero section of the turned chart is bijective. -/
theorem isRegularZero_turnedChart {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {ρ R : ℝ} (hR : 0 ≤ R)
    (hab : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ R
      (familyLead (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (htame : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 →
      0 < standardForm d v (changeCoords (coefficients (K t) x) G (s, 0) v)) :
    IsRegularZero (familyLead (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (0, (0 : StripSections d p)) ∧
      Function.Bijective (fderiv ℝ (fun ξ : StripSections d p =>
        stripMap (familyLead (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (familyZero (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ)) 0) := by
  set a := familyLead (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K
  set b := familyZero (turnedChart x G) fun _ : EuclideanSpace ℝ (Fin 0) => K
  have hlin := turnedChart_linearisation (K := K) (p := p) h0 hGt hG hG'
  have hjet : ⇑(CR.jet (0 : StripSections d p)) =ᵐ[volume.restrict strip] 0 :=
    Lp.coeFn_zero _ _ _
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : StripSections d p)) ∈
      stripDomain univ ρ := ⟨trivial, 0, hab.radius_pos, fun q => by simp⟩
  have hcomp : fderiv ℝ (fun ξ : StripSections d p => stripMap a b (0, ξ)) 0 =
      (fderiv ℝ (stripMap a b) (0, (0 : StripSections d p))).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (StripSections d p)) :=
    ((((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' hab.isOpen ρ).mem_nhds hdom)).differentiableAt
      (by simp)).hasFDerivAt.comp (0 : StripSections d p)
      (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin 0)) 0)).fderiv
  set K' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fun q => a q (0, 0)
  have hmem : ((0 : EuclideanSpace ℝ (Fin 0)), (0 : Fin d → ℂ)) ∈
      (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ ball (0 : Fin d → ℂ) ρ :=
    ⟨trivial, mem_ball_self hab.radius_pos⟩
  have hKs : ContDiffOn ℝ ∞ K' (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hab.contDiffOn_lead.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun q hq => ⟨hq, hmem⟩
  have hturn : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v, v ≠ 0 →
      0 < standardForm d (endRotation (halfAngles d) q.1 v)
        (endRotation (halfAngles d) q.1 (K' q v)) := fun q hq v hv => by
    rw [← standardForm_smul_I]
    simp only [K', a, (hlin q).2.2 v]
    refine htame q.2 q.1 hq.1 _ fun he => hv ?_
    rw [← endRotation_neg_apply (halfAngles d) q.1 v,
      (smul_eq_zero.1 he).resolve_left Complex.I_ne_zero, map_zero]
  have hbij := bijective_linOperator_of_turned (p := p) standardForm_skew standardForm_smul_I
    (fun v hv => standardForm_pos hv) standardForm_real hKs
    (fun q hq v => hab.sq_lead q hq _ hmem v) hturn hp hp' halfAngles_ne hR
    (fun s hs t ht => (hab.static_pos s hs t ht _ hmem).1)
    fun s hs t ht => (hab.static_neg s hs t ht _ hmem).1
  have hlo : (fderiv ℝ (stripMap a b) (0, (0 : StripSections d p))).comp
      (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 0)) (StripSections d p)) =
      linOperator K' fun _ => CR.diagTerm (fun k _ => halfAngles d k) (0, 0) := by
    rw [fderiv_stripMap_comp_inr hab hp hp' hdom (ζ := fun _ => 0) continuousOn_const
      (fun ε hε => ⟨0, fun _ _ _ => by simpa using hε.le⟩) (by
        filter_upwards [hjet] with q hq
        rw [hq]
        rfl)]
    congr 1
    · funext q
      simp [linLead, K']
    · exact funext fun q => (hlin q).2.1
  refine ⟨⟨Lp.ext ?_, hlo ▸ hbij.2⟩, hcomp.trans hlo ▸ hbij⟩
  filter_upwards [stripMap_ae hp hp' hab hdom, hjet,
    Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict strip)] with q h₁ h₂ h₃
  rw [h₁, h₃, h₂]
  simp [jetExpr, b, (hlin q).1]

/-- A joining family, as a family with parameters that ignores them, is smooth. -/
theorem contDiffOn_coefficients_const {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (h : IsPathJoining K J₀ J₁ T) (U : Set P)
    (x₀ : X) :
    ContDiffOn ℝ ∞ (fun q : (P × ℝ) × (ℝ × (Fin d → ℂ)) => coefficients (K q.1.2) x₀ q.2)
      ((U ×ˢ univ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)) :=
  (h.contDiffOn x₀).comp (f := fun q : (P × ℝ) × (ℝ × (Fin d → ℂ)) => (q.1.2, q.2))
    ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    fun _ hq => ⟨mem_univ _, hq.2⟩

variable {D : PointedDiagram} (A : NearlySymmetricData D)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {T : ℝ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The chart along the constant strip at a generator.** The constant disc is its zero section,
where the equation of a family of paths holds and has a bijective linearisation. -/
theorem exists_constantChart (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (x : D.Generator) :
    ∃ Φ Ψ V W ρ R, IsDiscChart (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
        Φ Ψ V W ρ R ∧
      IsSectionOf Φ ρ (0 : StripSections D.d p) (ContinuousMap.const _ x.1) ∧
      IsRegularZero (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, (0 : StripSections D.d p)) ∧
      Function.Bijective (fderiv ℝ (fun ξ : StripSections D.d p =>
        stripMap (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
          (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) (0, ξ)) 0) := by
  obtain ⟨G, h0, hG0, hGt, hG, hG', hα, hβ, htame⟩ := exists_tamedCoordinates A x (hK 0)
  obtain ⟨Ψ, V, W, ρ, hchart, -, hzero⟩ :=
    exists_isDiscChart_turnedChart h0 hG0 hGt hG hG' hα hβ
  refine ⟨_, Ψ, V, W, ρ, 0, hchart, ⟨⟨0, hchart.radius_pos, fun q => by simp⟩,
    fun q _ => ?_⟩, ?_⟩
  · simp [stripForm, diskExtension, hzero]
  have hab := isStripCoeff_family hchart (T := T) (U := (univ : Set (EuclideanSpace ℝ (Fin 0))))
    isOpen_univ (fun _ => K) (fun _ _ t => h.isPath t)
    (contDiffOn_coefficients_const h univ)
    (fun _ _ t ht => (h.eq_top t ht).trans (h.eq_top T le_rfl).symm)
    (fun _ _ t ht => (h.eq_bot t ht).trans (h.eq_bot (-T) le_rfl).symm)
    (fun _ _ t _ hz => exists_straightening_upper A (hK t) hz)
    fun _ _ t _ hz => exists_straightening_lower A (hK t) hz
  exact isRegularZero_turnedChart h0 hGt hG hG' hp hp'
    (le_trans (zero_le_one.trans (zero_add (1 : ℝ)).ge) (le_max_left (0 + 1) T)) hab
    fun t => htame (K t) (hK t)

/-- **The constant disc at a generator is regular** for every family of nearly symmetric paths
that joins two paths. -/
theorem isRegularMember_const (hp : 2 < p) (hp' : p ≠ ⊤) (h : IsPathJoining K J₀ J₁ T)
    (hK : ∀ t, A.IsPath (K t)) (x : D.Generator) :
    IsRegularMember p K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1
      (ContinuousMap.const _ x.1) := by
  obtain ⟨Φ, Ψ, V, W, ρ, R, hchart, hsec, hzero, -⟩ := exists_constantChart A hp hp' h hK x
  exact ⟨Φ, Ψ, V, W, ρ, R, hchart, 0, hsec, hzero⟩

end FloerAnalysis.Continuation
