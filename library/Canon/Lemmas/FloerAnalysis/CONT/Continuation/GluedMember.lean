/-
Discs of a joining family from zeros of a spliced equation.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Setting
import Canon.Lemmas.FloerAnalysis.CPT.StripPath
import Canon.Lemmas.FloerAnalysis.GLUA.InteriorSmooth
import Canon.Lemmas.FloerAnalysis.GLUA.Spliced
import Canon.Lemmas.FloerAnalysis.GLUB.ChartTranslation
import Canon.Lemmas.FloerAnalysis.GLUB.GluedClass
import Canon.Lemmas.FloerAnalysis.GLUB.SectionOfZero
import Canon.Lemmas.FloerAnalysis.TR.ChartStripCoeff
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.FloerAnalysis.TR.ZeroRegular

/-!
# The disc of a spliced zero

A disc of `J₀` followed by a disc of a family `K` that joins `J₀` to `J₁`, spliced at a long neck
`T`, lives in the glued chart, and there the spliced equation is that of the family `K` moved on
by `T`: on the part of the first disc the moved family is `J₀`.  So a zero of the spliced equation
with small values is, moved back, a disc of `K` in the juxtaposition of the two classes, and
conversely.  The same holds for a disc of `K` followed by one of `J₁`, with `T` replaced by `-T`;
both are cases of a family that, moved by `τ`, restricts to given families on the two sides.

## Main definitions

* `FloerAnalysis.Continuation.IsFamilyCoefficients c Φ L r`: `c` are the coefficients of the
  family `L` in the chart on the ball of radius `r`.

## Main results

* `FloerAnalysis.Continuation.isFamilyCoefficients_splice`: the spliced coefficients.
* `FloerAnalysis.Continuation.translate_mem_discs`: translated discs solve the moved equation.
* `FloerAnalysis.Continuation.exists_disc_of_spliced_zero`: the disc of a spliced zero.
* `FloerAnalysis.Continuation.exists_spliced_zero_of_disc`: the zero of a disc.
-/

open Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

open HeegaardFloer (strip realVectors diskExtension EndomorphismPath IsAlmostComplexPath
  IsWhitneyDisk WhitneyClass)
open HeegaardFloer.PathCoefficients (coefficients)

noncomputable section

namespace FloerAnalysis.Continuation

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T₀ : ℝ}
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- Moved in time, a joining family joins the same paths. -/
theorem IsPathJoining.comp_add (h : IsPathJoining K J₀ J₁ T₀) (τ : ℝ) :
    IsPathJoining (fun t => K (t + τ)) J₀ J₁ (T₀ + |τ|) where
  isPath _ := h.isPath _
  eq_bot _ ht := h.eq_bot _ (by linarith [le_abs_self τ])
  eq_top _ ht := h.eq_top _ (by linarith [neg_abs_le τ])
  contDiffOn x₀ := (h.contDiffOn x₀).comp
    ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contDiffOn
    fun _ ha => ⟨mem_univ _, ha.2⟩

omit [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The strip form of a translate is the translated strip form. -/
theorem stripForm_translate (τ : ℝ) (u : C(closedBall (0 : ℂ) 1, X)) {p : ℝ × ℝ}
    (hp : p ∈ strip) : stripForm (translate τ u) p = stripForm u (p.1, p.2 + τ) := by
  have h := DFunLike.congr_fun (StripPath.stripArc_comp_diskShift u τ p.2) ⟨p.1, hp.1⟩
  rwa [StripPath.stripArc_eq_stripForm, StripPath.stripArc_eq_stripForm] at h

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivative of a translated map. -/
theorem flatDeriv_comp_add {f : ℝ × ℝ → X} {p c : ℝ × ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) f (p + c)) (w : ℝ × ℝ) :
    (GLUB.flatDeriv (fun q => f (q + c)) p w : E) = GLUB.flatDeriv f (p + c) w := by
  have hg : HasFDerivAt (fun q : ℝ × ℝ => q + c) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p :=
    (hasFDerivAt_id p).add_const c
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := 𝓘(ℝ, E)) p hf
    hg.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hg.fderiv] at h
  exact ContinuousLinearMap.ext_iff.1 h w

/-- **Translated discs solve the moved equation**, in the same class. -/
theorem translate_mem_discs (h : IsPathJoining K J₀ J₁ T₀) {u : C(closedBall (0 : ℂ) 1, X)}
    (hu : u ∈ discs K Tα Tβ x y φ) (τ : ℝ) :
    translate τ u ∈ discs (fun t => K (t + τ)) Tα Tβ x y φ := by
  obtain ⟨hw, hφ, hsm, heq⟩ := (mem_discs_iff h).1 hu
  set c : ℝ × ℝ := (0, τ)
  have hmem : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), q + c ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun q hq => ⟨by simpa [c] using hq.1, mem_univ _⟩
  have hev : ∀ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      stripForm (translate τ u) =ᶠ[𝓝 q] fun q => stripForm u (q + c) := fun q hq =>
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq) fun r hr =>
      (stripForm_translate τ u ⟨Ioo_subset_Icc_self hr.1, mem_univ _⟩).trans
        (congrArg _ (Prod.ext (add_zero _).symm rfl))
  refine (mem_discs_iff (h.comp_add τ)).2 ⟨hw.comp_diskTranslation (abs_shiftParam_lt τ),
    (hw.whitneyClass_mk_comp_diskTranslation (abs_shiftParam_lt τ)).trans hφ, fun q hq => ?_,
    fun p hp => ?_⟩
  · exact (((hsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hmem q hq))).comp q
      (contDiff_id.add contDiff_const).contMDiff.contMDiffAt).congr_of_eventuallyEq
        (hev q hq)).contMDiffWithinAt
  · have hpU : p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := ⟨hp, mem_univ _⟩
    have hd := (hsm.contMDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (hmem p hpU))).mdifferentiableAt (by simp)
    have he := heq (p + c) (hmem p hpU).1
    simp only [GLUB.flatDeriv] at he ⊢
    rw [(hev p hpU).mfderiv_eq, (hev p hpU).eq_of_nhds]
    have h1 := flatDeriv_comp_add (E := E) hd
    simp only [GLUB.flatDeriv] at h1
    rw [h1, h1]
    simpa [c] using he

end Translation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y z : X} {p : ℝ≥0∞}
  {K L₁ L₂ : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T₀ : ℝ}
  {Φ Φ₁ Φ₂ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ Ψ₁ Ψ₂ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V V₁ V₂ : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W W₁ W₂ : Set ((ℝ × ℝ) × X)} {ρ R T r τ : ℝ}
  {c c₁ c₂ : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ)}

/-- `c` are, on the strip and the ball of radius `r`, the coefficients in the chart family `Φ` of
the equation of the family of paths `L`. -/
structure IsFamilyCoefficients
    (c : GLUB.Coefficients (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))) p (Fin d → ℂ))
    (Φ : (ℝ × ℝ) × (Fin d → ℂ) → X) (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (r : ℝ) :
    Prop where
  /-- The ball. -/
  radius_eq : c.radius = r
  /-- The coefficient of `∂ξ/∂t`. -/
  a_eq : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
    c.a q v = GLUB.chartA Φ (L q.2) (q, v)
  /-- The term of order zero. -/
  b_eq : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
    c.b q v = GLUB.chartB Φ (L q.2) (q, v)

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The spliced coefficients** are those of the moved family in the glued chart, if the moved
family is the first family before time zero and the second after it. -/
theorem isFamilyCoefficients_splice
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hT : R < T) (hr : r < ρ)
    (hc₁ : IsFamilyCoefficients c₁ Φ₁ L₁ r) (hc₂ : IsFamilyCoefficients c₂ Φ₂ L₂ r)
    (h₁ : ∀ t ≤ 0, K (t + τ) = L₁ (t + T)) (h₂ : ∀ t, 0 < t → K (t + τ) = L₂ (t - T)) :
    IsFamilyCoefficients (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T)
      (GLUB.glueTime T Φ₁ Φ₂) (fun t => K (t + τ)) r := by
  have key : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ v ∈ closedBall (0 : Fin d → ℂ) r,
      GLUA.splicedField c₁.a c₂.a T q v =
          GLUB.chartA (GLUB.glueTime T Φ₁ Φ₂) (K (q.2 + τ)) (q, v) ∧
        GLUA.splicedField c₁.b c₂.b T q v =
          GLUB.chartB (GLUB.glueTime T Φ₁ Φ₂) (K (q.2 + τ)) (q, v) := by
    intro q hq v hv
    obtain ⟨ea, eb⟩ := h.coefficients_glue (K (q.2 + τ))
      ((h.isDiscChart_glue hT).subset_source
        (mk_mem_prod (show q ∈ strip from hq) (closedBall_subset_ball hr hv)))
    rw [ea, eb]
    have hsh : ∀ a : ℝ, GLUA.timeShift a q = q + (0, a) := fun a => Prod.ext (add_zero _).symm rfl
    have hst : ∀ a : ℝ, GLUA.timeShift a q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun a =>
      ⟨hq.1, mem_univ _⟩
    unfold GLUA.splicedField GLUB.glueTime
    split_ifs with h0
    · rw [hc₁.a_eq _ (hst T) v hv, hc₁.b_eq _ (hst T) v hv, h₁ _ h0, hsh]
      exact ⟨rfl, rfl⟩
    · rw [hc₂.a_eq _ (hst (-T)) v hv, hc₂.b_eq _ (hst (-T)) v hv, h₂ _ (not_le.1 h0), hsh]
      exact ⟨rfl, rfl⟩
  exact ⟨by simp [GLUA.spliceCoefficients, hc₁.radius_eq, hc₂.radius_eq],
    fun q hq v hv => (key q hq v hv).1, fun q hq v hv => (key q hq v hv).2⟩

variable [Fact (1 ≤ p)] {Kj : ℝ}
  {hW : GLUA.IsJetSpace (TR.StripSections d p) GLUA.isTimeInvariant_strip Kj}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- With the coefficients of a family the quasilinear map is the equation of the family. -/
theorem IsFamilyCoefficients.op_eq_equation (hc : IsFamilyCoefficients c Φ K r)
    {ξ : TR.StripSections d p} (hin : c.InBall hW.jets ξ) :
    c.op hW.jets ξ = equation Φ K ξ := by
  have heq : c.opFun hW.jets ξ =ᵐ[volume.restrict strip] fun q =>
      TR.jetExpr (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
        (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, CR.jet ξ q) := by
    filter_upwards [hW.coeFn_jets ξ, hin, ae_restrict_mem CR.measurableSet_strip]
      with q hj hb hq
    rw [hc.radius_eq, hj.1] at hb
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, TR.jetExpr, familyLead, familyZero,
      TR.chartLead, TR.chartZero, hj.1, hj.2.1, hj.2.2, hc.a_eq q hq _ hb, hc.b_eq q hq _ hb]
  have hm := (c.memLp_opFun hW.jets hin).ae_eq heq
  refine Lp.ext ((c.coeFn_op hW.jets hin).trans (heq.trans ?_))
  rw [equation, TR.stripMap, dif_pos hm]
  exact hm.coeFn_toLp.symm

/-- A zero with small values of the equation of a joining family in a chart is a disc of the
family. -/
theorem exists_disc_of_family_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hK : IsPathJoining K J₀ J₁ T₀) (hD : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hc : IsFamilyCoefficients c Φ K r) (hr : r < ρ)
    {ξ : TR.StripSections d p} (hsup : ∀ q, ‖CR.rep ξ q‖ ≤ r) (hzero : c.op hW.jets ξ = 0) :
    ∃ w : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u},
      w.1 ∈ discs K Tα Tβ x y (Quot.mk _ w) ∧
        ∀ q ∈ strip, stripForm w.1 q = Φ (q, CR.rep ξ q) := by
  set f := CR.rep ξ
  set U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hUS : U ⊆ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := prod_mono Ioo_subset_Icc_self subset_rfl
  have hsec : GLUB.IsBallSection ρ f := TR.isBallSection_rep hp hp' ⟨r, hr, hsup⟩
  obtain ⟨u, hu, hform⟩ := GLUB.exists_whitneyDisk_of_isBallSection hD hx hy hsec
  have hfV : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (q, f q) ∈ V := fun q hq =>
    hD.subset_source (mk_mem_prod (show q ∈ strip from hq) (hsec.mem_ball q hq))
  set O : Set ((ℝ × ℝ) × (Fin d → ℂ)) := V ∩ U ×ˢ univ
  have hι : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, (q.1.2, q.2)) :=
    contDiff_fst.prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
  obtain ⟨ha', hb'⟩ := TR.contDiffOn_chartLead_and_chartZero (P := ℝ) (U := univ)
    hD.isOpen_source hD.contMDiffOn hD.isInvertible K hK.contDiffOn
    (S := {q | q.1.1 ∈ Icc (0 : ℝ) 1 ∧ (q.1, q.2.2) ∈ V}) fun q hq => ⟨hq.1, mem_univ _, hq.2⟩
  have hmaps : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => (q.1, (q.1.2, q.2))) O
      {q | q.1.1 ∈ Icc (0 : ℝ) 1 ∧ (q.1, q.2.2) ∈ V} := fun q hq =>
    ⟨Ioo_subset_Icc_self hq.2.1.1, hq.1⟩
  have ha : ContDiffOn ℝ ∞ (fun q => GLUB.chartA Φ (K q.1.2) q) O :=
    (ha'.comp hι.contDiffOn hmaps).congr fun q _ => by
      simp only [Function.comp_apply, TR.chartLead, Prod.mk.eta]
  have hb : ContDiffOn ℝ ∞ (fun q => GLUB.chartB Φ (K q.1.2) q) O :=
    (hb'.comp hι.contDiffOn hmaps).congr fun q _ => by
      simp only [Function.comp_apply, TR.chartZero, Prod.mk.eta]
  have hμ : (volume : Measure (ℝ × ℝ)).restrict U ≤
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := Measure.restrict_mono_set _ hUS
  have hmem := Lp.memLp (CR.jet ξ)
  have heq : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)).restrict U, (CR.jet ξ q).2.1 +
      GLUB.chartA Φ (K q.2) (q, f q) ((CR.jet ξ q).2.2) =
        -GLUB.chartB Φ (K q.2) (q, f q) := by
    have hin : c.InBall hW.jets ξ := by
      filter_upwards [hW.coeFn_jets ξ, CR.rep_ae_eq ξ] with q h h'
      rw [mem_closedBall_zero_iff, h.1, hc.radius_eq]
      exact (congrArg norm h').trans_le (hsup q)
    refine ae_mono hμ ?_
    filter_upwards [c.coeFn_op hW.jets hin,
      Lp.coeFn_zero (Fin d → ℂ) p (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ))),
      hW.coeFn_jets ξ, CR.rep_ae_eq ξ, ae_restrict_mem CR.measurableSet_strip]
      with q h h0 hj h' hq
    rw [hzero, h0] at h
    obtain ⟨h1, h2, h3⟩ := hj
    have hball : f q ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_zero_iff.2 (hsup q)
    have hv : ((ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) p
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)))) q).1 = f q := h'
    simp only [GLUB.Coefficients.opFun, GLUB.quasilinear, h1, h2, h3, hv, hc.a_eq q hq _ hball,
      hc.b_eq q hq _ hball, Pi.zero_apply] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have hproj : ∀ (P : (Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ) →L[ℝ] Fin d → ℂ) (L : Set (ℝ × ℝ)),
      L ⊆ U → MemLp (fun q => P (CR.jet ξ q)) p (volume.restrict L) := fun P L hL =>
    (P.comp_memLp' hmem).mono_measure (Measure.restrict_mono_set _ (hL.trans hUS))
  obtain ⟨hsm, hde⟩ := contDiffOn_of_weak_quasilinear hp hp' hU
    (hD.isOpen_source.inter (hU.prod isOpen_univ) : IsOpen O) ha hb.neg
    (fun q hq v => GLUB.chartA_chartA (hK.isPath q.1.2).1 (Ioo_subset_Icc_self hq.2.1.1)
      (hD.isInvertible _ hq.1) v)
    ((CR.continuousOn_rep ξ).mono hUS) (fun q hq => ⟨hfV q (hUS hq), hq, mem_univ _⟩)
    (fun L hL _ => hproj ((ContinuousLinearMap.fst ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))) L hL)
    (fun L hL _ => hproj ((ContinuousLinearMap.snd ℝ (Fin d → ℂ) (Fin d → ℂ)).comp
      (ContinuousLinearMap.snd ℝ (Fin d → ℂ) ((Fin d → ℂ) × (Fin d → ℂ)))) L hL)
    (GLUB.hasWeakPartial_openStrip (ξ.2.1.1.congr (CR.rep_ae_eq ξ) ae_eq_rfl))
    (GLUB.hasWeakPartial_openStrip (ξ.2.1.2.congr (CR.rep_ae_eq ξ) ae_eq_rfl)) heq
  have hΦat : ∀ q ∈ U, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ Φ (q, f q) :=
    fun q hq => hD.contMDiffOn.contMDiffAt (hD.isOpen_source.mem_nhds (hfV q (hUS hq)))
  have hev : ∀ q ∈ U, stripForm u =ᶠ[𝓝 q] fun q => Φ (q, f q) := fun q hq =>
    mem_of_superset (hU.mem_nhds hq) fun r hr => hform r (hUS hr)
  refine ⟨⟨u, hu⟩, (mem_discs_iff hK).2 ⟨hu, rfl, fun q hq => ?_, fun q hq => ?_⟩, hform⟩
  · exact (((hΦat q hq).comp q (contDiffAt_id.prodMk
      ((hsm.contDiffAt (hU.mem_nhds hq)))).contMDiffAt).congr_of_eventuallyEq
        (hev q hq)).contMDiffWithinAt
  · have hqU : q ∈ U := ⟨hq, mem_univ _⟩
    have h := (GLUB.equation_iff_chart_equation (J := K q.2)
      ((hΦat q hqU).mdifferentiableAt (by simp))
      ((hsm.contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp))
      (hD.isInvertible _ (hfV q (hUS hqU)))).2 (by rw [hde q hqU, neg_add_cancel])
    simp only [GLUB.flatDeriv] at h ⊢
    rw [(hev q hqU).mfderiv_eq, (hev q hqU).eq_of_nhds]
    exact h

/-- **The disc of a spliced zero.**  For joined charts along discs `u₁` from `x` to `y` and `u₂`
from `y` to `z`, a zero of the spliced equation with small values is, moved by `τ`, a disc of `K`
in the juxtaposition of the classes of `u₁` and `u₂`. -/
theorem exists_disc_of_spliced_zero (hp : 2 < p) (hp' : p ≠ ⊤)
    (hK : IsPathJoining K J₀ J₁ T₀)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hT : R < T) (hr : r < ρ)
    (hc₁ : IsFamilyCoefficients c₁ Φ₁ L₁ r) (hc₂ : IsFamilyCoefficients c₂ Φ₂ L₂ r)
    (h₁ : ∀ t ≤ 0, K (t + τ) = L₁ (t + T)) (h₂ : ∀ t, 0 < t → K (t + τ) = L₂ (t - T))
    (hx : x ∈ Tα ∩ Tβ) (hy : y ∈ Tα ∩ Tβ) (hz : z ∈ Tα ∩ Tβ)
    {u₁ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ x y u}}
    {u₂ : {u : C(closedBall (0 : ℂ) 1, X) // IsWhitneyDisk Tα Tβ y z u}}
    {ξ₁ ξ₂ : ℝ × ℝ → Fin d → ℂ} (hξ₁ : GLUB.IsBallSection ρ ξ₁) (hξ₂ : GLUB.IsBallSection ρ ξ₂)
    (hu₁ : ∀ q ∈ strip, stripForm u₁.1 q = Φ₁ (q, ξ₁ q))
    (hu₂ : ∀ q ∈ strip, stripForm u₂.1 q = Φ₂ (q, ξ₂ q))
    {ξ : TR.StripSections d p} (hsup : ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hzero : (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T).op hW.jets ξ = 0) :
    ∃ v ∈ discs K Tα Tβ x z (juxtapose (Quot.mk _ u₁) (Quot.mk _ u₂)), ∀ q ∈ strip,
      stripForm v q =
        GLUB.glueTime T Φ₁ Φ₂ ((q.1, q.2 - τ), CR.rep ξ (q.1, q.2 - τ)) := by
  obtain ⟨w, hw, hform⟩ := exists_disc_of_family_zero hp hp' (hK.comp_add τ)
    (h.isDiscChart_glue hT) hx hz (isFamilyCoefficients_splice h hT hr hc₁ hc₂ h₁ h₂) hr hsup
    hzero
  have hclass := h.mk_eq_juxtapose hT hx hy hz hξ₁ hξ₂ (TR.isBallSection_rep hp hp' ⟨r, hr, hsup⟩)
    hu₁ hu₂ hform
  have hv := translate_mem_discs (hK.comp_add τ) (hclass ▸ hw) (-τ)
  simp only [neg_add_cancel_right] at hv
  refine ⟨_, hv, fun q hq => ?_⟩
  rw [stripForm_translate _ _ hq, ← sub_eq_add_neg]
  exact hform _ ⟨hq.1, mem_univ _⟩

/-- **The zero of a disc.**  A disc `v` of `K` that, moved by `τ`, lies in the glued chart with
values at most `r`, is smooth on the strip and converges exponentially, is a zero of the spliced
equation there. -/
theorem exists_spliced_zero_of_disc (hK : IsPathJoining K J₀ J₁ T₀)
    (h : GLUB.IsJoinedChart Tα Tβ x y z Φ₁ Φ₂ Ψ₁ Ψ₂ V₁ V₂ W₁ W₂ ρ R) (hT : R < T) (hr : r < ρ)
    (hc₁ : IsFamilyCoefficients c₁ Φ₁ L₁ r) (hc₂ : IsFamilyCoefficients c₂ Φ₂ L₂ r)
    (h₁ : ∀ t ≤ 0, K (t + τ) = L₁ (t + T)) (h₂ : ∀ t, 0 < t → K (t + τ) = L₂ (t - T))
    {φ : WhitneyClass Tα Tβ x z} {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : w ∈ discs (fun t => K (t + τ)) Tα Tβ x z φ)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm w) strip)
    (hends : HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) w x z)
    (hnear : ∀ q ∈ strip, (q, stripForm w q) ∈ GLUB.glueSet T R W₁ W₂ ∧
      ‖GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm w q)‖ ≤ r) :
    ∃ ξ : TR.StripSections d p,
      (∀ q ∈ strip, CR.rep ξ q = GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm w q)) ∧
        (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T).op hW.jets ξ = 0 := by
  obtain ⟨hwW, -, -, -⟩ := (mem_discs_iff (hK.comp_add τ)).1 hw
  have hD := h.isDiscChart_glue hT
  have hc := isFamilyCoefficients_splice h hT hr hc₁ hc₂ h₁ h₂
  set g : ℝ × ℝ → Fin d → ℂ := fun q => GLUB.glueTime T Ψ₁ Ψ₂ (q, stripForm w q) with hg
  have hgS : ContDiffOn ℝ ∞ g strip := contMDiffOn_iff_contDiffOn.1
    (hD.contMDiffOn_inverse.comp (contMDiffOn_id.prodMk hsm) fun q hq => (hnear q hq).1)
  have hdec := GLUB.hasDecayingJet_chart_section hD hsm (fun q hq => (hnear q hq).1) hends.1
    hends.2
  have hball : ∀ q ∈ strip, g q ∈ ball (0 : Fin d → ℂ) ρ := fun q hq =>
    mem_ball_zero_iff.2 ((hnear q hq).2.trans_lt hr)
  have hΦg : ∀ q ∈ strip, GLUB.glueTime T Φ₁ Φ₂ (q, g q) = stripForm w q := fun q hq =>
    (hD.right_inv _ (hnear q hq).1).2
  have hedge : ∀ t : ℝ, g (0, t) ∈ CR.realSubspace d ∧ g (1, t) ∈ CR.realSubspace d := fun t => by
    have h0 : ((0 : ℝ), t) ∈ strip := ⟨by norm_num, mem_univ _⟩
    have h1 : ((1 : ℝ), t) ∈ strip := ⟨by norm_num, mem_univ _⟩
    exact ⟨(hD.edge_zero t _ (hball _ h0)).1
        ((hΦg _ h0).symm ▸ StripDisc.stripForm_mem_of_zero hwW t),
      (hD.edge_one t _ (hball _ h1)).1
        ((hΦg _ h1).symm ▸ StripDisc.stripForm_mem_of_one hwW t)⟩
  obtain ⟨ξ, hξ⟩ := GLUB.exists_section_of_hasDecayingJet (p := p)
    (F₀ := fun _ => CR.realSubspace d) (F₁ := fun _ => CR.realSubspace d) hdec hedge
  have hrep : EqOn (CR.rep ξ) g strip :=
    CR.rep_eqOn ξ hgS.continuousOn (hξ.mono fun _ hq => congrArg Prod.fst hq)
  refine ⟨ξ, fun q hq => hrep hq, ?_⟩
  have hin : (GLUA.spliceCoefficients GLUA.isTimeInvariant_strip c₁ c₂ T).InBall hW.jets ξ := by
    filter_upwards [hW.coeFn_jets ξ, hξ, ae_restrict_mem CR.measurableSet_strip] with q hj h' hq
    rw [mem_closedBall_zero_iff, hj.1, hc.radius_eq]
    exact (congrArg (fun j => ‖j.1‖) h').trans_le (hnear q hq).2
  have hsec : TR.IsSectionOf (GLUB.glueTime T Φ₁ Φ₂) ρ ξ w := by
    refine ⟨⟨max r 0, max_lt hr h.fst.radius_pos, fun q => ?_⟩, fun q hq => ?_⟩
    · by_cases hq : q ∈ strip
      · rw [hrep hq]
        exact (hnear q hq).2.trans (le_max_left _ _)
      · rw [CR.rep_of_notMem ξ hq, norm_zero]
        exact le_max_right _ _
    · rw [hrep hq]
      exact (hΦg q hq).symm
  rw [hc.op_eq_equation hin]
  exact equation_eq_zero_of_isSectionOf (hK.comp_add τ) hD hw hsec

omit [Fact (1 ≤ p)] in
/-- A disc of `J₀` before a member of `K`: for `T₀ ≤ T` the family moved on by `T` is `J₀` on the
side of the first and `K` on the side of the second. -/
theorem IsPathJoining.split_disc_member (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ T) :
    (∀ t ≤ 0, K (t + -T) = (fun _ => J₀) (t + T)) ∧ ∀ t, 0 < t → K (t + -T) = K (t - T) :=
  ⟨fun _ ht => hK.eq_bot _ (by linarith), fun _ _ => by rw [sub_eq_add_neg]⟩

omit [Fact (1 ≤ p)] in
/-- A member of `K` before a disc of `J₁`: for `T₀ ≤ T` the family moved back by `T` is `K` on the
side of the first and `J₁` on the side of the second. -/
theorem IsPathJoining.split_member_disc (hK : IsPathJoining K J₀ J₁ T₀) (hT : T₀ ≤ T) :
    (∀ t ≤ 0, K (t + T) = K (t + T)) ∧ ∀ t, 0 < t → K (t + T) = (fun _ => J₁) (t - T) :=
  ⟨fun _ _ => rfl, fun _ ht => hK.eq_top _ (by linarith)⟩

end FloerAnalysis.Continuation
