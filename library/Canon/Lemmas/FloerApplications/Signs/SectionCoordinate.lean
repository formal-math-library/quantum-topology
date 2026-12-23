/-
The value of a form at a point of the section as a coordinate of the nearby members.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli

/-!
# The coordinate of a member

Let the equation of a joining, completed by the value of a form at a point of the strip, have
bijective derivative at the section of a member seen at some time.  Then the sections of the
nearby members are a function, with a derivative at the member, of that value.

## Main definitions

* `FarFloer.Signs.coordinate`: the value, as a function of the member.
* `FarFloer.Signs.moveMember`: a member seen at a time, as a member of the joining moved in time.

## Main results

* `FarFloer.Signs.continuousAt_coordinate`: continuity.
* `FarFloer.Signs.exists_section_inverse`: the inverse and its derivative.
* `FarFloer.Signs.kernel_mem_stripSections`: the kernel is spanned by a decaying section.
* `FarFloer.Signs.fibreDeriv_comp_fderiv`: the derivative of a change of charts.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation FloerAnalysis.TR
open FloerAnalysis.Orientation (fieldOperator sectionSubmodule targetSubmodule sectionEmb evalForm)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X]

/-- The translate by zero. -/
theorem translate_zero_eq (w : C(closedBall (0 : ℂ) 1, X)) :
    translate 0 w = w := by
  simp [translate_eq_comp_diskShift, diskShift_zero]

/-- The value of the form `ℓ` at the point `p₀`, in the chart `Ψ`, of a map seen at the time
`τ`. -/
def coordinate (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (τ : ℝ)
    (w : C(closedBall (0 : ℂ) 1, X)) : ℝ :=
  ℓ (Ψ (p₀, stripForm (translate τ w) p₀))

variable [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {T : ℝ} {φ : WhitneyClass Tα Tβ x y} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A straight joining is a joining of its two ends. -/
theorem isPathJoining_of_isStraightJoining [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (hK : IsStraightJoining Tα Tβ K T) : IsPathJoining K (K (-T)) (K T) T :=
  ⟨fun t => (hK.tamed t).1, hK.eq_bot, hK.eq_top, hK.contDiffOn⟩

/-- A member seen at the time `τ`, as a member of the joining moved by `τ`. -/
def moveMember (hK : IsStraightJoining Tα Tβ K T) (τ : ℝ) (w : discs K Tα Tβ x y φ) :
    discs (fun t => K (t + τ)) Tα Tβ x y φ :=
  ⟨translate τ w.1, translate_mem_discs (isPathJoining_of_isStraightJoining hK) w.2 τ⟩

/-- Seeing a member at a time is continuous. -/
theorem continuous_moveMember (hK : IsStraightJoining Tα Tβ K T) (τ : ℝ) :
    Continuous (moveMember (φ := φ) hK τ) :=
  ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val).subtype_mk _

/-- A member seen at a time is a Whitney disk. -/
theorem isWhitneyDisk_moveMember (hK : IsStraightJoining Tα Tβ K T) {τ : ℝ}
    (w : discs K Tα Tβ x y φ) : IsWhitneyDisk Tα Tβ x y (translate τ w.1) :=
  (moveMember hK τ w).2.2.choose

/-- Members with one section are equal. -/
theorem eq_of_isSectionOf (hK : IsStraightJoining Tα Tβ K T) {τ : ℝ}
    {u u' : discs K Tα Tβ x y φ} {ξ : StripSections d p}
    (h : IsSectionOf Φ ρ ξ (translate τ u.1)) (h' : IsSectionOf Φ ρ ξ (translate τ u'.1)) :
    u = u' := by
  have he := h.disc_unique (isWhitneyDisk_moveMember hK u) (isWhitneyDisk_moveMember hK u') h'
  refine Subtype.ext (GLUB.eq_of_stripForm_eq u.2.2.choose u'.2.2.choose fun q hq => ?_)
  have hq' : (q.1, q.2 - τ) ∈ HeegaardFloer.strip := ⟨hq.1, mem_univ _⟩
  have h1 := congrArg (stripForm · (q.1, q.2 - τ)) he
  simp only [FloerAnalysis.Continuation.stripForm_translate τ _ hq', sub_add_cancel] at h1
  exact h1

/-- The coordinate is continuous at a member with a section. -/
theorem continuousAt_coordinate (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {τ : ℝ}
    {w : discs K Tα Tβ x y φ} {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) :
    ContinuousAt (fun w' : discs K Tα Tβ x y φ => coordinate Ψ p₀ ℓ τ w'.1) w := by
  obtain ⟨hW, -⟩ := hξ.eq_inverse hc hp₀
  have hΨ : ContinuousAt Ψ (p₀, stripForm (translate τ w.1) p₀) :=
    hc.contMDiffOn_inverse.continuousOn.continuousAt (hc.isOpen_target.mem_nhds hW)
  have hev : Continuous fun w' : discs K Tα Tβ x y φ => stripForm (translate τ w'.1) p₀ := by
    have h1 : Continuous fun w' : discs K Tα Tβ x y φ => translate τ w'.1 :=
      (ContinuousMap.continuous_precomp _).comp continuous_subtype_val
    simp only [stripForm, diskExtension]
    split_ifs with hmem
    · exact (ContinuousEvalConst.continuous_eval_const _).comp h1
    · exact (ContinuousEvalConst.continuous_eval_const _).comp h1
  exact ℓ.continuous.continuousAt.comp
    (hΨ.comp (f := fun w' : discs K Tα Tβ x y φ => (p₀, stripForm (translate τ w'.1) p₀))
      (continuousAt_const.prodMk hev.continuousAt))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At a point of a member the coordinate is the value of the form at the section. -/
theorem coordinate_eq (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {τ : ℝ}
    {w : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) : coordinate Ψ p₀ ℓ τ w = ℓ (CR.rep ξ p₀) :=
  congrArg ℓ (hξ.eq_inverse hc hp₀).2

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The fibre derivative of a chart is the derivative of its restriction to the fibre. -/
theorem mfderiv_fibre (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {q : ℝ × ℝ}
    {v : Fin d → ℂ} (hv : (q, v) ∈ V) :
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (fun v' => Φ (q, v')) v =
      GLUB.fibreDeriv Φ (q, v) := by
  have h1 := ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hv)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  exact (h1.comp v (hasFDerivAt_prodMk_right q v).hasMFDerivAt).mfderiv

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- **The derivative of a change of charts.**  Read in a second chart at `q'`, the fibre of the
first chart at `q` has as derivative the inverse of the second fibre derivative after the
first. -/
theorem fibreDeriv_comp_fderiv {x' y' : X} {Φ' : (ℝ × ℝ) × (Fin d → ℂ) → X}
    {Ψ' : (ℝ × ℝ) × X → Fin d → ℂ} {V' : Set ((ℝ × ℝ) × (Fin d → ℂ))}
    {W' : Set ((ℝ × ℝ) × X)} {ρ' R' : ℝ} (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hc' : IsDiscChart Tα Tβ x' y' Φ' Ψ' V' W' ρ' R') {q q' : ℝ × ℝ} {v : Fin d → ℂ}
    (hv : (q, v) ∈ V) (hW : (q', Φ (q, v)) ∈ W') :
    ∃ D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ),
      HasStrictFDerivAt (fun v' => Ψ' (q', Φ (q, v'))) D v ∧
      D = (GLUB.fibreDeriv Φ' (q', Ψ' (q', Φ (q, v)))).inverse.comp (GLUB.fibreDeriv Φ (q, v)) := by
  set v' := Ψ' (q', Φ (q, v))
  have hΦ : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (fun v => Φ (q, v)) v :=
    (hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hv)).comp v
      (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))
  have hh : ContDiffAt ℝ ∞ (fun v => Ψ' (q', Φ (q, v))) v :=
    contMDiffAt_iff_contDiffAt.1
      ((hc'.contMDiffOn_inverse.contMDiffAt (hc'.isOpen_target.mem_nhds hW)).comp v
        (contMDiffAt_const.prodMk hΦ))
  refine ⟨_, hh.hasStrictFDerivAt (by simp), ?_⟩
  set D := fderiv ℝ (fun v => Ψ' (q', Φ (q, v))) v
  have hv' : (q', v') ∈ V' := (hc'.right_inv _ hW).1
  have hev : (fun v => Φ' (q', Ψ' (q', Φ (q, v)))) =ᶠ[𝓝 v] fun v => Φ (q, v) := by
    filter_upwards [((continuousAt_const (y := q')).prodMk hΦ.continuousAt).eventually_mem
      (hc'.isOpen_target.mem_nhds hW)] with u hu using (hc'.right_inv _ hu).2
  have hchain : (GLUB.fibreDeriv Φ' (q', v')).comp D = GLUB.fibreDeriv Φ (q, v) := by
    have h1 := mfderiv_comp (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))
      (I'' := 𝓘(ℝ, Fin d → ℂ)) v (g := fun u => Φ' (q', u))
      (f := fun v => Ψ' (q', Φ (q, v)))
      (((hc'.contMDiffOn.contMDiffAt (hc'.isOpen_source.mem_nhds hv')).comp v'
        (contMDiffAt_iff_contDiffAt.2 (contDiffAt_const.prodMk contDiffAt_id))).mdifferentiableAt
          (by simp))
      (contMDiffAt_iff_contDiffAt.2 hh |>.mdifferentiableAt (by simp))
    rw [show ((fun u => Φ' (q', u)) ∘ fun v => Ψ' (q', Φ (q, v))) =
        fun v => Φ' (q', Ψ' (q', Φ (q, v))) from rfl, hev.mfderiv_eq, mfderiv_fibre hc hv,
      mfderiv_fibre hc' hv', mfderiv_eq_fderiv] at h1
    exact h1.symm
  obtain ⟨e, he⟩ := hc'.isInvertible _ hv'
  rw [← hchain, ← he, ContinuousLinearMap.inverse_equiv]
  ext u : 1
  simp [D]

section Analysis

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}

/-- **The inverse.**  Near a member at whose section the completed derivative is bijective the
sections are a function, differentiable at the member, of the coordinate. -/
theorem exists_section_inverse (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hK : IsStraightJoining Tα Tβ K T) (τ : ℝ)
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    (hsmooth : ∀ v ∈ discs (fun t => K (t + τ)) Tα Tβ x y φ,
      IsSmoothUpToBoundary 𝓘(ℝ, Fin d → ℂ) v ∧ HasExponentialEnds 𝓘(ℝ, Fin d → ℂ) v x y)
    (w : discs K Tα Tβ x y φ) {ξ : StripSections d p}
    (hξ : IsSectionOf Φ ρ ξ (translate τ w.1)) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ HeegaardFloer.strip)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ}
    (hb : Function.Bijective fun v : StripSections d p =>
      (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ v, ℓ (CR.rep v p₀))) :
    ∃ (g : ℝ → StripSections d p) (η : StripSections d p),
      HasStrictDerivAt g η (coordinate Ψ p₀ ℓ τ w.1) ∧ g (coordinate Ψ p₀ ℓ τ w.1) = ξ ∧
      fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ η = 0 ∧ ℓ (CR.rep η p₀) = 1 ∧
      ∀ O ∈ 𝓝 ξ, ∀ᶠ w' in 𝓝 w, g (coordinate Ψ p₀ ℓ τ w'.1) ∈ O ∧
        IsSectionOf Φ ρ (g (coordinate Ψ p₀ ℓ τ w'.1)) (translate τ w'.1) := by
  have : CompleteSpace (StripSections d p) := completeSpace_stripBoundarySpace hp hp' _ _
  have hKτ := hK.moved τ
  have hj := isPathJoining_of_isStraightJoining hKτ
  set U := {ζ : StripSections d p | ∃ r < ρ, ∀ q, ‖CR.rep ζ q‖ ≤ r}
  obtain ⟨hU, heq⟩ := isOpen_and_contDiffOn_equation (p := p) hp hp' (hKτ.isStripCoeff hc)
  set ev := evalForm hp hp' (⟨p₀, hp₀⟩ : HeegaardFloer.strip) ℓ with hevd
  set G := fun ζ : StripSections d p => (equation Φ (fun t => K (t + τ)) ζ, ev ζ) with hGd
  have hd := ((heq.contDiffAt (hU.mem_nhds hξ.1)).hasStrictFDerivAt (by simp)).prodMk
    ev.hasStrictFDerivAt
  let e : StripSections d p ≃L[ℝ] Lp (Fin d → ℂ) p (volume.restrict HeegaardFloer.strip) × ℝ :=
    ContinuousLinearEquiv.ofBijective _
      (LinearMap.ker_eq_bot.2 (show Function.Injective
        ((fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ).prod ev) from hb.1))
      (LinearMap.range_eq_top.2 (show Function.Surjective
        ((fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ).prod ev) from hb.2))
  have hs : HasStrictFDerivAt G (e : StripSections d p →L[ℝ] _) ξ := by
    simpa [e, hGd, ContinuousLinearEquiv.coe_ofBijective] using hd
  have hGξ : G ξ = (0, coordinate Ψ p₀ ℓ τ w.1) :=
    Prod.ext (equation_eq_zero_of_isSectionOf hj hc (moveMember hK τ w).2 hξ)
      (coordinate_eq hc hξ hp₀ ℓ).symm
  refine ⟨fun t => hs.localInverse G e ξ (0, t), e.symm (0, 1), ?_, ?_, ?_, ?_, fun O hO => ?_⟩
  · have h1 := hs.to_localInverse
    rw [hGξ] at h1
    exact h1.comp_hasStrictDerivAt _
      ((hasStrictDerivAt_const _ 0).prodMk (hasStrictDerivAt_id _))
  · show hs.localInverse G e ξ (0, coordinate Ψ p₀ ℓ τ w.1) = ξ
    rw [← hGξ]
    exact hs.localInverse_apply_image
  · have := congrArg Prod.fst (e.apply_symm_apply (0, (1 : ℝ)))
    exact this
  · have := congrArg Prod.snd (e.apply_symm_apply (0, (1 : ℝ)))
    exact this
  have hfred : (fderiv ℝ (equation (p := p) Φ fun t => K (t + τ)) ξ).IsFredholm := by
    have hw := isWhitneyDisk_moveMember (τ := τ) hK w
    obtain ⟨hsm, hen⟩ := hsmooth _ (moveMember hK τ w).2
    have hf := isDecayingSection_rep hc hsm hen hξ
    rw [hKτ.fderiv_eq hp hp' hc hw hf hξ.2]
    exact hKτ.toIsTamedJoining.isFredholm hp hp' hF (hKτ.isOver hc hf hw hξ.2)
  have hev := eventually_exists_close_section hp hp' hc (hKτ.isStripCoeff hc)
    (M := discs (fun t => K (t + τ)) Tα Tβ x y φ)
    (fun v hv => ⟨hv.2.choose, hsmooth v hv⟩)
    (fun v hv ζ hζ => equation_eq_zero_of_isSectionOf hj hc hv hζ) (moveMember hK τ w) hξ hfred
    (inter_mem hO hs.eventually_left_inverse)
  filter_upwards [((continuous_moveMember hK τ).tendsto w).eventually hev] with w' ⟨ζ, hζ, hsec⟩
  have hG : G ζ = (0, coordinate Ψ p₀ ℓ τ w'.1) :=
    Prod.ext (equation_eq_zero_of_isSectionOf hj hc (moveMember hK τ w').2 hsec)
      (coordinate_eq hc (w := w'.1) hsec hp₀ ℓ).symm
  have hinv : hs.localInverse G e ξ (0, coordinate Ψ p₀ ℓ τ w'.1) = ζ := hG ▸ hζ.2
  exact ⟨hinv.symm ▸ hζ.1, hinv.symm ▸ hsec⟩

/-- **The kernel is spanned by a decaying section.** -/
theorem kernel_mem_stripSections (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hK : IsStraightJoining Tα Tβ K T) (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
    {u : C(closedBall (0 : ℂ) 1, X)} (hw : IsWhitneyDisk Tα Tβ x y u) {ξ : StripSections d p}
    (hf : IsDecayingSection ρ (CR.rep ξ))
    (hu : ∀ q ∈ HeegaardFloer.strip, stripForm u q = Φ (q, CR.rep ξ q)) {η : StripSections d p}
    (hη : fderiv ℝ (equation (p := p) Φ K) ξ η = 0) :
    CR.rep η ∈ stripSections d ∧
      fieldOperator (Orientation.familyLead (memberRep Φ K (CR.rep ξ)) K)
        (memberRep Φ K (CR.rep ξ)).potential (CR.rep η) = 0 := by
  have hr := hK.isOver hc hf hw hu
  have hR := hK.toIsTamedJoining.realises (p := p) hp hp' hF hr
  rw [hK.fderiv_eq hp hp' hc hw hf hu] at hη
  obtain ⟨u', hu'⟩ := hR.regular η 0 (hη.trans (map_zero _).symm)
  have hu'' : sectionEmb (p := p) hp' u' = η := hu'
  subst hu''
  rw [Orientation.rep_sectionEmb]
  refine ⟨u'.2, ?_⟩
  have h0 : (Orientation.stripRealisation (d := d) hp hp').tgt
      ⟨_, hR.mapsTo u'⟩ = (Orientation.stripRealisation (d := d) hp hp').tgt 0 := by
    rw [← hR.comm, map_zero]
    exact hη
  exact congrArg Subtype.val ((Orientation.stripRealisation (d := d) hp hp').tgt_injective h0)

end Analysis

end FarFloer.Signs
