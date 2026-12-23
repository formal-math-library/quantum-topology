/-
Variations of a disc of a family of moved diagrams take all values at a point.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegular
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.MovedCokernel
import Canon.Lemmas.FloerAnalysis.GenericCurves.Proofs.Directions
import Canon.Lemmas.FloerAnalysis.GenericCurves.Submersions

/-!
# Variations of a disc take all values

The circles of a diagram are moved near their crossings, and with them a disc without constant
strands.  The solutions of the linearised equation in all parameters together have all values at
every point of the open strip.

## Main definitions

* `FloerAnalysis.GenericCurves.movedCoordinate`: the coordinates of the moved points.

## Main results

* `FloerAnalysis.GenericCurves.IsMovingFamily.exists_variation`: the variations take all values.
-/

open Set Metric MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients Filter
open FloerAnalysis.TR FarFloer SymmetricProductSpace
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- A map that is smooth in the open strip is near each point a section. -/
theorem exists_section_eventuallyEq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : ContDiffOn ℝ 1 f openStrip) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ openStrip) :
    ∃ η : StripSections d p, CR.rep η =ᶠ[𝓝 q₀] f := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_openStrip.mem_nhds hq₀)
  let χ : ContDiffBump q₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hts : tsupport (fun q => χ q • f q) ⊆ openStrip :=
    (tsupport_smul_subset_left _ _).trans (χ.tsupport_eq.trans_subset hsub)
  have hg : ContDiff ℝ 1 fun q => χ q • f q := contDiff_iff_contDiffAt.2 fun q => by
    by_cases hq : q ∈ tsupport fun q => χ q • f q
    · exact χ.contDiffAt.smul (hf.contDiffAt (isOpen_openStrip.mem_nhds (hts hq)))
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.1 hq)
  obtain ⟨η, hη⟩ := exists_testSection (p := p) hp' hg χ.hasCompactSupport.smul_right hts
  have h1 := CR.rep_eqOn η hg.continuous.continuousOn (hη.mono fun q hq => congrArg Prod.fst hq)
  refine ⟨η, ?_⟩
  filter_upwards [χ.eventuallyEq_one, isOpen_openStrip.mem_nhds hq₀] with q hq hqs
  exact (h1 (openStrip_subset_strip hqs)).trans (by simp only [hq, Pi.one_apply, one_smul])

variable {D : Based.BasedDiagram} {A : Based.AnalyticData D} {n : ℕ}
  {a b : Fin n → Circle → D.Surface} {φ : OpenPartialHomeomorph D.Surface ℂ}
  {w : crossings a b × ℤˣ × ℕ → ℝ} {Λ : ℂ → Parameters a b →L[ℝ] ℂ}
  {U : Set (Parameters a b)}
  {Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
    ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d}
  {G : Parameters a b → A.PathsOf}

/-- The coordinates of a point of a chart family, moved by the change of the parameter from `c` by
the second variable. -/
def movedCoordinate (Θ : Parameters a b → SymmetricProductSpace D.Surface D.d
      ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace D.Surface D.d)
    (Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d)
    (Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ) (c : Parameters a b)
    (z : (ℝ × ℝ) × Parameters a b × (Fin D.d → ℂ)) : Fin D.d → ℂ :=
  Ψ (z.1, (Θ c).symm (Θ (c + z.2.1) (Φ (z.1, z.2.2))))

section Chart

variable {x y : SymmetricProductSpace D.Surface D.d} {c : Parameters a b}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

/-- The coordinates of the moved points are smooth. -/
theorem IsMovingFamily.contDiffAt_movedCoordinate (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    {q : ℝ × ℝ} {v : Fin D.d → ℂ} (hv : (q, v) ∈ V) :
    ContDiffAt ℝ ∞ (movedCoordinate Θ Φ Ψ c) (q, 0, v) := by
  have h1 : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × Parameters a b × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞
      (fun z : (ℝ × ℝ) × Parameters a b × (Fin D.d → ℂ) => Φ (z.1, z.2.2)) (q, 0, v) :=
    ContMDiffAt.comp (q, (0 : Parameters a b), v) (g := Φ)
      (f := fun z : (ℝ × ℝ) × Parameters a b × (Fin D.d → ℂ) => (z.1, z.2.2))
      (h.contMDiffOn.contMDiffAt (h.isOpen_source.mem_nhds hv))
      (by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × Parameters a b × (Fin D.d → ℂ) =>
        (z.1, z.2.2)).contMDiff.contMDiffAt
  have h2 := ContMDiffAt.comp (q, (0 : Parameters a b), v)
    (g := fun a : Parameters a b × SymmetricProductSpace D.Surface D.d => Θ a.1 a.2)
    (f := fun z : (ℝ × ℝ) × Parameters a b × (Fin D.d → ℂ) => (c + z.2.1, Φ (z.1, z.2.2)))
    (H.contMDiffOn.contMDiffAt ((H.isOpen.prod isOpen_univ).mem_nhds ⟨by simpa using hc, trivial⟩))
    ((by fun_prop : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × Parameters a b × (Fin D.d → ℂ) =>
        c + z.2.1).contMDiff.contMDiffAt.prodMk h1)
  have h3 := contDiff_fst.contMDiff.contMDiffAt.prodMk ((Θ c).symm.contMDiff.contMDiffAt.comp _ h2)
  have hW : (q, (Θ c).symm (Θ (c + 0) (Φ (q, v)))) ∈ W := by
    rw [add_zero, (Θ c).symm_apply_apply]
    exact (h.left_inv _ hv).1
  exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (q, (0 : Parameters a b), v)
    (h.contMDiffOn_inverse.contMDiffAt (h.isOpen_target.mem_nhds hW)) h3)

/-- The velocity of the moved points is that of the motion and that of the coordinate. -/
theorem IsMovingFamily.hasDerivAt_movedCoordinate (H : IsMovingFamily A φ Λ U Θ G) (hc : c ∈ U)
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x y Φ Ψ V W ρ R)
    {q : ℝ × ℝ} {v : Fin D.d → ℂ} (hv : (q, v) ∈ V) (e : Parameters a b) (v' : Fin D.d → ℂ) :
    HasDerivAt (fun r : ℝ => movedCoordinate Θ Φ Ψ c (q, r • e, v + r • v'))
      (fderiv ℝ (movedCoordinate Θ Φ Ψ c) (q, 0, v) (0, e, 0) + v') 0 := by
  have hM := ((H.contDiffAt_movedCoordinate hc h hv).differentiableAt (by simp)).hasFDerivAt
  have h0 : (fun v => movedCoordinate Θ Φ Ψ c (q, 0, v)) =ᶠ[𝓝 v] id := by
    filter_upwards [((by fun_prop : Continuous fun v : Fin D.d → ℂ => (q, v)).continuousAt
      ).eventually_mem (h.isOpen_source.mem_nhds hv)] with v hv
    simp only [movedCoordinate, add_zero, (Θ c).symm_apply_apply]
    exact (h.left_inv _ hv).2
  have h1 : fderiv ℝ (movedCoordinate Θ Φ Ψ c) (q, 0, v) (0, 0, v') = v' := by
    have h1 := hM.comp v ((hasFDerivAt_prodMk_right q _).comp _
      (hasFDerivAt_prodMk_right (0 : Parameters a b) v))
    exact DFunLike.congr_fun (h1.unique ((hasFDerivAt_id _).congr_of_eventuallyEq h0)) v'
  have h2 : HasDerivAt (fun r : ℝ => (q, r • e, v + r • v')) (0, e, v') 0 :=
    (hasDerivAt_const (0 : ℝ) q).prodMk ((by simpa using (hasDerivAt_id (0 : ℝ)).smul_const e :
      HasDerivAt (fun r : ℝ => r • e) e 0).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v').const_add v))
  refine (hM.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)).congr_deriv ?_
  rw [← (by simp : ((0 : ℝ × ℝ), e, (0 : Fin D.d → ℂ)) + (0, 0, v') = (0, e, v')), map_add, h1]

end Chart

open Classical in
/-- No functional kills the linearisation and the derivatives of the equation in all directions. -/
theorem IsMovingFamily.eq_zero_of_directions (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u)
    {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ η, l (linearisation Φ (G c).1 ξ η) = 0)
    (hcol : ∀ i, l (fderiv ℝ (stripMap
      (chartLead Φ fun s : ℝ => (G (c + s • (lp.single 2 i 1 : Parameters a b))).1)
      (chartZero Φ fun s : ℝ => (G (c + s • (lp.single 2 i 1 : Parameters a b))).1))
        (0, ξ) (1, 0)) = 0) : l = 0 := by
  have hout : ((2 : ℝ), (0 : ℝ)) ∉ strip := fun hq => by
    have := hq.1.2
    norm_num at this
  have h3 : 𝓝[strip] ((2 : ℝ), (0 : ℝ)) = ⊥ := by
    rw [← notMem_closure_iff_nhdsWithin_eq_bot,
      (show IsClosed strip from CR.isClosed_strip).closure_eq]
    exact hout
  refine H.eq_zero_of_cokernel hΛ hφ ha hb hDa hDb hp hp' hc hfin hu h hξ (.inl hout)
    (fun η _ => hl η) fun i => ⟨0, ?_, hcol i⟩
  rw [h3]
  exact eventually_bot

open Classical in
/-- **Variations take all values.** -/
theorem IsMovingFamily.exists_variation (H : IsMovingFamily A φ Λ U Θ G)
    (hΛ : IsMotionSum a b φ w Λ) (hφ : IsFlat a b φ) (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hDa : ∀ i, D.lower i ∈ range a)
    (hDb : ∀ i, D.upper i ∈ range b) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {c : Parameters a b} (hc : c ∈ U) (hfin : {i | c i ≠ 0}.Finite) {x y : D.Generator}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Based.TR.IsDisc A (G c) x y u)
    (hstrand : ∀ e ∈ points x.1, ∃ q ∈ strip, e ∉ points (stripForm u q))
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (h : IsDiscChart (Based.TR.lowerTorus D) (Based.TR.upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hξ : IsSectionOf Φ ρ ξ u) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ openStrip)
    (v : Fin D.d → ℂ) :
    ∃ e ∈ Submodule.span ℝ (range fun i => (lp.single 2 i 1 : Parameters a b)),
      ∃ η : StripSections D.d p,
        fderiv ℝ (stripMap (chartLead Φ fun s : ℝ => (G (c + s • e)).1)
          (chartZero Φ fun s : ℝ => (G (c + s • e)).1)) (0, ξ) (1, η) = 0 ∧
        fderiv ℝ (movedCoordinate Θ Φ Ψ c) (q₀, 0, CR.rep ξ q₀) (0, e, 0) + CR.rep η q₀ = v := by
  have := completeSpace_stripBoundarySpace (V := Fin D.d → ℂ) hp hp'
    (fun _ => CR.realSubspace D.d) (fun _ => CR.realSubspace D.d)
  obtain ⟨K, hline, -⟩ := exists_parameterDerivative hp hp' h H.isOpen H.contDiffOn_coefficients hc
    hξ.1
  set T := linearisation Φ (G c).1 ξ
  have hT : T.IsFredholm := (A.hasDiscIndex hp hp' (G c) x y u hu Φ Ψ V W ρ R h ξ hξ).1
  have hV : ∀ q ∈ strip, (q, CR.rep ξ q) ∈ V := fun q hq => h.rep_mem_source hξ hq
  have hq₀s := openStrip_subset_strip hq₀
  let ev : StripSections D.d p →L[ℝ] (Fin D.d → ℂ) :=
    (BoundedContinuousFunction.evalCLM ℝ q₀).comp (stripEval hp hp')
  have hev : ∀ η, ev η = CR.rep η q₀ := fun η => by
    show stripEval hp hp' η q₀ = _
    rw [stripEval_apply, stripClamp_of_mem hq₀s]
  let N (q : ℝ × ℝ) : Parameters a b →L[ℝ] (Fin D.d → ℂ) :=
    (fderiv ℝ (movedCoordinate Θ Φ Ψ c) (q, 0, CR.rep ξ q)).comp
      ((ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _))
  have hN : ContDiffOn ℝ 1 N openStrip := fun q hq => by
    have hrep : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip :=
      contDiffOn_rep h hξ (StripDisc.contMDiffOn_stripForm hu.2.1)
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ (movedCoordinate Θ Φ Ψ c)) (q, 0, CR.rep ξ q) :=
      (H.contDiffAt_movedCoordinate hc h (hV q (openStrip_subset_strip hq))).fderiv_right
        (WithTop.coe_le_coe.2 le_top)
    have h2 : ContDiffAt ℝ 1 (fun q => (q, (0 : Parameters a b), CR.rep ξ q)) q :=
      contDiffAt_id.prodMk (contDiffAt_const.prodMk
        ((hrep.contDiffAt (isOpen_openStrip.mem_nhds hq)).of_le (by simp)))
    exact ((ContDiffAt.comp q h1 h2).clm_comp contDiffAt_const).contDiffWithinAt
  -- the values of the variations
  let E : (crossings a b × ℤˣ × ℕ) → Parameters a b := fun i => lp.single 2 i 1
  let Z : Submodule ℝ (Fin D.d → ℂ) := ((LinearMap.ker (K.coprod T.toLinearMap)) ⊓
    (Submodule.span ℝ (range E)).comap (LinearMap.fst ℝ _ _)).map
      ((N q₀).toLinearMap.coprod ev.toLinearMap)
  suffices hZ : Z = ⊤ by
    obtain ⟨⟨e, η⟩, ⟨h1, h2⟩, h3⟩ := hZ.symm ▸ Submodule.mem_top (x := v)
    refine ⟨e, h2, η, (hline e η).trans h1, ?_⟩
    rw [← hev η]
    exact h3
  by_contra hne
  obtain ⟨f, hf, hZf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let g : (Fin D.d → ℂ) →L[ℝ] ℝ := f.toContinuousLinearMap
  have hcok : ∀ l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ, (∀ η, l (T η) = 0) →
      (∀ i, l (K (E i)) = 0) → l = 0 := fun l h1 h2 =>
    H.eq_zero_of_directions hΛ hφ ha hb hDa hDb hp hp' hc hfin hu h hξ h1 fun i => by
      rw [hline, map_zero, add_zero]
      exact h2 i
  obtain ⟨l, hl⟩ := exists_dual_factor hT K E hcok (g.comp (N q₀)).toLinearMap (g.comp ev)
    fun e he η h0 => by
      have h1 : N q₀ e + ev η ∈ Z := ⟨(e, η), ⟨h0, he⟩, rfl⟩
      exact (map_add g _ _).symm.trans (hZf h1)
  have hl0 : l = 0 := by
    refine H.eq_zero_of_cokernel hΛ hφ ha hb hDa hDb hp hp' hc hfin hu h hξ
      (.inr ⟨hq₀, hstrand⟩) (fun η hη => ?_) fun i => ?_
    · have h1 := hl 0 (Submodule.zero_mem _) η
      rw [map_zero, map_zero, zero_add, zero_add] at h1
      rw [h1]
      show g (ev η) = 0
      rw [hev, hη.self_of_nhdsWithin hq₀s, map_zero]
    · obtain ⟨η, hη⟩ := exists_section_eventuallyEq (p := p) hp'
        (hN.clm_apply (contDiffOn_const (c := E i))).neg hq₀
      refine ⟨η, ?_, ?_⟩
      · filter_upwards [hη.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hqs
        exact (H.hasDerivAt_movedCoordinate hc h (hV q hqs) (E i) (CR.rep η q)).congr_deriv
          (by rw [hq]; exact add_neg_cancel (N q (E i)))
      · rw [hline, hl _ (Submodule.subset_span ⟨i, rfl⟩)]
        show g (N q₀ (E i)) + g (ev η) = 0
        rw [hev, hη.self_of_nhds, ← map_add, add_neg_cancel, map_zero]
  refine hf (LinearMap.ext fun v => ?_)
  obtain ⟨η, hη⟩ := exists_section_eventuallyEq (p := p) hp' (f := fun _ => v) contDiffOn_const hq₀
  have h1 := hl 0 (Submodule.zero_mem _) η
  rw [hl0, map_zero, map_zero, zero_add, zero_add] at h1
  have h2 : g (ev η) = 0 := h1.symm
  rwa [hev, hη.self_of_nhds] at h2

end FloerAnalysis.GenericCurves
