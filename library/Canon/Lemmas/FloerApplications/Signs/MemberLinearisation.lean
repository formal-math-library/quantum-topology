/-
The linearisations along chart members, proved through the fields of their representatives.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFraming
import Canon.Lemmas.FloerApplications.Signs.MemberSign

/-!
# Linearisations along chart members

The representative of a section of a chart family for a joining has at each point the map, the
frame and the operator of the representative of the path at that time.  So it is the linearisation
along the member, and a member with bijective linearised equation has a sign.  The proofs rewrite
these fields rather than unfold the two representatives by definition, which the kernel cannot
check quickly.

## Main results

* `FarFloer.Signs.isMemberRep_chartMember`: sections of members give linearisations.
* `FarFloer.Signs.memberSign_eq_one_or_chartMember`: bijective linearisations have a sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At one time the operator for the joining is that for the path at that time. -/
theorem operator_chartMember (f η : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    (memberRep Φ K f).operator (K p.2) η p =
      (Transverse.chartRep Φ (K p.2) f).operator (K p.2) η p := by
  simp only [StripRep.operator, StripRep.coframe, StripRep.potential, StripRep.map, StripRep.frame,
    memberRep, Transverse.chartRep]
  congr 1

/-- A section solving the equation of the joining in the chart gives its linearisation. -/
theorem isFamilyLinearization_chartMember (hK : Orientation.IsTamedJoining Tα Tβ K T)
    (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : IsDecayingSection ρ f)
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ f p (1, 0) +
      GLUB.chartA Φ (K p.2) (p, f p) (fderiv ℝ f p (0, 1)) +
        GLUB.chartB Φ (K p.2) (p, f p) = 0) :
    IsFamilyLinearization (memberRep Φ K f) fun s t => K t s := by
  intro η hη p hp
  have h := Transverse.isLinearizedAt_chartRep hc (hK.tamed p.2).1 hf.contDiffOn
    (fun q hq => hf.norm_lt hq) hη hp (heq p hp)
  rw [familyOperator, operator_chartMember]
  unfold StripRep.frameInChart at h ⊢
  rw [map_memberRep_eq (K p.2), frame_memberRep_eq (K p.2)]
  exact h

variable {φ : WhitneyClass Tα Tβ x y} {u : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)]

/-- **Sections of members give linearisations.** -/
theorem isMemberRep_chartMember (hK : IsStraightJoining Tα Tβ K T)
    (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hu : u ∈ discs K Tα Tβ x y φ)
    {ξ : TR.StripSections d p} (hf : IsDecayingSection ρ (CR.rep ξ))
    (hξ : TR.IsSectionOf Φ ρ ξ (translate τ u)) :
    IsMemberRep K φ u τ (memberRep Φ (fun t => K (t + τ)) (CR.rep ξ)) := by
  have h : IsPathJoining K (K (-T)) (K T) T :=
    ⟨fun t => (hK.tamed t).1, hK.eq_bot, hK.eq_top, hK.contDiffOn⟩
  obtain ⟨hw, hφ, hsm, heq⟩ := (mem_discs_iff (h.comp_add τ)).1 (translate_mem_discs h hu τ)
  refine ⟨?_, fun q hq => ?_, isFamilyLinearization_chartMember (hK.moved τ).toIsTamedJoining hc
    hf fun q hq => ?_⟩
  · exact hφ ▸ (hK.moved τ).isOver hc hf hw fun q hq => hξ.2 q hq
  · rw [map_memberRep, ← hξ.2 q hq, stripForm_translate τ u hq]
  have hqs : q ∈ HeegaardFloer.strip := ⟨Ioo_subset_Icc_self hq.1, mem_univ _⟩
  have hqU : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∈ 𝓝 q := (isOpen_Ioo.prod isOpen_univ).mem_nhds hq
  have hqV : (q, CR.rep ξ q) ∈ V := hc.subset_source ⟨hqs, hξ.mem_ball q⟩
  have hev : stripForm (translate τ u) =ᶠ[𝓝 q] fun q => Φ (q, CR.rep ξ q) :=
    mem_of_superset hqU fun w hw' => hξ.2 w ⟨Ioo_subset_Icc_self hw'.1, mem_univ _⟩
  refine (GLUB.equation_iff_chart_equation (J := K (q.2 + τ))
    ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds hqV)).mdifferentiableAt (by simp))
    ((hf.contDiffOn.contDiffAt (mem_of_superset hqU
      (prod_mono Ioo_subset_Icc_self Subset.rfl))).differentiableAt (by simp))
    (hc.isInvertible _ hqV)).1 ?_
  have h' := heq q hq.1
  simp only [GLUB.flatDeriv] at h' ⊢
  rw [hev.mfderiv_eq, hev.eq_of_nhds] at h'
  exact h'


variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {F : Orientation.FramedTori (d := d) Tα Tβ} {a b : ↥(Tα ∩ Tβ)}

/-- A member with a bijective linearised equation has the sign `1` or `-1`. -/
theorem memberSign_eq_one_or_chartMember (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hK : IsStraightJoining Tα Tβ K T) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hc : TR.IsDiscChart Tα Tβ (a : X) b Φ Ψ V W ρ R) {φ : WhitneyClass Tα Tβ (a : X) b}
    (hu : u ∈ discs K Tα Tβ (a : X) b φ) {ξ : TR.StripSections d p}
    (hf : IsDecayingSection ρ (CR.rep ξ)) (hξ : TR.IsSectionOf Φ ρ ξ u)
    (hbij : Function.Bijective (fderiv ℝ (equation (p := p) Φ K) ξ)) :
    memberSign o K φ u = 1 ∨ memberSign o K φ u = -1 := by
  have hr := isMemberRep_chartMember (τ := 0) hK hc hu hf (by
    rwa [translate_eq_comp_diskShift, diskShift_zero, ContinuousMap.comp_id])
  have e : (fun t => K (t + 0)) = K := by simp
  rw [e] at hr
  refine memberSign_eq_one_or hI hF hK.toIsTamedJoining hr ?_
  rw [e]
  refine isFraming_noBorder hp hp' hF hK.toIsTamedJoining hr.isOver ?_
  rwa [← hK.fderiv_eq hp hp' hc hu.2.choose hf fun q hq => hξ.2 q hq]

end FarFloer.Signs

end
