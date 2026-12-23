/-
Linearisations along one map for a joining that moves in time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyReframe

/-!
# Linearisations for a moving joining

Two linearisations along one map moved in time, the joining moved with it, are carried one to the
other by the change of frame, so they are oriented alike.

## Main results

* `FloerAnalysis.Continuation.operator_reframe_family`: the intertwining.
* `FloerAnalysis.Continuation.familySign_eq_of_isFamilyLinearization`: the orientations agree.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton

noncomputable section

namespace FloerAnalysis.Continuation

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **The intertwining.**  The change of frame carries one linearisation to a second along the
same map moved in time, the joining moved with it. -/
theorem operator_reframe_family (hK : Orientation.IsTamedJoining Tα Tβ K T)
    {φ : WhitneyClass Tα Tβ x y} {r q : StripRep d X} {c : ℝ} (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hl : IsFamilyLinearization r fun s t => K t s)
    (hl' : IsFamilyLinearization q fun s t => K (t - c) s) :
    ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      Orientation.fieldOperator (Orientation.familyLead q fun t => K (t - c)) q.potential
          (r.reframe q c ξ) p =
        r.reframe q c
          (Orientation.fieldOperator (Orientation.familyLead r K) r.potential ξ) p := by
  intro ξ hξ
  have hrs := Orientation.isSmoothlyOver_of_isOver hr
  have hqs := Orientation.isSmoothlyOver_of_isOver hq
  have cont : ∀ {s : StripRep d X} {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {S : ℝ}
      {η : ℝ × ℝ → Fin d → ℂ}, s.IsOver φ → Orientation.IsTamedJoining Tα Tβ L S →
      ContDiffOn ℝ ∞ η HeegaardFloer.strip → ContinuousOn
        (Orientation.fieldOperator (Orientation.familyLead s L) s.potential η)
        HeegaardFloer.strip := by
    intro s L S η hs hL hη
    have hD := hη.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)
    exact ((((hD.clm_apply continuousOn_const).add
      ((hL.hasBoundedDeriv_lead hs).1.continuousOn.clm_apply (hD.clm_apply continuousOn_const))).add
      (hs.2.2.2.1.continuousOn.clm_apply hη.continuousOn))).congr fun p hp =>
        Orientation.fieldOperator_apply _ _ η hp
  have hg := Orientation.reframe_mem_stripSections hrs hqs hm hξ
  refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun p hp => ?_)
    (cont hq (hK.shift c) hg.1.2.1) ?_ (prod_mono Ioo_subset_Icc_self Subset.rfl)
    Orientation.strip_subset_closure_interior
  · show _ = Orientation.frameChange r q c p
      (Orientation.fieldOperator (Orientation.familyLead r K) r.potential ξ (p.1, p.2 - c))
    rw [← Orientation.familyOperator_eq_fieldOperator q fun t => K (t - c),
      ← Orientation.familyOperator_eq_fieldOperator r K]
    exact Orientation.operator_reframe_apply hrs hqs hm hp (hl ξ hξ _ ⟨hp.1, mem_univ _⟩)
      (hl' _ hg p hp)
  · exact (Orientation.contDiffOn_frameChange hr hq hm).continuousOn.clm_apply
      ((cont hr hK hξ.1.2.1).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun w hw => Orientation.shift_mem_strip hw c)

section Sign

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b} {r q : StripRep d X} {c : ℝ}
  {f : StripBorder d}

/-- **Two linearisations along one map moved in time are oriented alike.** -/
theorem familySign_eq_of_isFamilyLinearization (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hK : Orientation.IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    (hq : q.IsOver φ) (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hl : IsFamilyLinearization r fun s t => K t s)
    (hl' : IsFamilyLinearization q fun s t => K (t - c) s)
    (hf : f.IsFraming (Orientation.fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d)) :
    Orientation.familySign o φ q (fun t => K (t - c))
        (f.transport (r.reframe q c) (q.reframe r (-c))) =
      Orientation.familySign o φ r K f :=
  Orientation.familySign_reframe hI hF hK hr hq hm (operator_reframe_family hK hr hq hm hl hl') hf

end Sign

end FloerAnalysis.Continuation
