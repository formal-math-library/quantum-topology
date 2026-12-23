/-
The linearisations along the members of a joining family and their signs.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilyFrames
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyReframe
import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep

/-!
# Linearisations along members and their signs

The representative of the section of a disc of a joining is the linearisation of the equation of
the joining along the disc.  Two linearisations along one map moved in time, the joining moved
with it, are oriented alike.  So a member whose linearised equation has the empty framing has a
sign, which does not depend on the time at which it is seen nor on the representative.

## Main definitions

* `FloerAnalysis.Continuation.IsMemberRep K φ w τ r`: the linearisations along a member, seen at
  the time `τ`.
* `FloerAnalysis.Continuation.memberSign o K φ w`: the sign of a member of index zero.

## Main results

* `FloerAnalysis.Continuation.isMemberRep_memberRep`: sections of members give linearisations.
* `FloerAnalysis.Continuation.memberSign_eq`: every linearisation computes the sign.
* `FloerAnalysis.Continuation.memberSign_translate`: translates have the same sign.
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

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- At one time the operator of a representative of the family is that of the representative of
the path at that time. -/
theorem operator_memberRep (f η : ℝ × ℝ → Fin d → ℂ) (p : ℝ × ℝ) :
    (memberRep Φ K f).operator (K p.2) η p =
      (Transverse.chartRep Φ (K p.2) f).operator (K p.2) η p := by
  simp only [StripRep.operator, StripRep.coframe, StripRep.potential, StripRep.map, StripRep.frame,
    memberRep, Transverse.chartRep]
  congr 1

/-- Where a section solves the equation of the joining in the chart, its representative is the
linearisation. -/
theorem isFamilyLinearization_memberRep (hK : Orientation.IsTamedJoining Tα Tβ K T)
    (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {f : ℝ × ℝ → Fin d → ℂ}
    (hf : IsDecayingSection ρ f)
    (heq : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), fderiv ℝ f p (1, 0) +
      GLUB.chartA Φ (K p.2) (p, f p) (fderiv ℝ f p (0, 1)) +
        GLUB.chartB Φ (K p.2) (p, f p) = 0) :
    IsFamilyLinearization (memberRep Φ K f) fun s t => K t s := by
  intro η hη p hp
  have h := Transverse.isLinearizedAt_chartRep hc (hK.tamed p.2).1 hf.contDiffOn
    (fun q hq => hf.norm_lt hq) hη hp (heq p hp)
  rw [familyOperator, operator_memberRep]
  unfold StripRep.frameInChart at h ⊢
  rw [map_memberRep_eq (K p.2), frame_memberRep_eq (K p.2)]
  exact h

section Sign

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b} {r q : StripRep d X} {c : ℝ}
  {f : StripBorder d}

/-- The change of frame between two linearisations carries framings to framings. -/
theorem isFraming_reframe_family (hF : F.ExtendsLocally)
    (hK : Orientation.IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hl : IsFamilyLinearization r fun s t => K t s)
    (hl' : IsFamilyLinearization q fun s t => K (t - c) s)
    (hf : f.IsFraming (Orientation.fieldOperator (Orientation.familyLead r K) r.potential)
      (stripSections d) (stripTargets d) (stripForms d)) :
    (f.transport (r.reframe q c) (q.reframe r (-c))).IsFraming
      (Orientation.fieldOperator (Orientation.familyLead q fun t => K (t - c)) q.potential)
      (stripSections d) (stripTargets d) (stripForms d) := by
  have h := Orientation.intertwines_familyScaling hK hF hr hq hm
    (operator_reframe_family hK hr hq hm hl hl') (right_mem_Icc.2 zero_le_one)
  rw [Orientation.scaledRep_one, hK.familyScaling_one, (hK.shift c).familyScaling_one] at h
  exact (Orientation.reframeChange hr hq hm).isFraming h hf

end Sign

section Member

variable {u : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ} {r : StripRep d X}

/-- The representative `r` is a linearisation of the joining along the member `u` seen at the
time `τ`: it lies over the class and has the map of `u` moved back by `τ`. -/
structure IsMemberRep (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ x y) (u : C(closedBall (0 : ℂ) 1, X)) (τ : ℝ) (r : StripRep d X) :
    Prop where
  /-- It lies over the class. -/
  isOver : r.IsOver φ
  /-- Its map is the member seen at the time. -/
  map_eq : ∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u (p.1, p.2 + τ)
  /-- It is the linearisation of the joining seen at the time. -/
  linearization : IsFamilyLinearization r fun s t => K (t + τ) s

variable {φ : WhitneyClass Tα Tβ x y}

/-- A linearisation along a translate is one along the member, seen at the later time. -/
theorem IsMemberRep.of_translate {s : ℝ}
    (h : IsMemberRep (fun t => K (t + s)) φ (translate s u) τ r) :
    IsMemberRep K φ u (τ + s) r where
  isOver := h.isOver
  map_eq p hp := by
    rw [h.map_eq p hp, stripForm_translate s u (p := (p.1, p.2 + τ)) ⟨hp.1, mem_univ _⟩,
      add_assoc]
  linearization := by
    have := h.linearization
    simpa only [add_assoc] using this

variable {p : ENNReal} [Fact (1 ≤ p)]

/-- **Sections of members give linearisations.** -/
theorem isMemberRep_memberRep (hK : IsStraightJoining Tα Tβ K T)
    (hc : TR.IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) (hu : u ∈ discs K Tα Tβ x y φ)
    {ξ : TR.StripSections d p} (hf : IsDecayingSection ρ (CR.rep ξ))
    (hξ : TR.IsSectionOf Φ ρ ξ (translate τ u)) :
    IsMemberRep K φ u τ (memberRep Φ (fun t => K (t + τ)) (CR.rep ξ)) := by
  have h : IsPathJoining K (K (-T)) (K T) T :=
    ⟨fun t => (hK.tamed t).1, hK.eq_bot, hK.eq_top, hK.contDiffOn⟩
  obtain ⟨hw, hφ, hsm, heq⟩ := (mem_discs_iff (h.comp_add τ)).1 (translate_mem_discs h hu τ)
  refine ⟨?_, fun q hq => ?_, isFamilyLinearization_memberRep (hK.moved τ).toIsTamedJoining hc hf
    fun q hq => ?_⟩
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

end Member

section MemberSign

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {a b : ↥(Tα ∩ Tβ)}
  {u : C(closedBall (0 : ℂ) 1, X)} {τ : ℝ} {r : StripRep d X}

open Classical in
/-- The sign of the member `u`: that of the empty framing for a linearisation along it, zero
where there is none. -/
def memberSign (o : CoherentOrientation 𝒥 Tα Tβ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (a : X) b) (u : C(closedBall (0 : ℂ) 1, X)) : ℤ :=
  if h : ∃ z : ℝ × StripRep d X, IsMemberRep K φ u z.1 z.2 then
    Orientation.familySign o φ h.choose.2 (fun t => K (t + h.choose.1)) (Orientation.noBorder d)
  else 0

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : Orientation.FramedTori (d := d) Tα Tβ}
  {o : CoherentOrientation 𝒥 Tα Tβ} {φ : WhitneyClass Tα Tβ (a : X) b}
  (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
  (hK : Orientation.IsTamedJoining Tα Tβ K T) (h : IsMemberRep K φ u τ r)
  (hb : (Orientation.noBorder d).IsFraming
    (Orientation.fieldOperator (Orientation.familyLead r fun t => K (t + τ)) r.potential)
    (stripSections d) (stripTargets d) (stripForms d))
include hI hF hK h hb

/-- **Every linearisation computes the sign**, at whatever time the member is seen. -/
theorem memberSign_eq :
    memberSign o K φ u =
      Orientation.familySign o φ r (fun t => K (t + τ)) (Orientation.noBorder d) := by
  have hex : ∃ z : ℝ × StripRep d X, IsMemberRep K φ u z.1 z.2 := ⟨(τ, r), h⟩
  rw [memberSign, dif_pos hex]
  generalize hex.choose = z, hex.choose_spec = hz
  obtain ⟨σ, q⟩ := z
  have hKτ : Orientation.IsTamedJoining Tα Tβ (fun t => K (t + τ)) (T + |τ|) := by
    simpa using hK.shift (-τ)
  have e : (fun t => K (t - (τ - σ) + τ)) = fun t => K (t + σ) :=
    funext fun t => congrArg K (by ring)
  have hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - (τ - σ)) := fun p hp => by
    rw [hz.map_eq p hp, h.map_eq (p.1, p.2 - (τ - σ)) ⟨hp.1, mem_univ _⟩]
    exact congrArg (stripForm u) (Prod.ext rfl (by ring))
  have key := familySign_eq_of_isFamilyLinearization (o := o) hI hF hKτ h.isOver hz.isOver hm
    h.linearization
    (by
      have := hz.linearization
      convert this using 3 with s t
      exact congrFun (congrFun e t) s)
    hb
  rw [Orientation.eq_noBorder (b := Border.transport _ _ (Orientation.noBorder d)) rfl rfl, e]
    at key
  exact key

/-- The sign of a member with a framed linearisation is `1` or `-1`. -/
theorem memberSign_eq_one_or : memberSign o K φ u = 1 ∨ memberSign o K φ u = -1 := by
  rw [memberSign_eq hI hF hK h hb]
  have hKτ : Orientation.IsTamedJoining Tα Tβ (fun t => K (t + τ)) (T + |τ|) := by
    simpa using hK.shift (-τ)
  exact Orientation.familySign_eq_one_or hI hF hKτ h.isOver hb

omit h hb in
/-- **The sign does not depend on the time**: a translate has, for the joining moved with it, the
sign of the member. -/
theorem memberSign_translate {s : ℝ}
    (h : IsMemberRep (fun t => K (t + s)) φ (translate s u) τ r)
    (hb : (Orientation.noBorder d).IsFraming
      (Orientation.fieldOperator (Orientation.familyLead r fun t => K (t + τ + s)) r.potential)
      (stripSections d) (stripTargets d) (stripForms d)) :
    memberSign o (fun t => K (t + s)) φ (translate s u) = memberSign o K φ u := by
  have hKs : Orientation.IsTamedJoining Tα Tβ (fun t => K (t + s)) (T + |s|) := by
    simpa using hK.shift (-s)
  have e : (fun t => K (t + (τ + s))) = fun t => K (t + τ + s) :=
    funext fun t => congrArg K (by ring)
  rw [memberSign_eq hI hF hKs h hb,
    memberSign_eq hI hF hK h.of_translate (by rw [e]; exact hb), e]

end MemberSign

end FloerAnalysis.Continuation
