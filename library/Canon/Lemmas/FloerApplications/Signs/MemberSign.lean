/-
The sign of a member of a joining, read through linearisations along it.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.GluedMember
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining
import Canon.Lemmas.FloerAnalysis.Orientation.Coherent
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.FamilyReframe
import Canon.Lemmas.FloerAnalysis.Transverse.ChartRep

/-!
# The sign of a member of a joining

A member of a joining is seen at a time through a representative of strips whose operator is the
linearised equation of the joining moved to that time.  Two of these differ by a change of frame
along the map moved in time, which intertwines the operators, so the sign of the empty framing
belongs to the member alone.

`IsMemberRep`, `memberSign` and the lemmas here are twins of those of the same names in
`FloerAnalysis.Continuation`.  That module also holds two checks by definition that take minutes
in the kernel, which every proof importing it repeats.  The signed continuation proofs import this
module instead, and `Signs.MemberSignAgree` proves the two signs equal.

## Main definitions

* `FarFloer.Signs.IsMemberRep K φ u τ r`: `r` linearises the joining along `u` seen at time `τ`.
* `FarFloer.Signs.memberSign o K φ u`: the sign of the member `u`.

## Main results

* `FarFloer.Signs.operator_reframe_family`: the change of frame intertwines linearisations.
* `FarFloer.Signs.familySign_eq_of_isFamilyLinearization`: linearisations are oriented alike.
* `FarFloer.Signs.memberSign_eq`: every linearisation computes the sign.
* `FarFloer.Signs.memberSign_translate`: translates have the same sign.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.Continuation
open FloerAnalysis.Orientation (fieldOperator familyLead familySign noBorder IsTamedJoining
  FramedTori)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T c : ℝ} {r q : StripRep d X}

section Reframe

variable {x y : X} {φ : WhitneyClass Tα Tβ x y}

/-- The operator of a representative for a tamed joining is continuous on sections. -/
theorem continuousOn_fieldOperator_family (hK : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    {η : ℝ × ℝ → Fin d → ℂ} (hη : ContDiffOn ℝ ∞ η HeegaardFloer.strip) :
    ContinuousOn (fieldOperator (familyLead r K) r.potential η) HeegaardFloer.strip := by
  have hD := hη.continuousOn_fderivWithin TR.uniqueDiffOn_strip (by simp)
  exact ((((hD.clm_apply continuousOn_const).add
    ((hK.hasBoundedDeriv_lead hr).1.continuousOn.clm_apply (hD.clm_apply continuousOn_const))).add
    (hr.2.2.2.1.continuousOn.clm_apply hη.continuousOn))).congr fun p hp =>
      Orientation.fieldOperator_apply _ _ η hp

/-- **The intertwining.**  The change of frame carries one linearisation to a second one along
the same map moved in time, the joining moved with it. -/
theorem operator_reframe_family (hK : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ)
    (hq : q.IsOver φ) (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hl : IsFamilyLinearization r fun s t => K t s)
    (hl' : IsFamilyLinearization q fun s t => K (t - c) s) :
    ∀ ξ ∈ stripSections d, ∀ p ∈ HeegaardFloer.strip,
      fieldOperator (familyLead q fun t => K (t - c)) q.potential (r.reframe q c ξ) p =
        r.reframe q c (fieldOperator (familyLead r K) r.potential ξ) p := fun ξ hξ => by
  have hrs := Orientation.isSmoothlyOver_of_isOver hr
  have hqs := Orientation.isSmoothlyOver_of_isOver hq
  have hg := Orientation.reframe_mem_stripSections hrs hqs hm hξ
  refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun p hp => ?_)
    (continuousOn_fieldOperator_family (hK.shift c) hq hg.1.2.1) ?_
    (prod_mono Ioo_subset_Icc_self Subset.rfl) Orientation.strip_subset_closure_interior
  · show _ = Orientation.frameChange r q c p
      (fieldOperator (familyLead r K) r.potential ξ (p.1, p.2 - c))
    rw [← Orientation.familyOperator_eq_fieldOperator q fun t => K (t - c),
      ← Orientation.familyOperator_eq_fieldOperator r K]
    exact Orientation.operator_reframe_apply hrs hqs hm hp (hl ξ hξ _ ⟨hp.1, mem_univ _⟩)
      (hl' _ hg p hp)
  · exact (Orientation.contDiffOn_frameChange hr hq hm).continuousOn.clm_apply
      ((continuousOn_fieldOperator_family hK hr hξ.1.2.1).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun w hw => Orientation.shift_mem_strip hw c)

end Reframe

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a b : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) b} {f : StripBorder d}

/-- The change of frame between two linearisations carries framings to framings. -/
theorem isFraming_reframe_family (hF : F.ExtendsLocally) (hK : IsTamedJoining Tα Tβ K T)
    (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hl : IsFamilyLinearization r fun s t => K t s)
    (hl' : IsFamilyLinearization q fun s t => K (t - c) s)
    (hf : f.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    (f.transport (r.reframe q c) (q.reframe r (-c))).IsFraming
      (fieldOperator (familyLead q fun t => K (t - c)) q.potential) (stripSections d)
      (stripTargets d) (stripForms d) := by
  have h := Orientation.intertwines_familyScaling hK hF hr hq hm
    (operator_reframe_family hK hr hq hm hl hl') (right_mem_Icc.2 zero_le_one)
  rw [Orientation.scaledRep_one, hK.familyScaling_one, (hK.shift c).familyScaling_one] at h
  exact (Orientation.reframeChange hr hq hm).isFraming h hf

/-- **Two linearisations along one map moved in time are oriented alike.** -/
theorem familySign_eq_of_isFamilyLinearization (hI : Orientation.complexPath d X ∈ 𝒥)
    (hF : F.ExtendsLocally) (hK : IsTamedJoining Tα Tβ K T) (hr : r.IsOver φ) (hq : q.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - c))
    (hl : IsFamilyLinearization r fun s t => K t s)
    (hl' : IsFamilyLinearization q fun s t => K (t - c) s)
    (hf : f.IsFraming (fieldOperator (familyLead r K) r.potential) (stripSections d)
      (stripTargets d) (stripForms d)) :
    familySign o φ q (fun t => K (t - c)) (f.transport (r.reframe q c) (q.reframe r (-c))) =
      familySign o φ r K f :=
  Orientation.familySign_reframe hI hF hK hr hq hm (operator_reframe_family hK hr hq hm hl hl') hf

variable {u : C(Metric.closedBall (0 : ℂ) 1, X)} {τ : ℝ}

/-- The representative `r` linearises the joining along the member `u` seen at the time `τ`. -/
structure IsMemberRep (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) {x y : X}
    (φ : WhitneyClass Tα Tβ x y) (u : C(Metric.closedBall (0 : ℂ) 1, X)) (τ : ℝ)
    (r : StripRep d X) : Prop where
  /-- The representative lies over the class. -/
  isOver : r.IsOver φ
  /-- Its map is the member, moved back by the time. -/
  map_eq : ∀ p ∈ HeegaardFloer.strip, r.map p = stripForm u (p.1, p.2 + τ)
  /-- Its operator is the linearised equation of the joining moved back by the time. -/
  linearization : IsFamilyLinearization r fun s t => K (t + τ) s

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A linearisation along a translate is one along the member, seen later. -/
theorem IsMemberRep.of_translate {x y : X} {φ : WhitneyClass Tα Tβ x y} {s : ℝ}
    (h : IsMemberRep (fun t => K (t + s)) φ (translate s u) τ r) :
    IsMemberRep K φ u (τ + s) r where
  isOver := h.isOver
  map_eq p hp := by
    rw [h.map_eq p hp, stripForm_translate s u (p := (p.1, p.2 + τ)) ⟨hp.1, mem_univ _⟩,
      add_assoc]
  linearization := by simpa only [add_assoc] using h.linearization

open Classical in
/-- The sign of the member `u`: that of the empty framing for a linearisation along it, and zero
where there is none.  By `memberSign_eq` the choice does not matter. -/
def memberSign (o : CoherentOrientation 𝒥 Tα Tβ) (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (φ : WhitneyClass Tα Tβ (a : X) b) (u : C(Metric.closedBall (0 : ℂ) 1, X)) : ℤ :=
  if h : ∃ z : ℝ × StripRep d X, IsMemberRep K φ u z.1 z.2 then
    familySign o φ h.choose.2 (fun t => K (t + h.choose.1)) (noBorder d)
  else 0

variable (hI : Orientation.complexPath d X ∈ 𝒥) (hF : F.ExtendsLocally)
  (hK : IsTamedJoining Tα Tβ K T) (h : IsMemberRep K φ u τ r)
  (hb : (noBorder d).IsFraming (fieldOperator (familyLead r fun t => K (t + τ)) r.potential)
    (stripSections d) (stripTargets d) (stripForms d))
include hI hF hK h hb

/-- **Every linearisation computes the sign**, at whatever time the member is seen. -/
theorem memberSign_eq :
    memberSign o K φ u = familySign o φ r (fun t => K (t + τ)) (noBorder d) := by
  have hex : ∃ z : ℝ × StripRep d X, IsMemberRep K φ u z.1 z.2 := ⟨(τ, r), h⟩
  rw [memberSign, dif_pos hex]
  generalize hex.choose = z, hex.choose_spec = hz
  obtain ⟨σ, q⟩ := z
  have hKτ : IsTamedJoining Tα Tβ (fun t => K (t + τ)) (T + |τ|) := by
    simpa using hK.shift (-τ)
  have e : (fun t => K (t - (τ - σ) + τ)) = fun t => K (t + σ) :=
    funext fun t => congrArg K (by ring)
  have hm : ∀ p ∈ HeegaardFloer.strip, q.map p = r.map (p.1, p.2 - (τ - σ)) := fun p hp => by
    rw [hz.map_eq p hp, h.map_eq (p.1, p.2 - (τ - σ)) ⟨hp.1, mem_univ _⟩]
    exact congrArg (stripForm u) (Prod.ext rfl (by ring))
  have hl' : IsFamilyLinearization q fun s t => K (t - (τ - σ) + τ) s := by
    convert hz.linearization using 3 with s t
    exact congrFun (congrFun e t) s
  have key := familySign_eq_of_isFamilyLinearization (o := o) hI hF hKτ h.isOver hz.isOver hm
    h.linearization hl' hb
  rw [Orientation.eq_noBorder (b := Border.transport _ _ (noBorder d)) rfl rfl, e] at key
  exact key

/-- The sign of a member with a framed linearisation is `1` or `-1`. -/
theorem memberSign_eq_one_or : memberSign o K φ u = 1 ∨ memberSign o K φ u = -1 := by
  rw [memberSign_eq hI hF hK h hb]
  exact Orientation.familySign_eq_one_or hI hF
    (show IsTamedJoining Tα Tβ (fun t => K (t + τ)) (T + |τ|) by simpa using hK.shift (-τ))
    h.isOver hb

omit h hb in
/-- **The sign does not depend on the time**: a translate has, for the joining moved with it, the
sign of the member. -/
theorem memberSign_translate {s : ℝ}
    (h : IsMemberRep (fun t => K (t + s)) φ (translate s u) τ r)
    (hb : (noBorder d).IsFraming (fieldOperator (familyLead r fun t => K (t + τ + s)) r.potential)
      (stripSections d) (stripTargets d) (stripForms d)) :
    memberSign o (fun t => K (t + s)) φ (translate s u) = memberSign o K φ u := by
  have hKs : IsTamedJoining Tα Tβ (fun t => K (t + s)) (T + |s|) := by
    simpa using hK.shift (-s)
  have e : (fun t => K (t + (τ + s))) = fun t => K (t + τ + s) :=
    funext fun t => congrArg K (by ring)
  rw [memberSign_eq hI hF hKs h hb,
    memberSign_eq hI hF hK h.of_translate (by rw [e]; exact hb), e]

end FarFloer.Signs

end
