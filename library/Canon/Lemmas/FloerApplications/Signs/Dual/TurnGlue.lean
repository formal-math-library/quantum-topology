/-
Representatives that agree on the strip, and turns of glued representatives.
-/
import Canon.Lemmas.FloerApplications.Signs.Dual.Turn
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberRep
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue

/-!
# Turns of glued representatives

Representatives that agree on the strip lie over the same classes and are oriented alike.  The
turn of two glued representatives agrees on the strip with the turned ones glued in the other
order, and the turn of a glued border is the turned second border glued to the turned first one,
the two blocks exchanged.

## Main results

* `FarFloer.Signs.sign_eq_of_eqOn_strip`: representatives that agree on the strip.
* `FarFloer.Signs.exists_isFraming_glue`: glued borders frame glued representatives.
* `FarFloer.Signs.agreeOn_strip_turnRep_glue`, `FarFloer.Signs.turnBorder_gluedBorder`: the turns.
-/

open scoped Manifold ContDiff
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open FloerAnalysis.StripTurn (turn turn_mem_strip_iff)

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Two representatives have the same data on the strip. -/
def AgreeOnStrip (r q : StripRep d X) : Prop :=
  ∀ p ∈ HeegaardFloer.strip, q.map p = r.map p ∧ q.frame p = r.frame p ∧
    q.coframe p = r.coframe p ∧ q.potential p = r.potential p

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] in
/-- Agreement on the strip is symmetric. -/
theorem AgreeOnStrip.symm {r q : StripRep d X} (h : AgreeOnStrip r q) : AgreeOnStrip q r :=
  fun p hp => by simp [h p hp]

/-- Representatives that agree on the strip have one operator. -/
theorem AgreeOnStrip.operator_eq {r q : StripRep d X} (h : AgreeOnStrip r q)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : q.operator J = r.operator J := by
  funext ξ p
  by_cases hp : p ∈ HeegaardFloer.strip
  · obtain ⟨h1, h2, h3, h4⟩ := h p hp
    simp only [StripRep.operator, if_pos hp, h2, h3, h4]
    exact congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
        fderivWithin ℝ ξ HeegaardFloer.strip p (1, 0) +
          r.coframe p (A (r.frame p (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1)))) +
          r.potential p (ξ p))
      (congrArg (fun w => show (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) from J p.1 w) h1)
  · simp [StripRep.operator, hp]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}

/-- Representatives that agree on the strip lie over the same classes. -/
theorem AgreeOnStrip.isOver {r q : StripRep d X} (h : AgreeOnStrip r q) {x y : X}
    {φ : WhitneyClass Tα Tβ x y} (hr : r.IsOver φ) : q.IsOver φ := by
  obtain ⟨⟨u, hu, hφ, hmap⟩, hinv, hsm, hpot, hedge, hx, hy⟩ := hr
  have hend : ∀ {z : X} {σ : ℤˣ}, r.HasEnd z σ → q.HasEnd z σ := fun he =>
    Continuation.hasEnd_congr_late he (T₀ := 0) fun p hp _ =>
      ⟨(h p hp).1, (h p hp).2.1, (h p hp).2.2.2⟩
  refine ⟨⟨u, hu, hφ, fun p hp => (h p hp).1.trans (hmap p hp)⟩, fun p hp => ?_, ?_,
    hpot.congr fun p hp => (h p hp).2.2.2, fun t => ?_, hend hx, hend hy⟩
  · obtain ⟨-, h2, h3, -⟩ := h p hp
    rw [h2, h3]
    exact hinv p hp
  · refine hsm.congr fun a ha => ?_
    obtain ⟨h1, h2, -⟩ := h a.1 ha.1
    rw [h1, h2]
  · obtain ⟨h1, h2, -⟩ := h (1, t) ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
    obtain ⟨h1', h2', -⟩ := h (0, t) ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
    rw [h1, h2, h1', h2']
    exact hedge t

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The change of frame between such representatives fixes the sections that vanish off it. -/
theorem AgreeOnStrip.reframe_eq {r q : StripRep d X} (h : AgreeOnStrip r q)
    (hinv : ∀ p ∈ HeegaardFloer.strip, (r.coframe p).comp (r.frame p) = ContinuousLinearMap.id ℝ _)
    {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ∀ p ∉ HeegaardFloer.strip, ξ p = 0) :
    r.reframe q 0 ξ = ξ := by
  funext p
  simp only [StripRep.reframe, sub_zero, Prod.mk.eta]
  by_cases hp : p ∈ HeegaardFloer.strip
  · rw [(h p hp).2.2.1]
    exact DFunLike.congr_fun (hinv p hp) _
  · simp [hξ p hp]

variable {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- **Representatives that agree on the strip are oriented alike.** -/
theorem sign_eq_of_eqOn_strip (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    {φ : WhitneyClass Tα Tβ (x : X) y} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {r q : StripRep d X} {b : StripBorder d} (hJ : J ∈ 𝒥) (hr : r.IsOver φ)
    (h : AgreeOnStrip r q)
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    o.sign φ J q b = o.sign φ J r b := by
  have hinv := fun p hp => (hr.2.1 p hp).2
  have hinv' : ∀ p ∈ HeegaardFloer.strip,
      (q.coframe p).comp (q.frame p) = ContinuousLinearMap.id ℝ _ := fun p hp => by
    obtain ⟨-, h2, h3, -⟩ := h p hp
    rw [h2, h3]
    exact hinv p hp
  have key : b.transport (r.reframe q 0) (q.reframe r (-0)) = b := by
    obtain ⟨m, n, ψ, Q, M⟩ := b
    obtain ⟨hψ, hQ, -, -, -⟩ := hb
    refine congrArg₂ (fun ψ' Q' => (⟨m, n, ψ', Q', M⟩ : StripBorder d))
      (funext fun j => h.reframe_eq hinv (hψ j).1) (funext fun u => funext fun i => ?_)
    obtain ⟨p, ℓ, hp, hq⟩ := hQ i
    refine (congrFun hq _).trans (Eq.trans ?_ (congrFun hq u).symm)
    show ℓ (q.reframe r (-0) u p) = ℓ (u p)
    simp only [StripRep.reframe, neg_zero, sub_zero, Prod.mk.eta]
    rw [(h p hp).2.1]
    exact congrArg ℓ (DFunLike.congr_fun (hinv p hp) _)
  have := o.sign_reframe φ J r (q, 0) b hJ hr (h.isOver hr) (fun p hp => by simp [h p hp])
    (fun ξ hξ p _ => by
      rw [h.reframe_eq hinv hξ.1.1, h.reframe_eq hinv fun p hp => by simp [StripRep.operator, hp],
        h.operator_eq]) hb
  rwa [key] at this

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {x y z : X} {φ : WhitneyClass Tα Tβ x y}
  {φ' : WhitneyClass Tα Tβ y z} {r r' : StripRep d X} {R : ℝ}

/-- **Glued borders frame** the operator of representatives glued far apart. -/
theorem exists_isFraming_glue {F : FramedTori (d := d) Tα Tβ} (hF : F.ExtendsLocally)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ J) (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) {b b' : StripBorder d}
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d))
    (hb' : b'.IsFraming (r'.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, (gluedBorder b b' T).IsFraming ((r.glue r' T).operator J)
      (stripSections d) (stripTargets d) (stripForms d) := by
  obtain ⟨hxI, hyI⟩ := mem_inter_of_isOver hr
  have hover : ∀ T, |R| < T → (r.glue r' T).IsOver (juxtapose φ φ') := fun T hT =>
    isOver_glue_juxtapose hxI hyI (mem_inter_of_isOver hr').2 hr hr' hst hst' hT fun s hs =>
      ⟨hseam s hs, (eq_at_seam hr hr' hst hst' hseam hs le_rfl le_rfl).2.2.2⟩
  obtain ⟨T₀, h⟩ := exists_isFraming_gluedBorder_field (P := Unit) (K := univ) isCompact_univ
    (R := R) (A := fun _ => lead r J) (B := fun _ => r.potential) (A' := fun _ => lead r' J)
    (B' := fun _ => r'.potential) (fun _ _ => hJ.isFredholmField hF hr)
    (fun _ _ => hJ.isFredholmField hF hr') (isSupContinuous_const _) (isSupContinuous_const _)
    (isSupContinuous_const _) (isSupContinuous_const _)
    (fun _ _ => ⟨fun s hs t t' ht ht' => by
        obtain ⟨e1, e2, e3, -⟩ := eq_at_seam hr hr' hst hst' hseam hs ht ht'
        simp only [lead, e1, e2, e3],
      fun s hs t t' ht ht' => (eq_at_seam hr hr' hst hst' hseam hs ht ht').2.2.2⟩)
    (fun T hT _ _ => by
      have h := hJ.isFredholmField hF (hover T hT)
      rwa [lead_glue] at h)
    (f := b) (f' := b') (fun _ _ => by rw [← operator_eq_fieldOperator]; exact hb)
    (fun _ _ => by rw [← operator_eq_fieldOperator]; exact hb')
  exact ⟨T₀, fun T hT => by rw [operator_glue]; exact h T hT () (mem_univ _)⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] in
/-- **The turn of glued representatives** is the turned ones glued in the other order. -/
theorem agreeOn_strip_turnRep_glue (hr : r.IsOver φ) (hr' : r'.IsOver φ')
    (hst : r.IsStaticBeyond R) (hst' : r'.IsStaticBeyond R)
    (hseam : ∀ s ∈ Icc (0 : ℝ) 1, r.frame (s, |R|) = r'.frame (s, -|R|)) {T : ℝ} (hT : |R| ≤ T) :
    AgreeOnStrip (turnRep (r.glue r' T)) ((turnRep r').glue (turnRep r) T) := by
  intro p hp
  simp only [map_turnRep, frame_turnRep, coframe_turnRep, potential_turnRep]
  have hq := turn_mem_strip_iff.2 hp
  simp only [StripRep.glue, StripRep.map, StripRep.frame, StripRep.coframe, StripRep.potential,
    turnRep, StripTurn.turn_apply]
  rcases lt_trichotomy p.2 0 with h | h | h
  · rw [if_pos h.le, if_pos h.le, if_pos h.le, if_pos h.le]
    simp only [if_neg (show ¬-p.2 ≤ 0 by linarith), neg_add', and_self]
  · obtain ⟨e1, e2, e3, e4⟩ := eq_at_seam hr hr' hst hst' hseam hq.1 (t := T) (t' := -T) hT
      (by linarith)
    rw [if_pos h.le, if_pos h.le, if_pos h.le, if_pos h.le]
    simp only [h, neg_zero, le_refl, if_true, zero_add]
    rw [turn_fst] at e1 e2 e3 e4
    exact ⟨e1.symm, e2.symm, e3.symm, congrArg Neg.neg e4.symm⟩
  · rw [if_neg h.not_ge, if_neg h.not_ge, if_neg h.not_ge, if_neg h.not_ge]
    simp only [if_pos (show -p.2 ≤ 0 by linarith), neg_sub, neg_add_eq_sub, and_self]

/-- The blocks of a turned glued border. -/
theorem turnBorder_gluedBorder (b b' : StripBorder d) (T : ℝ) :
    turnBorder (gluedBorder b b' T) =
      ((turnBorder b).transport (stripShift T) (stripShift (-T))).append
        ((turnBorder b').transport (stripShift (-T)) (stripShift T)) := by
  have hout : ∀ (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ),
      turnOut d (stripShift c f) = stripShift (-c) (turnOut d f) := fun c f => by
    funext p
    simp [stripShift, StripTurn.turn_apply]
    ring_nf
  have hback : ∀ (c : ℝ) (f : ℝ × ℝ → Fin d → ℂ),
      stripShift c (turnBack d f) = turnBack d (stripShift (-c) f) := fun c f => by
    funext p
    simp [stripShift, StripTurn.turn_apply]
    ring_nf
  obtain ⟨m, n, ψ, Q, M⟩ := b
  obtain ⟨m', n', ψ', Q', M'⟩ := b'
  simp only [gluedBorder_mk, turnBorder, Border.transport, Border.append]
  refine congrArg₂ (fun a c => (⟨m + m', n + n', a, c, _⟩ : StripBorder d)) ?_ ?_
  · funext j
    induction j using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, hout]
  · funext u i
    induction i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, hback]

end FarFloer.Signs

end
