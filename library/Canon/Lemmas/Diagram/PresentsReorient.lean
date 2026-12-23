/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Skein.Kauffman.Code

/-!
# The code of a plane diagram with some components reversed

A code records no direction of its own: the direction is the separate datum `o`.  If the oriented
code `(P, o)` is the code of the plane diagram `D`, then `P` with other directions of its darts is
the code of `D` with some components reversed.

## Main results

* `Diagram.PD.IsMarking.reorient`: a placing of a code on a plane diagram gives a placing on the
  diagram with some components reversed, once the direction bits of the darts on the reversed
  components are negated.
* `Diagram.PD.IsMarking.exists_orientation_reorient`: directions with these bits exist.
* `Skein.KauffmanSphere.isDiagramOf_reorient`: a diagram of a link of `ℝ³` is, with other
  directions, a diagram of the link with some components reversed.
* `Skein.KauffmanSphere.isDiagramOf_of_unorientedEquivalent`: a diagram of a link is, with other
  directions, a diagram of every link which is the same unoriented link with unnumbered
  components.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- Directions of the darts of a placed code with the bits negated on the components marked by
`ε`: the marked components are whole arcs and whole strands, so these bits are again the
directions of a code. -/
theorem IsMarking.exists_orientation_reorient (h : P.IsMarking o D comp par) (ε : Fin k → Bool) :
    ∃ o' : P.Orientation, ∀ d, o'.out d = (o.out d != ε (comp d)) :=
  ⟨⟨fun d => o.out d != ε (comp d),
    fun d => by
      rw [o.out_edge, h.comp_edge]
      cases o.out d <;> cases ε (comp d) <;> rfl,
    fun d => by
      rw [o.out_opp, h.comp_opp]
      cases o.out d <;> cases ε (comp d) <;> rfl,
    o.loopDir⟩, fun _ => rfl⟩

/-- A placing of a code on a plane diagram gives a placing on the diagram with the components
marked by `ε` reversed: every dart stays on its component, at the opposite parameter if the
component is reversed, and the direction bits of the darts on the reversed components are
negated. -/
theorem IsMarking.reorient (h : P.IsMarking o D comp par) (ε : Fin k → Bool) {o' : P.Orientation}
    (ho : ∀ d, o'.out d = (o.out d != ε (comp d))) :
    P.IsMarking o' (D.reorient ε) comp (fun d => PlaneDiagram.flipParam (ε (comp d)) (par d)) := by
  have happ : ∀ (i : Fin k) (t : ℝ),
      D.reorient ε i (PlaneDiagram.flipParam (ε i) t) = D i t := by
    intro i t
    rw [PlaneDiagram.reorient_apply, PlaneDiagram.flipParam_flipParam]
  have hcr : (D.reorient ε).crossings = D.crossings := PlaneDiagram.crossings_reorient D ε
  have hderiv : ∀ (i : Fin k) (s : ℝ),
      deriv (D.reorient ε i) (PlaneDiagram.flipParam (ε i) s) =
        (bif ε i then (-1 : ℝ) else 1) • deriv (D i) s := by
    intro i s
    have h1 := PlaneDiagram.deriv_comp_flipParam (D i) (ε i) (PlaneDiagram.flipParam (ε i) s)
    rw [PlaneDiagram.flipParam_flipParam] at h1
    exact h1
  refine ⟨fun d => ⟨h.comp_opp d, ?_⟩, fun c => ⟨?_, ?_⟩, fun c => ?_, fun c => ?_, ?_,
    fun d hd => ?_, ?_⟩
  · show PlaneDiagram.flipParam (ε (comp (P.opp d))) (par (P.opp d)) =
      PlaneDiagram.flipParam (ε (comp d)) (par d)
    rw [h.comp_opp d, h.par_opp d]
  · show D.reorient ε (comp (c, 0)) (PlaneDiagram.flipParam (ε (comp (c, 0))) (par (c, 0))) =
      D.reorient ε (comp (c, 1)) (PlaneDiagram.flipParam (ε (comp (c, 1))) (par (c, 1)))
    rw [happ, happ]
    exact h.apply_eq c
  · show ¬ SameParam (comp (c, 0)) (comp (c, 1))
      (PlaneDiagram.flipParam (ε (comp (c, 0))) (par (c, 0)))
      (PlaneDiagram.flipParam (ε (comp (c, 1))) (par (c, 1)))
    rw [PlaneDiagram.sameParam_flipParam ε]
    exact h.not_sameParam c
  · rw [h.oddOver_iff c]
    show D.IsOver (comp (c, 1)) (par (c, 1)) ↔ D.IsOver (comp (c, 1))
      (PlaneDiagram.flipParam (ε (comp (c, 1)))
        (PlaneDiagram.flipParam (ε (comp (c, 1))) (par (c, 1))))
    rw [PlaneDiagram.flipParam_flipParam]
  · show o'.out (c, 0) = o'.out (c, 1) ↔ 0 < planeDet
      (deriv (D.reorient ε (comp (c, 0))) (PlaneDiagram.flipParam (ε (comp (c, 0))) (par (c, 0))))
      (deriv (D.reorient ε (comp (c, 1))) (PlaneDiagram.flipParam (ε (comp (c, 1))) (par (c, 1))))
    rw [hderiv, hderiv, PlaneDiagram.planeDet_smul_smul, ho, ho]
    have hne := D.planeDet_deriv_ne_zero (h.apply_eq c) (h.not_sameParam c)
    have hiff := h.out_eq_iff c
    cases h0 : ε (comp (c, 0)) <;> cases h1 : ε (comp (c, 1)) <;>
      cases h2 : o.out (c, 0) <;> cases h3 : o.out (c, 1) <;>
      simp only [h2, h3, cond_true, cond_false, Bool.xor_true, Bool.xor_false, Bool.not_true,
        Bool.not_false, mul_one, one_mul, neg_mul, mul_neg,
        neg_neg, Left.neg_pos_iff, true_iff, false_iff, not_lt, reduceCtorEq] at hiff ⊢ <;>
      first
        | exact hiff
        | exact hiff.le
        | exact lt_of_le_of_ne hiff hne
  · rw [hcr]
    have hf : (fun c : P.Crossing => D.reorient ε (comp (c, 0))
        (PlaneDiagram.flipParam (ε (comp (c, 0))) (par (c, 0)))) =
        fun c => D (comp (c, 0)) (par (c, 0)) := by
      funext c
      rw [happ]
    show Set.BijOn (fun c : P.Crossing => D.reorient ε (comp (c, 0))
        (PlaneDiagram.flipParam (ε (comp (c, 0))) (par (c, 0)))) Set.univ D.crossings
    rw [hf]
    exact h.bijOn
  · have hce : comp (P.edge d) = comp d := h.comp_edge d
    show ∃ δ > 0, SameParam (comp (P.edge d)) (comp d)
        (PlaneDiagram.flipParam (ε (comp (P.edge d))) (par (P.edge d)))
        (PlaneDiagram.flipParam (ε (comp d)) (par d) + δ) ∧
      ∀ θ ∈ Set.Ioo 0 δ, D.reorient ε (comp d) (PlaneDiagram.flipParam (ε (comp d)) (par d) + θ) ∉
        (D.reorient ε).crossings
    rw [hcr, hce]
    have hod := ho d
    rw [hd] at hod
    cases hε : ε (comp d)
    · rw [hε] at hod
      have hd' : o.out d = true := by
        cases h0 : o.out d
        · rw [h0] at hod
          simp at hod
        · rfl
      obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd'
      rw [hce] at hs
      refine ⟨δ, hδ, hs, fun θ hθ => ?_⟩
      rw [PlaneDiagram.reorient_apply, hε]
      exact hfree θ hθ
    · rw [hε] at hod
      have hd' : o.out d = false := by
        cases h0 : o.out d
        · rfl
        · rw [h0] at hod
          simp at hod
      have hedge : o.out (P.edge d) = true := by rw [o.out_edge, hd']; rfl
      obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 (P.edge d) hedge
      rw [P.edge_edge] at hs
      obtain ⟨hc, m, hm⟩ := hs
      refine ⟨δ, hδ, ⟨rfl, m, ?_⟩, fun θ hθ => ?_⟩
      · simp only [PlaneDiagram.flipParam, cond_true]
        linarith
      · rw [PlaneDiagram.reorient_apply, hε]
        simp only [PlaneDiagram.flipParam, cond_true]
        have hs2 : SameParam (comp d) (comp (P.edge d)) (-(-par d + θ))
            (par (P.edge d) + (δ - θ)) := ⟨hc, m, by linarith⟩
        rw [D.apply_eq_of_sameParam hs2]
        exact hfree (δ - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  · rw [h.loops_eq, hcr]
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)).symm
    constructor
    · intro h1 t
      have := h1 (PlaneDiagram.flipParam (ε i) t)
      rwa [happ] at this
    · intro h1 t
      rw [PlaneDiagram.reorient_apply]
      exact h1 _

end PD

end Diagram

namespace Skein

namespace KauffmanSphere

open Diagram

/-- (A1) A diagram of a link is, with other directions of its darts, a diagram of the link with
some components reversed.  Model: `Diagram.PD.IsDiagramOf.reverse`, `Presents.reverse`
(Lemmas/Diagram/PresentsNatural.lean), `PlaneDiagram.IsDiagramOf.reorient`. -/
theorem isDiagramOf_reorient {k : ℕ} {P : PD} {o : P.Orientation} {L : Knot.Link 𝓘(ℝ, E3) E3 k}
    (h : P.IsDiagramOf o L) (ε : Fin k → Bool) :
    ∃ o' : P.Orientation, P.IsDiagramOf o' (L.reorient ε) := by
  obtain ⟨D, ⟨comp, par, hm⟩, hD⟩ := h
  obtain ⟨o', ho'⟩ := hm.exists_orientation_reorient ε
  exact ⟨o', D.reorient ε, ⟨_, _, hm.reorient ε ho'⟩, hD.reorient ε⟩

/-- (A2) from (A1), `IsDiagramOf.reindex`, `IsDiagramOf.of_isotopic`. -/
theorem isDiagramOf_of_unorientedEquivalent {k : ℕ} {P : PD} {o : P.Orientation}
    {L L' : Knot.Link 𝓘(ℝ, E3) E3 k} (h : P.IsDiagramOf o L) (hL : L.UnorientedEquivalent L') :
    ∃ o' : P.Orientation, P.IsDiagramOf o' L' := by
  obtain ⟨σ, ε, hiso⟩ := hL
  obtain ⟨o', ho'⟩ := isDiagramOf_reorient (h.reindex σ) ε
  exact ⟨o', ho'.of_isotopic hiso⟩

end KauffmanSphere

end Skein
