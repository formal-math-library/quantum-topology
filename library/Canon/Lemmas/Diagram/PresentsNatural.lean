/-
The code of a plane diagram under relabelling of the components, reversal and mirror image.
-/
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PlaneNatural

/-!
# Naturality of the code of a plane diagram

Let the oriented code `(P, o)` be the code of the plane diagram `D`, in the sense of
`Diagram.PD.Presents`.

* `Diagram.PD.Presents.reindex`: `(P, o)` is also the code of `D` with its components numbered
  differently; a code does not record the numbering of the components.
* `Diagram.PD.Presents.reverse`: the same code with every direction bit of a dart negated is the
  code of the reversed diagram, in which every component is run through backwards.
* `Diagram.PD.IsDiagramOf.reindex`, `Diagram.PD.IsDiagramOf.reverse`,
  `Diagram.PD.IsDiagramOf.mirror`: the corresponding statements for diagrams of links in `ℝ³`.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- A placing of a code on a plane diagram gives a placing on the diagram with relabelled
components: every dart keeps its parameter and moves to the new label of its component. -/
theorem IsMarking.reindex (h : P.IsMarking o D comp par) (σ : Equiv.Perm (Fin k)) :
    P.IsMarking o (D.reindex σ) (fun d => σ.symm (comp d)) par := by
  have happ : ∀ d t, (D.reindex σ) (σ.symm (comp d)) t = D (comp d) t := by
    intro d t
    show D (σ (σ.symm (comp d))) t = D (comp d) t
    rw [Equiv.apply_symm_apply]
  have hfun : ∀ d, (D.reindex σ) (σ.symm (comp d)) = D (comp d) := fun d => funext (happ d)
  have hsame : ∀ d d' s t, SameParam (σ.symm (comp d)) (σ.symm (comp d')) s t ↔
      SameParam (comp d) (comp d') s t := by
    intro d d' s t
    exact ⟨fun hs => ⟨σ.symm.injective hs.1, hs.2⟩, fun hs => ⟨congrArg σ.symm hs.1, hs.2⟩⟩
  refine ⟨fun d => ⟨congrArg σ.symm (h.comp_opp d), h.par_opp d⟩, fun c => ⟨?_, ?_⟩, fun c => ?_,
    fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [happ, happ]
    exact h.apply_eq c
  · rw [hsame]
    exact h.not_sameParam c
  · rw [h.oddOver_iff c]
    show D.IsOver (comp (c, 1)) (par (c, 1)) ↔ D.IsOver (σ (σ.symm (comp (c, 1)))) (par (c, 1))
    rw [Equiv.apply_symm_apply]
  · rw [hfun, hfun]
    exact h.out_eq_iff c
  · rw [PlaneDiagram.crossings_reindex]
    have hf : (fun c : P.Crossing => (D.reindex σ) (σ.symm (comp (c, 0))) (par (c, 0))) =
        fun c => D (comp (c, 0)) (par (c, 0)) := funext fun c => happ _ _
    rw [hf]
    exact h.bijOn
  · obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 d hd
    refine ⟨δ, hδ, (hsame _ _ _ _).2 hs, fun θ hθ => ?_⟩
    rw [happ, PlaneDiagram.crossings_reindex]
    exact hfree θ hθ
  · rw [h.loops_eq]
    refine (Nat.card_congr (σ.subtypeEquiv fun i => ?_)).symm
    rw [PlaneDiagram.crossings_reindex]
    exact Iff.rfl

/-- The oriented code of a plane diagram is also the code of the diagram with relabelled
components. -/
theorem Presents.reindex (h : P.Presents o D) (σ : Equiv.Perm (Fin k)) :
    P.Presents o (D.reindex σ) := by
  obtain ⟨comp, par, hm⟩ := h
  exact ⟨_, _, hm.reindex σ⟩

/-- A placing of a code on a plane diagram gives a placing on the reversed diagram: every dart
stays on its component at the opposite parameter, and the direction bit of every dart is
negated. -/
theorem IsMarking.reverse (h : P.IsMarking o D comp par) {o' : P.Orientation}
    (ho : ∀ d, o'.out d = !o.out d) :
    P.IsMarking o' D.reverse comp (fun d => -par d) := by
  have happ : ∀ (i : Fin k) (t : ℝ), D.reverse i t = D i (-t) := fun i t => rfl
  have hcr : D.reverse.crossings = D.crossings := PlaneDiagram.crossings_reorient D _
  have hderiv : ∀ (i : Fin k) (s : ℝ), deriv (D.reverse i) (-s) = (-1 : ℝ) • deriv (D i) s := by
    intro i s
    have h1 := PlaneDiagram.deriv_comp_flipParam (D i) true (-s)
    have h2 : PlaneDiagram.flipParam true (-s) = s := by simp [PlaneDiagram.flipParam]
    rw [h2] at h1
    exact h1
  have hsame : ∀ (i j : Fin k) (s t : ℝ), SameParam i j (-s) (-t) ↔ SameParam i j s t :=
    fun i j s t => PlaneDiagram.sameParam_flipParam (i := i) (j := j) (s := s) (t := t)
      fun _ => true
  refine ⟨fun d => ⟨h.comp_opp d, congrArg Neg.neg (h.par_opp d)⟩, fun c => ⟨?_, ?_⟩, fun c => ?_,
    fun c => ?_, ?_, fun d hd => ?_, ?_⟩
  · rw [happ, happ, neg_neg, neg_neg]
    exact h.apply_eq c
  · rw [hsame]
    exact h.not_sameParam c
  · rw [h.oddOver_iff c]
    show D.IsOver (comp (c, 1)) (par (c, 1)) ↔ D.IsOver (comp (c, 1)) (-(-par (c, 1)))
    rw [neg_neg]
  · rw [hderiv, hderiv, PlaneDiagram.planeDet_smul_smul, ho, ho]
    have e : ((-1 : ℝ) * -1) = 1 := by norm_num
    rw [e, one_mul, ← h.out_eq_iff c]
    constructor
    · intro h1
      cases h0 : o.out (c, 0) <;> cases h1' : o.out (c, 1) <;> simp_all
    · intro h1
      rw [h1]
  · rw [hcr]
    have hf : (fun c : P.Crossing => D.reverse (comp (c, 0)) (-par (c, 0))) =
        fun c => D (comp (c, 0)) (par (c, 0)) := by
      funext c
      rw [happ, neg_neg]
    rw [hf]
    exact h.bijOn
  · have hd' : o.out d = false := by
      have := ho d
      rw [hd] at this
      cases h0 : o.out d
      · rfl
      · rw [h0] at this
        simp at this
    have hedge : o.out (P.edge d) = true := by rw [o.out_edge, hd']; rfl
    obtain ⟨δ, hδ, hs, hfree⟩ := h.2.2.2.2.2.1 (P.edge d) hedge
    rw [P.edge_edge] at hs
    obtain ⟨hc, m, hm⟩ := hs
    refine ⟨δ, hδ, ⟨hc.symm, m, by linarith⟩, fun θ hθ => ?_⟩
    rw [hcr, happ]
    have hs2 : SameParam (comp d) (comp (P.edge d)) (-(-par d + θ))
        (par (P.edge d) + (δ - θ)) := ⟨hc, m, by linarith⟩
    rw [D.apply_eq_of_sameParam hs2]
    exact hfree (δ - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  · rw [h.loops_eq, hcr]
    refine (Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)).symm
    constructor
    · intro h1 t
      have := h1 (-t)
      rwa [happ, neg_neg] at this
    · intro h1 t
      rw [happ]
      exact h1 (-t)

/-- The code of a plane diagram, with the direction bit of every dart negated, is the code of
the reversed diagram. -/
theorem Presents.reverse (h : P.Presents o D) {o' : P.Orientation}
    (ho : ∀ d, o'.out d = !o.out d) : P.Presents o' D.reverse := by
  obtain ⟨comp, par, hm⟩ := h
  exact ⟨_, _, hm.reverse ho⟩

/-- Every orientation of a code has a reverse: an orientation with the direction bit of every
dart negated. -/
theorem Orientation.exists_reverse (o : P.Orientation) :
    ∃ o' : P.Orientation, ∀ d, o'.out d = !o.out d :=
  ⟨⟨fun d => !o.out d, fun d => by rw [o.out_edge], fun d => by rw [o.out_opp],
    fun i => !o.loopDir i⟩, fun _ => rfl⟩

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}

/-- A diagram of a link in `ℝ³` is a diagram of the same link with its components numbered
differently. -/
theorem IsDiagramOf.reindex (h : P.IsDiagramOf o L) (σ : Equiv.Perm (Fin k)) :
    P.IsDiagramOf o (L.reindex σ) := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D.reindex σ, h1.reindex σ, h2.reindex σ⟩

/-- A diagram of a link in `ℝ³`, with the direction bit of every dart negated, is a diagram of
the reversed link. -/
theorem IsDiagramOf.reverse (h : P.IsDiagramOf o L) {o' : P.Orientation}
    (ho : ∀ d, o'.out d = !o.out d) : P.IsDiagramOf o' L.reverse := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D.reverse, h1.reverse ho, h2.reverse⟩

/-- The mirror code of a diagram of a link in `ℝ³`, with the same directions, is a diagram of
the mirror image of the link. -/
theorem IsDiagramOf.mirror (h : P.IsDiagramOf o L) :
    P.mirror.IsDiagramOf ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩ L.mirror := by
  obtain ⟨D, h1, h2⟩ := h
  exact ⟨D.mirror, h1.mirror, h2.mirror⟩

end PD

end Diagram
