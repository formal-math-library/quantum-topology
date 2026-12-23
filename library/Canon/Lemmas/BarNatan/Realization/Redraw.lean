/-
Redrawing a link diagram by conformal maps of its components.
-/
import Canon.Knot.Movie
import Canon.Lemmas.Diagram.PlaneDet
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.Raw.Marking

/-!
# Redrawn frames

Two plane diagrams whose curves cross at the same parameters, in the same way, are diagrams of the
same code.  So a frame may be redrawn: its diagram is replaced by one that crosses alike.  An
example is the diagram obtained by moving every component with a conformal map, if components that
cross are moved by the same map and others stay apart.

## Main definitions and results

* `AdditionalLemmas.CrossesAlike`: two plane diagrams cross alike.
* `AdditionalLemmas.redraw`: the frame with another diagram that crosses alike.
* `AdditionalLemmas.IsConformal`, `AdditionalLemmas.movedDiagram`, `AdditionalLemmas.IsConformal.crossesAlike`.
-/

open scoped Manifold ContDiff
open Diagram ComplexCurve

noncomputable section

namespace AdditionalLemmas

variable {n : ℕ}

/-- Two plane diagrams **cross alike**: their curves meet at the same parameters, with the same
overcrossings and with the same turns from one branch to the other. -/
structure CrossesAlike (D D' : PlaneDiagram n) : Prop where
  meet : ∀ i j s t, D' i s = D' j t ↔ D i s = D j t
  over : ∀ i s, D'.IsOver i s ↔ D.IsOver i s
  turn : ∀ i j s t, D i s = D j t → (0 < planeDet (deriv (D' i) s) (deriv (D' j) t) ↔
    0 < planeDet (deriv (D i) s) (deriv (D j) t))

namespace CrossesAlike

variable {D D' : PlaneDiagram n} (h : CrossesAlike D D')

include h

theorem mem_crossings_iff (i : Fin n) (t : ℝ) : D' i t ∈ D'.crossings ↔ D i t ∈ D.crossings := by
  constructor
  · rintro ⟨j, k, s, u, h1, h2, hne⟩
    exact ⟨j, k, s, u, (h.meet j i s t).1 h1, (h.meet k i u t).1 h2, hne⟩
  · rintro ⟨j, k, s, u, h1, h2, hne⟩
    exact ⟨j, k, s, u, (h.meet j i s t).2 h1, (h.meet k i u t).2 h2, hne⟩

/-- A code placed on a diagram is placed in the same way on one that crosses alike. -/
theorem isMarking {P : PD} {o : P.Orientation} {comp : P.Dart → Fin n} {par : P.Dart → ℝ}
    (hm : P.IsMarking o D comp par) : P.IsMarking o D' comp par := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hm
  refine ⟨h1, fun c => ⟨(h.meet _ _ _ _).2 (h2 c).1, (h2 c).2⟩,
    fun c => (h3 c).trans (h.over _ _).symm, fun c => (h4 c).trans (h.turn _ _ _ _ (h2 c).1).symm,
    ⟨fun c _ => (h.mem_crossings_iff _ _).2 (h5.mapsTo (Set.mem_univ c)),
      fun c hc c' hc' e => h5.injOn hc hc' ((h.meet _ _ _ _).1 e), ?_⟩,
    fun d hd => ?_, h7.trans ?_⟩
  · rintro _ ⟨i, j, s, t, rfl, h', hne⟩
    obtain ⟨c, -, hc⟩ := h5.surjOn ⟨i, j, s, t, rfl, (h.meet _ _ _ _).1 h', hne⟩
    exact ⟨c, Set.mem_univ c, (h.meet _ _ _ _).2 hc⟩
  · obtain ⟨δ, hδ, hs, hf⟩ := h6 d hd
    exact ⟨δ, hδ, hs, fun θ hθ h' => hf θ hθ ((h.mem_crossings_iff _ _).1 h')⟩
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun i => forall_congr' fun t =>
      not_congr (h.mem_crossings_iff i t).symm)

end CrossesAlike

/-- The frame `F` with another diagram that crosses alike. -/
abbrev redraw {X : Σ P : PD, P.Orientation} (F : Knot.Frame X) {D' : PlaneDiagram F.n}
    (h : CrossesAlike F.diagram D') : Knot.Frame X where
  n := F.n
  link := D'.exists_isProjectionOf.choose
  diagram := D'
  isProjectionOf := D'.exists_isProjectionOf.choose_spec
  comp := F.comp
  par := F.par
  isMarking := h.isMarking F.isMarking
  loop := F.loop.trans (Equiv.subtypeEquivRight fun i => forall_congr' fun t =>
      not_congr (h.mem_crossings_iff i t).symm)

/-! ### Conformal maps -/

/-- The complex plane as the Euclidean plane. -/
def complexToPlane : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.reCLM.smulRight (EuclideanSpace.single 0 1) +
    Complex.imCLM.smulRight (EuclideanSpace.single 1 1)

@[simp]
theorem planeToComplex_complexToPlane (z : ℂ) : planeToComplex (complexToPlane z) = z :=
  Complex.ext (by simp [planeToComplex_re, complexToPlane])
    (by simp [planeToComplex_im, complexToPlane])

theorem complexToPlane_injective : Function.Injective complexToPlane :=
  Function.LeftInverse.injective planeToComplex_complexToPlane

/-- The maps `ψ i` of the complex plane, with the derivatives `ψ' i` along the components of the
diagram `D`, are conformal there, agree where components cross, and keep other points apart. -/
structure IsConformal (D : PlaneDiagram n) (ψ : Fin n → ℂ → ℂ) (ψ' : Fin n → ℝ → ℂ) : Prop where
  contDiffAt : ∀ i t, ContDiffAt ℝ ∞ (ψ i) (planeToComplex (D i t))
  hasDerivAt : ∀ i t, HasDerivAt (ψ i) (ψ' i t) (planeToComplex (D i t))
  ne_zero : ∀ i t, ψ' i t ≠ 0
  meet : ∀ i j s t, ψ i (planeToComplex (D i s)) = ψ j (planeToComplex (D j t)) ↔ D i s = D j t
  agree : ∀ i j s t, D i s = D j t → ψ' i s = ψ' j t

namespace IsConformal

variable {D : PlaneDiagram n} {ψ : Fin n → ℂ → ℂ} {ψ' : Fin n → ℝ → ℂ} (h : IsConformal D ψ ψ')

include h

/-- The derivative of a moved component, in the complex plane. -/
theorem hasDerivAt_comp (i : Fin n) (t : ℝ) :
    HasDerivAt (fun t => ψ i (planeToComplex (D i t))) (ψ' i t * planeToComplex (deriv (D i) t))
      t :=
  (h.hasDerivAt i t).comp t
    (planeToComplex.hasFDerivAt.comp_hasDerivAt t
      (((D.contDiff i).differentiable (by simp)) t).hasDerivAt)

theorem deriv_complexToPlane (i : Fin n) (t : ℝ) :
    deriv (fun t => complexToPlane (ψ i (planeToComplex (D i t)))) t =
      complexToPlane (ψ' i t * planeToComplex (deriv (D i) t)) :=
  (complexToPlane.hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt_comp i t)).deriv

/-- The turn from one branch to the other at a crossing, up to a positive factor. -/
theorem planeDet_deriv {i j : Fin n} {s t : ℝ} (e : D i s = D j t) :
    planeDet (deriv (fun t => complexToPlane (ψ i (planeToComplex (D i t)))) s)
        (deriv (fun t => complexToPlane (ψ j (planeToComplex (D j t)))) t) =
      Complex.normSq (ψ' i s) * planeDet (deriv (D i) s) (deriv (D j) t) := by
  rw [h.deriv_complexToPlane, h.deriv_complexToPlane, ← cross_planeToComplex,
    planeToComplex_complexToPlane, planeToComplex_complexToPlane, ← h.agree i j s t e,
    ← cross_planeToComplex]
  simp only [cross, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

end IsConformal

/-- The diagram `D` with every component `i` moved by the map `ψ i`. -/
def movedDiagram (D : PlaneDiagram n) {ψ : Fin n → ℂ → ℂ} {ψ' : Fin n → ℝ → ℂ}
    (h : IsConformal D ψ ψ') : PlaneDiagram n where
  toFun i t := complexToPlane (ψ i (planeToComplex (D i t)))
  contDiff' i := contDiff_iff_contDiffAt.2 fun t => complexToPlane.contDiff.contDiffAt.comp t
    ((h.contDiffAt i t).comp t (planeToComplex.contDiff.comp (D.contDiff i)).contDiffAt)
  periodic' i t := by
    show complexToPlane (ψ i (planeToComplex (D i (t + 2 * Real.pi)))) = _
    rw [D.periodic i t]
  deriv_ne_zero' i t h0 := by
    rw [h.deriv_complexToPlane, ← map_zero complexToPlane] at h0
    refine D.deriv_ne_zero i t (planeToComplex_injective ?_)
    rw [map_zero]
    exact (mul_eq_zero.1 (complexToPlane_injective h0)).resolve_left (h.ne_zero i t)
  transversal' i j s t e hne := by
    have e' := (h.meet i j s t).1 (complexToPlane_injective e)
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [h.planeDet_deriv e']
    exact mul_ne_zero (Complex.normSq_pos.2 (h.ne_zero i s)).ne'
      (planeDet_ne_zero_of_linearIndependent (D.transversal e' hne))
  no_triple' i j k s t u e e' := D.no_triple ((h.meet i j s t).1 (complexToPlane_injective e))
    ((h.meet j k t u).1 (complexToPlane_injective e'))
  IsOver := D.IsOver
  isOver_periodic' := D.isOver_periodic
  isOver_crossing' i s hs := by
    obtain ⟨j, t, e, hne⟩ := D.isOver_crossing hs
    exact ⟨j, t, congrArg complexToPlane ((h.meet i j s t).2 e), hne⟩
  isOver_xor' i j s t e hne := D.isOver_xor ((h.meet i j s t).1 (complexToPlane_injective e)) hne

theorem planeToComplex_movedDiagram (D : PlaneDiagram n) {ψ : Fin n → ℂ → ℂ} {ψ' : Fin n → ℝ → ℂ}
    (h : IsConformal D ψ ψ') (i : Fin n) (t : ℝ) :
    planeToComplex (movedDiagram D h i t) = ψ i (planeToComplex (D i t)) :=
  planeToComplex_complexToPlane _

/-- **The moved diagram crosses alike.** -/
theorem IsConformal.crossesAlike {D : PlaneDiagram n} {ψ : Fin n → ℂ → ℂ} {ψ' : Fin n → ℝ → ℂ}
    (h : IsConformal D ψ ψ') : CrossesAlike D (movedDiagram D h) where
  meet i j s t := complexToPlane_injective.eq_iff.trans (h.meet i j s t)
  over _ _ := Iff.rfl
  turn i j s t e := by
    refine Iff.trans (iff_of_eq (congrArg (0 < ·) (h.planeDet_deriv e))) ?_
    exact mul_pos_iff_of_pos_left (Complex.normSq_pos.2 (h.ne_zero i s))

end AdditionalLemmas

end
