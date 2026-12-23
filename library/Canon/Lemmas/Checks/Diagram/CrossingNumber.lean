/-
The crossing number of a plane diagram depends only on its curve, up to ambient isotopy.
-/
import Canon.Lemmas.Checks.Diagram.Crossings
import Canon.Lemmas.Diagram.PlaneCrossings
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The crossing number of a plane diagram is the number of vertices of its graph

For Coward and Lackenby a link diagram is a 4-valent graph in the plane whose vertices are
decorated, and two diagrams are the same if their graphs are ambient isotopic.  The crossing number
is the number of the vertices.  It is shown here that the crossing number of a diagram is the number
of the transversal double points of its curve, which are finitely many, that each of them is passed
exactly twice, so that the graph has twice as many edges as vertices, and that a diffeomorphism of
the plane that carries the curve of one diagram to the curve of another one preserves the number,
whatever their components, parametrisations and overcrossings are.

## Main statements

* `Checks.PlaneDiagramCrossings.crossingNumber_eq`: the crossing number counts the vertices.
* `Checks.PlaneDiagramCrossings.ncard_passages`: the crossings are passed twice each.
* `Checks.PlaneDiagramCrossings.crossingNumber_eq_of_diffeomorph`: ambient isotopic curves have the
  same crossing number.
-/

open scoped ContDiff Topology Manifold

namespace Checks.PlaneDiagramCrossings

open Diagram

/-- A diffeomorphism of the plane carries transversal double points to such points. -/
theorem IsTransversalDoublePoint.image {S : Set Plane} {p : Plane}
    (hp : IsTransversalDoublePoint S p) (h : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) :
    IsTransversalDoublePoint (h '' S) (h p) := by
  obtain ⟨φ, ⟨hφ, h0, hb⟩, hS⟩ := hp
  have hg : ContDiff ℝ ∞ h.symm := h.symm.contDiff
  have e : h.symm (h p) = p := h.symm_apply_apply p
  have h1 := (hg.differentiable (by simp) (h p)).hasFDerivAt
  have h2 := (h.contDiff.differentiable (by simp) p).hasFDerivAt
  have hgb : Function.Bijective (fderiv ℝ h.symm (h p)) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fderiv ℝ h p, fun x => ?_, fun x => ?_⟩
    · have := (e.symm ▸ h2 : HasFDerivAt h (fderiv ℝ h p) (h.symm (h p))).comp (h p) h1
      have hid : (h ∘ h.symm : Plane → Plane) = id := funext h.apply_symm_apply
      rw [hid] at this
      exact congrArg (fun L : Plane →L[ℝ] Plane => L x) (this.unique (hasFDerivAt_id _))
    · have := h1.comp p h2
      have hid : (h.symm ∘ h : Plane → Plane) = id := funext h.symm_apply_apply
      rw [hid] at this
      exact congrArg (fun L : Plane →L[ℝ] Plane => L x) (this.unique (hasFDerivAt_id _))
  have hφ' : ContDiffAt ℝ ∞ φ (h.symm (h p)) := e.symm ▸ hφ
  refine ⟨φ ∘ h.symm, ⟨hφ'.comp _ hg.contDiffAt, by simp [e, h0], ?_⟩, ?_⟩
  · rw [fderiv_comp _ (hφ'.differentiableAt (by simp)) h1.differentiableAt, e]
    exact hb.comp hgb
  · have := (hg.continuous.continuousAt.tendsto (x := h p))
    rw [e] at this
    filter_upwards [this.eventually hS] with x hx
    rw [Function.comp_apply, ← hx]
    exact ⟨fun ⟨y, hy, e⟩ => e ▸ (h.symm_apply_apply y).symm ▸ hy,
      fun hx => ⟨_, hx, h.apply_symm_apply x⟩⟩

variable {n m : ℕ}

/-- **The crossing number of a diagram is the number of the transversal double points of its
curve**, which are finitely many. -/
theorem crossingNumber_eq (D : PlaneDiagram n) :
    {p | IsTransversalDoublePoint (⋃ i, Set.range (D i)) p}.Finite ∧
      D.crossingNumber = {p | IsTransversalDoublePoint (⋃ i, Set.range (D i)) p}.ncard := by
  rw [← crossings_eq]
  exact ⟨D.finite_crossings, rfl⟩

/-- Over each crossing lies exactly one overcrossing and exactly one undercrossing, here for the
parameters `q` with `IsOver` as given by `b`. -/
theorem bijOn_branches (D : PlaneDiagram n) (b : Prop) :
    Set.BijOn (fun q : Fin n × ℝ => D q.1 q.2) {q | q.2 ∈ Set.Ico 0 (2 * Real.pi) ∧
      D q.1 q.2 ∈ D.crossings ∧ (D.IsOver q.1 q.2 ↔ b)} D.crossings := by
  refine ⟨fun q hq => hq.2.1, ?_, fun p hp => ?_⟩
  · rintro ⟨i, s⟩ ⟨hs, -, hb⟩ ⟨j, t⟩ ⟨ht, -, hb'⟩ (e : D i s = D j t)
    obtain ⟨rfl, k, hk⟩ := by_contra fun hne : ¬ SameParam i j s t => by
      have := D.isOver_xor e hne
      tauto
    have h1 := (toIcoMod_eq_self Real.two_pi_pos (a := 0) (b := s)).2 (by rwa [zero_add])
    have h2 := (toIcoMod_eq_self Real.two_pi_pos (a := 0) (b := t)).2 (by rwa [zero_add])
    rw [show s = t + k • (2 * Real.pi) by rw [zsmul_eq_mul]; linarith, toIcoMod_add_zsmul, h2,
      zsmul_eq_mul, ← hk] at h1
    rw [show s = t by linarith]
  · obtain ⟨i, s, hi, hb⟩ : ∃ i s, D i s = p ∧ (D.IsOver i s ↔ b) := by
      obtain ⟨i, j, s, t, hi, hj, hne⟩ := hp
      have := D.isOver_xor (hi.trans hj.symm) hne
      by_cases h : D.IsOver i s ↔ b
      · exact ⟨i, s, hi, h⟩
      · exact ⟨j, t, hj, by tauto⟩
    have hS : SameParam i i (toIcoMod Real.two_pi_pos 0 s) s :=
      ⟨rfl, -toIcoDiv Real.two_pi_pos 0 s, by
        rw [toIcoMod, zsmul_eq_mul]
        push_cast
        ring⟩
    refine ⟨(i, toIcoMod Real.two_pi_pos 0 s), ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 s
    · exact (D.apply_eq_of_sameParam hS).trans hi ▸ hp
    · exact (D.over_iff_of_sameParam hS).trans hb
    · exact (D.apply_eq_of_sameParam hS).trans hi

/-- **The circles of a diagram pass through the crossings twice as often as there are crossings**,
so the circles that have crossings are cut there into twice as many edges as the graph has
vertices. -/
theorem ncard_passages (D : PlaneDiagram n) :
    {q : Fin n × ℝ | q.2 ∈ Set.Ico 0 (2 * Real.pi) ∧ D q.1 q.2 ∈ D.crossings}.ncard =
      2 * D.crossingNumber := by
  have h1 := bijOn_branches D True
  have h2 := bijOn_branches D False
  have e1 := h1.injOn.ncard_image
  have e2 := h2.injOn.ncard_image
  rw [h1.image_eq] at e1
  rw [h2.image_eq] at e2
  calc _ = _ := congrArg Set.ncard ?_
    _ = _ := Set.ncard_union_eq (Set.disjoint_left.2 fun q hq hq' =>
      hq'.2.2.1 (hq.2.2.2 trivial)) (h1.finite_iff_finite.2 D.finite_crossings)
      (h2.finite_iff_finite.2 D.finite_crossings)
    _ = 2 * D.crossingNumber := by rw [← e1, ← e2, ← two_mul, PlaneDiagram.crossingNumber]
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  tauto

/-- **Diagrams whose curves correspond under a diffeomorphism of the plane have the same crossing
number**, whatever their numbers of components, parametrisations and overcrossings are. -/
theorem crossingNumber_eq_of_diffeomorph (D : PlaneDiagram n) (D' : PlaneDiagram m)
    (h : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane)
    (hD : h '' (⋃ i, Set.range (D i)) = ⋃ i, Set.range (D' i)) :
    D.crossingNumber = D'.crossingNumber := by
  have hc : h '' D.crossings = D'.crossings := by
    rw [crossings_eq, crossings_eq, ← hD]
    refine Set.Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact hp.image h
    · have := IsTransversalDoublePoint.image hq h.symm
      rw [← Set.image_comp, (funext h.symm_apply_apply : (h.symm ∘ h : Plane → Plane) = id),
        Set.image_id] at this
      exact ⟨_, this, h.apply_symm_apply q⟩
  rw [PlaneDiagram.crossingNumber, PlaneDiagram.crossingNumber, ← hc]
  exact (Set.ncard_image_of_injective _ h.injective).symm

end Checks.PlaneDiagramCrossings
