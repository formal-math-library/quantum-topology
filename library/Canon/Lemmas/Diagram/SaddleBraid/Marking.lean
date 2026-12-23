/-
A diagram of a subdivided code with the numbers of the code.
-/
import Canon.Lemmas.Diagram.ComponentEquiv
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.Layout.Numbered
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PresentsNatural

/-!
# A subdivided code on a diagram of the same numbered link

Let the code `Y` be the code `P` subdivided at two arcs whose ends are joined by other arcs, and
let `P` be marked on a diagram of a numbered link.  Then `Y` is marked on a diagram of the same
numbered link, every old dart with its number.

## Main results

* `Diagram.PD.IsSubdivision.exists_marking`: the diagram of the subdivided code.
-/

open scoped Manifold

namespace Diagram

namespace PD

variable {k : ℕ}

/-- A marking numbers the components through the crossings by `Fin k`, and the other numbers are
those of the loops. -/
theorem IsMarking.card_range_add_loops {P : PD} {o : P.Orientation} {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par) :
    Nat.card (Set.range comp) + P.loops = k := by
  classical
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  have h1 : Set.range comp = e '' Set.range P.componentOf := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun d => (he d).symm)
  have h2 : Set.range P.componentOf = Set.range (Sum.inl : Quotient P.componentSetoid → _) := by
    ext C
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨Quotient.mk _ d, rfl⟩
    · rintro ⟨q, rfl⟩
      induction q using Quotient.inductionOn with
      | h d => exact ⟨d, rfl⟩
  have h3 : Fintype.card (Quotient P.componentSetoid ⊕ Fin P.loops) = k :=
    (Fintype.card_congr e).trans (Fintype.card_fin k)
  rw [h1, Nat.card_image_of_injective e.injective, h2]
  refine (congrArg (· + P.loops) (Nat.card_range_of_injective Sum.inl_injective)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin, ← Nat.card_eq_fintype_card] at h3
  exact h3

variable {P Y : PD} {o : P.Orientation} {o' : Y.Orientation} {f : P.Crossing → Y.Crossing}
  {d : Bool → P.Dart} {z : Bool → Bool → Y.Dart} {ov : Bool}

/-- Every dart of a subdivided code is on the curve of an old dart. -/
theorem IsSubdivision.exists_comp_eq (h : IsSubdivision o o' f d z ov) {D : PlaneDiagram k}
    {comp : Y.Dart → Fin k} {par : Y.Dart → ℝ} (hm : Y.IsMarking o' D comp par) (w : Y.Dart) :
    ∃ a : P.Dart, comp w = comp (f a.1, a.2) := by
  by_cases hw : ∃ a, w.1 = f a
  · obtain ⟨c, hc⟩ := hw
    exact ⟨(c, w.2), by rw [← hc]⟩
  push Not at hw
  obtain ⟨b, i, hbi⟩ := h.cover w hw
  have hz : comp w = comp (z b i) := by
    rcases hbi with rfl | rfl
    exacts [rfl, hm.comp_opp _]
  obtain ⟨-, h1, h2, -⟩ := h.chain b
  refine ⟨d b, hz.trans ?_⟩
  cases i
  · rw [← h1, hm.comp_edge]
  · rw [← h2, hm.comp_edge, hm.comp_opp, ← h1, hm.comp_edge]

/-- **The subdivided code on a diagram of the same numbered link.** -/
theorem IsSubdivision.exists_marking (h : IsSubdivision o o' f d z ov) {D : PlaneDiagram k}
    {comp : P.Dart → Fin k} {par : P.Dart → ℝ} (hm : P.IsMarking o D comp par)
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hL : D.IsDiagramOf L)
    (hjoin : ∀ b, Relation.EqvGen (fun c c' : P.Crossing => ∃ a : P.Dart,
      a.1 = c ∧ (P.edge a).1 = c' ∧ ∀ b, a ≠ d b ∧ a ≠ P.edge (d b))
        (d b).1 (P.edge (d b)).1)
    (hloops : Y.loops = P.loops) :
    ∃ (D' : PlaneDiagram k) (comp' : Y.Dart → Fin k) (par' : Y.Dart → ℝ),
      D'.IsDiagramOf L ∧ Y.IsMarking o' D' comp' par' ∧
        ∀ a : P.Dart, comp' (f a.1, a.2) = comp a := by
  classical
  obtain ⟨k', L', D', ⟨comp', par', hm'⟩, hL'⟩ := exists_isDiagramOf Y o'
  have hc := hm.isCourse
  have hc' := h.isCourse_old hm'.isCourse
  have hcard : Nat.card (Set.range comp') = Nat.card (Set.range comp) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun i : Set.range comp' => (⟨comp (h.exists_comp_eq hm' i.2.choose).choose, _, rfl⟩ :
        Set.range comp)) ⟨?_, ?_⟩)
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have e := hc.comp_eq_comp hc' (congrArg Subtype.val hij)
      apply Subtype.ext
      show i = j
      rw [← hi.choose_spec, ← hj.choose_spec, (h.exists_comp_eq hm' hi.choose).choose_spec,
        (h.exists_comp_eq hm' hj.choose).choose_spec]
      exact e
    · rintro ⟨_, a, rfl⟩
      refine ⟨⟨comp' (f a.1, a.2), _, rfl⟩, Subtype.ext ?_⟩
      refine hc'.comp_eq_comp hc ?_
      exact ((h.exists_comp_eq hm' _).choose_spec.symm.trans
        (⟨_, rfl⟩ : ∃ w, comp' w = comp' (f a.1, a.2)).choose_spec)
  obtain rfl : k' = k := by
    rw [← hm'.card_range_add_loops, ← hm.card_range_add_loops, hcard, hloops]
  obtain ⟨σ, φ, -, hplace⟩ := hc.exists_reparam hc'
  have hσ : ∀ a : P.Dart, σ (comp a) = comp' (f a.1, a.2) := fun a => (hplace a).1
  refine ⟨D'.reindex σ, fun w => σ.symm (comp' w), par', ?_, hm'.reindex σ, fun a => ?_⟩
  · exact (hL'.reindex σ).of_isotopic (h.isotopicB hm hm' hjoin hL hL' hσ).symm
  · show σ.symm (comp' (f a.1, a.2)) = comp a
    rw [← hσ a, σ.symm_apply_apply]

end PD

end Diagram
