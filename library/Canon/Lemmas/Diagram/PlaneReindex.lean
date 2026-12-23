/-
Plane diagrams with their components renumbered: Reidemeister moves.
-/
import Canon.Diagram.PlaneMoves
import Canon.Diagram.Presents
import Canon.Diagram.Projection
import Canon.Lemmas.Diagram.PlaneSymmetry
import Canon.Lemmas.Diagram.PresentsNatural

/-!
# Renumbering the components of a plane diagram

The diagram `D.reindex σ` is the diagram `D` with its components renumbered by the permutation
`σ`: its `j`-th curve is the curve of `D` with the number `σ j`.  Nothing of what one sees in the
plane changes.  That the renumbered diagram is the vertical projection of the renumbered link,
and that a code placed on a diagram is placed on the renumbered diagram, is proved in
`Canon.Lemmas.Diagram.PlaneNatural` and `Canon.Lemmas.Diagram.PresentsNatural`; here:

* `Diagram.PlaneDiagram.AddsKink.reindex`, `Diagram.PlaneDiagram.AddsBigon.reindex`,
  `Diagram.PlaneDiagram.SlidesTriangle.reindex`: two diagrams that differ by a Reidemeister move
  still do so when both are renumbered in the same way.
-/

open scoped Manifold ContDiff

namespace Diagram

/-- A permutation of the numbers of the circles does not change which parameter points are the
same point. -/
theorem sameParam_apply_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} {s t : ℝ} :
    SameParam (σ i) (σ j) s t ↔ SameParam i j s t :=
  ⟨fun h => ⟨σ.injective h.1, h.2⟩, fun h => ⟨congrArg σ h.1, h.2⟩⟩

namespace PlaneDiagram

variable {n : ℕ}

/-- The `j`-th curve of the renumbered diagram is the curve of the diagram with the number
`σ j`. -/
theorem reindex_apply (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    (D.reindex σ) j = D (σ j) := rfl

/-- The curve with the number `σ⁻¹ i` of the renumbered diagram is the `i`-th curve of the
diagram. -/
theorem reindex_symm_apply (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (D.reindex σ) (σ.symm i) = D i := by
  rw [reindex_apply, Equiv.apply_symm_apply]

/-- The overcrossings of the renumbered diagram. -/
theorem reindex_isOver (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (j : Fin n) (t : ℝ) :
    (D.reindex σ).IsOver j t ↔ D.IsOver (σ j) t := Iff.rfl

/-- The overcrossings of the renumbered diagram on its curve with the number `σ⁻¹ i`. -/
theorem reindex_isOver_symm (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (i : Fin n) (t : ℝ) :
    (D.reindex σ).IsOver (σ.symm i) t ↔ D.IsOver i t := by
  rw [reindex_isOver, Equiv.apply_symm_apply]

/-- A point lies on the closed arc of the circle `σ⁻¹ i` exactly when the point with the number
of its circle changed by `σ` lies on that arc of the circle `i`. -/
theorem onArc_symm_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : ℝ) (j : Fin n) (u : ℝ) :
    OnArc (σ.symm i) a b j u ↔ OnArc i a b (σ j) u := by
  unfold OnArc
  rw [Equiv.eq_symm_apply]

/-- A point lies on the open arc of the circle `σ⁻¹ i` exactly when the point with the number
of its circle changed by `σ` lies on that arc of the circle `i`. -/
theorem inArc_symm_apply (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : ℝ) (j : Fin n) (u : ℝ) :
    InArc (σ.symm i) a b j u ↔ InArc i a b (σ j) u := by
  unfold InArc
  rw [Equiv.eq_symm_apply]

/-- The double points of an arc of the renumbered diagram. -/
theorem arcSelfMeet_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (a b : ℝ) : (D.reindex σ).arcSelfMeet (σ.symm i) a b = D.arcSelfMeet i a b := by
  unfold arcSelfMeet
  rw [reindex_symm_apply]

/-- The points where two arcs of the renumbered diagram meet. -/
theorem arcMeet_reindex (D : PlaneDiagram n) (σ : Equiv.Perm (Fin n)) (i : Fin n) (a b : ℝ)
    (j : Fin n) (a' b' : ℝ) :
    (D.reindex σ).arcMeet (σ.symm i) a b (σ.symm j) a' b' = D.arcMeet i a b j a' b' := by
  unfold arcMeet
  rw [reindex_symm_apply, reindex_symm_apply]

/-- A disc meets the renumbered diagram in the renumbered arcs. -/
theorem MeetsDisc.reindex {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {C O : Fin n → ℝ → Prop} (h : D.MeetsDisc c r C O) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).MeetsDisc c r (fun j u => C (σ j) u) (fun j u => O (σ j) u) :=
  ⟨fun j u => h.1 (σ j) u, fun j u => h.2 (σ j) u⟩

/-- Two diagrams that differ only inside a disc still do so when both are renumbered in the same
way. -/
theorem ChangedInDisc.reindex {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {C O : Fin n → ℝ → Prop} (h : ChangedInDisc D D' c r C O) (σ : Equiv.Perm (Fin n)) :
    ChangedInDisc (D.reindex σ) (D'.reindex σ) c r (fun j u => C (σ j) u)
      (fun j u => O (σ j) u) :=
  ⟨fun j u hO => h.1 (σ j) u hO, h.2.1.reindex σ, h.2.2.reindex σ⟩

/-- A kink added to a diagram is a kink added to the renumbered diagram. -/
theorem AddsKink.reindex {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i : Fin n} {a b s t : ℝ} (h : D.AddsKink D' c r i a b s t) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).AddsKink (D'.reindex σ) c r (σ.symm i) a b s t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · have h := h1.reindex σ
    simp only [← onArc_symm_apply, ← inArc_symm_apply] at h
    exact h
  · rw [arcSelfMeet_reindex]
    exact h2
  · rw [arcSelfMeet_reindex]
    exact h3

/-- A strand pushed over another in a diagram is pushed over it in the renumbered diagram. -/
theorem AddsBigon.reindex {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j : Fin n} {a b a' b' : ℝ} {p q : ℝ × ℝ} (h : D.AddsBigon D' c r i j a b a' b' p q)
    (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).AddsBigon (D'.reindex σ) c r (σ.symm i) (σ.symm j) a b a' b' p q := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h8, ?_, ?_⟩
  · have h := h1.reindex σ
    simp only [← onArc_symm_apply, ← inArc_symm_apply] at h
    exact h
  · rw [arcSelfMeet_reindex]
    exact h2
  · rw [arcSelfMeet_reindex]
    exact h3
  · rw [arcMeet_reindex]
    exact h4
  · rw [arcSelfMeet_reindex]
    exact h5
  · rw [arcSelfMeet_reindex]
    exact h6
  · rw [arcMeet_reindex]
    exact h7
  · rw [reindex_isOver_symm]
    exact h9
  · rw [reindex_isOver_symm]
    exact h10

/-- A triangle of three arcs of a diagram is a triangle of the renumbered diagram. -/
theorem IsTriangle.reindex {D : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (h : D.IsTriangle c r i j k a b a' b' a'' b'' x y z) (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).IsTriangle c r (σ.symm i) (σ.symm j) (σ.symm k) a b a' b' a'' b'' x y z := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := h1.reindex σ
    simp only [← onArc_symm_apply, ← inArc_symm_apply] at h
    exact h
  · rw [arcSelfMeet_reindex]
    exact h2
  · rw [arcSelfMeet_reindex]
    exact h3
  · rw [arcSelfMeet_reindex]
    exact h4
  · rw [arcMeet_reindex]
    exact h5
  · rw [arcMeet_reindex]
    exact h6
  · rw [arcMeet_reindex]
    exact h7
  · rw [reindex_isOver_symm]
    exact h8
  · rw [reindex_isOver_symm]
    exact h9
  · rw [reindex_isOver_symm]
    exact h10

/-- A strand moved across a crossing of a diagram is moved across it in the renumbered
diagram. -/
theorem SlidesTriangle.reindex {D D' : PlaneDiagram n} {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {i j k : Fin n} {a b a' b' a'' b'' : ℝ} {x y z x' y' z' : ℝ × ℝ}
    (h : D.SlidesTriangle D' c r i j k a b a' b' a'' b'' x y z x' y' z')
    (σ : Equiv.Perm (Fin n)) :
    (D.reindex σ).SlidesTriangle (D'.reindex σ) c r (σ.symm i) (σ.symm j) (σ.symm k) a b a' b'
      a'' b'' x y z x' y' z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨fun l u hi hj hk => ?_, h2.reindex σ, h3.reindex σ, h4, h5, h6⟩
  rw [inArc_symm_apply] at hi hj hk
  exact h1 (σ l) u hi hj hk

end PlaneDiagram

end Diagram
