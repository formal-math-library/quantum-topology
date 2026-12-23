/-
The common points of three arcs forming a triangle lie on the open arcs.
-/
import Canon.Lemmas.Diagram.EventArcVertices

/-!
# Common points of the arcs of a triangle

The pattern `Diagram.IsTriangleArcs` describes three arcs of a system of closed plane curves
which have no double points and meet pairwise in exactly one point, with parameters in the open
arcs.  For a system of period `2π` no common point of such arcs has one of its parameter points
at an end of an arc: `Diagram.IsTriangleArcs.inArc_of_eq`.
-/

open Set

namespace Diagram

variable {n : ℕ}

open PlaneDiagram

/-- **No common point of a triangle pattern lies at an end of an arc.**  Let the arcs `[a, b]`,
`[a', b']`, `[a'', b'']` of the curves `i`, `j`, `k` of the system `D`, of period `2π`, have no
double points and meet pairwise exactly once, at parameters of the open arcs.  If two different
points of the circles on the closed arcs have the same image under `D`, then the first of them
lies on one of the open arcs. -/
theorem IsTriangleArcs.inArc_of_eq {D : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {i j k : Fin n}
    {a b a' b' a'' b'' : ℝ} {x y z : ℝ × ℝ}
    (ht : IsTriangleArcs D i j k a b a' b' a'' b'' x y z)
    (hD : ∀ l, Function.Periodic (D l) (2 * Real.pi)) {l m : Fin n} {u v : ℝ}
    (hne : ¬ SameParam l m u v)
    (hu : OnArc i a b l u ∨ OnArc j a' b' l u ∨ OnArc k a'' b'' l u)
    (hv : OnArc i a b m v ∨ OnArc j a' b' m v ∨ OnArc k a'' b'' m v) (heq : D l u = D m v) :
    InArc i a b l u ∨ InArc j a' b' l u ∨ InArc k a'' b'' l u := by
  have hper : ∀ {l m : Fin n} {u v : ℝ} (c c' : ℤ), D l u = D m v →
      D l (u + c * (2 * Real.pi)) = D m (v + c' * (2 * Real.pi)) := by
    intro l m u v c c' heq
    rw [(hD l).int_mul c u, (hD m).int_mul c' v, heq]
  rcases hu with ⟨hl, c, hc₁⟩ | ⟨hl, c, hc₁⟩ | ⟨hl, c, hc₁⟩ <;>
    rcases hv with ⟨hm, c', hc₂⟩ | ⟨hm, c', hc₂⟩ | ⟨hm, c', hc₂⟩ <;> subst l m
  · -- both points on the first arc
    exact absurd (sameParam_of_add_eq_add (ht.injOn₁ hc₁ hc₂ (hper c c' heq))) hne
  · -- the first and the second arc
    have e1 : u + c * (2 * Real.pi) = x.1 :=
      congrArg Prod.fst ((ht.eq_iff₁₂ _ hc₁ _ hc₂).1 (hper c c' heq))
    exact Or.inl ⟨rfl, c, e1 ▸ ht.mem₁₂.1⟩
  · -- the first and the third arc
    have e1 : u + c * (2 * Real.pi) = y.1 :=
      congrArg Prod.fst ((ht.eq_iff₁₃ _ hc₁ _ hc₂).1 (hper c c' heq))
    exact Or.inl ⟨rfl, c, e1 ▸ ht.mem₁₃.1⟩
  · -- the second and the first arc
    have e1 : u + c * (2 * Real.pi) = x.2 :=
      congrArg Prod.snd ((ht.eq_iff₁₂ _ hc₂ _ hc₁).1 (hper c' c heq.symm))
    exact Or.inr (Or.inl ⟨rfl, c, e1 ▸ ht.mem₁₂.2⟩)
  · -- both points on the second arc
    exact absurd (sameParam_of_add_eq_add (ht.injOn₂ hc₁ hc₂ (hper c c' heq))) hne
  · -- the second and the third arc
    have e1 : u + c * (2 * Real.pi) = z.1 :=
      congrArg Prod.fst ((ht.eq_iff₂₃ _ hc₁ _ hc₂).1 (hper c c' heq))
    exact Or.inr (Or.inl ⟨rfl, c, e1 ▸ ht.mem₂₃.1⟩)
  · -- the third and the first arc
    have e1 : u + c * (2 * Real.pi) = y.2 :=
      congrArg Prod.snd ((ht.eq_iff₁₃ _ hc₂ _ hc₁).1 (hper c' c heq.symm))
    exact Or.inr (Or.inr ⟨rfl, c, e1 ▸ ht.mem₁₃.2⟩)
  · -- the third and the second arc
    have e1 : u + c * (2 * Real.pi) = z.2 :=
      congrArg Prod.snd ((ht.eq_iff₂₃ _ hc₂ _ hc₁).1 (hper c' c heq.symm))
    exact Or.inr (Or.inr ⟨rfl, c, e1 ▸ ht.mem₂₃.2⟩)
  · -- both points on the third arc
    exact absurd (sameParam_of_add_eq_add (ht.injOn₃ hc₁ hc₂ (hper c c' heq))) hne

end Diagram
