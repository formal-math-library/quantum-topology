/-
Links of Euclidean 3-space whose vertical projection is a clasp.
-/
import Canon.Lemmas.Diagram.ClaspMarking
import Canon.Lemmas.Diagram.LinkVelocity
import Canon.Lemmas.Diagram.OfLink
import Canon.Lemmas.Diagram.PlaneExamples

/-!
# Links that project to a clasp

A parametrized link of `ℝ³` is in *clasp position* (`Diagram.IsClaspLink`) when its vertical
projection is immersed and has no other double points than `2 k` transversal crossings of one
component, the clasp, with other components, the strands, arranged as in
`Diagram.PlaneDiagram.IsClasp`: along the clasp the strands are met in the order
`s₁, ..., s_k, s_k, ..., s₁`, the clasp lies above the strand at the first `k` crossings and
below it at the last `k`, and each strand crosses the clasp in opposite directions at its two
crossings.  The vertical projection of such a link is a plane diagram and a clasp
(`Diagram.IsClaspLink.exists_isClasp`).
-/

open scoped Manifold ContDiff

open Set

namespace Diagram

variable {n : ℕ}

/-- The link `L` of `ℝ³` is in clasp position with `k` strands: its vertical projection is
immersed; the component `cl` passes, at the increasing parameters `a c` of one period, over or
under the point of the component `st c ≠ cl` with the parameter `b c`; these are the only double
points of the projection; the crossings `c` and `2 k - 1 - c` lie on the same strand, which has no
other; the clasp is above the strand at the first `k` crossings and below it at the last `k`; the
crossings are transversal, and a strand crosses the clasp in opposite directions at its two
crossings. -/
structure IsClaspLink (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (k : ℕ) (cl : Fin n) (st : Fin (2 * k) → Fin n) (a b : Fin (2 * k) → ℝ) : Prop where
  /-- The vertical projection is immersed. -/
  immersed : ∀ i t, vertProj (deriv (L i) t) ≠ 0
  /-- The strands are not the clasp. -/
  st_ne : ∀ c, st c ≠ cl
  /-- The crossings `c` and `2 k - 1 - c` lie on the same strand. -/
  st_rev : ∀ c, st (Fin.rev c) = st c
  /-- A strand carries only two crossings. -/
  st_eq : ∀ c c', st c = st c' → c' = c ∨ c' = Fin.rev c
  /-- The parameters of the crossings on the clasp increase. -/
  strictMono : StrictMono a
  /-- The parameters of the crossings on the clasp lie in one period. -/
  lt_add : ∀ c c', a c < a c' + 2 * Real.pi
  /-- The clasp and the strand have the same projection at the crossing. -/
  apply_eq : ∀ c, vertProj (L cl (a c)) = vertProj (L (st c) (b c))
  /-- The projection has no other double points. -/
  complete : ∀ i j s t, vertProj (L i s) = vertProj (L j t) → ¬ SameParam i j s t →
    ∃ c, (SameParam i cl s (a c) ∧ SameParam j (st c) t (b c)) ∨
      (SameParam j cl t (a c) ∧ SameParam i (st c) s (b c))
  /-- The strand lies above the clasp at the last `k` crossings. -/
  height_iff : ∀ c, L cl (a c) 2 < L (st c) (b c) 2 ↔ k ≤ c.val
  /-- The crossings are transversal. -/
  det_ne : ∀ c,
    planeDet (vertProj (deriv (L cl) (a c))) (vertProj (deriv (L (st c)) (b c))) ≠ 0
  /-- A strand crosses the clasp in opposite directions at its two crossings. -/
  det_rev : ∀ c,
    0 < planeDet (vertProj (deriv (L cl) (a (Fin.rev c))))
        (vertProj (deriv (L (st (Fin.rev c))) (b (Fin.rev c)))) ↔
      ¬ 0 < planeDet (vertProj (deriv (L cl) (a c))) (vertProj (deriv (L (st c)) (b c)))

namespace IsClaspLink

variable {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} {k : ℕ}
  {cl : Fin n} {st : Fin (2 * k) → Fin n} {a b : Fin (2 * k) → ℝ}

/-- The double points of the projection of a link in clasp position are transversal. -/
theorem linearIndependent (h : IsClaspLink L k cl st a b) {i j : Fin n} {s t : ℝ}
    (he : vertProj (L i s) = vertProj (L j t)) (hne : ¬ SameParam i j s t) :
    LinearIndependent ℝ ![vertProj (deriv (L i) s), vertProj (deriv (L j) t)] := by
  obtain ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h.complete i j s t he hne
  · rw [deriv_link_eq_of_sameParam L h1, deriv_link_eq_of_sameParam L h2]
    exact linearIndependent_of_planeDet_ne_zero (h.det_ne c)
  · rw [deriv_link_eq_of_sameParam L h1, deriv_link_eq_of_sameParam L h2]
    refine linearIndependent_of_planeDet_ne_zero ?_
    rw [planeDet_swap]
    exact neg_ne_zero.2 (h.det_ne c)

/-- The projection of a link in clasp position has no triple points. -/
theorem no_triple (h : IsClaspLink L k cl st a b) {i j l : Fin n} {s t u : ℝ}
    (he : vertProj (L i s) = vertProj (L j t)) (he' : vertProj (L j t) = vertProj (L l u)) :
    SameParam i j s t ∨ SameParam j l t u ∨ SameParam i l s u := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  obtain ⟨c₁, ⟨hi, hj⟩ | ⟨hj, hi⟩⟩ := h.complete i j s t he h1 <;>
    obtain ⟨c₂, ⟨hj', hl⟩ | ⟨hl, hj'⟩⟩ := h.complete j l t u he' h2
  · exact h.st_ne c₁ (hj.symm.trans hj').1
  · have hc : c₁ = c₂ := by
      by_contra hc
      have e : vertProj (L cl (a c₁)) = vertProj (L cl (a c₂)) := by
        rw [← PlaneDiagram.link_apply_eq_of_sameParam L hi,
          ← PlaneDiagram.link_apply_eq_of_sameParam L hl, he, he']
      have hsp : ¬ SameParam cl cl (a c₁) (a c₂) := fun hs =>
        hc (eq_of_sameParam_of_strictMono h.strictMono h.lt_add hs)
      obtain ⟨c, ⟨-, hx⟩ | ⟨-, hx⟩⟩ := h.complete cl cl (a c₁) (a c₂) e hsp
      · exact h.st_ne c hx.1.symm
      · exact h.st_ne c hx.1.symm
    subst hc
    exact h3 (hi.trans hl.symm)
  · have hc : c₁ = c₂ := eq_of_sameParam_of_strictMono h.strictMono h.lt_add (hj.symm.trans hj')
    subst hc
    exact h3 (hi.trans hl.symm)
  · exact h.st_ne c₂ (hj'.symm.trans hj).1

/-- **The projection of a link in clasp position is a clasp.** -/
theorem exists_isClasp (h : IsClaspLink L k cl st a b) :
    ∃ D : PlaneDiagram n, D.IsProjectionOf L ∧ D.IsClasp k cl st a b := by
  have hdiff : ∀ i t, DifferentiableAt ℝ (L i) t := fun i t =>
    (L.contDiff i).differentiable (by simp) t
  refine ⟨PlaneDiagram.ofLink L h.immersed (fun i j s t he hne => h.linearIndependent he hne)
    (fun i j l s t u he he' => h.no_triple he he'),
    PlaneDiagram.isProjectionOf_ofLink _ _ _ _, ?_⟩
  have hproj := PlaneDiagram.isProjectionOf_ofLink L h.immersed
    (fun i j s t he hne => h.linearIndependent he hne)
    (fun i j l s t u he he' => h.no_triple he he')
  refine ⟨h.st_ne, h.st_rev, h.st_eq, h.strictMono, h.lt_add, h.apply_eq, h.complete,
    fun c => ?_, fun c => ?_⟩
  · rw [← h.height_iff c]
    exact hproj.2 (st c) cl (b c) (a c) (h.apply_eq c).symm (fun hs => h.st_ne c hs.1)
  · show 0 < planeDet (deriv (fun t => vertProj (L cl t)) (a (Fin.rev c)))
        (deriv (fun t => vertProj (L (st (Fin.rev c)) t)) (b (Fin.rev c))) ↔
      ¬ 0 < planeDet (deriv (fun t => vertProj (L cl t)) (a c))
        (deriv (fun t => vertProj (L (st c) t)) (b c))
    rw [deriv_vertProj_comp (hdiff _ _), deriv_vertProj_comp (hdiff _ _),
      deriv_vertProj_comp (hdiff _ _), deriv_vertProj_comp (hdiff _ _)]
    exact h.det_rev c

end IsClaspLink

end Diagram
