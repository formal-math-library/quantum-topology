/-
Positive domains between generators cannot go round a cycle in an admissible diagram.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Mathlib.Logic.Relation

/-!
# Acyclicity from admissibility

In the proof of Ozsváth and Szabó's Proposition 9.8 the triangles that leave the thin region
between the curves `β` and their translates lower an energy.  Seen outside the thin region such
a triangle is a non-zero, non-negative domain of the diagram `(α, β)` whose corners are those of
two generators.  Admissibility alone forbids a cycle of them, which is all that the energy was
used for.

## Main results

* `FloerAnalysis.HS.IsDomainBetween`: the bookkeeping for such a domain.
* `FloerAnalysis.HS.not_transGen_self`: a relation carried by non-negative, non-zero domains
  between the generators has no cycle.
-/

open Set HeegaardFloer Manifold3

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] {G : Type*}

/-- `φ` is constant on the regions, vanishes at the points of `b`, and at every crossing `p` its
alternating sum over the quarters of the chart `ch p` is `corner x p - corner y p`.  The number
`corner x p` is that of the corners of a domain at the generator `x`: up to the sign of the chart,
one if `p` is a point of `x`. -/
def IsDomainBetween (A A' b : Set S) (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ)
    (corner : G → S → ℤ) (x y : G) (φ : S → ℤ) : Prop :=
  (∀ u ∈ univ \ (A ∪ A'), ∀ v ∈ connectedComponentIn (univ \ (A ∪ A')) u, φ v = φ u) ∧
    (∀ v ∈ b, φ v = 0) ∧
    ∀ p ∈ A ∩ A', ∀ q : ZMod 4 → S, (∀ j, q j ∈ HeegaardFloer.cornerSet (ch p) j) →
      ∑ j : ZMod 4, (-1) ^ j.val * φ (q j) = corner x p - corner y p

variable {A A' b : Set S} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {corner : G → S → ℤ}
  {x y z : G} {φ ψ : S → ℤ}

/-- Domains between successive generators add. -/
theorem IsDomainBetween.add (h : IsDomainBetween A A' b ch corner x y φ)
    (h' : IsDomainBetween A A' b ch corner y z ψ) :
    IsDomainBetween A A' b ch corner x z (φ + ψ) := by
  refine ⟨fun u hu v hv => ?_, fun v hv => ?_, fun p hp q hq => ?_⟩
  · simp [h.1 u hu v hv, h'.1 u hu v hv]
  · simp [h.2.1 v hv, h'.2.1 v hv]
  · simp [mul_add, Finset.sum_add_distrib, h.2.2 p hp q hq, h'.2.2 p hp q hq]

/-- A domain from a generator to itself is periodic. -/
theorem IsDomainBetween.isPeriodicDomain [LocallyConnectedSpace S] (hA : IsClosed A)
    (hA' : IsClosed A') (hch : ∀ p ∈ A ∩ A', IsCrossingChart univ A A' p (ch p))
    (h : IsDomainBetween A A' b ch corner x x φ) : IsPeriodicDomain univ A A' b φ :=
  isPeriodicDomain_of_isSplit (isSplit_of_forall_exists hA hA' h.1 fun p hp =>
    ⟨ch p, hch p hp, fun q hq => by rw [h.2.2 p hp q hq, sub_self]⟩) h.2.1

variable {d : ℕ} {a c : Fin d → Circle → S}

/-- In an admissible diagram, a relation on generators each of whose pairs has a non-negative
domain between them that is not zero has no cycle. -/
theorem not_transGen_self [LocallyConnectedSpace S]
    (hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet c))
    (hch : ∀ p ∈ circleSet a ∩ circleSet c,
      IsCrossingChart univ (circleSet a) (circleSet c) p (ch p))
    (hadm : IsAdmissibleDiagram univ a c b) {r : G → G → Prop}
    (hr : ∀ x y, r x y → ∃ φ, IsDomainBetween (circleSet a) (circleSet c) b ch corner x y φ ∧
      (∀ v ∈ univ \ (circleSet a ∪ circleSet c), 0 ≤ φ v) ∧
      ∃ v ∈ univ \ (circleSet a ∪ circleSet c), φ v ≠ 0) (x : G) :
    ¬ Relation.TransGen r x x := by
  intro hx
  have key : ∀ y, Relation.TransGen r x y → ∃ φ,
      IsDomainBetween (circleSet a) (circleSet c) b ch corner x y φ ∧
        (∀ v ∈ univ \ (circleSet a ∪ circleSet c), 0 ≤ φ v) ∧
          ∃ v ∈ univ \ (circleSet a ∪ circleSet c), φ v ≠ 0 := by
    intro y hy
    induction hy with
    | single h => exact hr _ _ h
    | tail _ h ih =>
      obtain ⟨φ, hφ, hφ0, v, hv, hφv⟩ := ih
      obtain ⟨ψ, hψ, hψ0, -⟩ := hr _ _ h
      refine ⟨φ + ψ, hφ.add hψ, fun u hu => add_nonneg (hφ0 u hu) (hψ0 u hu), v, hv, ?_⟩
      have := hφ0 v hv
      have := hψ0 v hv
      simp only [Pi.add_apply]
      omega
  obtain ⟨φ, hφ, hφ0, v, hv, hφv⟩ := key x hx
  exact hφv (hadm φ (hφ.isPeriodicDomain hclosed.1 hclosed.2 hch) hφ0 v hv)

end FloerAnalysis.HS
