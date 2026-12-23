/-
A triangle that does not join a generator to its translate is a non-zero domain outside the band.
-/
import Canon.Lemmas.FloerAnalysis.HS.Acyclic
import Canon.Lemmas.FloerAnalysis.HS.Collapse
import Canon.Lemmas.Manifold3.CrossingChart

/-!
# The triangles that join a generator to another one's translate form no cycle

Fix in every quarter of every crossing of `α` and `β` a point outside the thin band, with the
basepoints and a point of every region.  If the values of a triangle domain at these four points
of each crossing have as alternating sum the difference of the corners of the generator and of
the one whose translate is the third vertex, the values extend to a domain of `(α, β)` between
the two generators.  When the generators differ it is not zero.  So the relation of being joined
by a non-negative triangle has no cycle among different generators, as Ozsváth and Szabó's
Proposition 9.8 needs.

## Main results

* `FloerAnalysis.HS.exists_isDomainBetween`: the domain seen from outside the band.
* `FloerAnalysis.HS.not_transGen_self_of_outside`: no cycle.
-/

open Set HeegaardFloer Manifold3

namespace FloerAnalysis.HS

variable {S : Type*} [TopologicalSpace S] {G : Type*}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {corner : G → S → ℤ}

/-- The values at the chosen points of a function constant on the regions of three families extend
to a domain of the first two. -/
theorem exists_isDomainBetween {A A' b D Q : Set S} (hbQ : b ⊆ Q) (hQT : Q ⊆ univ \ (A ∪ A'))
    (hQ : ∀ x ∈ univ \ (A ∪ A'), (connectedComponentIn (univ \ (A ∪ A')) x ∩ Q).Nonempty)
    (hjoin : ∀ q ∈ Q, ∀ q' ∈ Q, q' ∈ connectedComponentIn (univ \ (A ∪ A')) q →
      q' ∈ connectedComponentIn ((univ \ (A ∪ A')) \ D) q)
    (hch : ∀ p ∈ A ∩ A', IsCrossingChart univ A A' p (ch p))
    {q : S → ZMod 4 → S} (hq : ∀ p ∈ A ∩ A', ∀ j, q p j ∈ cornerSet (ch p) j ∩ Q)
    {x y : G} {f : S → ℤ}
    (hf : ∀ u ∈ (univ \ (A ∪ A')) \ D,
      ∀ v ∈ connectedComponentIn ((univ \ (A ∪ A')) \ D) u, f v = f u)
    (hfb : ∀ v ∈ b, f v = 0) (hfQ : ∀ v ∈ Q, 0 ≤ f v)
    (hcorner : ∀ p ∈ A ∩ A',
      ∑ j : ZMod 4, (-1) ^ j.val * f (q p j) = corner x p - corner y p) :
    ∃ φ, IsDomainBetween A A' b ch corner x y φ ∧ (∀ v ∈ univ \ (A ∪ A'), 0 ≤ φ v) ∧
      EqOn φ f Q := by
  obtain ⟨φ, hφQ, hφ, hval⟩ := exists_extension f hQ hQT hjoin hf
  refine ⟨φ, ⟨hφ, fun v hv => (hφQ (hbQ hv)).trans (hfb v hv), fun p hp r hr => ?_⟩,
    fun v hv => ?_, hφQ⟩
  · rw [← hcorner p hp]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hT := (hch p hp).cornerSet_subset j
    have hmem : r j ∈ connectedComponentIn (univ \ (A ∪ A')) (q p j) :=
      ((hch p hp).isPreconnected_cornerSet j).subset_connectedComponentIn (hq p hp j).1 hT (hr j)
    rw [hφ _ (hT (hq p hp j).1) _ hmem, hφQ (hq p hp j).2]
  · obtain ⟨u, hu, he⟩ := hval v hv
    exact he ▸ hfQ u hu

variable {d : ℕ} {a c : Fin d → Circle → S} {b Q D : Set S}

/-- Let each related pair of generators carry a function constant on the regions of three
families, non-negative and with the corners of the two generators at the chosen points outside
the band.  If the corners tell generators apart and the diagram of the first two families is
admissible, the relation between different generators has no cycle. -/
theorem not_transGen_self_of_outside [LocallyConnectedSpace S]
    (hclosed : IsClosed (circleSet a) ∧ IsClosed (circleSet c))
    (hadm : IsAdmissibleDiagram univ a c b)
    (hbQ : b ⊆ Q) (hQT : Q ⊆ univ \ (circleSet a ∪ circleSet c))
    (hQ : ∀ x ∈ univ \ (circleSet a ∪ circleSet c),
      (connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) x ∩ Q).Nonempty)
    (hjoin : ∀ q ∈ Q, ∀ q' ∈ Q,
      q' ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet c)) q →
        q' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) q)
    (hch : ∀ p ∈ circleSet a ∩ circleSet c,
      IsCrossingChart univ (circleSet a) (circleSet c) p (ch p))
    (hinj : ∀ x y : G, (∀ p ∈ circleSet a ∩ circleSet c, corner x p = corner y p) → x = y)
    {q : S → ZMod 4 → S}
    (hq : ∀ p ∈ circleSet a ∩ circleSet c, ∀ j, q p j ∈ cornerSet (ch p) j ∩ Q)
    {r : G → G → Prop}
    (hr : ∀ x y, r x y → x ≠ y ∧ ∃ f : S → ℤ,
      (∀ u ∈ (univ \ (circleSet a ∪ circleSet c)) \ D,
        ∀ v ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet c)) \ D) u, f v = f u) ∧
      (∀ v ∈ b, f v = 0) ∧ (∀ v ∈ Q, 0 ≤ f v) ∧
      ∀ p ∈ circleSet a ∩ circleSet c,
        ∑ j : ZMod 4, (-1) ^ j.val * f (q p j) = corner x p - corner y p)
    (x : G) : ¬ Relation.TransGen r x x := by
  refine not_transGen_self (b := b) (corner := corner) hclosed hch hadm (fun y z hyz => ?_) x
  obtain ⟨hne, f, hf, hfb, hfQ, hcorner⟩ := hr y z hyz
  obtain ⟨φ, hφ, hφ0, -⟩ := exists_isDomainBetween hbQ hQT hQ hjoin hch hq hf hfb hfQ hcorner
  refine ⟨φ, hφ, hφ0, ?_⟩
  by_contra! hzero
  refine hne (hinj y z fun p hp => sub_eq_zero.1 ?_)
  rw [← hφ.2.2 p hp (q p) fun j => (hq p hp j).1]
  exact Finset.sum_eq_zero fun j _ => by
    rw [hzero _ ((hch p hp).cornerSet_subset j (hq p hp j).1), mul_zero]

end FloerAnalysis.HS
