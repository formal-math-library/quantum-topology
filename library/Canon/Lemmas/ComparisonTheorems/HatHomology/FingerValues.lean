/-
Non-negative domains between the matched generators of a finger vanish at the far points.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Potential

/-!
# Domains between matched generators of a finger

A finger of the upper circles matches each generator with its translate, and the generators with one
of the two new crossings in pairs.  Matched generators lie in the same windows of the lower circles.
So a disk or triangle between them passes no window in total, and its values at the far points are
those of a periodic domain of an admissible diagram.  If they are not negative and vanish at the
basepoints, they are all zero.

## Main results

* `ComparisonTheorems.HatHomology.eqOn_zero_of_finger`: the values at the far points.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily Manifold3 FloerAnalysis FloerAnalysis.HS
open FarFloer.Signs

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {d : ℕ}
  {a b c : Fin d → Circle → S} {Q K w : Set S} {circ : S → Fin d} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {q : S → ZMod 4 → S} {k₀ : Fin d} {lo₀ hi₀ : ℝ}
  {side : S → ℤ}

/-- **Matched generators of a finger.**  A disk or triangle between two generators in the same
windows vanishes at all far points if it is not negative and vanishes at the basepoints. -/
theorem eqOn_zero_of_finger (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hfar : IsWindowData a b Q K circ lo hi ch q) (hwQ : w ⊆ Q) (hcK : Disjoint (circleSet c) K)
    (hadm : IsAdmissibleDiagram univ a b w)
    (hK₀ : a k₀ (Circle.exp lo₀) ∈ K ∧ a k₀ (Circle.exp hi₀) ∈ K)
    (hside : ∀ f : S → ℤ, (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c,
        ∀ u' ∈ connectedComponentIn ((univ \ (circleSet a ∪ circleSet b)) \ circleSet c) u,
          f u' = f u) →
      ∀ m n : ℤ, HasJump f (a k₀) hi₀ m → HasJump f (a k₀) lo₀ n →
      ∀ u ∈ Q, ∀ v ∈ Q, v ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) u →
        f v - f u = (side v - side u) * (m - n))
    {x v : SymmetricProductSpace S d} {s t : Fin d → ℝ}
    (hs : SymmetricProductSpace.mk (fun k => a k (Circle.exp (s k))) = x)
    (ht : SymmetricProductSpace.mk (fun k => a k (Circle.exp (t k))) = v)
    (hwin : ∀ p ∈ circleSet a ∩ circleSet b,
      windowCount (lo p) (hi p) (t (circ p)) = windowCount (lo p) (hi p) (s (circ p)))
    (hwin₀ : windowCount lo₀ hi₀ (t k₀) = windowCount lo₀ hi₀ (s k₀)) {f : S → ℤ}
    (hf : (∃ y, IsTriangleDomain a b c x y v f ∨ IsTriangleDomain a c b x y v f) ∨
      ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) x v,
        IsDomain (range ∘ a) (range ∘ c) φ f)
    (hfw : ∀ p ∈ w, f p = 0)
    (hnn : ∀ p ∈ (univ \ (circleSet a ∪ circleSet b)) \ circleSet c, 0 ≤ f p) : EqOn f 0 Q := by
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have hclosed : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → IsClosed (circleSet e) := fun he =>
    isClosed_iUnion_of_finite fun k => (isCompact_range (he.continuous k)).isClosed
  obtain ⟨hconst, A, A', hA, hA', hjump⟩ :=
    exists_jumps_of_isDomain_or ha hc hfar.disjoint hcK hf
  have hAs := exp_eq_of_mk_eq ha (hA.trans hs.symm)
  have hAt := exp_eq_of_mk_eq ha (hA'.trans ht.symm)
  have hpass : HasEdgePassages a b q circ lo hi A A' f := fun p hp =>
    hfar.passage _ (hclosed hc) hcK f hconst p hp _ _ (hjump _ _ (hfar.ends p hp).2)
      (hjump _ _ (hfar.ends p hp).1)
  refine eqOn_zero_of_potential ⟨hclosed ha, hclosed hb⟩ hadm hwQ hfar.off hfar.meets hfar.chart
    hfar.quarter hfw
    (fun p hp => hnn p ⟨hfar.off hp, fun h => disjoint_left.1 hcK h (hfar.subset hp)⟩)
    (fun u hu u' hu' huu => sub_eq_zero.1 ?_) fun p hp => ?_
  · rw [hside f hconst _ _ (hjump _ _ hK₀.2) (hjump _ _ hK₀.1) u hu u' hu' huu,
      crossCount_sub_crossCount, windowCount_eq_of_exp_eq (hAs k₀),
      windowCount_eq_of_exp_eq (hAt k₀), hwin₀, sub_self, mul_zero]
  · rw [hpass.sum_eq hp, windowCount_eq_of_exp_eq (hAs _), windowCount_eq_of_exp_eq (hAt _),
      hwin p hp, sub_self]

end ComparisonTheorems.HatHomology

end
