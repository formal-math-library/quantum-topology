/-
Tame links of the 3-sphere as subsets: tubes and polygons.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.TameLink

/-!
# Tame subsets of the 3-sphere

A subset of the 3-sphere is a finite disjoint union of knots with tubes exactly when it is ambient
isotopic to a polygonal link.  `SharedLemmasB.isTameLink_iff` says this for links given by closed
curves; here the curves are found from the subset.

## Main results

* `ComparisonTheorems.TameLink.exists_closedCurves`: a tame subset of a space is the union of disjoint
  embedded closed curves.
* `ComparisonTheorems.TameLink.isTameLink_iff_exists_isPolygonalLink`: the 3-sphere.
-/

open Set Metric Topology

noncomputable section

namespace ComparisonTheorems.TameLink

/-- A tame subset of a space is the union of finitely many closed curves of period `2π` which are
pairwise disjoint embedded circles. -/
theorem exists_closedCurves {M : Type*} [TopologicalSpace M] {L : Set M}
    (h : QuantumHyperbolic.IsTameLink L) :
    ∃ (n : ℕ) (γ : Fin n → ℝ → M), (∀ i, Continuous (γ i)) ∧
      (∀ i, Function.Periodic (γ i) (2 * Real.pi)) ∧
      (∀ i j s t, γ i s = γ j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ⋃ i, range (γ i) = L := by
  obtain ⟨n, K, hd, rfl, hK⟩ := h
  choose ν hν hνK _ using hK
  have hr : ∀ i, range (fun t : ℝ => ν i (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      K i := fun i => by
    rw [← hνK i]
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rfl, rfl⟩
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact ⟨t, congrArg (fun w => ν i (Circle.exp t, w)) (Subtype.ext hw.symm)⟩
  refine ⟨n, fun i t => ν i (Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩),
    fun i => (hν i).continuous.comp (by fun_prop), fun i t => ?_, fun i j s t hst => ?_,
    iUnion_congr hr⟩
  · simp [Circle.exp_add]
  · obtain rfl : i = j := by
      by_contra hij
      exact disjoint_left.1 (hd hij) (hr i ▸ mem_range_self s) (hr j ▸ ⟨t, hst.symm⟩)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst ((hν i).injective hst))
    exact ⟨rfl, k, by linarith⟩

/-- **Tame links of the 3-sphere are the subsets ambient isotopic to polygonal links.**  A subset
of the 3-sphere is a finite disjoint union of knots with tubes if and only if an ambient isotopy
carries it onto the image of a polygonal link of Euclidean 3-space under the inverse stereographic
projection. -/
theorem isTameLink_iff_exists_isPolygonalLink
    {L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    QuantumHyperbolic.IsTameLink L ↔ ∃ (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 3))),
      Knot.IsPolygonalLink P n ∧ Knot.AmbientIsotopic L (Knot.stereoInv '' P) := by
  constructor
  · intro h
    obtain ⟨n, γ, hc, hp, hi, rfl⟩ := exists_closedCurves h
    obtain ⟨-, -, -, P, hP, hiso⟩ := (SharedLemmasB.isTameLink_iff hc hp hi).2
      (SharedLemmasB.isTameLink_iff_quantumHyperbolic.2 h)
    exact ⟨n, P, hP, hiso⟩
  · rintro ⟨n, P, hP, hiso⟩
    obtain ⟨γ, hγ, rfl⟩ := Knot.exists_isTameLink_of_ambientIsotopic hP hiso
    exact SpineCalculus.isTameLink_iUnion_range hγ

end ComparisonTheorems.TameLink
