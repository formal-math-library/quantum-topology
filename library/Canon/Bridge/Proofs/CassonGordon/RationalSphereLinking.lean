/-
The nonsingular linking pairing of a prime power cyclic branched cover.
-/
import Canon.Lemmas.CassonGordon.RationalSphere.Basic
import Canon.Bridge.Proofs.Manifold3.ClosedLinkingPairing

/-!
# The linking pairing of a cyclic branched cover of prime power order

The symmetric linking pairing of a closed connected oriented 3-manifold has trivial radical
(`Manifold3.exists_isLinkingPairing_of_closed`), so it is nonsingular on the `n`-fold smooth
cyclic branched cover along a knot for a prime power `n`, whose first homology is finite.

* `Knot.IsSmoothCyclicBranchedCover.exists_isLinkingPairing`: the case of branched covers.
-/

open scoped Manifold ContDiff Matrix
open Metric CategoryTheory AlgebraicTopology

noncomputable section

namespace Knot.IsSmoothCyclicBranchedCover

variable {n : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The linking pairing of a cyclic branched cover of prime power order** exists, is
symmetric and is nonsingular. -/
theorem exists_isLinkingPairing (h : IsSmoothCyclicBranchedCover n K o p) (hn : IsPrimePow n) :
    ∃ l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+
        AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ AddCircle (1 : ℚ),
      Manifold3.IsLinkingPairing o l ∧ (∀ x y, l x y = l y x) ∧ Function.Bijective l := by
  have := h.1.compactSpace
  have := h.connectedSpace
  have := h.1.t2Space
  obtain ⟨l, hl, hsymm, hnd, -⟩ := Manifold3.exists_isLinkingPairing_of_closed o
  have : Finite (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :=
    (h.isRationalHomologySphere hn).2.2.2.2.2
  exact ⟨l, hl, hsymm, l.bijective_of_forall_eq_zero hnd⟩

end Knot.IsSmoothCyclicBranchedCover

end
