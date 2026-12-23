/-
Every link in the 3-sphere is a closed braid.
-/
import Canon.Lemmas.Braid.BraidedClosure
import Canon.Lemmas.Knot.Braided
import Canon.Lemmas.Knot.SphereEquivalence

/-!
# Alexander's theorem in the 3-sphere

* `Braid.exists_isClosure_toSphere_equivalent`: every oriented link in the 3-sphere is equivalent
  to the image of a closure of the braid of some word.
-/

open scoped Manifold

namespace Braid

/-- Every oriented link in the 3-sphere is equivalent to the image of a closed braid: the link
misses a point of the sphere, so comes from a link of `ℝ³`, to which Alexander's theorem
applies. -/
theorem exists_isClosure_toSphere_equivalent {m : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃ (s : ℕ) (w : List (Fin (s - 1) × Bool))
      (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m),
      IsClosure (BraidGroup.mk s (FreeGroup.mk w)) K ∧ K.toSphere.Equivalent L := by
  obtain ⟨k, hk⟩ := L.exists_isotopic_toSphere
  obtain ⟨k₁, hk₁, hbr⟩ := k.exists_isotopic_braided
  obtain ⟨s, β, hβ⟩ := IsBraided.exists_isClosure (K := k₁) hbr
  obtain ⟨w, K, hw, hK, hiso⟩ := hβ.of_isotopic hk₁.symm
  exact ⟨s, w, k, ⟨w, K, rfl, hK, hiso⟩, 1, hk.symm⟩

end Braid
