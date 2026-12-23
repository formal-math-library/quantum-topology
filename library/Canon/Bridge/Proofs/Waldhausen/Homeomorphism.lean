/-
Free splittings of the three-sphere of one genus correspond under a homeomorphism.
-/
import Canon.Bridge.Proofs.Waldhausen.DiagonalPairs
import Canon.Bridge.Proofs.Waldhausen.ReducibleInduction
import Canon.Bridge.Proofs.Waldhausen.Sweep.WeaklyReducible
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SphereBalls

/-!
# Free splittings of one genus correspond

Free splittings of genus at least two of the three-sphere are weakly reducible.  If weakly
reducible ones are reducible, each splitting has a diagonal system, and two with such systems are
carried onto one another.

## Main results

* `WaldhausenSphere.exists_homeomorph_sides`: the homeomorphism, given that weakly reducible
  splittings are reducible.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

open Canon Canon.Chartwise

/-- If weakly reducible free splittings of the three-sphere are reducible, two free splittings of
one genus are carried onto one another, side to side, by a homeomorphism. -/
theorem exists_homeomorph_sides
    (hred : ∀ f : SphereThree → ℝ, IsFreeSplitting f → IsWeaklyReducible f → IsReducible f)
    {g : ℕ} {h k : SphereThree → ℝ} (hh : IsFreeSplitting h) (hhg : HasGenus h g)
    (hk : IsFreeSplitting k) (hkg : HasGenus k g) :
    ∃ F : SphereThree ≃ₜ SphereThree,
      (∀ x, 0 < h x ↔ 0 < k (F x)) ∧ ∀ x, h x = 0 ↔ k (F x) = 0 := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : SimplyConnectedSpace SphereThree := Canon.simplyConnectedSpace_sphere (by simp)
  have hD : ∀ f : SphereThree → ℝ, IsFreeSplitting f → HasGenus f g →
      Nonempty (DiagonalSystem f g) := fun f hf hfg =>
    nonempty_diagonalSystem_of_isReducible (ManifoldOrientation.sphere 3)
      (fun x => spheresBoundBalls_sphereThree (by simpa using isConnected_singleton))
      (fun f g hf hfg hg => hred f hf (Sweep.isWeaklyReducible_of_two_le_genus hf hfg hg)) hf hfg
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_diagonalSystem hh.contMDiff hh.regular hk.contMDiff
    hk.regular hhg hkg (hD h hh hhg).some (hD k hk hkg).some
  exact ⟨Φ.toHomeomorph, fun x => (hΦ x).1, fun x => (hΦ x).2⟩

end WaldhausenSphere
