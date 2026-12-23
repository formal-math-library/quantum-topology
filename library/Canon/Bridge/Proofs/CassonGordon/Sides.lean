/-
The open sides of a Heegaard splitting, in which spheres bound balls.
-/
import Canon.Bridge.Proofs.CassonGordon.Balls
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.Manifold3.IrreducibleHandlebody
import Canon.Lemmas.Manifold3.SmoothHeegaard
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.OpenIrreducible
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# The open sides of a Heegaard splitting

The inside of a handlebody is an open subset of space with connected complement that is not
compact, so it is irreducible, and smooth spheres of an open side of a splitting bound balls.  A
manifold all whose smooth spheres bound balls is irreducible.

## Main results

* `CassonGordon.ballsIn_sides`
* `CassonGordon.isIrreducible_of_ballsIn_univ`
-/

open Set Metric Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

/-- The inside of the standard handlebody is irreducible. -/
theorem isIrreducible_interior_handlebody (g : ℕ) :
    Manifold3.IsIrreducible (interior (Manifold3.handlebody g)) := fun c hc => by
  obtain ⟨e⟩ := Manifold3.nonempty_homeomorph_complex_prod_real
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
  exact Manifold3.forall_bicollar_exists_ball_subtype isOpen_interior
    (Manifold3.isPreconnected_compl_interior_handlebody g)
    (Manifold3.not_isCompact_compl_interior_handlebody g)
    (Manifold3.forall_bicollar_exists_ball_of_homeomorph e fun _ hc' =>
      Schoenflies.exists_ball_of_bicollar (by rw [← Module.finrank_eq_rank]; simp) hc') c hc

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [SecondCountableTopology N] [IsManifold (𝓡 3) ∞ N] {g : ℕ} {k : N → ℝ}

/-- Smooth spheres off the frontier inside a smooth handlebody bound balls. -/
theorem ballsIn_diff_frontier (o : Manifold.Orientation (𝓡 3) N) {H : Set N}
    (h : Manifold3.IsSmoothHandlebody g H) : BallsIn (H \ frontier H) := by
  obtain ⟨e, he⟩ := h.exists_homeomorph_handlebody
  have hcl : IsClosed H := h.isCompact.isClosed
  rw [self_sdiff_frontier]
  let O : TopologicalSpace.Opens N := ⟨interior H, isOpen_interior⟩
  have hmem : ∀ x : H, (x : N) ∈ interior H ↔
      (e x : ℂ × ℝ) ∈ interior (Manifold3.handlebody g) := fun x => by
    rw [← self_sdiff_frontier, ← self_sdiff_frontier (Manifold3.handlebody g)]
    exact and_congr (iff_of_true x.2 (e x).2) (not_congr (he x))
  let E : O ≃ₜ interior (Manifold3.handlebody g) :=
  { toFun := fun x => ⟨e ⟨x, interior_subset x.2⟩, (hmem ⟨x, interior_subset x.2⟩).1 x.2⟩
    invFun := fun y => ⟨e.symm ⟨y, interior_subset y.2⟩,
      (hmem _).2 (by rw [e.apply_symm_apply]; exact y.2)⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp)
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  have hirr : Manifold3.IsIrreducible O := Manifold3.forall_bicollar_exists_ball_of_homeomorph
    E.symm (isIrreducible_interior_handlebody g)
  exact ballsIn_of_spheresBoundBalls (spheresBoundBalls_of_isIrreducible o.toOther O
    (hirr.toOther (.ofOther (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace))))

/-- **Spheres of the open sides of a Heegaard splitting bound balls.** -/
theorem ballsIn_sides (o : Manifold.Orientation (𝓡 3) N)
    (h : Manifold3.IsSmoothHeegaardSplitting g {x | 0 ≤ k x} {x | k x ≤ 0}) :
    BallsIn {x | 0 < k x} ∧ BallsIn {x | k x < 0} := by
  refine ⟨(ballsIn_diff_frontier o h.isSmoothHandlebody_fst).mono fun x (hx : 0 < k x) =>
      ⟨hx.le, ?_⟩,
    (ballsIn_diff_frontier o h.isSmoothHandlebody_snd).mono fun x (hx : k x < 0) =>
      ⟨hx.le, ?_⟩⟩
  · rw [← h.inter_eq_frontier_fst]
    exact fun hx' => (not_le.2 hx) hx'.2
  · rw [← h.inter_eq_frontier_snd]
    exact fun hx' => (not_le.2 hx) hx'.1

/-- A manifold in which smooth spheres bound balls is irreducible, as is every space
homeomorphic to it. -/
theorem isIrreducible_of_ballsIn_univ (o : Manifold.Orientation (𝓡 3) N)
    (h : BallsIn (univ : Set N)) {M : Type*} [TopologicalSpace M] (e : M ≃ₜ N) :
    Manifold3.IsIrreducible M :=
  Manifold3.forall_bicollar_exists_ball_of_homeomorph
    ((Homeomorph.Set.univ N).trans e.symm)
    (SpheresBoundBalls.isIrreducible o.toOther isOpen_univ h.spheresBoundBalls).toManifold3

end CassonGordon
