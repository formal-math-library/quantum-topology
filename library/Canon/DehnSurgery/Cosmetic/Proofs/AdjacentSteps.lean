/-
Neighbouring classes with monodromy one up to sign on a generating curve.
-/
import Canon.DehnSurgery.Cosmetic.Proofs.AdjacentClasses
import Canon.DehnSurgery.Cosmetic.Proofs.MeridianGenerates
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerApplications.Cosmetic.Proofs.FieldRootsInjective

/-!
# All cyclic neighbours from one run

Root monodromies on homologous closed curves agree.  So if `p - 1` consecutive steps of a
sequence of `p` distinct classes have monodromy `1` or `-1` on a closed curve homologous to one
that generates first homology, every cyclic step has monodromy `1` or `-1` on the latter.

## Main results

* `FarFloer.Cosmetic.exists_adjacent_steps`: the cyclic steps.
-/

noncomputable section

open Set Function AlgebraicTopology Canon
open scoped Manifold ContDiff
open FurtherProofs.RationalSurgery.FarFloer.Cosmetic

namespace FarFloer.Cosmetic

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {p : ℕ}

/-- **All cyclic steps.** -/
theorem exists_adjacent_steps (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (o : Manifold.Orientation (𝓡 3) Y) (hp : p ≠ 0)
    (hcard : Manifold3.firstHomologyOrder Y = p) {m c : C(Circle, Y)}
    (hmc : curveLoopClass m = curveLoopClass c)
    (hgen : ∀ z : AlgebraicTopology.singularHomology ℤ 1 Y, ∃ n : ℤ, n • curveLoopClass c = z)
    {f : ZMod p → Manifold.VectorFieldClass (𝓡 3) Y} (hf : Injective f) (i₀ : ZMod p)
    (h : ∀ j : ℕ, j + 1 < p → ∃ k : ZMod p, (k = 1 ∨ k = -1) ∧
      HasRootMonodromy he p (f (i₀ + (j + 1 : ℕ))) (f (i₀ + j)) (curvePath m) k) (i : ZMod p) :
    (∃ k : ZMod p, (k = 1 ∨ k = -1) ∧
        HasRootMonodromy he p (f (i + 1)) (f i) (curvePath c) k) ∧
      ∃ k : ZMod p, (k = 1 ∨ k = -1) ∧
        HasRootMonodromy he p (f i) (f (i + 1)) (curvePath c) k := by
  have : ConnectedSpace Y := hY.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) Y
  obtain ⟨ε, hε, hall⟩ := exists_hasRootMonodromy_steps hY o hp hcard (γ := curvePath c)
    (fun θ => eq_zero_of_curveLoopClass_generates c hgen θ) hf i₀ fun j hj => by
      obtain ⟨k, hk, H⟩ := h j hj
      have H' := HasRootMonodromy.of_curveLoopClass_eq H hmc
      exact hk.imp (fun e => e ▸ H') fun e => e ▸ H'
  exact ⟨⟨ε, hε, hall i⟩, -ε, hε.symm.imp (fun e => by rw [e, neg_neg]) (fun e => by rw [e]),
    (hall i).symm⟩

end FarFloer.Cosmetic

end
