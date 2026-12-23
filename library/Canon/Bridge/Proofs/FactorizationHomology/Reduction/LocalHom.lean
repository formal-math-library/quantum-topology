/-
Morphisms of oriented surfaces from a map which is one locally.
-/
import Canon.Lemmas.FactorizationHomology.SurfaceFactor

/-!
# Maps which are morphisms locally

An injective map of oriented surfaces which, after enough embedded surfaces, is the map of a
morphism, is the map of a morphism.

* `FactorizationHomology.Bridge.exists_hom_of_local`: the morphism.
-/

universe u

open CategoryTheory Topology Set
open scoped Manifold ContDiff

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface

/-- An injective map which is a morphism after embeddings covering the source is the map of a
morphism. -/
theorem exists_hom_of_local {M N : Surface.{u} false} (φ : M → N) (hφ : Function.Injective φ)
    (h : ∀ x : M, ∃ (D : Surface.{u} false) (d : D ⟶ M) (f : D ⟶ N),
      x ∈ range (Hom.toContinuousMap d) ∧
        φ ∘ Hom.toContinuousMap d = Hom.toContinuousMap f) :
    ∃ σ : M ⟶ N, ⇑(Hom.toContinuousMap σ) = φ := by
  choose D d f hd hf using h
  have hc : Continuous φ := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨p, hp⟩ := hd x
    rw [← hp, ← (Hom.isOpenEmbedding (d x)).continuousAt_iff, hf x]
    exact (Hom.toContinuousMap (f x)).continuous.continuousAt
  have hl : IsLocalDiffeomorph M.corners N.corners ∞ φ := fun x => by
    obtain ⟨p, hp⟩ := hd x
    have hdp : IsLocalDiffeomorphAt (D x).corners M.corners ∞ (d x).1 p := (d x).2.1.2 p
    have h2 : IsLocalDiffeomorphAt (D x).corners N.corners ∞ (f x).1
        (hdp.localInverse ((d x).1 p)) := by
      rw [hdp.localInverse_left_inv hdp.localInverse_mem_target]
      exact (f x).2.1.2 p
    rw [← hp]
    refine isLocalDiffeomorphAt_congr
      (hdp.localInverse_isLocalDiffeomorphAt.comp N.corners N h2) ?_
    filter_upwards [hdp.localInverse_eventuallyEq_right] with q hq
    exact (congrFun (hf x) _).symm.trans (congrArg φ hq)
  have ho : M.orientation.Preserves N.orientation φ := fun x => by
    obtain ⟨p, hp⟩ := hd x
    rw [← hp]
    refine Manifold.Orientation.PreservesAt.of_comp_right ((d x).2.2 p) ?_
      ((hl _).mdifferentiableAt (by simp)) ((d x).2.1.mdifferentiableAt p)
    rw [hf x]
    exact (f x).2.2 p
  exact ⟨(⟨⟨φ, hc⟩, ⟨hφ, hl⟩, ho⟩ : OrientedEmbedding M N), rfl⟩

end FactorizationHomology.Bridge

end
