/-
Open sets whose smooth spheres bound balls in the whole manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic

/-!
# Spheres of a set bounding balls somewhere

In the proof that a manifold with an irreducible weakly reducible splitting is irreducible it is
only asked of a part of the manifold that its smooth spheres bound balls in the whole manifold;
the balls may leave the part.  So the property passes to smaller sets and to unions of separated
open sets.

## Main definitions

* `CassonGordon.BallsIn O`

## Main results

* `CassonGordon.ballsIn_of_chart`
* `CassonGordon.BallsIn.spheresBoundBalls`
-/

open Set Metric Function Topology Canon
open scoped Manifold ContDiff

noncomputable section

namespace CassonGordon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Every smooth sphere in the set bounds a smooth ball in the manifold. -/
def BallsIn (O : Set N) : Prop :=
  ∀ Z, IsLevelSphere Z → Z ⊆ O → BoundsSmoothBallIn univ Z

/-- A smaller set has the property too. -/
theorem BallsIn.mono {O O' : Set N} (h : BallsIn O') (hOO' : O ⊆ O') : BallsIn O :=
  fun Z hZ hZO => h Z hZ (hZO.trans hOO')

/-- A set in which spheres bound balls in the set has the property. -/
theorem ballsIn_of_spheresBoundBalls {O : Set N} (h : Chartwise.SpheresBoundBalls O) :
    BallsIn O := by
  intro Z ⟨hs, U, f, hU, hf, hr, hZ⟩ hZO
  subst hZ
  exact (h U f hU hf hr hZO hs).mono (subset_univ _)

/-- The whole manifold has the property exactly when spheres bound balls in it. -/
theorem BallsIn.spheresBoundBalls (h : BallsIn (univ : Set N)) :
    Chartwise.SpheresBoundBalls (univ : Set N) :=
  fun U f hU hf hr _ hs => h _ ⟨hs, U, f, hU, hf, hr, rfl⟩ (subset_univ _)

/-- The source of a chart onto the whole space has the property, by Alexander's theorem. -/
theorem ballsIn_of_chart {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))}
    (hφ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ φ.source) (hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target)
    (ht : φ.target = univ) : BallsIn φ.source := fun _ hZ hZs =>
  let ⟨Φ, h1, h2, h3, _, h5⟩ := hZ.exists_chart hφ hφ' ht hZs
  ⟨Φ, h1, h2, h3, h5, subset_univ _⟩

/-- Of two separated open sets with the property the union has it. -/
theorem BallsIn.union {A B : Set N} (hA : BallsIn A) (hB : BallsIn B) (hAo : IsOpen A)
    (hBo : IsOpen B) (hd : Disjoint A B) : BallsIn (A ∪ B) := fun Z hZ hZAB =>
  (hZ.isConnected.isPreconnected.subset_or_subset hAo hBo hd hZAB).elim (hA Z hZ) (hB Z hZ)

/-- So has a union of separated open sets with the property. -/
theorem ballsIn_iUnion {ι : Type*} {A : ι → Set N} (hA : ∀ i, BallsIn (A i))
    (hAo : ∀ i, IsOpen (A i)) (hd : Pairwise (Disjoint on A)) : BallsIn (⋃ i, A i) := by
  intro Z hZ hZA
  obtain ⟨x, hx⟩ := hZ.isConnected.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hZA hx)
  refine hA i Z hZ ?_
  refine hZ.isConnected.isPreconnected.subset_left_of_subset_union (v := ⋃ j ≠ i, A j) (hAo i)
    (isOpen_biUnion fun j _ => hAo j) ?_ ?_ ⟨x, hx, hi⟩
  · exact disjoint_iUnion₂_right.2 fun j hj => hd (Ne.symm hj)
  · intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hZA hy)
    rcases eq_or_ne j i with rfl | hne
    exacts [Or.inl hj, Or.inr (mem_iUnion₂.2 ⟨j, hne, hj⟩)]

end CassonGordon
