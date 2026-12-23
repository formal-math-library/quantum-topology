import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Manifold.Orientation.Sphere
import Canon.WRT.HeegaardSplitting

/-!
# The orientation of the sphere of a Heegaard splitting

A Heegaard splitting orients the 3-sphere so that the collar of the Heegaard surface preserves
orientation. Such an orientation exists for every collar, and there is only one.

## Main results

* `Checks.HeegaardCollar.existsUnique_preserves`
-/

open scoped Manifold ContDiff

namespace Checks.HeegaardCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ E G}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G F] [IsManifold J ∞ F]

/-- **One orientation of the sphere for each collar.** A local diffeomorphism of the thickening of a
connected oriented surface into the 3-sphere preserves orientation for exactly one orientation of
the sphere. -/
theorem existsUnique_preserves [ConnectedSpace F] (oF : Manifold.Orientation J F)
    {i : F × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hi : IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ i) :
    ∃! o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (Skein.thickenedOrientation oF).Preserves o i := by
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Subtype.connectedSpace (isConnected_sphere
      (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  have hsign (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
      (Skein.thickenedOrientation oF).Preserves o i ∨
        (Skein.thickenedOrientation oF).Preserves (-o) i := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty (F × ℝ))
    rcases Manifold.Orientation.preservesAt_or_neg (Skein.thickenedOrientation oF) o
      ((hi x₀).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact Or.inl fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt ENat.LEInfty.out
        isPreconnected_univ (fun y _ => hi y) (Set.mem_univ _) (Set.mem_univ x)
    · exact Or.inr fun x => h.of_isPreconnected_of_isLocalDiffeomorphAt ENat.LEInfty.out
        isPreconnected_univ (fun y _ => hi y) (Set.mem_univ _) (Set.mem_univ x)
  have huniq {o o' : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
      (h : (Skein.thickenedOrientation oF).Preserves o i)
      (h' : (Skein.thickenedOrientation oF).Preserves o' i) : o = o' := by
    refine (Manifold.Orientation.eq_or_eq_neg o o').resolve_right fun hn => ?_
    obtain ⟨x⟩ := (inferInstance : Nonempty (F × ℝ))
    obtain ⟨A, hA, hAo⟩ := h x
    obtain ⟨A', hA', hAo'⟩ := h' x
    obtain rfl : A = A' := LinearEquiv.ext fun v => (hA v).trans (hA' v).symm
    rw [hAo, hn] at hAo'
    exact Module.Ray.ne_neg_self _ hAo'.symm
  rcases hsign (Manifold.sphereOrientation 3) with h | h
  · exact ⟨_, h, fun _ h' => huniq h' h⟩
  · exact ⟨_, h, fun _ h' => huniq h' h⟩

end Checks.HeegaardCollar
