/-
Manifolds cut by spheres into punctured three-spheres.
-/
import Canon.TopManifold.PrimeDecomposition.Proofs.Existence
import Canon.TopManifold.PrimeDecomposition.Proofs.Uniqueness

/-!
# Sums of products of a circle and a sphere

If disjoint spheres cut a closed oriented three-manifold into punctured three-spheres, then its
prime summands are products of a circle and a sphere, and their number is the number of spheres less
the number of pieces, plus one.

## Main results

* `KneserMilnor.exists_list_circle_prod_sphere`
-/

open Set Metric Topology TopManifold

namespace KneserMilnor

universe u

/-- The three-sphere. -/
private abbrev S3 := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

variable {M : OrientedManifold.{u} 3} [CompactSpace M.carrier] [ConnectedSpace M.carrier]

/-- **A manifold cut into punctured three-spheres** is a connected sum of products of a circle and
a sphere, one for each unit of the number of spheres less the number of pieces, plus one. -/
theorem exists_list_circle_prod_sphere {F : Set (Set M.carrier)} (hF : IsSphereFamily F)
    (ht : ∀ P ∈ cutComponents F, IsTrivialPiece P) :
    ∃ L : List (OrientedManifold.{u} 3), (L.length : ℤ) = excess F ∧
      (∀ P ∈ L, Nonempty (P.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      IsIteratedConnectedSum L M := by
  classical
  have hD : IsDecomposition F := ⟨hF, fun P hP => .inl (ht P hP)⟩
  by_cases hM : Nonempty (M.carrier ≃ₜ S3)
  · have hirr : Manifold3.IsIrreducible M.carrier := by
      obtain ⟨e⟩ := hM
      exact Manifold3.forall_bicollar_exists_ball_of_homeomorph e.symm fun c hc =>
        Manifold3.exists_ball_of_bicollar_sphere hc
    obtain ⟨G, hG, he, -⟩ := exists_decomposition_of_isIterated [M] M (List.cons_ne_nil _ _)
      (fun P hP => .inl (List.mem_singleton.1 hP ▸ hirr)) (homeomorphic_refl M)
    refine ⟨[], ?_, by simp, hM⟩
    rw [(hD.isEquivalent hG).1, he]
    simp [hirr]
  · obtain ⟨L, hL, hP, hLM⟩ := exists_isIteratedConnectedSum_isPrime_proved M hM
    have hI : ∀ P ∈ L, Manifold3.IsIrreducible P.carrier ∨
        Nonempty (P.carrier ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun P hPL => by
      obtain ⟨_, _, -, hprime⟩ := hP P hPL
      exact isIrreducible_or_homeomorph_circle_prod_sphere_of_isPrime_proved P hprime
    obtain ⟨G, hG, he, hc⟩ := exists_decomposition_of_isIterated L M hL hI hLM
    obtain ⟨he', hc'⟩ := hD.isEquivalent hG
    have hn : ∀ P ∈ L, ¬ Manifold3.IsIrreducible P.carrier := fun P hPL hirr => by
      have hPS := (hP P hPL).2.2.1
      have h0 : capCount F P = 0 := by
        rw [capCount, show {Q ∈ cutComponents F | CapsTo Q P} = ∅ from
          eq_empty_of_forall_notMem fun Q hQ =>
            hPS (hQ.2.nonempty_homeomorph_of_trivial (ht Q hQ.1)), ncard_empty]
      rw [hc' P hPS, hc P hPS, List.countP_eq_zero] at h0
      exact h0 P hPL (by simpa using ⟨hirr, homeomorphic_refl P⟩)
    refine ⟨L, ?_, fun P hPL => (hI P hPL).resolve_left (hn P hPL), hLM⟩
    rw [he', he, List.countP_eq_length.2 fun P hPL => by simpa using hn P hPL]

end KneserMilnor
