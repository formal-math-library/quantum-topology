import Canon.Lemmas.Bordism.Components
import Canon.Lemmas.Manifold.OneManifold.Oriented
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Bordism.SumDiffeomorph

/-!
# Closed oriented one-dimensional manifolds are disjoint unions of circles

Every closed oriented manifold of dimension one is a disjoint union of finitely many circles:
its connected components are compact connected oriented one-dimensional manifolds, and each of
these is diffeomorphic to the circle, compatibly with the orientations.

The statements are given for an arbitrary connected closed oriented one-dimensional manifold `S`
in the role of the circle, since any two of them are diffeomorphic by an orientation-preserving
diffeomorphism.

## Main results

* `BordismB.ClosedOrientedManifold.exists_diffeomorph_preserves_of_connectedSpace`: two connected
  closed oriented manifolds of dimension one are diffeomorphic, compatibly with the orientations.
* `BordismB.ClosedOrientedManifold.induction_on_circles`: a property of closed oriented
  one-dimensional manifolds which is invariant under orientation-preserving diffeomorphisms,
  holds for the empty manifold, and passes from `N` to `S ⊔ N`, holds for all of them.
* `BordismB.ClosedOrientedManifold.exists_diffeomorph_iterate_sum`: every closed oriented
  one-dimensional manifold is diffeomorphic, compatibly with the orientations, to the disjoint
  union `S ⊔ (S ⊔ (⋯ ⊔ ∅))` of `k` copies of `S`, for some `k`.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace BordismB

namespace ClosedOrientedManifold

/-- Two connected closed oriented manifolds of dimension one are diffeomorphic by an
orientation-preserving diffeomorphism: both are circles. -/
theorem exists_diffeomorph_preserves_of_connectedSpace (S C : ClosedOrientedManifold 1)
    [ConnectedSpace S.carrier] [ConnectedSpace C.carrier] :
    ∃ φ : S.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ C.carrier, S.orientation.Preserves C.orientation φ := by
  obtain ⟨f, hf⟩ := Manifold.exists_diffeomorph_circle_preserves
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) S.orientation
  obtain ⟨g, hg⟩ := Manifold.exists_diffeomorph_circle_preserves
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) C.orientation
  exact ⟨f.symm.trans g, hf.diffeomorph_symm.diffeomorph_trans hg⟩

/-- Equal closed oriented manifolds are diffeomorphic by an orientation-preserving
diffeomorphism. -/
theorem exists_diffeomorph_preserves_of_eq {m : ℕ} {M N : ClosedOrientedManifold m} (h : M = N) :
    ∃ φ : M.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N.carrier, M.orientation.Preserves N.orientation φ := by
  subst h
  exact ⟨Diffeomorph.refl (𝓡 m) M.carrier ∞, M.orientation.preserves_diffeomorph_refl⟩

/-- **Induction over circles.**  Let `S` be a connected closed oriented manifold of dimension
one (a circle).  A property of closed oriented manifolds of dimension one holds for all of them
as soon as it is invariant under orientation-preserving diffeomorphisms, holds for the empty
manifold, and holds for `S ⊔ N` whenever it holds for `N`. -/
theorem induction_on_circles {P : ClosedOrientedManifold 1 → Prop} (S : ClosedOrientedManifold 1)
    [ConnectedSpace S.carrier]
    (hdiff : ∀ (M N : ClosedOrientedManifold 1) (φ : M.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N.carrier),
      M.orientation.Preserves N.orientation φ → P M → P N)
    (hempty : P (empty 1)) (hsum : ∀ N : ClosedOrientedManifold 1, P N → P (S.sum N))
    (M : ClosedOrientedManifold 1) : P M := by
  refine induction_on_components hdiff hempty (fun C N hC hN => ?_) M
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_preserves_of_connectedSpace S C
  exact hdiff (S.sum N) (C.sum N) (sumCongr φ (Diffeomorph.refl (𝓡 1) N.carrier ∞))
    (Manifold.Orientation.Preserves.sumMap hφ N.orientation.preserves_diffeomorph_refl)
    (hsum N hN)

/-- **Closed oriented one-dimensional manifolds are disjoint unions of circles.**  Let `S` be a
connected closed oriented manifold of dimension one (a circle).  Every closed oriented manifold
`M` of dimension one is diffeomorphic, by an orientation-preserving diffeomorphism, to the
disjoint union `S ⊔ (S ⊔ (⋯ ⊔ ∅))` of `k` copies of `S`, for some natural number `k`. -/
theorem exists_diffeomorph_iterate_sum (S : ClosedOrientedManifold 1) [ConnectedSpace S.carrier]
    (M : ClosedOrientedManifold 1) :
    ∃ (k : ℕ) (φ : ((fun N => S.sum N)^[k] (empty 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier),
      ((fun N => S.sum N)^[k] (empty 1)).orientation.Preserves M.orientation φ := by
  refine induction_on_circles (P := fun M => ∃ (k : ℕ)
    (φ : ((fun N => S.sum N)^[k] (empty 1)).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M.carrier),
      ((fun N => S.sum N)^[k] (empty 1)).orientation.Preserves M.orientation φ) S ?_ ?_ ?_ M
  · rintro M N ψ hψ ⟨k, φ, hφ⟩
    exact ⟨k, φ.trans ψ, hφ.diffeomorph_trans hψ⟩
  · exact ⟨0, Diffeomorph.refl (𝓡 1) (empty 1).carrier ∞,
      (empty 1).orientation.preserves_diffeomorph_refl⟩
  · rintro N ⟨k, φ, hφ⟩
    obtain ⟨ψ, hψ⟩ := exists_diffeomorph_preserves_of_eq
      (Function.iterate_succ_apply' (fun N => S.sum N) k (empty 1))
    exact ⟨k + 1, ψ.trans (sumCongr (Diffeomorph.refl (𝓡 1) S.carrier ∞) φ),
      hψ.diffeomorph_trans
        (Manifold.Orientation.Preserves.sumMap S.orientation.preserves_diffeomorph_refl hφ)⟩

end ClosedOrientedManifold

end BordismB
