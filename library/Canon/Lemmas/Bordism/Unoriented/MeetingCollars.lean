/-
Equivalence of bordisms whose collars may meet, read off the boundary.
-/
import Canon.Lemmas.Bordism.Unoriented.CollarUnique
import Canon.Lemmas.Bordism.Unoriented.ShrinkCollars

/-!
# Bordisms whose collars may meet

`BordismB.equiv_iff_exists_boundary` says that bordisms with disjoint collars are equivalent exactly
when some diffeomorphism is compatible with the identifications of their boundaries with the two
ends.  The same holds for bordisms whose collars may run into each other away from the boundary.

## Main results

* `Unoriented.BordismB.exists_equiv_of_meeting`: shortened collars are disjoint, so every bordism
  is equivalent to one with disjoint collars.
* `Unoriented.BordismB.equiv_iff_boundary`: equivalence of bordisms is diffeomorphism compatible
  with the identifications of the boundaries.
-/

open scoped Manifold ContDiff

namespace Unoriented.BordismB

variable {m : ℕ} {M N : ClosedManifold m} {apart apart' : Bool}

/-- The incoming and the outgoing end of a bordism are disjoint. -/
theorem inCollar_zero_ne_outCollar_zero (W : BordismB M N apart) (x : M.carrier) (y : N.carrier) :
    W.inCollar (Manifold.halfLineMk 0, x) ≠ W.outCollar (Manifold.halfLineMk 0, y) := by
  have h0 : ∀ z : M.carrier ⊕ N.carrier,
      (Manifold.halfLineMk 0, z) ∈ {p : EuclideanHalfSpace 1 × (M.carrier ⊕ N.carrier) |
        p.1.1 0 = 0} := fun z => by simp [Manifold.halfLineMk]
  have hinj : Set.InjOn (Manifold.elimCollar W.inCollar W.outCollar) {p | p.1.1 0 = 0} := by
    cases apart
    · exact W.injective_collar.2.2
    · exact W.injective_collar.injOn
  exact fun h => Sum.inl_ne_inr (Prod.mk.inj (hinj (h0 (Sum.inl x)) (h0 (Sum.inr y)) h)).2

/-- Every bordism has the collars of a bordism with disjoint collars near the boundary. -/
theorem exists_equiv_of_meeting (W : BordismB M N apart) : ∃ W₀ : BordismB M N, W₀.Equiv W := by
  have h := exists_eq_collars_near_boundary W.isLocalDiffeomorph_inCollar W.injective_inCollar
    W.isLocalDiffeomorph_outCollar W.injective_outCollar W.inCollar_zero_ne_outCollar_zero
    W.boundary_eq
  obtain ⟨W₀, ψ, ε, hε, hin, hout⟩ := h
  exact ⟨W₀, ψ, ⟨ε, hε, hin⟩, ⟨ε, hε, hout⟩⟩

/-- **Two bordisms are equivalent exactly when they are diffeomorphic compatibly with the
identifications of their boundaries with the disjoint union of the two ends.**  The collars, which
may meet or not, do not matter beyond their values on the boundary. -/
theorem equiv_iff_boundary {W : BordismB M N apart} {W' : BordismB M N apart'} :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
      (∀ x, ψ (W.inCollar (Manifold.halfLineMk 0, x)) = W'.inCollar (Manifold.halfLineMk 0, x)) ∧
      ∀ y, ψ (W.outCollar (Manifold.halfLineMk 0, y)) =
        W'.outCollar (Manifold.halfLineMk 0, y) := by
  have hz : ∀ {ε : ℝ}, 0 < ε → (Manifold.halfLineMk 0 : EuclideanHalfSpace 1).1 0 < ε := fun h => by
    simpa [Manifold.halfLineMk] using h
  constructor
  · rintro ⟨ψ, ⟨ε, hε, hin⟩, ⟨δ, hδ, hout⟩⟩
    exact ⟨ψ, fun x => hin _ (hz hε), fun y => hout _ (hz hδ)⟩
  rintro ⟨ψ, hin, hout⟩
  obtain ⟨V, φ, ⟨ε, hε, h1⟩, ⟨δ, hδ, h2⟩⟩ := W.exists_equiv_of_meeting
  obtain ⟨V', φ', ⟨ε', hε', h1'⟩, ⟨δ', hδ', h2'⟩⟩ := W'.exists_equiv_of_meeting
  have hV : V.Equiv V' :=
    equiv_of_boundary ((φ.trans ψ).trans φ'.symm)
      (fun x => φ'.symm_apply_eq.2 (((congrArg ψ (h1 _ (hz hε))).trans (hin x)).trans
        (h1' (_, x) (hz hε')).symm))
      (fun y => φ'.symm_apply_eq.2 (((congrArg ψ (h2 _ (hz hδ))).trans (hout y)).trans
        (h2' (_, y) (hz hδ')).symm))
  obtain ⟨χ, ⟨a, ha, h3⟩, ⟨b, hb, h4⟩⟩ := hV
  refine ⟨(φ.symm.trans χ).trans φ', ⟨min ε (min a ε'), lt_min hε (lt_min ha hε'), fun p hp => ?_⟩,
    ⟨min δ (min b δ'), lt_min hδ (lt_min hb hδ'), fun p hp => ?_⟩⟩
  · obtain ⟨hpε, hpa, hpε'⟩ := (lt_min_iff.1 hp).imp_right lt_min_iff.1
    exact (congrArg (fun x => φ' (χ x)) (φ.symm_apply_eq.2 (h1 p hpε).symm)).trans
      ((congrArg φ' (h3 p hpa)).trans (h1' p hpε'))
  · obtain ⟨hpδ, hpb, hpδ'⟩ := (lt_min_iff.1 hp).imp_right lt_min_iff.1
    exact (congrArg (fun x => φ' (χ x)) (φ.symm_apply_eq.2 (h2 p hpδ).symm)).trans
      ((congrArg φ' (h4 p hpb)).trans (h2' p hpδ'))

end Unoriented.BordismB
