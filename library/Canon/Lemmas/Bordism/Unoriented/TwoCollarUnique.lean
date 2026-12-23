/-
Uniqueness of collars for bordisms between unoriented bordisms without ends.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.Unoriented.Boundary
import Canon.Lemmas.Bordism.Unoriented.Cylinder

/-!
# Uniqueness of collars, for bordisms between bordisms without ends

The relation `TwoBordism.Equiv` asks a diffeomorphism of bordisms between bordisms to respect
the four collars near the boundary.  When the closed manifolds `M` and `N` are empty, the
bordisms `S` and `T` from `M` to `N` are closed manifolds, and a bordism from `S` to `T` has
two faces and no corners.  Then, by the uniqueness of collars
(`Manifold.exists_diffeomorph_comp_collar_eq`), the relation holds as soon as some
diffeomorphism respects the identifications of the two faces alone: it is the relation of the
source, diffeomorphism compatible with the identifications of the boundary.

## Main results

* `Unoriented.BordismB.boundarylessManifold_of_isEmpty`: a bordism between empty manifolds has
  no boundary.
* `Unoriented.BordismB.TwoBordism.equiv_of_boundary`,
  `Unoriented.BordismB.TwoBordism.equiv_iff_exists_boundary`: equivalence of bordisms between
  bordisms without ends from agreement on the boundary.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m}

/-- A bordism between empty manifolds has no boundary: it is a closed manifold. -/
theorem boundarylessManifold_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier]
    (S : BordismB M N) : BoundarylessManifold (𝓡∂ (m + 1)) S.carrier :=
  ModelWithCorners.Boundaryless.of_boundary_eq_empty (by
    rw [← S.range_boundaryMap]
    exact Set.range_eq_empty _)

namespace TwoBordism

variable {S T : BordismB M N}

/-- **Bordisms between bordisms without ends are equivalent as soon as they are diffeomorphic
compatibly with the identifications of the boundary.**  Let `M` and `N` be empty.  If a
diffeomorphism `ψ` between two bordisms from `S` to `T` carries the source face to the source
face and the target face to the target face, `ψ (W.sourceCollar (0, p)) = W'.sourceCollar (0, p)`
and `ψ (W.targetCollar (0, q)) = W'.targetCollar (0, q)`, then the bordisms are equivalent: some
other such diffeomorphism respects the collars near the boundary.  This is the uniqueness of
collars. -/
theorem equiv_of_boundary [IsEmpty M.carrier] [IsEmpty N.carrier] {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hs : ∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
      W'.sourceCollar (Manifold.halfLineMk 0, p))
    (ht : ∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
      W'.targetCollar (Manifold.halfLineMk 0, q)) : W.Equiv W' := by
  have := boundarylessManifold_of_isEmpty S
  have := boundarylessManifold_of_isEmpty T
  -- straighten the collar of the source
  obtain ⟨Φ₁, ε₁, hε₁, hΦ₁, hΦ₁fix, -⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := ψ ∘ W.sourceCollar) (c' := W'.sourceCollar)
    (fun p => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier
      (W.isLocalDiffeomorph_sourceCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_sourceCollar) W'.isLocalDiffeomorph_sourceCollar
    W'.injective_sourceCollar hs
  -- then the collar of the target, which the first step has not moved along the face
  have ht' : ∀ q : T.carrier, (Φ₁ ∘ ψ ∘ W.targetCollar) (Manifold.halfLineMk 0, q) =
      W'.targetCollar (Manifold.halfLineMk 0, q) := by
    intro q
    change Φ₁ (ψ (W.targetCollar (Manifold.halfLineMk 0, q))) = _
    rw [ht q]
    exact hΦ₁fix _ fun h =>
      Set.disjoint_left.1 W'.disjoint_range_sourceCollar_targetCollar h ⟨_, rfl⟩
  obtain ⟨Φ₂, ε₂, hε₂, hΦ₂, hΦ₂fix, -⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := Φ₁ ∘ ψ ∘ W.targetCollar) (c' := W'.targetCollar)
    (fun p => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier
      (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier
        (W.isLocalDiffeomorph_targetCollar p) (ψ.isLocalDiffeomorph _))
      (Φ₁.isLocalDiffeomorph _))
    (Φ₁.injective.comp (ψ.injective.comp W.injective_targetCollar))
    W'.isLocalDiffeomorph_targetCollar W'.injective_targetCollar ht'
  refine ⟨ψ.trans (Φ₁.trans Φ₂), min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_, fun p hp => ?_,
    fun p _ => isEmptyElim (cylinderDiffeomorph M p.2).2,
    fun p _ => isEmptyElim (cylinderDiffeomorph N p.2).2⟩
  · change Φ₂ (Φ₁ (ψ (W.sourceCollar p))) = W'.sourceCollar p
    have h1 : Φ₁ (ψ (W.sourceCollar p)) = W'.sourceCollar p :=
      hΦ₁ p (lt_of_lt_of_le hp (min_le_left _ _))
    rw [h1]
    exact hΦ₂fix _ fun h =>
      Set.disjoint_left.1 W'.disjoint_range_sourceCollar_targetCollar ⟨_, rfl⟩ h
  · exact hΦ₂ p (lt_of_lt_of_le hp (min_le_right _ _))

/-- Two bordisms between bordisms without ends are equivalent exactly when some diffeomorphism
between them is compatible with the identifications of the two faces: it carries
`W.sourceCollar (0, p)` to `W'.sourceCollar (0, p)` and `W.targetCollar (0, q)` to
`W'.targetCollar (0, q)`. -/
theorem equiv_iff_exists_boundary [IsEmpty M.carrier] [IsEmpty N.carrier]
    {W W' : TwoBordism S T} :
    W.Equiv W' ↔ ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)),
        (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
      (∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
        W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
      ∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
        W'.targetCollar (Manifold.halfLineMk 0, q) := by
  constructor
  · rintro ⟨ψ, ε, hε, hs, ht, -, -⟩
    have h0 : (Manifold.halfLineMk 0).1 0 < ε := by
      change Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hε
    exact ⟨ψ, fun p => hs _ h0, fun q => ht _ h0⟩
  · rintro ⟨ψ, hs, ht⟩
    exact equiv_of_boundary ψ hs ht

end TwoBordism

end BordismB

end

end Unoriented
