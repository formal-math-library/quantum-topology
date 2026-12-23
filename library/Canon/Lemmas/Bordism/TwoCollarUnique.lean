/-
Oriented bordisms between closed bordisms which are diffeomorphic compatibly with the
parametrisations of their boundaries are equivalent.
-/
import Canon.Bordism.TwoBordism
import Canon.Lemmas.Bordism.CollarUnique

/-!
# Uniqueness of collars, for oriented bordisms between closed bordisms

The relation `BordismB.TwoBordism.Equiv` asks an orientation-preserving diffeomorphism of
bordisms between bordisms to respect the four collars near the boundary.  When the bordisms `S`
and `T` at the two ends are closed, there are no sides and no corners, and by the uniqueness of
collars (`Manifold.exists_diffeomorph_comp_collar_eq`) the relation holds as soon as some
orientation-preserving diffeomorphism respects the parametrisations of the source and of the
target alone: the classes do not depend on the collars which the two bordisms carry.

## Main results

* `BordismB.boundary_eq_empty_of_isEmpty`: a bordism between manifolds without points has no
  boundary.
* `BordismB.TwoBordism.equiv_of_boundary`, `BordismB.TwoBordism.equiv_iff_exists_boundary`:
  equivalence of bordisms between closed bordisms from agreement on the boundary.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- A bordism between manifolds without points has no boundary. -/
theorem boundary_eq_empty_of_isEmpty [IsEmpty M.carrier] [IsEmpty N.carrier] (S : BordismB M N) :
    (𝓡∂ (m + 1)).boundary S.carrier = ∅ := by
  rw [S.boundary_eq]
  ext w
  simp only [mem_union, mem_image, mem_empty_iff_false, iff_false, not_or]
  exact ⟨fun ⟨p, _⟩ => isEmptyElim p.2, fun ⟨p, _⟩ => isEmptyElim p.2⟩

namespace TwoBordism

variable {S T : BordismB M N}

/-- **Oriented bordisms between closed bordisms are equivalent as soon as they are diffeomorphic
compatibly with the parametrisations of the boundary.**  Let `S` and `T` be bordisms between
manifolds without points.  If an orientation-preserving diffeomorphism `ψ` between two bordisms
from `S` to `T` carries the source to the source and the target to the target,
`ψ (W.sourceCollar (0, p)) = W'.sourceCollar (0, p)` and
`ψ (W.targetCollar (0, q)) = W'.targetCollar (0, q)`, then the two are equivalent: some other
such diffeomorphism respects the collars near the boundary. -/
theorem equiv_of_boundary [IsEmpty M.carrier] [IsEmpty N.carrier] {W W' : TwoBordism S T}
    (ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ)
    (hs : ∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
      W'.sourceCollar (Manifold.halfLineMk 0, p))
    (ht : ∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
      W'.targetCollar (Manifold.halfLineMk 0, q)) : W.Equiv W' := by
  have : BoundarylessManifold (𝓡∂ (m + 1)) S.carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty S.boundary_eq_empty_of_isEmpty
  have : BoundarylessManifold (𝓡∂ (m + 1)) T.carrier :=
    ModelWithCorners.Boundaryless.of_boundary_eq_empty T.boundary_eq_empty_of_isEmpty
  have : IsEmpty (cylinder M).carrier := Function.isEmpty (cylinderDiffeomorph M)
  have : IsEmpty (cylinder N).carrier := Function.isEmpty (cylinderDiffeomorph N)
  have hne : ∀ (p : EuclideanHalfSpace 1 × S.carrier) (q : EuclideanHalfSpace 1 × T.carrier),
      W'.sourceCollar p ≠ W'.targetCollar q := fun p q h =>
    Set.disjoint_left.1 W'.disjoint_range_sourceCollar_targetCollar (mem_range_self p)
      (h ▸ mem_range_self q)
  -- straighten the collar of the source
  obtain ⟨Φ₁, ε₁, hε₁, hΦ₁, hΦ₁fix, hΦ₁or⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := ψ ∘ W.sourceCollar) (c' := W'.sourceCollar)
    (fun p => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier
      (W.isLocalDiffeomorph_sourceCollar p) (ψ.isLocalDiffeomorph _))
    (ψ.injective.comp W.injective_sourceCollar) W'.isLocalDiffeomorph_sourceCollar
    W'.injective_sourceCollar hs
  -- then the collar of the target, which the first step has not moved along the target
  have ht' : ∀ q : T.carrier, (Φ₁ ∘ ψ ∘ W.targetCollar) (Manifold.halfLineMk 0, q) =
      W'.targetCollar (Manifold.halfLineMk 0, q) := by
    intro q
    change Φ₁ (ψ (W.targetCollar (Manifold.halfLineMk 0, q))) = _
    rw [ht q]
    exact hΦ₁fix _ fun ⟨p, hp⟩ => hne p _ hp
  obtain ⟨Φ₂, ε₂, hε₂, hΦ₂, hΦ₂fix, hΦ₂or⟩ := Manifold.exists_diffeomorph_comp_collar_eq
    (c := Φ₁ ∘ ψ ∘ W.targetCollar) (c' := W'.targetCollar)
    (fun p => IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier
      (IsLocalDiffeomorphAt.comp ((𝓡∂ 1).prod (𝓡∂ (m + 1))) W'.carrier
        (W.isLocalDiffeomorph_targetCollar p) (ψ.isLocalDiffeomorph _))
      (Φ₁.isLocalDiffeomorph _))
    (Φ₁.injective.comp (ψ.injective.comp W.injective_targetCollar))
    W'.isLocalDiffeomorph_targetCollar W'.injective_targetCollar ht'
  refine ⟨ψ.trans (Φ₁.trans Φ₂), ?_, min ε₁ ε₂, lt_min hε₁ hε₂, fun p hp => ?_, fun p hp => ?_,
    fun p _ => isEmptyElim p.2, fun p _ => isEmptyElim p.2⟩
  · exact hψ.diffeomorph_trans ((hΦ₁or _ _ W'.preserves_sourceCollar).diffeomorph_trans
      (hΦ₂or _ _ (Manifold.Orientation.neg_preserves_iff.2 W'.reverses_targetCollar)))
  · change Φ₂ (Φ₁ (ψ (W.sourceCollar p))) = W'.sourceCollar p
    have h1 : Φ₁ (ψ (W.sourceCollar p)) = W'.sourceCollar p :=
      hΦ₁ p (lt_of_lt_of_le hp (min_le_left _ _))
    rw [h1]
    exact hΦ₂fix _ fun ⟨q, hq⟩ => hne p q hq.symm
  · exact hΦ₂ p (lt_of_lt_of_le hp (min_le_right _ _))

/-- Two oriented bordisms between closed bordisms are equivalent exactly when some
orientation-preserving diffeomorphism between them is compatible with the parametrisations of
the boundary: it carries `W.sourceCollar (0, p)` to `W'.sourceCollar (0, p)` and
`W.targetCollar (0, q)` to `W'.targetCollar (0, q)`. -/
theorem equiv_iff_exists_boundary [IsEmpty M.carrier] [IsEmpty N.carrier]
    {W W' : TwoBordism S T} :
    W.Equiv W' ↔
      ∃ ψ : W.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ W'.carrier,
        W.orientation.Preserves W'.orientation ψ ∧
        (∀ p : S.carrier, ψ (W.sourceCollar (Manifold.halfLineMk 0, p)) =
          W'.sourceCollar (Manifold.halfLineMk 0, p)) ∧
        ∀ q : T.carrier, ψ (W.targetCollar (Manifold.halfLineMk 0, q)) =
          W'.targetCollar (Manifold.halfLineMk 0, q) := by
  constructor
  · rintro ⟨ψ, hψ, ε, hε, hs, ht, -, -⟩
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) < ε := by
      rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl]
      exact hε
    exact ⟨ψ, hψ, fun p => hs _ h0, fun q => ht _ h0⟩
  · rintro ⟨ψ, hψ, hs, ht⟩
    exact equiv_of_boundary ψ hψ hs ht

end TwoBordism

end BordismB
