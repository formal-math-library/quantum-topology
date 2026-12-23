/-
The bordism between bordisms attached to a diffeomorphism of bordisms.
-/
import Canon.Bordism.Unoriented.TwoBordism
import Canon.Bordism.Unoriented.TwoCylinder
import Canon.Lemmas.Bordism.CollarRelabel

/-!
# Mapping cylinders of diffeomorphisms of bordisms

A bordism `W` from the bordism `S` to the bordism `T` is a manifold with corners together with
parametrisations of its four faces.  Changing the parametrisation of the target face by a
diffeomorphism `T ≃ T'` which respects the collars of the two ends gives a bordism from `S` to
`T'` with the same manifold.  Doing this to the cylinder `[0, 1] × S` gives the bordism from `S`
to `T` attached to a diffeomorphism `S ≃ T`.

## Main definitions

* `Unoriented.BordismB.TwoBordism.relabelTarget W ψ hin hout`: for a diffeomorphism
  `ψ : T ≃ T'` which agrees with the collars near the ends, the bordism from `S` to `T'` with
  target collar `(t, q) ↦ W.targetCollar (t, ψ⁻¹ q)`.
* `Unoriented.BordismB.TwoBordism.mappingCylinder ψ hin hout`: for a diffeomorphism `ψ : S ≃ T`
  which agrees with the collars near the ends, the cylinder `[0, 1] × S` as a bordism from `S`
  to `T`, its target `{1} × S` read through `ψ`.

The diffeomorphism points in the direction of the bordism, as for
`Unoriented.BordismB.relabelOut` and `Unoriented.BordismB.ofDiffeo`.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedManifold m} {S T T' : BordismB M N}

/-- The bordism `W` from `S` to `T`, seen as a bordism from `S` to `T'` through a
diffeomorphism `ψ : T ≃ T'` which agrees with the collars of the two ends near the boundary: the
manifold, the collar of the source and the collars of the two sides are unchanged, and the
collar of the target becomes `(t, q) ↦ W.targetCollar (t, ψ⁻¹ q)`. -/
def relabelTarget (W : TwoBordism S T)
    (ψ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (T.inCollar p) = T'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (T.outCollar p) = T'.outCollar p) : TwoBordism S T' where
  carrier := W.carrier
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar ∘ Prod.map id ψ.symm
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  isLocalDiffeomorph_targetCollar :=
    _root_.BordismB.isLocalDiffeomorph_collar_comp ψ.symm W.isLocalDiffeomorph_targetCollar
  injective_targetCollar :=
    _root_.BordismB.injective_collar_comp ψ.symm.toEquiv W.injective_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar :=
    (_root_.BordismB.range_collar_comp ψ.symm.toEquiv).symm ▸
      W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := W.exists_sourceCollar_inCollar
  exists_sourceCollar_outCollar := W.exists_sourceCollar_outCollar
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    obtain ⟨δ, hδ, h'⟩ := hin
    refine ⟨min ε δ, lt_min hε hδ, fun s t x hs ht => ?_⟩
    have h1 : ψ.symm (T'.inCollar (t, x)) = T.inCollar (t, x) := by
      rw [← h' (t, x) (lt_of_lt_of_le ht (min_le_right _ _)), ψ.symm_apply_apply]
    exact (congrArg (fun q => W.targetCollar (s, q)) h1).trans
      (h s t x (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _)))
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := hout
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    have h1 : ψ.symm (T'.outCollar (t, y)) = T.outCollar (t, y) := by
      rw [← h' (t, y) (lt_of_lt_of_le ht (min_le_right _ _)), ψ.symm_apply_apply]
    exact (congrArg (fun q => W.targetCollar (s, q)) h1).trans
      (h s t y (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _)))
  boundary_eq :=
    (_root_.BordismB.image_collar_comp (c := W.targetCollar) ψ.symm.toEquiv).symm ▸ W.boundary_eq

/-- The bordism from `S` to `T` attached to a diffeomorphism `ψ : S ≃ T` which agrees with the
collars of the two ends near the boundary: the cylinder `[0, 1] × S` whose target `{1} × S` is
parametrised by `T` through `ψ`, so that its target collar is
`(t, q) ↦ (1 - t / (1 + 2 t), ψ⁻¹ q)`.

See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: an isomorphism of 1-bordisms is a diffeomorphism agreeing with the collars of the two ends near the boundary, as in `Unoriented.BordismB.Equiv`; it points from the source of the 2-bordism to its target: the point `(1, p)` of the cylinder is the point `ψ p` of `T`, as for `BordismB.ofDiffeo`. -/
def mappingCylinder (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p) : TwoBordism S T :=
  (cylinder S).relabelTarget ψ hin hout

end TwoBordism

end BordismB

end

end Unoriented
