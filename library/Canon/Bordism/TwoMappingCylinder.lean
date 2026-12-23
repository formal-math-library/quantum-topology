/-
Relabelling the source and the target of a bordism between bordisms; mapping cylinders.
-/
import Canon.Bordism.TwoBordism
import Canon.Bordism.TwoCylinder
import Canon.Lemmas.Bordism.CollarRelabel
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Mapping cylinders of diffeomorphisms of bordisms

An orientation-preserving diffeomorphism `ψ : T ≃ T'` of bordisms from `M` to `N` which agrees
with the collars near the boundary, that is, a witness of `BordismB.Equiv T T'`, turns a bordism
from `S` to `T` into a bordism from `S` to `T'`: the target face is read through `ψ`.  Applied
to the cylinder `[0, 1] × S` this gives the mapping cylinder of a diffeomorphism `S ≃ T`.

## Main definitions

* `BordismB.TwoBordism.relabelTarget W ψ hψ hin hout`: the bordism `W` from `S` to `T`, seen as
  a bordism from `S` to `T'`.
* `BordismB.TwoBordism.relabelSource W φ hφ hin hout`: the bordism `W` from `S` to `T`, seen as
  a bordism from `S'` to `T`, for `φ : S' ≃ S`.
* `BordismB.TwoBordism.mappingCylinder ψ hψ hin hout`: the mapping cylinder of `ψ : S ≃ T`, a
  bordism from `S` to `T`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

namespace TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S S' T T' : BordismB M N}

/-- The bordism `W` from `S` to `T`, seen as a bordism from `S` to `T'` through an
orientation-preserving diffeomorphism `ψ : T ≃ T'` which carries the collars of `T` to the
collars of `T'` near the boundary: the manifold, its orientation and the collars of the source
and of the two sides are unchanged, and the collar of the target becomes
`(t, q) ↦ W.targetCollar (t, ψ⁻¹ q)`. -/
def relabelTarget (W : TwoBordism S T)
    (ψ : T.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T'.carrier)
    (hψ : T.orientation.Preserves T'.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (T.inCollar p) = T'.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (T.outCollar p) = T'.outCollar p) : TwoBordism S T' where
  carrier := W.carrier
  orientation := W.orientation
  sourceCollar := W.sourceCollar
  targetCollar := W.targetCollar ∘ Prod.map id ψ.symm
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar := W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := W.injective_sourceCollar
  preserves_sourceCollar := W.preserves_sourceCollar
  isLocalDiffeomorph_targetCollar :=
    isLocalDiffeomorph_collar_comp ψ.symm W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := injective_collar_comp ψ.symm.toEquiv W.injective_targetCollar
  reverses_targetCollar :=
    preserves_collar_comp ψ.symm
      (hψ.of_inverse ψ.apply_symm_apply (ψ.mdifferentiable (by simp))
        (ψ.symm.mdifferentiable (by simp)))
      W.isLocalDiffeomorph_targetCollar W.reverses_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar :=
    (range_collar_comp ψ.symm.toEquiv).symm ▸ W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := W.exists_sourceCollar_inCollar
  exists_sourceCollar_outCollar := W.exists_sourceCollar_outCollar
  exists_targetCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_inCollar
    obtain ⟨δ, hδ, h'⟩ := hin
    refine ⟨min ε δ, lt_min hε hδ, fun s t x hs ht => ?_⟩
    have h1 : ψ.symm (T'.inCollar (t, x)) = T.inCollar (t, x) := by
      rw [← h' (t, x) (lt_of_lt_of_le ht (min_le_right _ _)), Diffeomorph.symm_apply_apply]
    show W.targetCollar (s, ψ.symm (T'.inCollar (t, x))) = _
    rw [h1]
    exact h s t x (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _))
  exists_targetCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_targetCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := hout
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    have h1 : ψ.symm (T'.outCollar (t, y)) = T.outCollar (t, y) := by
      rw [← h' (t, y) (lt_of_lt_of_le ht (min_le_right _ _)), Diffeomorph.symm_apply_apply]
    show W.targetCollar (s, ψ.symm (T'.outCollar (t, y))) = _
    rw [h1]
    exact h s t y (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _))
  boundary_eq :=
    (image_collar_comp (c := W.targetCollar) ψ.symm.toEquiv).symm ▸ W.boundary_eq

/-- The bordism `W` from `S` to `T`, seen as a bordism from `S'` to `T` through an
orientation-preserving diffeomorphism `φ : S' ≃ S` which carries the collars of `S'` to the
collars of `S` near the boundary: the manifold, its orientation and the collars of the target
and of the two sides are unchanged, and the collar of the source becomes
`(t, q) ↦ W.sourceCollar (t, φ q)`. -/
def relabelSource (W : TwoBordism S T)
    (φ : S'.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ S.carrier)
    (hφ : S'.orientation.Preserves S.orientation φ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      φ (S'.inCollar p) = S.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      φ (S'.outCollar p) = S.outCollar p) : TwoBordism S' T where
  carrier := W.carrier
  orientation := W.orientation
  sourceCollar := W.sourceCollar ∘ Prod.map id φ
  targetCollar := W.targetCollar
  inCollar := W.inCollar
  outCollar := W.outCollar
  isLocalDiffeomorph_sourceCollar :=
    isLocalDiffeomorph_collar_comp φ W.isLocalDiffeomorph_sourceCollar
  injective_sourceCollar := injective_collar_comp φ.toEquiv W.injective_sourceCollar
  preserves_sourceCollar :=
    preserves_collar_comp φ hφ W.isLocalDiffeomorph_sourceCollar W.preserves_sourceCollar
  isLocalDiffeomorph_targetCollar := W.isLocalDiffeomorph_targetCollar
  injective_targetCollar := W.injective_targetCollar
  reverses_targetCollar := W.reverses_targetCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  disjoint_range_sourceCollar_targetCollar :=
    (range_collar_comp φ.toEquiv).symm ▸ W.disjoint_range_sourceCollar_targetCollar
  disjoint_range_inCollar_outCollar := W.disjoint_range_inCollar_outCollar
  exists_sourceCollar_inCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_inCollar
    obtain ⟨δ, hδ, h'⟩ := hin
    refine ⟨min ε δ, lt_min hε hδ, fun s t x hs ht => ?_⟩
    show W.sourceCollar (s, φ (S'.inCollar (t, x))) = _
    rw [h' (t, x) (lt_of_lt_of_le ht (min_le_right _ _))]
    exact h s t x (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _))
  exists_sourceCollar_outCollar := by
    obtain ⟨ε, hε, h⟩ := W.exists_sourceCollar_outCollar
    obtain ⟨δ, hδ, h'⟩ := hout
    refine ⟨min ε δ, lt_min hε hδ, fun s t y hs ht => ?_⟩
    show W.sourceCollar (s, φ (S'.outCollar (t, y))) = _
    rw [h' (t, y) (lt_of_lt_of_le ht (min_le_right _ _))]
    exact h s t y (lt_of_lt_of_le hs (min_le_left _ _)) (lt_of_lt_of_le ht (min_le_left _ _))
  exists_targetCollar_inCollar := W.exists_targetCollar_inCollar
  exists_targetCollar_outCollar := W.exists_targetCollar_outCollar
  boundary_eq := (image_collar_comp (c := W.sourceCollar) φ.toEquiv).symm ▸ W.boundary_eq

/-- The mapping cylinder of an orientation-preserving diffeomorphism `ψ : S ≃ T` of bordisms
from `M` to `N` which carries the collars of `S` to the collars of `T` near the boundary: the
cylinder `[0, 1] × S` whose target face `{1} × S` is parametrised by `T` through `ψ`, so that
the collar of its target is `(t, q) ↦ (1 - t / (1 + 2 t), ψ⁻¹ q)`.  It is a bordism from `S` to
`T`.

See more: bdsv-extended-3d-bordism-modular-objects p.6
See more: schommer-pries-thesis-2d-extended-tqft p.210
Convention: the point `(1, p)` of the cylinder is the point `ψ p` of the target `T`: `ψ` points from the source to the target, as for `BordismB.ofDiffeo`; `ψ` is a diffeomorphism of bordisms, respecting the collars of the ends near the boundary as in `BordismB.Equiv`; any dimension, the first source's being 3. -/
def mappingCylinder (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ T.carrier)
    (hψ : S.orientation.Preserves T.orientation ψ)
    (hin : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (S.inCollar p) = T.inCollar p)
    (hout : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (S.outCollar p) = T.outCollar p) : TwoBordism S T :=
  (cylinder S).relabelTarget ψ hψ hin hout

end TwoBordism

end BordismB
