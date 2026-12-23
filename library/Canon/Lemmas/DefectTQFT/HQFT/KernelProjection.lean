/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.KernelTheory

/-!
# The projections of the colourings of all marks

In the theory of a matrix kernel the coordinate vectors of every mark map onto the space of the
manifold.  Two vectors have the same projection exactly if the idempotent of the mark takes
them to the same vector.  The projections commute with X-homeomorphisms and with the matrices of
X-cobordisms, and are tensor products on disjoint unions.

## Main definitions

* `HQFT.StateSum.MatrixKernel.markProj`: the projection at a mark.
-/

open scoped Manifold ContDiff Kronecker TensorProduct
open Matrix

universe u v w s t

noncomputable section

namespace HQFT.StateSum.MatrixKernel

variable {X : Type v} [TopologicalSpace X] {x : X} {n : ℕ} {K : Type w} [Field K]
  (Z : MatrixKernel.{u, v, w, s, t} X x n K) {M N L : XManifold.{u} X x n}

/-- The projection of the coordinate vectors of a mark to the space. -/
def markProj (m : Z.Mark M) : (Z.Col m → K) →ₗ[K] Z.spaceRange M :=
  (Z.proj M).comp (Z.act (XManifold.XHomeomorph.refl M) m (Z.mark M)).mulVecLin

/-- The coordinates of a projection are given by the change of marks. -/
theorem coord_markProj (m : Z.Mark M) (v : Z.Col m → K) :
    Z.coord M (Z.markProj m v) =
      Z.act (XManifold.XHomeomorph.refl M) m (Z.mark M) *ᵥ v :=
  (Z.coord_proj M _).trans (Z.refl_mulVec_act _ _ _ _ _)

/-- The projection at every mark is onto. -/
theorem markProj_surjective (m : Z.Mark M) : Function.Surjective (Z.markProj m) := fun y =>
  ⟨Z.act (XManifold.XHomeomorph.refl M) (Z.mark M) m *ᵥ Z.coord M y,
    Z.coord_injective M <| by
      rw [coord_markProj, Z.refl_mulVec_act]
      exact Z.idem_mulVec_coord y⟩

/-- Vectors have the same projection exactly if the idempotent of the mark takes them to the same
vector. -/
theorem markProj_eq_iff (m : Z.Mark M) (v v' : Z.Col m → K) :
    Z.markProj m v = Z.markProj m v' ↔
      Z.act (XManifold.XHomeomorph.refl M) m m *ᵥ v =
        Z.act (XManifold.XHomeomorph.refl M) m m *ᵥ v' := by
  refine ⟨fun h => ?_, fun h => Z.coord_injective M ?_⟩
  · rw [← Z.refl_mulVec_act (XManifold.XHomeomorph.refl M) m (Z.mark M) m v, ← Z.coord_markProj,
      h, Z.coord_markProj, Z.refl_mulVec_act]
  · rw [coord_markProj, coord_markProj, ← Z.act_mulVec_refl (XManifold.XHomeomorph.refl M) m m
      (Z.mark M) v, h, Z.act_mulVec_refl]

/-- The projections follow X-homeomorphisms. -/
theorem actEquiv_markProj (f : M.XHomeomorph N) (m : Z.Mark M) (m' : Z.Mark N)
    (v : Z.Col m → K) :
    Z.actEquiv f (Z.markProj m v) = Z.markProj m' (Z.act f m m' *ᵥ v) := by
  refine Z.coord_injective N ?_
  rw [coord_actEquiv, coord_markProj, coord_markProj, Z.act_mulVec_refl, Z.refl_mulVec_act]

/-- The map of an X-cobordism is given at any marks by its matrix. -/
theorem cobMap_markProj (W : XCobordism.{u} X x n) (a : Z.Mark W.xBase₀) (b : Z.Mark W.xBase₁)
    (v : Z.Col a → K) :
    Z.cobMap W (Z.markProj a v) = Z.markProj b (Z.mat W a b *ᵥ v) := by
  refine Z.coord_injective W.xBase₁ ?_
  rw [coord_cobMap, coord_markProj, coord_markProj]
  exact Z.mat_mulVec_refl a (Z.mark W.xBase₀) b (Z.mark W.xBase₁) v

/-- On a disjoint union the projection is the tensor product of those of the pieces. -/
theorem splitEquiv_markProj (D : M.DisjointUnion N L) (a : Z.Mark M) (b : Z.Mark N)
    (v : Z.Col a → K) (w : Z.Col b → K) :
    Z.splitEquiv D (Z.markProj (Z.union D a b)
        fun c => v (Z.colUnion D a b c).1 * w (Z.colUnion D a b c).2) =
      Z.markProj a v ⊗ₜ Z.markProj b w := by
  refine Z.pairCoord_injective M N ?_
  rw [pairCoord_splitEquiv, coord_markProj, Z.refl_mulVec_act,
    ← Z.kronecker_mulVec_union D D (XManifold.XHomeomorph.refl M) (XManifold.XHomeomorph.refl N)
      (XManifold.XHomeomorph.refl L) (fun _ => rfl) (fun _ => rfl)]
  funext p
  rw [show Z.pairCoord M N (Z.markProj a v ⊗ₜ Z.markProj b w) p =
    Z.coord M (Z.markProj a v) p.1 * Z.coord N (Z.markProj b w) p.2 from rfl, coord_markProj,
    coord_markProj]
  rw [show (fun c => v (Z.colUnion D a b c).1 * w (Z.colUnion D a b c).2) ∘
    (Z.colUnion D a b).symm = fun q => v q.1 * w q.2 from funext fun q => by simp]
  exact kronecker_mulVec_mul _ _ v w p

end HQFT.StateSum.MatrixKernel

end
