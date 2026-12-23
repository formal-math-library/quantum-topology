/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.GradedStateSum.Proofs.Assembly.Kernel
import Canon.Lemmas.DefectTQFT.HQFT.KernelProjection

/-!
# The projections of the colourings of marks in the state sum theory

In the theory of the state sum the colourings of every mark map onto the space of its surface.
These maps follow isomorphisms of marks and do not see the projection of the mark.

## Main statements

* `HQFT.StateSum.TransportLaws.actEquiv_markProj_iso`
* `HQFT.StateSum.TransportLaws.cobMap_markProj_idem`
* `HQFT.StateSum.TransportLaws.splitEquiv_markProj_iso`
-/

open CategoryTheory MonoidalCategory TensorCat Matrix
open scoped Manifold TensorProduct

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum.TransportLaws

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G} {R : Reps k γ}
  (L : TransportLaws.{u} φ R) (U : UnionLaws.{u} φ R)
include L U

/-- The maps onto the spaces follow isomorphisms of marks. -/
theorem actEquiv_markProj_iso {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N} {m : Mark x M}
    {m' : Mark x N} (i : Mark.Iso f m m') (v : m.Col φ R → k) :
    (L.kernel U).actEquiv f ((L.kernel U).markProj m v) =
      (L.kernel U).markProj m' (v ∘ (i.colEquiv φ R).symm) := by
  classical
  refine ((L.kernel U).actEquiv_markProj f m m' v).trans ?_
  refine ((L.kernel U).markProj_eq_iff m' _ _).2 ?_
  change actMatrix φ R _ m' m' *ᵥ (actMatrix φ R f m m' *ᵥ v) =
    actMatrix φ R _ m' m' *ᵥ (v ∘ (i.colEquiv φ R).symm)
  rw [L.actMatrix_refl, L.actMatrix_of_iso i, ← L.idem_natural i, submatrix_submatrix,
    mulVec_mulVec]
  simp only [Equiv.self_comp_symm, Function.comp_id]
  rw [← submatrix_id_id (m'.idem φ R), submatrix_submatrix, Function.comp_id, Function.id_comp,
    ← submatrix_mul _ _ id id (i.colEquiv φ R) Function.bijective_id, L.idem_mul_idem,
    submatrix_mulVec_equiv, Function.comp_id, submatrix_id_id]

/-- The projection of a mark does not change the image in the space. -/
theorem markProj_idem_mulVec {M : XManifold.{u} X x 2} (m : Mark x M) (v : m.Col φ R → k) :
    (L.kernel U).markProj m (m.idem φ R *ᵥ v) = (L.kernel U).markProj m v := by
  classical
  refine ((L.kernel U).markProj_eq_iff m _ _).2 ?_
  change actMatrix φ R _ m m *ᵥ (m.idem φ R *ᵥ v) = actMatrix φ R _ m m *ᵥ v
  rw [L.actMatrix_refl, mulVec_mulVec, L.idem_mul_idem]

/-- On the images of projected colourings the map of an X-cobordism is the value of any
filling. -/
theorem cobMap_markProj_idem {W : XCobordism.{u} X x 2} {a : Mark x W.xBase₀}
    {b : Mark x W.xBase₁} (F : Filling W a b) (v : a.Col φ R → k) :
    (L.kernel U).cobMap W ((L.kernel U).markProj a (a.idem φ R *ᵥ v)) =
      (L.kernel U).markProj b (F.value φ R *ᵥ (a.idem φ R *ᵥ v)) := by
  classical
  rw [(L.kernel U).cobMap_markProj W a b]
  change (L.kernel U).markProj b (cobMatrix φ R W a b *ᵥ (a.idem φ R *ᵥ v)) = _
  rw [L.cobMatrix_eq F]
  refine Eq.trans (congrArg ((L.kernel U).markProj b) ?_) (L.markProj_idem_mulVec U b _)
  have key : ∀ (B : Matrix (b.Col φ R) (b.Col φ R) k) (A : Matrix (a.Col φ R) (a.Col φ R) k),
      A * A = A → (B * F.value φ R * A) *ᵥ (A *ᵥ v) = B *ᵥ (F.value φ R *ᵥ (A *ᵥ v)) :=
    fun B A hA => by simp only [mulVec_mulVec, Matrix.mul_assoc, hA]
  exact key (b.idem φ R) (a.idem φ R) (L.idem_mul_idem a)

/-- On a mark isomorphic to the union of two marks the projection of a product of colourings is
the tensor product of the projections. -/
theorem splitEquiv_markProj_iso {M N P : XManifold.{u} X x 2} (D : M.DisjointUnion N P)
    {a : Mark x M} {b : Mark x N} {m : Mark x P}
    (i : Mark.Iso (XManifold.XHomeomorph.refl P) (a.union D b) m) (v : a.Col φ R → k)
    (w : b.Col φ R → k) :
    (L.kernel U).splitEquiv D ((L.kernel U).markProj m fun c =>
        v (a.unionColEquiv D b φ R ((i.colEquiv φ R).symm c)).1 *
          w (a.unionColEquiv D b φ R ((i.colEquiv φ R).symm c)).2) =
      (L.kernel U).markProj a v ⊗ₜ (L.kernel U).markProj b w := by
  classical
  rw [← (L.kernel U).splitEquiv_markProj D a b v w]
  refine congrArg _ (((L.actEquiv_markProj_iso U i fun c =>
    v (a.unionColEquiv D b φ R c).1 * w (a.unionColEquiv D b φ R c).2).symm).trans ?_)
  refine (L.kernel U).coord_injective P ?_
  rw [MatrixKernel.coord_actEquiv]
  exact (L.kernel U).idem_mulVec_coord _

end HQFT.StateSum.TransportLaws

end
