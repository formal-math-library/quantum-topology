/-
The values do not depend on the triangulation of a bordism.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismInvariance
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.BordismSystem
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Invariance.StateInvariance

/-!
# Independence of the triangulation

A triangulated bordism with the order of its vertices reversed is a triangulated bordism between
the ends in their reversed orders, and the values are invariant under changes.  So all
triangulations of a bordism that extend given ordered triangulations of the ends have, reversed,
the same values.

## Main definitions

* `FieldTheoryResults.Orbifold.reversedBordism t`: the triangulated bordism in the reversed order.

## Main results

* `FieldTheoryResults.Orbifold.stateSet_reversed_eq`: the values do not depend on the triangulation.
-/

open Set Function
open CategoryTheory MonoidalCategory DefectTQFT TensorCat DGGPR
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.Orbifold

/-- An ordered triangulation of a surface with the order of its vertices reversed. -/
def reversedEnd {X : BordismB.ClosedOrientedManifold 2} (τ : OrderedTriangulation X) :
    OrderedTriangulation X where
  toTriangulation := reversed τ.toTriangulation
  isOfClass := τ.isOfClass.reindex Fin.revPerm
  sign := ((τ.isOfClass.reindex Fin.revPerm).exists_signedChain_isFundamentalCycle X.orientation
    finrank_euclideanSpace_fin).choose
  isFundamentalCycle := ((τ.isOfClass.reindex Fin.revPerm).exists_signedChain_isFundamentalCycle
    X.orientation finrank_euclideanSpace_fin).choose_spec

/-- Simplices in the reversed order go to simplices in the reversed order. -/
theorem image_mem_reversed {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {S : TriangulationB A} {T : TriangulationB B} {f : Fin S.numVertices → Fin T.numVertices}
    (hf : ∀ r ∈ S.faces, r.image f ∈ T.faces) {s : Finset (Fin S.numVertices)}
    (hs : s ∈ (reversed S).faces) :
    s.image (fun u => (f u.rev).rev) ∈ (reversed T).faces := by
  classical
  have h := hf _ hs
  rw [Finset.map_eq_image, Finset.image_image] at h
  show (s.image fun u => (f u.rev).rev).map (Fin.revPerm (n := T.numVertices)).symm.toEmbedding ∈
    T.faces
  rw [Finset.map_eq_image, Finset.image_image]
  convert h using 1
  exact Finset.image_congr fun u _ => Fin.rev_rev _

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ : OrderedTriangulation X} {τ' : OrderedTriangulation Y}

/-- **A triangulated bordism in the reversed order.** -/
def reversedBordism (t : BordismTriangulation W τ τ') :
    BordismTriangulation W (reversedEnd τ) (reversedEnd τ') where
  toTriangulation := reversed t.toTriangulation
  isOfClass := t.isOfClass.reindex Fin.revPerm
  sign := reversedSign t.sign
  isFundamentalCycle := isFundamentalCycle_reversedSign t.isOfClass t.isFundamentalCycle
  inVertex u := (t.inVertex u.rev).rev
  outVertex u := (t.outVertex u.rev).rev
  strictMono_inVertex _ _ h := Fin.rev_lt_rev.2 (t.strictMono_inVertex (Fin.rev_lt_rev.2 h))
  strictMono_outVertex _ _ h := Fin.rev_lt_rev.2 (t.strictMono_outVertex (Fin.rev_lt_rev.2 h))
  inVertex_mem _ hs := image_mem_reversed t.inVertex_mem hs
  outVertex_mem _ hs := image_mem_reversed t.outVertex_mem hs
  inVertex_apply y y' s hs h :=
    t.inVertex_apply (TriangulationB.reindexHomeomorph τ.toTriangulation.faces Fin.revPerm y)
      (TriangulationB.reindexHomeomorph t.toTriangulation.faces Fin.revPerm y') s hs fun w =>
        (congrArg (fun u : Fin _ => y'.1 (t.inVertex u).rev) (Fin.rev_rev w).symm).trans (h w.rev)
  outVertex_apply y y' s hs h :=
    t.outVertex_apply (TriangulationB.reindexHomeomorph τ'.toTriangulation.faces Fin.revPerm y)
      (TriangulationB.reindexHomeomorph t.toTriangulation.faces Fin.revPerm y') s hs fun w =>
        (congrArg (fun u : Fin _ => y'.1 (t.outVertex u).rev) (Fin.rev_rev w).symm).trans (h w.rev)

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {D : SpecialOrbifoldDatum k θ} {Z : RTTheory k θ r} {hθ : TensorCat.IsModular k θ}

/-- **The values of the reversed triangulations of a bordism agree.** -/
theorem stateSet_reversed_eq (hr : r ^ 2 = TensorCat.premodularDim k θ) (hfree : IsWeightFree D Z)
    (hpillow : ∀ σ, HasWeightedPillow D hθ.1.2 σ)
    (hball₀₁ : ∀ σ, HasWeightedBall D hθ.1.2 σ {0, 1})
    (hball₁₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {1, 4})
    (hball₃₄ : ∀ σ, HasWeightedBall D hθ.1.2 σ {3, 4})
    {S S' : BordismB.ExtendedSurface} (W : BordismB.ExtendedBordismB S S')
    (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
    (t t' : BordismTriangulation W.toBordismB τ τ') :
    stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
        W.weight (reversed t.toTriangulation) (reversedSign t.sign) (fun _ _ => PUnit.unit) =
      stateSet D Z (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ') W.toBordismB
        W.weight (reversed t'.toTriangulation) (reversedSign t'.sign) fun _ _ => PUnit.unit :=
  eq_of_isChangeInvariant
    (isChangeInvariant_stateSet (S := halfDualSurface D S τ) (S' := halfDualSurface D S' τ')
      (V := W.toBordismB) (n := W.weight) (hθ := hθ) hr hfree hpillow hball₀₁ hball₁₄ hball₃₄)
    (reversedBordism t') (reversedBordism t) (fun _ _ => PUnit.unit) fun _ _ => PUnit.unit

end FieldTheoryResults.Orbifold

end
