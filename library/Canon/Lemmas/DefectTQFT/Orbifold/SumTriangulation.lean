import Canon.Bordism.TQFT
import Canon.DefectTQFT.Orbifold.Sum
import Canon.Lemmas.DefectTQFT.Orbifold.PointTriangulation
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.HQFT.StateSum.Renumber
import Canon.Lemmas.Triangulation.ClassMap
import Canon.Lemmas.Triangulation.SumPoints

/-!
# Ordered triangulations of disjoint unions of points

The disjoint union of two ordered triangulations, and two points numbered the other way round.

## Main definitions

* `DefectTQFT.SumModel.sum`: the disjoint union of two ordered triangulations.
* `DefectTQFT.SumModel.swappedPoints`: two positive points with exchanged numbers.

## Main results

* `DefectTQFT.SumModel.isSum`: the disjoint union restricts to its parts.
-/

noncomputable section

namespace DefectTQFT.SumModel

open CategoryTheory MonoidalCategory AbstractSimplicialComplex Manifold AlgebraicTopology
open scoped Manifold ContDiff

variable {m : ℕ} {X Y : BordismB.ClosedOrientedManifold m}

/-- The disjoint union of two ordered triangulations, the vertices of the first coming first. -/
def sum (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y) :
    OrderedTriangulation (X ⊗ Y) where
  toTriangulation := τ₁.toTriangulation.sum τ₂.toTriangulation
  isOfClass := by
    refine ⟨le_rfl, fun s hs => ?_⟩
    rcases (τ₁.toTriangulation.mem_sum_faces τ₂.toTriangulation).1 hs with
      ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact τ₁.isOfClass.exists_extension_image (fun p => isLocalDiffeomorphAt_inl (n := ∞) p)
        (by simp) (Fin.castAdd_injective _ _)
        (TriangulationB.sum_toHomeomorph_of_castAdd _ _) ht
    · exact τ₂.isOfClass.exists_extension_image (fun p => isLocalDiffeomorphAt_inr (n := ∞) p)
        (by simp) (Fin.natAdd_injective _ _)
        (TriangulationB.sum_toHomeomorph_of_natAdd _ _) ht
  sign s := Sum.elim τ₁.sign τ₂.sign (TriangulationB.Simplex.sumEquiv.symm s)
  isFundamentalCycle := by
    have h := τ₁.isFundamentalCycle.sum τ₂.isFundamentalCycle
    refine (congrArg (Manifold.IsFundamentalCycle (X.orientation.sum Y.orientation)) ?_).mpr h
    show TriangulationB.signedChain (τ₁.toTriangulation.sum τ₂.toTriangulation) _ = _
    simp only [TriangulationB.signedChain]
    rw [← Equiv.sum_comp TriangulationB.Simplex.sumEquiv, Fintype.sum_sum_type, map_sum, map_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun s _ => ?_)
      (Finset.sum_congr rfl fun s _ => ?_)
    · rw [singularChainPush_single, Equiv.symm_apply_apply]
      exact congrArg (fun a => Finsupp.single a _) (TriangulationB.Simplex.sumInl_toSSet s)
    · rw [singularChainPush_single, Equiv.symm_apply_apply]
      exact congrArg (fun a => Finsupp.single a _) (TriangulationB.Simplex.sumInr_toSSet s)

/-- Two positive points with the numbers of their vertices exchanged. -/
def swappedPoints : OrderedTriangulation (BordismB.point ⊗ BordismB.point) where
  toTriangulation := (sum PointModel.point PointModel.point).toTriangulation.reindex
    (Equiv.swap ⟨0, Nat.two_pos⟩ ⟨1, Nat.one_lt_two⟩)
  isOfClass := (sum PointModel.point PointModel.point).isOfClass.reindex _
  sign s := (sum PointModel.point PointModel.point).sign
    (TriangulationB.reindexSimplexEquiv _ _ s)
  isFundamentalCycle := by
    refine (congrArg _ (TriangulationB.signedChain_reindex (fun u v huv h => ?_) _)).mpr
      (sum PointModel.point PointModel.point).isFundamentalCycle
    have hc : ∀ t : Finset (Fin 1), t.card ≤ 1 := fun t =>
      (Finset.card_le_univ t).trans_eq (Fintype.card_fin _)
    obtain ⟨t, -, hte⟩ | ⟨t, -, hte⟩ := h <;>
      have h2 := ((Finset.card_map _).symm.trans (congrArg Finset.card hte)).trans
        (Finset.card_pair huv.ne) <;>
      exact absurd (h2.symm.le.trans (hc t)) (by decide)

/-- The disjoint union restricts to its parts. -/
theorem isSum (τ₁ : OrderedTriangulation X) (τ₂ : OrderedTriangulation Y) :
    (sum τ₁ τ₂).IsSum τ₁ τ₂ (Fin.castAdd τ₂.toTriangulation.numVertices)
      (Fin.natAdd τ₁.toTriangulation.numVertices) :=
  ⟨Fin.strictMono_castAdd _, Fin.strictMono_natAdd _,
    fun y => ⟨τ₁.toTriangulation.sumRealizationMap τ₂.toTriangulation (Sum.inl y),
      fun v => Fin.append_left y.1 0 v,
      τ₁.toTriangulation.sum_toHomeomorph_inl τ₂.toTriangulation y⟩,
    fun y => ⟨τ₁.toTriangulation.sumRealizationMap τ₂.toTriangulation (Sum.inr y),
      fun v => Fin.append_right 0 y.1 v,
      τ₁.toTriangulation.sum_toHomeomorph_inr τ₂.toTriangulation y⟩⟩

end DefectTQFT.SumModel

end
