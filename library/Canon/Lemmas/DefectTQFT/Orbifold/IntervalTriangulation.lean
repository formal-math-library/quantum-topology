import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.DefectTQFT.Orbifold.IntervalModel
import Canon.Lemmas.DefectTQFT.Orbifold.PointTriangulation
import Canon.Lemmas.DefectTQFT.Orbifold.Reindex

/-!
# The interval as a triangulated bordism

One edge triangulates the cylinder over the positive point and restricts to the triangulation of
the point at both ends, its first vertex on the incoming one.  With the numbers of the two
vertices exchanged it is a triangulation with the other order.

## Main definitions

* `DefectTQFT.IntervalModel.interval`: this triangulated bordism.
* `DefectTQFT.IntervalModel.flippedInterval`: the same with the other order.
-/

noncomputable section

namespace DefectTQFT.IntervalModel

open scoped Manifold ContDiff
open AbstractSimplicialComplex PointModel

attribute [local instance] PointModel.uniquePointCarrier

/-- The interval as a triangulated bordism from the point to the point. -/
def interval : BordismTriangulation (BordismB.cylinder BordismB.point) point point where
  toTriangulation := intervalTriangulation
  isOfClass := isOfClass
  sign := (isOfClass.exists_signedChain_isFundamentalCycle _ finrank_euclideanSpace_fin).choose
  isFundamentalCycle :=
    (isOfClass.exists_signedChain_isFundamentalCycle _ finrank_euclideanSpace_fin).choose_spec
  inVertex _ := (0 : Fin 2)
  outVertex _ := (1 : Fin 2)
  strictMono_inVertex := fun (a b : Fin 1) h => absurd h (Subsingleton.elim a b ▸ lt_irrefl b)
  strictMono_outVertex := fun (a b : Fin 1) h => absurd h (Subsingleton.elim a b ▸ lt_irrefl b)
  inVertex_mem s hs := Finset.Nonempty.image (pointTriangulation.nonempty_of_mem s hs) _
  outVertex_mem s hs := Finset.Nonempty.image (pointTriangulation.nonempty_of_mem s hs) _
  inVertex_apply y y' t ht h := by
    let z : Fin 2 → ℝ := y'.1
    have h0 : z 0 = 1 := (h (0 : Fin 1)).trans (congrFun (realization_subsingleton y) 0)
    have h1 : ∑ i, z i = 1 := (realization_top.subset y'.2).2
    rw [Fin.sum_univ_two] at h1
    refine (apply_eq y').trans (Prod.ext (Subtype.ext ?_) (Subsingleton.elim _ _))
    show z 1 = Set.projIcc (0 : ℝ) 1 zero_le_one _
    rw [collar_eq ht, Set.projIcc_left]
    show z 1 = 0
    linarith
  outVertex_apply y y' t ht h := by
    let z : Fin 2 → ℝ := y'.1
    have h0 : z 1 = 1 := (h (0 : Fin 1)).trans (congrFun (realization_subsingleton y) 0)
    refine (apply_eq y').trans (Prod.ext (Subtype.ext ?_) (Subsingleton.elim _ _))
    show z 1 = Set.projIcc (0 : ℝ) 1 zero_le_one _
    rw [collar_eq ht, sub_zero, Set.projIcc_right]
    exact h0

/-- The exchange of the two vertices of the edge. -/
def exchange : Fin intervalTriangulation.numVertices ≃ Fin 2 := (Fin.revPerm : Fin 2 ≃ Fin 2)

/-- The edge with the other order triangulates the cylinder in class `C¹`. -/
theorem isOfClass_exchange : (reindex intervalTriangulation exchange).IsOfClass (𝓡∂ 1) 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_reindex_faces intervalTriangulation exchange hs
  exact isOfClass.exists_extension_image
    (Diffeomorph.refl (𝓡∂ 1) (BordismB.cylinder BordismB.point).carrier 1).isLocalDiffeomorph
    le_rfl exchange.injective
    (fun y y' hy => reindex_apply intervalTriangulation exchange y y' hy) hr

/-- The interval as a triangulated bordism from the point to the point, its first vertex on the
outgoing end. -/
def flippedInterval : BordismTriangulation (BordismB.cylinder BordismB.point) point point where
  toTriangulation := reindex intervalTriangulation exchange
  isOfClass := isOfClass_exchange
  sign := (isOfClass_exchange.exists_signedChain_isFundamentalCycle _
    finrank_euclideanSpace_fin).choose
  isFundamentalCycle := (isOfClass_exchange.exists_signedChain_isFundamentalCycle _
    finrank_euclideanSpace_fin).choose_spec
  inVertex _ := (1 : Fin 2)
  outVertex _ := (0 : Fin 2)
  strictMono_inVertex := fun (a b : Fin 1) h => absurd h (Subsingleton.elim a b ▸ lt_irrefl b)
  strictMono_outVertex := fun (a b : Fin 1) h => absurd h (Subsingleton.elim a b ▸ lt_irrefl b)
  inVertex_mem s hs := ((pointTriangulation.nonempty_of_mem s hs).image _).map
  outVertex_mem s hs := ((pointTriangulation.nonempty_of_mem s hs).image _).map
  inVertex_apply y y' t ht h := by
    let z : Fin 2 → ℝ := y'.1
    have h1 : z 1 = 1 := (h (0 : Fin 1)).trans (congrFun (realization_subsingleton y) 0)
    have hs : ∑ i, z i = 1 :=
      (realization_top.subset (comp_mem intervalTriangulation exchange y')).2 |>
        (Equiv.sum_comp exchange z).symm.trans
    rw [Fin.sum_univ_two] at hs
    refine (apply_eq ⟨z ∘ exchange, comp_mem intervalTriangulation exchange y'⟩).trans
      (Prod.ext (Subtype.ext ?_) (Subsingleton.elim _ _))
    show z 0 = Set.projIcc (0 : ℝ) 1 zero_le_one _
    rw [collar_eq ht, Set.projIcc_left]
    show z 0 = 0
    linarith
  outVertex_apply y y' t ht h := by
    let z : Fin 2 → ℝ := y'.1
    have h0 : z 0 = 1 := (h (0 : Fin 1)).trans (congrFun (realization_subsingleton y) 0)
    refine (apply_eq ⟨z ∘ exchange, comp_mem intervalTriangulation exchange y'⟩).trans
      (Prod.ext (Subtype.ext ?_) (Subsingleton.elim _ _))
    show z 0 = Set.projIcc (0 : ℝ) 1 zero_le_one _
    rw [collar_eq ht, sub_zero, Set.projIcc_right]
    exact h0

end DefectTQFT.IntervalModel

end
