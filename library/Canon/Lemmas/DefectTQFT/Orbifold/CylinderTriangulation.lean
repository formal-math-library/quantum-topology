/-
The staircase prism as a triangulated bordism of a cylinder.
-/
import Canon.DefectTQFT.Orbifold.Triangulation
import Canon.Lemmas.DefectTQFT.Orbifold.IntervalModel
import Canon.Lemmas.DefectTQFT.Orbifold.PrismCylinder
import Canon.Lemmas.Triangulation.BoundarySigns

/-!
# Triangulated cylinders

The staircase prism over an ordered triangulation of a closed manifold, with its bottom vertices
before its top ones and the signs of the orientation, triangulates the cylinder over the manifold as
a bordism from that triangulation to itself.

## Main definitions

* `DefectTQFT.cylinderTriangulation`: this triangulated bordism.
-/

noncomputable section

open scoped Manifold ContDiff
open AbstractSimplicialComplex TriangulationB

namespace DefectTQFT

variable {m : ℕ} {X : BordismB.ClosedOrientedManifold m} (τ : OrderedTriangulation X)

/-- The prism over an ordered triangulation, as a triangulated bordism. -/
def cylinderTriangulation : BordismTriangulation (BordismB.cylinder X) τ τ where
  toTriangulation := prismCylinder (m := m) τ.toTriangulation
  isOfClass := isOfClass_prismCylinder τ.isOfClass
  sign := ((isOfClass_prismCylinder (m := m) τ.isOfClass).exists_signedChain_isFundamentalCycle
    (BordismB.cylinder X).orientation finrank_euclideanSpace_fin).choose
  isFundamentalCycle :=
    ((isOfClass_prismCylinder (m := m) τ.isOfClass).exists_signedChain_isFundamentalCycle
      (BordismB.cylinder X).orientation finrank_euclideanSpace_fin).choose_spec
  inVertex := Fin.castAdd τ.toTriangulation.numVertices
  outVertex := Fin.natAdd τ.toTriangulation.numVertices
  strictMono_inVertex := Fin.strictMono_castAdd _
  strictMono_outVertex := Fin.strictMono_natAdd _
  inVertex_mem s hs := by
    show s.image _ ∈ τ.toTriangulation.prismFaces
    have h := τ.toTriangulation.map_castAdd_mem_prismFaces hs
    rw [Finset.map_eq_image] at h
    exact h
  outVertex_mem s hs := by
    show s.image _ ∈ τ.toTriangulation.prismFaces
    have h := τ.toTriangulation.map_natAdd_mem_prismFaces hs
    rw [Finset.map_eq_image] at h
    exact h
  inVertex_apply y y' t ht h := by
    have hs : ∑ k, y'.1 k = 1 :=
      ((τ.toTriangulation.prismComplex.realization_subset_stdSimplex y'.2)).2
    have hy : ∑ k, y.1 k = 1 :=
      ((τ.toTriangulation.complex.realization_subset_stdSimplex y.2)).2
    have hh : prismHeight y'.1 = 0 := by
      have hsum := hs
      rw [Fin.sum_univ_add, Finset.sum_congr rfl fun v _ => h v, hy] at hsum
      unfold prismHeight
      linarith
    have hpos := (τ.toTriangulation.prismComplex.realization_subset_stdSimplex y'.2).1
    refine congrArg (toPrismSpace m X.carrier) (Prod.ext (Subtype.ext ?_)
      (congrArg τ.toTriangulation.toHomeomorph (Subtype.ext (funext fun i => ?_))))
    · show prismHeight y'.1 = Set.projIcc (0 : ℝ) 1 zero_le_one _
      rw [IntervalModel.collar_eq ht, Set.projIcc_left, hh]
    · show prismBase y'.1 i = y.1 i
      rw [prismBase, h i,
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos _).1 hh i (Finset.mem_univ i), add_zero]
  outVertex_apply y y' t ht h := by
    have hs : ∑ k, y'.1 k = 1 :=
      ((τ.toTriangulation.prismComplex.realization_subset_stdSimplex y'.2)).2
    have hy : ∑ k, y.1 k = 1 :=
      ((τ.toTriangulation.complex.realization_subset_stdSimplex y.2)).2
    have hh : prismHeight y'.1 = 1 := (Finset.sum_congr rfl fun v _ => h v).trans hy
    have hbot : ∑ i, y'.1 (Fin.castAdd τ.toTriangulation.numVertices i) = 0 := by
      have hsum := hs
      rw [Fin.sum_univ_add] at hsum
      unfold prismHeight at hh
      linarith
    have hpos := (τ.toTriangulation.prismComplex.realization_subset_stdSimplex y'.2).1
    refine congrArg (toPrismSpace m X.carrier) (Prod.ext (Subtype.ext ?_)
      (congrArg τ.toTriangulation.toHomeomorph (Subtype.ext (funext fun i => ?_))))
    · show prismHeight y'.1 = Set.projIcc (0 : ℝ) 1 zero_le_one _
      rw [IntervalModel.collar_eq ht, sub_zero, Set.projIcc_right, hh]
    · show prismBase y'.1 i = y.1 i
      rw [prismBase, h i,
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hpos _).1 hbot i (Finset.mem_univ i), zero_add]

end DefectTQFT

end
