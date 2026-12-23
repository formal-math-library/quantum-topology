/-
The equator of the round 3-sphere as a parametrised wall.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.EquatorPush
import Canon.Lemmas.DefectTQFT.RTDefect.SphereModel
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallSimplices
import Canon.Lemmas.DefectTQFT.RTDefect.SphereWallSmooth

/-!
# The parametrised spherical wall

The wall of the sphere cobordism is the equator, with the triangulation of the round 2-sphere by
a tetrahedron and the signs of its standard orientation.

## Main results

* `DefectTQFT.RTDefect.toHomeomorph_equator`, `DefectTQFT.RTDefect.hasSimplexSign_equator`: the
  thickening of the equator carries this triangulation to the wall, with these signs.
-/

open scoped Manifold ContDiff
open Finset Manifold

noncomputable section

universe u

namespace DefectTQFT.RTDefect

open StratifiedComplex

/-- The triangulation of the round 2-sphere by a tetrahedron is of class `C¹`. -/
theorem isOfClass_tetrahedralSphere : (sphereTriangulation 2).IsOfClass (𝓡 2) 1 :=
  ⟨le_rfl, fun _ hs => ⟨sphereTriangulationMap 2, fun y _ => sphereTriangulationMap_eq y,
    (contMDiffOn_sphereTriangulationMap.mono fun _ hw =>
      simplexPoint_ne_zero (closedFace_subset_simplexBoundary hs hw)).of_le (mod_cast le_top),
    fun _ hy _ hL _ hv hsum hLv => eq_zero_of_hasMFDerivWithinAt_sphereTriangulation hs
      (fun w _ => sphereTriangulationMap_eq w) hy hL hv hsum hLv⟩⟩

/-- The vertices of the equator among those of the suspension. -/
def equatorVertex (a : Fin 4) : Fin 6 :=
  ⟨a, a.isLt.trans (by norm_num)⟩

/-- The names of the simplices of the equator. -/
theorem equator_faces : ∀ t : Finset (Fin 4),
    (t.Nonempty ∧ t ≠ univ) ↔
      t.Nonempty ∧ (t.image fun a => 2 * (equatorVertex a : ℕ)) ∈ wallSimplices := by
  decide +kernel

/-- The signs of its triangles. -/
theorem equator_signs : ∀ a : Fin 3 → Fin 4,
    2 * (a 0 : ℕ) < 2 * (a 1 : ℕ) → 2 * (a 1 : ℕ) < 2 * (a 2 : ℕ) →
      (univ.image fun j => 2 * (equatorVertex (a j) : ℕ)) ∈ wallSimplices ∧
      (univ.image fun j => 2 * (equatorVertex (a j) : ℕ)).card = 3 ∧
      ((0 < facetDet a ∧ shadeSign (univ.image fun j => 2 * (equatorVertex (a j) : ℕ)) = 1) ∨
        (facetDet a < 0 ∧
          shadeSign (univ.image fun j => 2 * (equatorVertex (a j) : ℕ)) = -1)) := by
  simp only [facetDet, shadeSign]
  decide +kernel

variable {D : DefectData.{u} 3} {x : D.Label 2} {a b : D.Label 3}
  (hx : D.adjacency 2 x 1 = Class.mk (twoPointSphere a b)) (n : ℤ)

/-- The point of the suspension with the coordinates of a point of the equator. -/
theorem point_eq_equatorInclusion {y : Fin 4 → ℝ} {z : Fin 6 → ℝ}
    (hy : y ∈ stdSimplex ℝ (Fin 4)) (hz : z ∈ stdSimplex ℝ (Fin 6))
    (h : ∀ a, z (equatorVertex a) = y a) :
    RadialSphere.point SuspensionSphere.vertex z = equatorInclusion (simplexPoint 2 y) := by
  have hs := hz.2
  have hs' := hy.2
  rw [Fin.sum_univ_six] at hs
  rw [Fin.sum_univ_four] at hs'
  have e0 : z 0 = y 0 := h 0
  have e1 : z 1 = y 1 := h 1
  have e2 : z 2 = y 2 := h 2
  have e3 : z 3 = y 3 := h 3
  have e4 : z 4 = 0 := le_antisymm (by linarith [hz.1 5]) (hz.1 4)
  have e5 : z 5 = 0 := le_antisymm (by linarith [hz.1 4]) (hz.1 5)
  obtain ⟨a0, a1, a2, a3⟩ := SuspensionSphere.point_coord z
  obtain ⟨b0, b1, b2, b3⟩ := equatorInclusion_apply (simplexPoint 2 y)
  have hk := fun k => sum_smul_simplexVertex_apply 2 y k
  simp only [← simplexPoint_apply] at hk
  ext i
  fin_cases i
  · exact a0.trans ((congrArg₂ (· - ·) e1 e0).trans ((hk 0).symm.trans b0.symm))
  · exact a1.trans ((congrArg₂ (· - ·) e2 e0).trans ((hk 1).symm.trans b1.symm))
  · exact a2.trans ((congrArg₂ (· - ·) e3 e0).trans ((hk 2).symm.trans b2.symm))
  · exact a3.trans ((congrArg₂ (· - ·) e4 e5).trans ((sub_self _).trans b3.symm))

/-- The thickening carries the triangulation of the 2-sphere to the simplices of the wall. -/
theorem toHomeomorph_equator
    (y : (AbstractSimplicialComplex.simplexBoundaryB 2).stdRealization)
    (z : SuspensionSphere.complex.stdRealization)
    (h : ∀ a, (z : Fin 6 → ℝ) (equatorVertex a) = (y : Fin 4 → ℝ) a) :
    equatorThickening ((sphereTriangulation 2).toHomeomorph y, 0) =
      SuspensionSphere.triangulation.toHomeomorph z := by
  have hy := (mem_realization_simplexBoundary_iff.1 y.2).1
  have hz := (SuspensionSphere.mem_stdRealization_iff.1 z.2).1
  have hp := point_eq_equatorInclusion hy hz h
  have hsy : simplexPoint 2 y.1 ≠ 0 := simplexPoint_ne_zero y.2
  refine congrArg (ModelChange.equiv _ _ _) (Subtype.ext ?_)
  refine Eq.trans (coe_equatorPush ((sphereTriangulation 2).toHomeomorph y, (0 : ℝ))) ?_
  refine Eq.trans ?_ (congrArg Subtype.val
    (SuspensionSphere.isRadial.toHomeomorph_roundTriangulation z)).symm
  rw [RadialSphere.coe_radialMap _ (SuspensionSphere.isRadial.point_ne_zero z.2),
    show RadialSphere.point SuspensionSphere.vertex z.1 = _ from hp]
  simp only [zero_smul, add_zero, norm_equatorInclusion]
  rw [show ((sphereTriangulation 2).toHomeomorph y).1 = _ from
    coe_sphereTriangulation_toHomeomorph y, map_smul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hsy), inv_one, one_smul]

include hx in
/-- The stratum gives the triangles of the wall the signs of the standard orientation of the
2-sphere. -/
theorem hasSimplexSign_equator (c : Fin 3 → Fin 4)
    (hc : StrictMono fun j => 2 * (equatorVertex (c j) : ℕ)) :
    HasSimplexSign (sphereTriangulation 2) (sphereOrientation 2) c
      ((wallCobordism hx n).shape.complex.orient
        (univ.image fun j => 2 * (equatorVertex (c j) : ℕ))) := by
  have h01 : 2 * ((c 0 : Fin 4) : ℕ) < 2 * ((c 1 : Fin 4) : ℕ) := hc (by decide : (0 : Fin 3) < 1)
  have h12 : 2 * ((c 1 : Fin 4) : ℕ) < 2 * ((c 2 : Fin 4) : ℕ) := hc (by decide : (1 : Fin 3) < 2)
  obtain ⟨hmem, hcard, hsign⟩ := equator_signs c h01 h12
  have hinj : Function.Injective c := fun i j h =>
    hc.injective (congrArg (fun z : Fin 4 => 2 * (z : ℕ)) h)
  have htop : ((shadedSphere true).mapLabel (shadeMap x a b)).IsTop
      (univ.image fun j => 2 * (equatorVertex (c j) : ℕ)) := by
    refine ⟨⟨2, x⟩, (label_wallBordism_eq_iff hx).2 ⟨hmem, rfl⟩, ?_⟩
    rw [hcard]
    rfl
  change HasSimplexSign (sphereTriangulation 2) (sphereOrientation 2) c
    (((shadedSphere true).mapLabel (shadeMap x a b)).orient
    (univ.image fun j => 2 * (equatorVertex (c j) : ℕ)))
  rw [((hasSigns_shadedSphere true).mapLabel (shadeMap x a b)) _ htop]
  unfold HasSimplexSign
  rcases hsign with ⟨hd, he⟩ | ⟨hd, he⟩
  · rw [show shadeSign _ = (1 : ℤˣ) from he, if_pos rfl]
    exact ((Set.ext_iff.1 (setOf_isPositiveOrdering_sphereTriangulation
      (sphereOrientation 2) (π := id) Function.injective_id (Φ := id)
      (fun _ _ => Iff.rfl) (Homeomorph.refl _) fun _ => rfl)) c).2 ⟨hinj, hd⟩
  · rw [show shadeSign _ = (-1 : ℤˣ) from he, if_neg (by decide)]
    exact isPositiveOrdering_neg_sphere hinj hd

end DefectTQFT.RTDefect

end
