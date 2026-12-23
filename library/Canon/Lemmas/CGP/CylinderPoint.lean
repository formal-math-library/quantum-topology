/-
Points of the cylinder over a surface: heights, projection, collars and ends.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.Cylinder

/-!
# Points of the cylinder over a surface

The cylinder `[0, 1] × F` over a closed oriented surface `F` has the points
`CGP.cylinderPoint F t x`, of height `t` over `x`, and the projection `CGP.cylinderProj F` onto
`F`.  This file records how they fit with the collars and the two ends of the cylinder.

## Main definitions

* `CGP.cylinderPoint F t x`: the point of the cylinder at the height `t` over `x`.
* `CGP.cylinderProj F`: the projection of the cylinder onto the surface.

## Main results

* `CGP.exists_eq_cylinderPoint`: every point of the cylinder is a point `cylinderPoint F t x`
  with `0 ≤ t ≤ 1`.
* `CGP.cylinderPoint_inj`: the height in `[0, 1]` and the point of `F` are determined.
* `CGP.cylinder_inCollar_eq`, `CGP.cylinder_outCollar_eq`: the collars in these terms.
* `CGP.contMDiffOn_cylinderPoint`: the point depends smoothly on the height in `(0, 1)` and on
  the point of the surface.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Manifold

noncomputable section

namespace CGP

/-- The point of the cylinder `[0, 1] × F` over a surface `F` at the height `t`, clamped to
`[0, 1]`, over the point `x`. -/
def cylinderPoint (F : ClosedOrientedManifold 2) (t : ℝ) (x : F.carrier) :
    (BordismB.cylinder F).carrier :=
  (BordismB.cylinderDiffeomorph F).symm (projIcc (0 : ℝ) 1 zero_le_one t, x)

/-- The projection of the cylinder `[0, 1] × F` over a surface `F` onto `F`. -/
def cylinderProj (F : ClosedOrientedManifold 2) (z : (BordismB.cylinder F).carrier) : F.carrier :=
  (BordismB.cylinderDiffeomorph F z).2

variable (F : ClosedOrientedManifold 2)

/-- The point of the cylinder of height `t` over `x`, read in the product `[0, 1] × F`. -/
theorem cylinderDiffeomorph_cylinderPoint (t : ℝ) (x : F.carrier) :
    cylinderDiffeomorph F (cylinderPoint F t x) = (projIcc (0 : ℝ) 1 zero_le_one t, x) :=
  (cylinderDiffeomorph F).apply_symm_apply _

/-- The projection of the point of the cylinder over `x` is `x`. -/
@[simp]
theorem cylinderProj_cylinderPoint (t : ℝ) (x : F.carrier) :
    cylinderProj F (cylinderPoint F t x) = x := by
  rw [cylinderProj, cylinderDiffeomorph_cylinderPoint]

/-- The projection of the cylinder onto the surface is continuous. -/
theorem continuous_cylinderProj : Continuous (cylinderProj F) :=
  continuous_snd.comp (cylinderDiffeomorph F).continuous

/-- Every point of the cylinder is the point of some height `t` in `[0, 1]` over its
projection. -/
theorem exists_eq_cylinderPoint (z : (BordismB.cylinder F).carrier) :
    ∃ t ∈ Icc (0 : ℝ) 1, z = cylinderPoint F t (cylinderProj F z) := by
  refine ⟨(cylinderDiffeomorph F z).1, (cylinderDiffeomorph F z).1.2, ?_⟩
  rw [cylinderPoint, projIcc_val, cylinderProj, Prod.mk.eta, Diffeomorph.symm_apply_apply]

/-- The height, if it lies in `[0, 1]`, and the point of the surface are determined by the
point of the cylinder. -/
theorem cylinderPoint_inj {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    {x x' : F.carrier} (h : cylinderPoint F t x = cylinderPoint F t' x') : t = t' ∧ x = x' := by
  have h1 := (cylinderDiffeomorph F).symm.injective h
  rw [Prod.mk.injEq] at h1
  refine ⟨?_, h1.2⟩
  have h2 := congrArg Subtype.val h1.1
  rwa [projIcc_of_mem _ ht, projIcc_of_mem _ ht'] at h2

/-- The in-collar of the cylinder at the parameter `u ≥ 0` over `x` is the point of height
`u / (1 + 2 u)` over `x`. -/
theorem cylinder_inCollar_eq {u : ℝ} (hu : 0 ≤ u) (x : F.carrier) :
    (BordismB.cylinder F).inCollar (halfLineMk u, x) = cylinderPoint F (collarProfile u) x := by
  have hc : halfLineCoord (halfLineMk u) = u := by simp [halfLineCoord, halfLineMk, hu]
  have key : cylinderDiffeomorph F ((BordismB.cylinder F).inCollar (halfLineMk u, x)) =
      cylinderDiffeomorph F (cylinderPoint F (collarProfile u) x) := by
    rw [cylinderDiffeomorph_inCollar, cylinderDiffeomorph_cylinderPoint, cylinderInCollar, hc]
  exact (cylinderDiffeomorph F).injective key

/-- The out-collar of the cylinder at the parameter `u ≥ 0` over `x` is the point of height
`1 - u / (1 + 2 u)` over `x`. -/
theorem cylinder_outCollar_eq {u : ℝ} (hu : 0 ≤ u) (x : F.carrier) :
    (BordismB.cylinder F).outCollar (halfLineMk u, x) =
      cylinderPoint F (1 - collarProfile u) x := by
  have hc : halfLineCoord (halfLineMk u) = u := by simp [halfLineCoord, halfLineMk, hu]
  have key : cylinderDiffeomorph F ((BordismB.cylinder F).outCollar (halfLineMk u, x)) =
      cylinderDiffeomorph F (cylinderPoint F (1 - collarProfile u) x) := by
    rw [cylinderDiffeomorph_outCollar, cylinderDiffeomorph_cylinderPoint, cylinderOutCollar, hc]
  exact (cylinderDiffeomorph F).injective key

/-- The incoming end of the cylinder is at the height `0`. -/
theorem cylinder_inEnd_eq (x : F.carrier) :
    (BordismB.cylinder F).inEnd x = cylinderPoint F 0 x := by
  have h := cylinder_inCollar_eq F le_rfl x
  rw [collarProfile_zero] at h
  exact h

/-- The outgoing end of the cylinder is at the height `1`. -/
theorem cylinder_outEnd_eq (x : F.carrier) :
    (BordismB.cylinder F).outEnd x = cylinderPoint F 1 x := by
  have h := cylinder_outCollar_eq F le_rfl x
  rw [collarProfile_zero, sub_zero] at h
  exact h

/-- The point of the cylinder depends smoothly on the height, strictly between `0` and `1`,
and on the point of the surface. -/
theorem contMDiffOn_cylinderPoint :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × F.carrier => cylinderPoint F p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
  have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun p : ℝ × F.carrier => (projIcc (0 : ℝ) 1 zero_le_one p.1, p.2))
      (Ioo (0 : ℝ) 1 ×ˢ univ) := by
    refine ContMDiffOn.prodMk ?_ contMDiffOn_snd
    exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).comp contMDiffOn_fst
      fun p hp => Ioo_subset_Icc_self hp.1
  exact (cylinderDiffeomorph F).symm.contMDiff.comp_contMDiffOn h1

/-- At a height strictly between `0` and `1`, the point of the cylinder depends smoothly on the
point of the surface. -/
theorem contMDiff_cylinderPoint_right {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ (cylinderPoint F t) := by
  intro x
  have h1 : ContMDiffAt (𝓡 2) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (fun x : F.carrier => (t, x)) x :=
    contMDiffAt_const.prodMk contMDiffAt_id
  have h2 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × F.carrier => cylinderPoint F p.1 p.2) (t, x) :=
    (contMDiffOn_cylinderPoint F).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have h3 := ContMDiffAt.comp x h2 h1
  exact h3

end CGP
