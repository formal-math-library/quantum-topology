/-
The chart of the tubes of a cylinder over a surface preserves orientation.
-/
import Canon.Lemmas.CGP.TubeChart
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.RibbonGraph.InManifold

/-!
# Orientation of the tubes of a cylinder

The chart of the tubes around the vertical segments of the cylinder over a decorated surface
(`CGP.MarkDiscs.chart`) is, near each point, the composite of the affine map
`(x, y, t) ↦ (t, l • ((x, y) - c))` from space to the product of the line and the Euclidean
plane, of the product of the projection of the line onto `[0, 1]` with an oriented disc of the
surface, and of the identification of `[0, 1] × F` with the cylinder.  Each of them preserves
orientation, the first because its determinant in the standard bases is `l ^ 2`.

## Main results

* `CGP.preservesAt_spaceToLinePlane`: the affine map preserves orientation.
* `CGP.preservesAt_cylinderPoint_comp`: a rescaled tube placed in the cylinder through an
  oriented disc keeps the standard orientation of space.
* `CGP.MarkDiscs.preservesAt_chart`: the chart of the tubes preserves orientation on its domain.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Module

noncomputable section

namespace CGP

/-- The basis `(1, 0)`, `(0, e₀)`, `(0, e₁)` of the product of the line and the Euclidean
plane. -/
def linePlaneBasis : Basis (Fin (1 + 2)) ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  ((Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).reindex
    finSumFinEquiv

/-- The product of the line and the Euclidean plane has dimension three. -/
theorem finrank_linePlane : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 1 + 2 := by
  rw [Module.finrank_prod, finrank_self, finrank_euclideanSpace_fin]

/-- The first vector of the basis of the product of the line and the plane is `(1, 0)`. -/
theorem linePlaneBasis_zero : linePlaneBasis 0 = (1, 0) := by
  have h : finSumFinEquiv.symm (0 : Fin (1 + 2)) = (Sum.inl 0 : Fin 1 ⊕ Fin 2) := by decide
  rw [linePlaneBasis, Basis.reindex_apply, h, Basis.prod_apply]
  simp

/-- The second vector of the basis of the product of the line and the plane is `(0, e₀)`. -/
theorem linePlaneBasis_one : linePlaneBasis 1 = (0, EuclideanSpace.single 0 1) := by
  have h : finSumFinEquiv.symm (1 : Fin (1 + 2)) = (Sum.inr 0 : Fin 1 ⊕ Fin 2) := by decide
  rw [linePlaneBasis, Basis.reindex_apply, h, Basis.prod_apply]
  simp

/-- The third vector of the basis of the product of the line and the plane is `(0, e₁)`. -/
theorem linePlaneBasis_two : linePlaneBasis 2 = (0, EuclideanSpace.single 1 1) := by
  have h : finSumFinEquiv.symm (2 : Fin (1 + 2)) = (Sum.inr 1 : Fin 1 ⊕ Fin 2) := by decide
  rw [linePlaneBasis, Basis.reindex_apply, h, Basis.prod_apply]
  simp

/-- The orientation of the product of the oriented line and the oriented Euclidean plane is
that of the basis `(1, 0)`, `(0, e₀)`, `(0, e₁)`. -/
theorem lineOrientation_prod_euclidean_toFun (z : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).toFun z =
      (linePlaneBasis.reindex (finCongr finrank_linePlane.symm)).orientation := by
  have h := Orientation.prod_reindex_orientation (finrank_self ℝ)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (Basis.singleton (Fin 1) ℝ)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis finrank_linePlane.symm
  rw [Basis.orientation_reindex (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis] at h
  exact h

/-- The linear map `(x, y, t) ↦ (t, l • (x, y))` from space to the product of the line and the
Euclidean plane. -/
def spaceToLinePlane (l : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    ((planeEuclid : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (l • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

/-- The value of the linear map `(x, y, t) ↦ (t, l • (x, y))` at a vector of space. -/
theorem spaceToLinePlane_apply (l : ℝ) (v : ℝ × ℝ × ℝ) :
    spaceToLinePlane l v = (v.2.2, planeEuclid (l • (v.1, v.2.1))) :=
  rfl

/-- The determinant of the images of the standard basis of space under
`(x, y, t) ↦ (t, l • (x, y))` is `l ^ 2`. -/
theorem det_spaceToLinePlane (l : ℝ) :
    linePlaneBasis.det (fun i => spaceToLinePlane l
      ((Basis.ofEquivFun RibbonGraphB.spaceCoord) i)) = l ^ 2 := by
  have hfun : (fun i => spaceToLinePlane l ((Basis.ofEquivFun RibbonGraphB.spaceCoord) i)) =
      fun i : Fin (1 + 2) => (![l, l, 1] : Fin (1 + 2) → ℝ) i • linePlaneBasis (finRotate 3 i) := by
    funext i
    rw [Basis.coe_ofEquivFun, spaceToLinePlane_apply]
    fin_cases i
    · have h : finRotate 3 (0 : Fin (1 + 2)) = 1 := by decide
      show _ = l • linePlaneBasis (finRotate 3 (0 : Fin (1 + 2)))
      rw [h, linePlaneBasis_one]
      refine Prod.ext (by simp [RibbonGraphB.spaceCoord]) ?_
      ext j
      fin_cases j <;> simp [RibbonGraphB.spaceCoord]
    · have h : finRotate 3 (1 : Fin (1 + 2)) = 2 := by decide
      show _ = l • linePlaneBasis (finRotate 3 (1 : Fin (1 + 2)))
      rw [h, linePlaneBasis_two]
      refine Prod.ext (by simp [RibbonGraphB.spaceCoord]) ?_
      ext j
      fin_cases j <;> simp [RibbonGraphB.spaceCoord]
    · have h : finRotate 3 (2 : Fin (1 + 2)) = 0 := by decide
      show _ = (1 : ℝ) • linePlaneBasis (finRotate 3 (2 : Fin (1 + 2)))
      rw [h, linePlaneBasis_zero]
      refine Prod.ext (by simp [RibbonGraphB.spaceCoord]) ?_
      ext j
      fin_cases j <;> simp [RibbonGraphB.spaceCoord]
  have hsmul := linePlaneBasis.det.toMultilinearMap.map_smul_univ
    (![l, l, 1] : Fin (1 + 2) → ℝ) (fun i => linePlaneBasis (finRotate 3 i))
  rw [hfun]
  refine hsmul.trans ?_
  have hperm : linePlaneBasis.det (fun i : Fin (1 + 2) => linePlaneBasis (finRotate 3 i)) = 1 := by
    have h := AlternatingMap.map_perm linePlaneBasis.det (⇑linePlaneBasis) (finRotate 3)
    rw [Basis.det_self, sign_finRotate] at h
    refine Eq.trans (show _ = linePlaneBasis.det (⇑linePlaneBasis ∘ ⇑(finRotate 3)) from rfl)
      (h.trans ?_)
    norm_num
  show (∏ i : Fin (1 + 2), (![l, l, 1] : Fin (1 + 2) → ℝ) i) •
    linePlaneBasis.det (fun i : Fin (1 + 2) => linePlaneBasis (finRotate 3 i)) = l ^ 2
  rw [hperm, Fin.prod_univ_three]
  simp [pow_two]

/-- The affine map `(x, y, t) ↦ (t, l • ((x, y) - c))` has the derivative
`(x, y, t) ↦ (t, l • (x, y))`. -/
theorem hasMFDerivAt_spaceToLinePlane (l : ℝ) (c : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2))
      (fun p : ℝ × ℝ × ℝ => (p.2.2, planeEuclid (l • ((p.1, p.2.1) - c)))) x
      (spaceToLinePlane l) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ × ℝ => p.2.2) x
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.hasMFDerivAt
  set Lg : (ℝ × ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (planeEuclid : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      (l • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hLg
  have hfun : (fun p : ℝ × ℝ × ℝ => planeEuclid (l • ((p.1, p.2.1) - c))) =
      fun p => Lg p - planeEuclid (l • c) := by
    funext p
    rw [smul_sub, map_sub]
    rfl
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2)
      (fun p : ℝ × ℝ × ℝ => planeEuclid (l • ((p.1, p.2.1) - c))) x Lg := by
    rw [hfun]
    exact (Lg.hasFDerivAt.sub_const _).hasMFDerivAt
  exact h1.prodMk h2

/-- The affine map `(x, y, t) ↦ (t, l • ((x, y) - c))`, for `l > 0`, carries the standard
orientation of space to the product of the orientations of the line and of the Euclidean
plane. -/
theorem preservesAt_spaceToLinePlane {l : ℝ} (hl : 0 < l) (c : ℝ × ℝ) (x : ℝ × ℝ × ℝ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2))
      (fun p : ℝ × ℝ × ℝ => (p.2.2, planeEuclid (l • ((p.1, p.2.1) - c)))) x := by
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 1 + 2) RibbonGraphB.finrank_space
    finrank_linePlane (Basis.ofEquivFun RibbonGraphB.spaceCoord) linePlaneBasis rfl
    (lineOrientation_prod_euclidean_toFun _) ?_
  rw [(hasMFDerivAt_spaceToLinePlane l c x).mfderiv]
  refine lt_of_lt_of_eq (pow_pos hl 2) (det_spaceToLinePlane l).symm

/-- A tube of space, rescaled into an oriented disc of a surface and placed at its heights in
the cylinder over the surface, keeps the standard orientation of space. -/
theorem preservesAt_cylinderPoint_comp (F : ClosedOrientedManifold 2)
    {e : EuclideanSpace ℝ (Fin 2) → F.carrier} (hes : ContMDiff (𝓡 2) (𝓡 2) ∞ e)
    (heo : (Manifold.Orientation.euclidean 2).Preserves F.orientation e) {l : ℝ} (hl : 0 < l)
    (c : ℝ × ℝ) {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Set.Ioo (0 : ℝ) 1) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (BordismB.cylinder F).orientation
      (fun p : ℝ × ℝ × ℝ => cylinderPoint F p.2.2 (e (planeEuclid (l • ((p.1, p.2.1) - c)))))
      p := by
  set G : ℝ × ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 2) :=
    fun p => (p.2.2, planeEuclid (l • ((p.1, p.2.1) - c))) with hG
  have h1 := preservesAt_spaceToLinePlane hl c p
  have hG1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) G p :=
    (hasMFDerivAt_spaceToLinePlane l c p).mdifferentiableAt
  have hproj1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 1) 1 (Set.projIcc (0 : ℝ) 1 zero_le_one) p.2.2 :=
    (contMDiffOn_projIcc p.2.2 (Ioo_subset_Icc_self hp)).contMDiffAt (Icc_mem_nhds hp.1 hp.2)
  have hproj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 1) (Set.projIcc (0 : ℝ) 1 zero_le_one) (G p).1 :=
    hproj1.mdifferentiableAt one_ne_zero
  have he : MDifferentiableAt (𝓡 2) (𝓡 2) e (G p).2 := hes.mdifferentiableAt (by norm_num)
  have h2 : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 2)).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod F.orientation)
      (Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) e) (G p) :=
    Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_projIcc hp.1 hp.2)
      (heo _) hproj he
  have h2d : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) e) (G p) :=
    hproj.prodMap he
  have h12 : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      ((Manifold.Orientation.icc 0 1).prod F.orientation)
      (Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) e ∘ G) p := h2.comp h1 h2d hG1
  have h12d : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 1).prod (𝓡 2))
      (Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) e ∘ G) p := h2d.comp p hG1
  have h3 : ((Manifold.Orientation.icc 0 1).prod F.orientation).PreservesAt
      (BordismB.cylinder F).orientation (cylinderDiffeomorph F).symm
      ((Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) e ∘ G) p) :=
    preserves_cylinderDiffeomorph_symm F _
  have h3d : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) (cylinderDiffeomorph F).symm
      ((Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) e ∘ G) p) :=
    (cylinderDiffeomorph F).symm.contMDiff.mdifferentiableAt (by norm_num)
  exact Manifold.Orientation.PreservesAt.comp
    (f := Prod.map (Set.projIcc (0 : ℝ) 1 zero_le_one) e ∘ G) h3 h12 h3d h12d

namespace MarkDiscs

variable {r : ℕ} {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)
  [Nonempty S.surface.carrier]

/-- The chart of the tubes of the cylinder over a decorated surface carries the standard
orientation of space to the orientation of the cylinder. -/
theorem preservesAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ D.nhd) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) RibbonGraphB.spaceOrientation).PreservesAt
      (BordismB.cylinder S.surface).orientation D.chart p := by
  obtain ⟨⟨i, hi⟩, ht⟩ := hp
  have hev : D.chart =ᶠ[𝓝 p] fun p : ℝ × ℝ × ℝ =>
      cylinderPoint S.surface p.2.2
        (D.disc i (planeEuclid (D.scale • ((p.1, p.2.1) - tubeCentre n i)))) := by
    have hopen : IsOpen ((fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) ⁻¹' tube n i) :=
      (isOpen_tube n i).preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hi] with p' hp'
    exact D.chart_of_mem hp'
  exact (preservesAt_cylinderPoint_comp S.surface (D.contMDiff_disc i) (D.preserves_disc i)
    D.scale_pos (tubeCentre n i) ht).congr_of_eventuallyEq hev.symm

end MarkDiscs

end CGP
