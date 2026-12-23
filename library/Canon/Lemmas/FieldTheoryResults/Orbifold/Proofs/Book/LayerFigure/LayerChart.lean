/-
The straight coordinates of the layers of the reference pattern.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Straight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.Face
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.LayerTetrahedron
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.FaceBend
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RimMove
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.DoublePattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionLens.PlaneReference

/-!
# The straight coordinates of the layers

The straight point of the foot and the height are coordinates of the cylinder over the inside of
the disc with holes.  In them a tetrahedron of a layer over the reference pattern is the straight
one on four affinely independent points: its chart is a local diffeomorphism at every open point.

## Main definitions

* `FieldTheoryResults.Orbifold.layerCoord`: the coordinates.
* `FieldTheoryResults.Orbifold.layerVertex`: the vertices of a tetrahedron in them.

## Main results

* `FieldTheoryResults.Orbifold.layerCoord_layerPoint`: the tetrahedra are straight.
* `FieldTheoryResults.Orbifold.isLocalDiffeomorphAt_layerCoord`: the coordinates are a chart off the rims.
* `FieldTheoryResults.Orbifold.isLocalDiffeomorphAt_layerChart`: a tetrahedron is regular at open points.
-/

open Set Filter Function Topology DefectTQFT
open DefectTQFT.SurgeryHQFT.OpenBook
open DefectTQFT.SurgeryHQFT.OpenBook.Model (position)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (slots)
open scoped Manifold ContDiff
open Canon.HandlebodyProfile (Surface)
open Canon.StandardSurface (lift plane sign lift_plane)
open Canon.RegularFunction (incl)
open Port (IsRegularAt)

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The straight point of the foot, at the height. -/
def layerCoord (g N : ℕ) (z : (BordismB.cylinder (atomSurface g).surface).carrier) :
    ℝ × ℝ × ℝ :=
  Cell.toSpace
    (referenceChart g N
      ((plane (g := g) (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2).1,
        (plane (g := g) (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2).2, 0))
    ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ)

/-- The vertices of the tetrahedron under the corner `k` in the straight coordinates: the corners
at height one, the new vertex under its own at height one half. -/
def layerVertex {g : ℕ} (x : RegionIndex g) (after : Bool) (k : Fin 3) (a : Fin 4) : ℝ × ℝ × ℝ :=
  Cell.toSpace (position (slots (g + 2)) (regionCorner x (k.predAbove a)))
    (if a = freshPosition after k then 1 / 2 else 1)

variable {g N : ℕ}

/-! ### The straight tetrahedra -/

/-- A combination of points of space is taken coordinatewise. -/
theorem sum_smul_toSpace {ι : Type*} [Fintype ι] (y : ι → ℝ) (z : ι → ℂ) (t : ι → ℝ) :
    ∑ a, y a • Cell.toSpace (z a) (t a) = Cell.toSpace (∑ a, y a • z a) (∑ a, y a * t a) := by
  simp only [Cell.toSpace]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [Prod.fst_sum, Prod.snd_sum, Complex.re_sum,
    Complex.im_sum]

/-- A straight point is the combination of the corners. -/
theorem regionPoint_eq_sum (x : RegionIndex g) (q : stdSimplex ℝ (Fin 3)) :
    regionPoint (reference_le g) x q = ∑ m, q m • position (slots (g + 2)) (regionCorner x m) := by
  conv_lhs => rw [← stdSimplex.map_id_apply q]
  exact regionPoint_map _ x id q

/-- **The straight tetrahedron**: weights of sum one give the straight point of the collapsed
weights at the height of the new one. -/
theorem sum_layerVertex (x : RegionIndex g) (after : Bool) (k : Fin 3) {y : Fin 4 → ℝ}
    (hy : ∑ a, y a = 1) {q : stdSimplex ℝ (Fin 3)}
    (hq : ∀ m, q m = ∑ a, if k.predAbove a = m then y a else 0) :
    ∑ a, y a • layerVertex x after k a =
      Cell.toSpace (regionPoint (reference_le g) x q) (1 - y (freshPosition after k) / 2) := by
  simp only [layerVertex, sum_smul_toSpace]
  congr 1
  · rw [regionPoint_eq_sum]
    simp only [hq, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    simp
  · simp only [show ∀ a, y a * (if a = freshPosition after k then (1 / 2 : ℝ) else 1) =
      y a - if a = freshPosition after k then y a / 2 else 0 from fun a => by
        split_ifs <;> ring]
    simp [Finset.sum_sub_distrib, hy]

/-- In the simplex the collapsed weights are the image of the weights. -/
theorem sum_layerVertex_simplex (x : RegionIndex g) (after : Bool) (k : Fin 3)
    (y : stdSimplex ℝ (Fin 4)) :
    ∑ a, y a • layerVertex x after k a =
      Cell.toSpace (regionPoint (reference_le g) x (stdSimplex.map k.predAbove y))
        (1 - y (freshPosition after k) / 2) :=
  sum_layerVertex x after k (stdSimplex.sum_eq_one y) (map_coord _ y)

/-- **The vertices are affinely independent.** -/
theorem layerVertex_independent (x : RegionIndex g) (after : Bool) (k : Fin 3) (d : Fin 4 → ℝ)
    (h0 : ∑ a, d a = 0) (h : ∑ a, d a • layerVertex x after k a = 0) : d = 0 := by
  set M : ℝ := ∑ a, |d a| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun a _ => abs_nonneg _
  set ε : ℝ := 1 / (4 * (M + 1)) with hε
  have hεp : 0 < ε := by positivity
  have hsmall : ∀ a, |ε * d a| ≤ 1 / 4 := fun a => by
    have ha : |d a| ≤ M := Finset.single_le_sum (f := fun a => |d a|)
      (fun a _ => abs_nonneg _) (Finset.mem_univ a)
    rw [abs_mul, abs_of_pos hεp, hε, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by norm_num)]
    linarith
  have hy : (fun a => 1 / 4 + ε * d a) ∈ stdSimplex ℝ (Fin 4) := by
    refine ⟨fun a => by linarith [(abs_le.1 (hsmall a)).1], ?_⟩
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0]
    simp
  set y : stdSimplex ℝ (Fin 4) := ⟨_, hy⟩
  have hsum : ∑ a, y a • layerVertex x after k a =
      ∑ a, TetraSystem.centre a • layerVertex x after k a := by
    show ∑ a, (1 / 4 + ε * d a) • layerVertex x after k a = ∑ a, (1 / 4 : ℝ) • _
    simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum, h, smul_zero,
      add_zero]
  rw [sum_layerVertex_simplex, sum_layerVertex_simplex] at hsum
  simp only [Cell.toSpace, Prod.mk.injEq] at hsum
  obtain ⟨hre, him, hf⟩ := hsum
  have hcol := regionPoint_injective (h := reference_le g) x (Complex.ext hre him)
  have e := eq_of_collapse (after := after) hcol (by linarith)
  funext a
  have ha : 1 / 4 + ε * d a = (1 / 4 : ℝ) :=
    congrArg (fun z : stdSimplex ℝ (Fin 4) => z a) e
  simpa [hεp.ne'] using ha

/-- Read at a face, combinations of independent points are affine with bijective linear part. -/
theorem exists_faceReading {V : Fin 4 → ℝ × ℝ × ℝ}
    (hV : ∀ d : Fin 4 → ℝ, ∑ a, d a = 0 → ∑ a, d a • V a = 0 → d = 0) (j : Fin 4) :
    ∃ A : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ, ∀ w,
      ∑ a, DualModel.bary (TetraSystem.faceDiffeo j w) a • V a =
        ∑ a, DualModel.bary (TetraSystem.faceDiffeo j 0) a • V a + A w := by
  let U : Fin 3 → ℝ × ℝ × ℝ := fun m => V (j.succAbove m)
  let L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).smulRight (U 0 - U 2) +
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        (U 1 - U 2) +
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight
        ((1 / 4 : ℝ) • V j - (1 / 12 : ℝ) • (U 0 + U 1 + U 2))
  have key : ∀ w, ∑ a, DualModel.bary (TetraSystem.faceDiffeo j w) a • V a =
      ∑ a, DualModel.bary (TetraSystem.faceDiffeo j 0) a • V a + L w := fun w => by
    simp only [Fin.sum_univ_succAbove _ j, TetraSystem.bary_faceDiffeo_self,
      TetraSystem.bary_faceDiffeo_succAbove, Fin.sum_univ_three]
    simp [L, U, TetraSystem.faceWeights]
    module
  have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun w hw => by
    have h := hV (DualModel.bary (TetraSystem.faceDiffeo j w) -
      DualModel.bary (TetraSystem.faceDiffeo j 0))
      (by simp [Finset.sum_sub_distrib, DualModel.sum_bary])
      (by simp [sub_smul, Finset.sum_sub_distrib, key w, hw])
    exact (TetraSystem.faceDiffeo j).injective (DualModel.bary_injective (sub_eq_zero.1 h))
  exact ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv, key⟩

/-- An affine map with bijective linear part is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_add_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (v : E) (A : E ≃L[ℝ] E) (x : E) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun w => v + A w) x :=
  isLocalDiffeomorphAt_of_isRegularAt <| .of_forall fun _ =>
    IsRegularAt.of_hasFDerivAt (contDiffAt_const.add A.contDiff.contDiffAt)
      (A.hasFDerivAt.const_add v) A.bijective

/-! ### The coordinates are a chart -/

/-- The height over the plane squares to the profile. -/
theorem planeProfile_plane (p : Surface g) : planeProfile g (plane p) = incl p 2 ^ 2 := by
  rw [planeProfile_eq, Canon.HandlebodyProfile.profile_congr (q' := incl p) (by simp [plane])
    (by simp [plane]), ← Canon.StandardSurface.sq_height]

/-- Off the rims the projection to the plane is a chart of the surface. -/
theorem isLocalDiffeomorphAt_plane {p : Surface g} (hp : 0 < planeProfile g (plane p)) :
    IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ) ∞ (plane (g := g)) p := by
  have hne : incl p 2 ≠ 0 := fun h => hp.ne' (by simp [planeProfile_plane, h])
  obtain ⟨c, hc⟩ : ∃ c, 0 < sign c * incl p 2 := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨false, by simpa [sign] using h⟩
    · exact ⟨true, by simpa [sign] using h⟩
  have hincl : Continuous (incl : Surface g → EuclideanSpace ℝ (Fin 3)) :=
    Canon.RegularFunction.isEmbedding_incl.continuous
  have hsign : sign c * sign c = 1 := by cases c <;> simp [sign]
  refine InvOn.isLocalDiffeomorphAt (g := lift g c)
    (U := {q : Surface g | 0 < sign c * incl q 2}) (V := {u : ℝ × ℝ | 0 < planeProfile g u})
    ⟨fun q hq => lift_plane (le_of_lt hq), fun u hu => plane_sheet (le_of_lt hu)⟩
    (isOpen_lt continuous_const (by fun_prop))
    (isOpen_lt continuous_const (continuous_planeProfile g)) (fun q hq => ?_) (fun u hu => ?_)
    ?_ (fun u hu => (contMDiffAt_sheet hu).contMDiffWithinAt) hc
  · show 0 < planeProfile g (plane q)
    rw [planeProfile_plane]
    exact pow_two_pos_of_ne_zero fun h => by simp [h] at hq
  · show 0 < sign c * incl (lift g c u) 2
    rw [incl_sheet (le_of_lt hu)]
    simp [← mul_assoc, hsign, Real.sqrt_pos.2 hu]
  · refine (ContMDiff.comp (g := fun v : EuclideanSpace ℝ (Fin 3) => (v 0, v 1)) ?_
      Canon.RegularFunction.contMDiff_incl).contMDiffOn
    exact ContDiff.contMDiff (by fun_prop)

/-- Inside the segment the inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_intervalVal {t : Icc (0 : ℝ) 1} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) t :=
  InvOn.isLocalDiffeomorphAt (g := projIcc (0 : ℝ) 1 zero_le_one)
    (U := Subtype.val ⁻¹' Ioo (0 : ℝ) 1) (V := Ioo (0 : ℝ) 1)
    ⟨fun z _ => projIcc_val _ z,
      fun z hz => congrArg Subtype.val (projIcc_of_mem _ (Ioo_subset_Icc_self hz))⟩
    (isOpen_Ioo.preimage continuous_subtype_val) isOpen_Ioo (fun z hz => hz)
    (fun z hz => by
      simp only [mem_preimage]
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self hz)]
      exact hz)
    contMDiff_subtypeVal_Icc.contMDiffOn
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1)).mono Ioo_subset_Icc_self) ht

/-- Inside, the height and the straight point are coordinates of the height and the foot. -/
theorem isRegularAt_straightFoot {q : ℝ × ℝ × ℝ} (hq : (q.2.1, q.2.2, 0) ∈ openRounded g) :
    IsRegularAt (fun q : ℝ × ℝ × ℝ =>
      Cell.toSpace (referenceChart g N (q.2.1, q.2.2, 0)) q.1) q := by
  let ι : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod 0)
  obtain ⟨hs, hdet⟩ := referenceChart_smooth (N := N) hq
  set D := fderiv ℝ (referenceChart g N) (q.2.1, q.2.2, 0) with hD
  have hR : HasFDerivAt (fun q : ℝ × ℝ × ℝ => referenceChart g N (q.2.1, q.2.2, 0))
      (D.comp ι) q :=
    HasFDerivAt.comp q (g := referenceChart g N) (f := ι)
      (hs.differentiableAt (by simp)).hasFDerivAt ι.hasFDerivAt
  have hd : HasFDerivAt (fun q : ℝ × ℝ × ℝ =>
      Cell.toSpace (referenceChart g N (q.2.1, q.2.2, 0)) q.1)
      ((Complex.reCLM.comp (D.comp ι)).prod ((Complex.imCLM.comp (D.comp ι)).prod
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) q :=
    (Complex.reCLM.hasFDerivAt.comp q hR).prodMk
      ((Complex.imCLM.hasFDerivAt.comp q hR).prodMk hasFDerivAt_fst)
  have hc : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => referenceChart g N (q.2.1, q.2.2, 0)) q :=
    hs.comp q ι.contDiff.contDiffAt
  refine .of_injective rfl ((Complex.reCLM.contDiff.contDiffAt.comp q hc).prodMk
    ((Complex.imCLM.contDiff.contDiffAt.comp q hc).prodMk contDiffAt_fst)) ?_
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have e : D (ι v) = v.2.1 • D (1, 0, 0) + v.2.2 • D (0, 1, 0) := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg D (by simp [ι])
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, e, map_add, map_smul,
    Complex.reCLM_apply, Complex.imCLM_apply, ContinuousLinearMap.coe_fst', Prod.mk_eq_zero,
    smul_eq_mul] at hv
  obtain ⟨h₁, h₂, h₃⟩ := hv
  have ha : v.2.1 = 0 := (mul_eq_zero.1 (show v.2.1 * ((D (1, 0, 0)).re * (D (0, 1, 0)).im -
      (D (1, 0, 0)).im * (D (0, 1, 0)).re) = 0 by
    linear_combination (D (0, 1, 0)).im * h₁ - (D (0, 1, 0)).re * h₂)).resolve_right hdet.ne'
  have hb : v.2.2 = 0 := (mul_eq_zero.1 (show v.2.2 * ((D (1, 0, 0)).re * (D (0, 1, 0)).im -
      (D (1, 0, 0)).im * (D (0, 1, 0)).re) = 0 by
    linear_combination (D (1, 0, 0)).re * h₂ - (D (1, 0, 0)).im * h₁)).resolve_right hdet.ne'
  exact Prod.ext h₃ (Prod.ext ha hb)

/-- **Off the rims, inside the cylinder, the straight coordinates are a chart.** -/
theorem isLocalDiffeomorphAt_layerCoord
    {z : (BordismB.cylinder (atomSurface g).surface).carrier}
    (hh : ((BordismB.cylinderDiffeomorph (atomSurface g).surface z).1 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hp : 0 < planeProfile g
      (plane (g := g) (BordismB.cylinderDiffeomorph (atomSurface g).surface z).2)) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (layerCoord g N) z := by
  set d := BordismB.cylinderDiffeomorph (atomSurface g).surface
  have h₂ : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (Prod.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (plane (g := g))) (d z) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact (isLocalDiffeomorphAt_intervalVal hh).prodMap (isLocalDiffeomorphAt_plane hp)
  have hO : IsOpen {q : ℝ × ℝ × ℝ | (q.2.1, q.2.2, (0 : ℝ)) ∈ openRounded g} :=
    (isOpen_openRounded g).preimage (by fun_prop)
  have h₃ : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
      (fun q : ℝ × ℝ × ℝ => Cell.toSpace (referenceChart g N (q.2.1, q.2.2, 0)) q.1)
      (((d z).1 : ℝ), plane (g := g) (d z).2) :=
    isLocalDiffeomorphAt_of_isRegularAt ((hO.eventually_mem (by
      show (0 : ℝ) ^ 2 < planeProfile g (plane (g := g) (d z).2)
      simpa using hp)).mono fun v hv => isRegularAt_straightFoot hv)
  exact ((d.isLocalDiffeomorph z).comp _ _ h₂).comp _ _ h₃

variable {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)} {h : 1 + g ≤ g + 2}
  {K : ℝ × ℝ × ℝ → ℂ} (hδ : IsRegionPattern g δ) (hK : IsRegionChart h δ K)
  (hN : ∀ x q, δ x q = referenceTriangle g N x q)
include hN

/-- The place of a point of a tetrahedron under a corner over the plane. -/
theorem plane_layerPoint (x : RegionIndex g) (c after : Bool) (k : Fin 3)
    (y : stdSimplex ℝ (Fin 4)) :
    plane (g := g) (BordismB.cylinderDiffeomorph (atomSurface g).surface
      ((doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y)).2 =
      referenceTriangle g N x (stdSimplex.map k.predAbove y) := by
  rw [((doublePattern hδ hK).cylinderDiffeomorph_layerPoint after (doubleIndex g (x, c), k) y).2,
    doublePattern_tri, ← hN]
  exact plane_sheet (hδ.profile_nonneg _ _)

/-- **The tetrahedra under the corners are straight in the coordinates.** -/
theorem layerCoord_layerPoint (x : RegionIndex g) (c after : Bool) (k : Fin 3)
    (y : stdSimplex ℝ (Fin 4)) :
    layerCoord g N ((doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y) =
      ∑ a, y a • layerVertex x after k a := by
  rw [sum_layerVertex_simplex, layerCoord, plane_layerPoint hδ hK hN,
    referenceChart_triangle,
    ((doublePattern hδ hK).cylinderDiffeomorph_layerPoint after (doubleIndex g (x, c), k) y).1]

/-- At a point of a tetrahedron off the top, with its foot inside, the coordinates are a chart. -/
theorem isLocalDiffeomorphAt_layerCoord_layerPoint {x : RegionIndex g} (c : Bool) {after : Bool}
    {k : Fin 3} {y : stdSimplex ℝ (Fin 4)} (hy : 0 < y (freshPosition after k))
    (hp : 0 < planeProfile g (δ x (stdSimplex.map k.predAbove y))) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (layerCoord g N)
      ((doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y) := by
  refine isLocalDiffeomorphAt_layerCoord ?_ ?_
  · rw [((doublePattern hδ hK).cylinderDiffeomorph_layerPoint after (doubleIndex g (x, c), k) y).1]
    constructor <;> linarith [stdSimplex.le_one y (freshPosition after k)]
  · rw [plane_layerPoint hδ hK hN, ← hN]
    exact hp

omit hN in
/-- The corner keeps weight when all four weights are positive. -/
theorem collapse_pos {k : Fin 3} {y : stdSimplex ℝ (Fin 4)} (hy : ∀ a, 0 < y a) (m : Fin 3) :
    0 < stdSimplex.map k.predAbove y m := by
  rcases eq_or_ne m k with rfl | hm
  · rw [collapse_apply_corner true]
    exact add_pos (hy _) (hy _)
  · rw [collapse_apply_other k m hm]
    exact hy _

variable {T : TetraSystem (BordismB.cylinder (atomSurface g).surface).carrier
  ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier)}
  {t : Fin T.card} {x : RegionIndex g} {c after : Bool} {k : Fin 3}
  (hcell : ∀ y, T.cell t y = (doublePattern hδ hK).layerPoint after (doubleIndex g (x, c), k) y)
include hcell

/-- A tetrahedron of a layer in the coordinates. -/
theorem layerCoord_chart {p : ℝ × ℝ × ℝ} (hp : DualModel.bary p ∈ stdSimplex ℝ (Fin 4)) :
    layerCoord g N (T.chart t p) = ∑ a, DualModel.bary p a • layerVertex x after k a := by
  rw [T.chart_of_mem hp, hcell, layerCoord_layerPoint hδ hK hN]
  rfl

/-- **A tetrahedron of a layer is regular at every open point.** -/
theorem isLocalDiffeomorphAt_layerChart {p : ℝ × ℝ × ℝ} (hp : p ∈ DualModel.openTetrahedron) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (T.chart t) p := by
  have hmem : ∀ {q}, q ∈ DualModel.openTetrahedron → DualModel.bary q ∈ stdSimplex ℝ (Fin 4) :=
    fun hq => ⟨fun i => (hq i).le, DualModel.sum_bary _⟩
  have hD : DualModel.openTetrahedron ∈ 𝓝 p := DualModel.isOpen_openTetrahedron.mem_nhds hp
  refine IsLocalDiffeomorphAt.of_comp_left (I₃ := 𝓘(ℝ, ℝ × ℝ × ℝ)) (q := layerCoord g N)
    ((T.continuousOn_chart t).continuousAt (mem_of_superset hD fun q hq => hmem hq)) ?_ ?_
  · rw [T.chart_of_mem (hmem hp), hcell]
    exact isLocalDiffeomorphAt_layerCoord_layerPoint hδ hK hN c (hp _)
      (hδ.pos _ _ (collapse_pos hp))
  · obtain ⟨A, hA⟩ := exists_faceReading (layerVertex_independent x after k) (0 : Fin 4)
    set v : ℝ × ℝ × ℝ :=
      ∑ a, DualModel.bary (TetraSystem.faceDiffeo 0 0) a • layerVertex x after k a
    have hr : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        ((fun w => v + A w) ∘ (TetraSystem.faceDiffeo 0).symm) p :=
      ((TetraSystem.faceDiffeo 0).symm.isLocalDiffeomorph p).comp _ _
        (isLocalDiffeomorphAt_add_linear v A _)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hr ?_
    filter_upwards [hD] with q hq
    rw [comp_apply, comp_apply, ← hA, Diffeomorph.apply_symm_apply,
      layerCoord_chart hδ hK hN hcell (hmem hq)]

end FieldTheoryResults.Orbifold
