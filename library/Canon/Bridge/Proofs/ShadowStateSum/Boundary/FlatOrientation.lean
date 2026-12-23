/-
A smoothing of the boundary read on a flat tetrahedron of the level set.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.FlatPoint
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.SmoothingUnique
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Flat points and the orientation of the smoothed boundary

A smoothing of the boundary, moved to the level set around a shadow, preserves orientation on
some flat tetrahedron in every open part of the level set: that which, behind a point of weight
more than one half, makes a positive simplex of the manifold.

## Main results

* `Geometry.SimplicialComplex.Orientation.IsBoundarySmoothing.preservingAt_simplexPoint`: a
  smoothing read in affine coordinates of a positively listed boundary tetrahedron.
* `Canon.ShadowRow.exists_flatOrientation`: the flat tetrahedron.
-/

open Set Filter Topology Function Module
open scoped Manifold ContDiff

noncomputable section

namespace Geometry.SimplicialComplex.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {h : (W.boundary 4).space ≃ₜ M}

/-- A smoothing, read in positively changed coordinates of a boundary tetrahedron whose listing
is positive, preserves orientation. -/
theorem IsBoundarySmoothing.preservingAt_simplexPoint (hs : oW.IsBoundarySmoothing h o) {a : E}
    {u : Fin 4 → E} (hu : (W.boundary 4).IsOrderedFace u)
    (hau : oW.toFun (Fin.cons a u : Fin 5 → E) = 1)
    {a₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : 0 < LinearMap.det L.toLinearMap)
    (hv₀ : ∀ᶠ v in 𝓝 (a₀ + L v₀), simplexPoint u v ∈ convexHull ℝ (range u))
    {f : EuclideanSpace ℝ (Fin 3) → M}
    (hf : ∀ᶠ v in 𝓝 v₀, ∀ y : (W.boundary 4).space,
      (y : E) = simplexPoint u (a₀ + L v) → f v = h y) :
    Canon.IsTopologicallyOrientationPreservingAt (Canon.standardOrientation 3) o.toOther f v₀ := by
  have hsub : ∀ v, simplexPoint u v ∈ convexHull ℝ (range u) →
      simplexPoint u v ∈ (W.boundary 4).space := fun v hv =>
    (W.boundary 4).convexHull_subset_space hu.2 (by simpa using hv)
  let x : (W.boundary 4).space := ⟨_, hsub _ hv₀.self_of_nhds⟩
  have ha : W.IsOrderedFace (Fin.cons a u : Fin 5 → E) := by_contra fun hn => by
    rw [oW.toFun_eq_zero _ hn] at hau
    exact zero_ne_one hau
  obtain ⟨G, T, hG, hGy, hTo⟩ := hs.exists_read hu ha hv₀ (x := x) rfl
  rw [if_pos hau] at hTo
  set A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v => a₀ + L v
  have hA : HasFDerivAt A L v₀ := L.hasFDerivAt.const_add a₀
  set P := hG.toOpenPartialHomeomorph G
  set φ := extChartAt (𝓡 3) (h x)
  have hev : ∀ᶠ v in 𝓝 v₀, A v ∈ P.source ∧ f v ∈ φ.source ∧ φ (f v) = G (A v) := by
    filter_upwards [hf, hA.continuousAt.eventually (hv₀.and hGy),
      hA.continuousAt.eventually (P.open_source.mem_nhds hG.mem_toOpenPartialHomeomorph_source)]
      with v hfv ⟨hv, hvy⟩ hvP
    rw [hfv ⟨_, hsub _ hv⟩ rfl]
    obtain ⟨h1, h2⟩ := hvy ⟨_, hsub _ hv⟩ rfl
    exact ⟨hvP, h1, h2.symm⟩
  obtain ⟨U, hUsub, hU, hvU⟩ := mem_nhds_iff.1 hev
  have hfx : f v₀ = h x := hf.self_of_nhds x rfl
  have hPA : ∀ v ∈ U, P (A v) = φ (f v) := fun v hv => by
    rw [(hUsub hv).2.2]
    rfl
  have hfU : ∀ v ∈ U, f v = φ.symm (G (A v)) := fun v hv => by
    rw [← (hUsub hv).2.2, φ.left_inv (hUsub hv).2.1]
  have hLi : Injective L := fun v w hvw => by
    by_contra hne
    exact hL.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hk => hne (sub_eq_zero.1 <| by
      rw [← Submodule.mem_bot (R := ℝ), ← hk, LinearMap.mem_ker]
      simp [hvw]))
  have hinj : InjOn f U := fun v hv w hw hvw => by
    have := P.injOn (hUsub hv).1 (hUsub hw).1 (by rw [hPA v hv, hPA w hw, hvw])
    exact hLi (add_left_cancel this)
  have hcont : ContinuousOn f U := by
    refine ContinuousOn.congr ?_ hfU
    refine (continuousOn_extChartAt_symm (h x)).comp
      (P.continuousOn.comp (continuous_const.add L.continuous).continuousOn
        fun v hv => (hUsub hv).1) fun v hv => ?_
    show P (A v) ∈ φ.target
    rw [hPA v hv]
    exact φ.map_source (hUsub hv).2.1
  set D := (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp L
  have hd : HasFDerivAt (fun v => φ (f v)) D v₀ :=
    (hG.hasFDerivAt.comp v₀ hA).congr_of_eventuallyEq (hev.mono fun v hv => hv.2.2)
  have hmf : HasMFDerivAt (𝓡 3) (𝓡 3) f v₀ D := by
    refine ⟨hcont.continuousAt (hU.mem_nhds hvU), ?_⟩
    rw [show range (𝓡 3) = univ from range_id]
    refine hasFDerivWithinAt_univ.2 ?_
    simp only [writtenInExtChartAt, hfx, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id_eq]
    exact hd
  refine Canon.isTopologicallyOrientationPreservingAt_of_preservesOrientation hU hvU hcont hinj
    hmf.mdifferentiableAt ?_
  rw [Canon.differential, hmf.mfderiv, Manifold.Orientation.toOther_orient, hfx, ← hTo,
    Basis.orientation_map]
  exact ((Canon.preservesOrientation_self_iff_det_pos L.toLinearMap
    (Canon.euclideanOrientation 3)).2 hL).comp
      ((Canon.preservesOrientation_self_iff_exists_linearEquiv _ _ _).2
        ⟨T.toLinearEquiv, fun z => rfl, rfl⟩)

end Geometry.SimplicialComplex.Orientation

namespace Canon.ShadowRow

open Geometry Geometry.SimplicialComplex Canon.GluingSpines HandleCalculus
open Geometry.SimplicialComplex.Orientation (edgeMap simplexPoint simplexPoint_eq_sum
  exists_simplexPoint)

/-- A matrix with rows of sum one has the determinant of the differences from its first row. -/
theorem det_eq_det_sub_row_zero (M : Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ i, ∑ j, M i j = 1) :
    M.det = Matrix.det (Matrix.of fun i j : Fin 3 => M i.succ j.succ - M 0 j.succ) := by
  have h0 : ∀ i, M i 0 = 1 - M i 1 - M i 2 - M i 3 := fun i => by
    have := h i
    rw [Fin.sum_univ_four] at this
    linarith
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, h0]
  ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W K : SimplicialComplex ℝ E}

omit [DecidableEq E] in
/-- A listing in a tetrahedron changes coordinates affinely, by the differences of weights. -/
theorem simplexPoint_combination {u p : Fin 4 → E} {M : Matrix (Fin 4) (Fin 4) ℝ}
    (h1 : ∀ i, ∑ j, M i j = 1) (hp : ∀ i, p i = ∑ j, M i j • u j)
    (v : EuclideanSpace ℝ (Fin 3)) :
    simplexPoint p v = simplexPoint u ((WithLp.toLp 2 fun j : Fin 3 => M 0 j.succ) +
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        (Matrix.of fun i j : Fin 3 => M j.succ i.succ - M 0 i.succ) v) := by
  have h : ∀ i, p i = u 0 + ∑ j : Fin 3, M i j.succ • (u j.succ - u 0) := fun i => by
    rw [hp i, Fin.sum_univ_succ]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
    rw [show M i 0 = 1 - ∑ j : Fin 3, M i j.succ from
      eq_sub_of_add_eq ((Fin.sum_univ_succ _).symm.trans (h1 i)), sub_smul, one_smul]
    abel
  simp only [simplexPoint, edgeMap, sum_apply, ContinuousLinearMap.smulRight_apply,
    PiLp.proj_apply, PiLp.add_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
    dotProduct, Matrix.of_apply]
  rw [h 0]
  simp only [Fin.sum_univ_three, h]
  module

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- Near the middle of the coordinate tetrahedron the coordinates are weights. -/
theorem eventually_coords_mem_stdSimplex :
    ∀ᶠ v in 𝓝 (WithLp.toLp 2 fun _ => 1 / 4 : EuclideanSpace ℝ (Fin 3)),
      (Fin.cons (1 - ∑ i, v i) fun i => v i : Fin 4 → ℝ) ∈ _root_.stdSimplex ℝ (Fin 4) := by
  have h : ∀ᶠ v in 𝓝 (WithLp.toLp 2 fun _ => 1 / 4 : EuclideanSpace ℝ (Fin 3)),
      (∀ i, (0 : ℝ) < v i) ∧ 0 < 1 - ∑ i, v i := by
    refine (eventually_all.2 fun i => ?_).and ?_
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.tendsto _).eventually
        (eventually_gt_nhds (by norm_num))
    · exact ((continuous_const.sub (continuous_finsetSum _ fun i _ =>
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)).tendsto _).eventually
        (eventually_gt_nhds (by norm_num [Fin.sum_univ_three]))
  filter_upwards [h] with v hv
  refine ⟨Fin.cases ?_ fun i => ?_, by simp [Fin.sum_univ_succ]⟩
  · simpa using hv.2.le
  · simpa using (hv.1 i).le

variable [FiniteDimensional ℝ E] {X : Set E} {oW : W.Orientation 4}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M}
  {h : (W.boundary 4).space ≃ₜ M}

omit [FiniteDimensional ℝ E] in
/-- A positively listed simplex has volume one. -/
theorem hasSignedVolume_self {u : Fin 5 → E} (hu : oW.toFun u = 1) :
    oW.HasSignedVolume u 1 := by
  refine ⟨u, 1, by_contra fun hn => ?_, fun i j => ?_, fun i => ?_, fun i => ?_, by simp [hu]⟩
  · rw [oW.toFun_eq_zero _ hn] at hu
    exact zero_ne_one hu
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply, ite_smul]

omit [FiniteDimensional ℝ E] in
/-- A positive simplex in another with its facet opposite the first point in that facet gives the
facet a positive change of affine coordinates. -/
theorem exists_coordsChange {u p : Fin 5 → E} {c c' : ℝ} (hu : oW.HasSignedVolume u c)
    (hc : 0 < c) (hp : oW.HasSignedVolume p c') (hc' : 0 < c')
    (hp₀ : p 0 ∈ convexHull ℝ (range u))
    (hpu : ∀ i : Fin 4, p i.succ ∈ convexHull ℝ (range fun i : Fin 4 => u i.succ)) :
    ∃ (a₀ : EuclideanSpace ℝ (Fin 3))
      (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < LinearMap.det L.toLinearMap ∧ Surjective L ∧
      ∀ v, simplexPoint (fun i : Fin 4 => p i.succ) v =
        simplexPoint (fun i : Fin 4 => u i.succ) (a₀ + L v) := by
  choose w hw hwp using fun i : Fin 4 => exists_stdSimplex_of_mem_convexHull (hpu i)
  obtain ⟨r, hr, hrp⟩ := exists_stdSimplex_of_mem_convexHull hp₀
  set N : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (Fin.cons r fun i => Fin.cons 0 (w i))
  have hM1 : ∀ i, ∑ j, (Matrix.of w) i j = 1 := fun i => (hw i).2
  have hN : oW.HasSignedVolume p (N.det * c) := by
    refine hasSignedVolume_combination hu (fun i j => ?_) (fun i => ?_) fun i => ?_
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hr.1 j
      · exact Fin.cases le_rfl (fun j => (hw i).1 j) j
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hr.2
      · simp [N, (hw i).2]
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa [N] using hrp.symm
      · rw [← hwp i, Fin.sum_univ_succ (n := 4)]
        simp [N]
  have hdet : 0 < (Matrix.of w).det := by
    have hc0 : 0 < N.det := (pos_iff_pos_of_mul_pos (hp.unique hN ▸ hc')).2 hc
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ] at hc0
    have hsm : N.submatrix Fin.succ Fin.succ = Matrix.of w := by
      ext i j
      simp [N]
    rw [Finset.sum_eq_zero fun x _ => by simp [N], add_zero, Fin.succAbove_zero, hsm,
      show (-1 : ℝ) ^ ((0 : Fin 5) : ℕ) * N 0 0 = r 0 by simp [N]] at hc0
    exact (pos_iff_pos_of_mul_pos hc0).1
      ((hr.1 0).lt_of_ne fun h0 => by simp [← h0] at hc0)
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => w j.succ i.succ - w 0 i.succ
  set L := Matrix.toEuclideanCLM (𝕜 := ℝ) D
  have hL : 0 < LinearMap.det L.toLinearMap := by
    rw [show L.toLinearMap =
        Matrix.toLin (PiLp.basisFun 2 ℝ (Fin 3)) (PiLp.basisFun 2 ℝ (Fin 3)) D by
      rw [← Matrix.toLpLin_eq_toLin]
      exact Matrix.coe_toEuclideanCLM_eq_toEuclideanLin D, LinearMap.det_toLin,
      ← Matrix.det_transpose]
    exact (det_eq_det_sub_row_zero _ hM1) ▸ hdet
  refine ⟨WithLp.toLp 2 fun j : Fin 3 => w 0 j.succ, L, hL,
    LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero _).2 fun v hv =>
      by_contra fun hne => hL.ne' (LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hk => hne (by
        rwa [← Submodule.mem_bot (R := ℝ), ← hk, LinearMap.mem_ker]))),
    fun v => simplexPoint_combination (M := Matrix.of w) hM1 (fun i => (hwp i).symm) v⟩

/-- **The orientation at a flat point.**  Every open part of the level set holds a tetrahedron
making a positive simplex of the manifold behind a point of weight more than one half, on which
the smoothing, moved to the level set, preserves orientation. -/
theorem exists_flatOrientation (hW : W.IsCombinatorialManifoldWithBoundary 4)
    (hs : oW.IsBoundarySmoothing h o) (hK : K.faces.Finite) (hsub : IsSubdivision K W) {G : E → E}
    (hG : IsPiecewiseAffineBijOn G W.space {y ∈ K.space | 1 / 2 ≤ weightIn K X y})
    (hsign : HasSign oW oW G W.space 1) (e : (W.boundary 4).space ≃ₜ levelSet K X)
    (he : ∀ x, (e x : E) = G x) {O : Set E} (hO : IsOpen O)
    (hne : (O ∩ levelSet K X).Nonempty) :
    ∃ (q : Fin 5 → E) (c : ℝ) (v₀ : EuclideanSpace ℝ (Fin 3)),
      oW.HasSignedVolume q c ∧ 0 < c ∧ (∀ i : Fin 4, q i.succ ∈ levelSet K X) ∧
      1 / 2 < weightIn K X (q 0) ∧ convexHull ℝ (range q) ⊆ O ∧
      (∀ᶠ v in 𝓝 v₀, simplexPoint (fun i : Fin 4 => q i.succ) v ∈
        convexHull ℝ (range fun i : Fin 4 => q i.succ) ∩ levelSet K X) ∧
      ∀ f : EuclideanSpace ℝ (Fin 3) → M,
        (∀ᶠ v in 𝓝 v₀, ∀ z : levelSet K X,
          (z : E) = simplexPoint (fun i : Fin 4 => q i.succ) v → f v = h (e.symm z)) →
        IsTopologicallyOrientationPreservingAt (standardOrientation 3) o.toOther f v₀ := by
  classical
  have him : G '' (W.boundary 4).space = levelSet K X :=
    Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact he ⟨x, hx⟩ ▸ (e ⟨x, hx⟩).2)
      fun z hz => ⟨e.symm ⟨z, hz⟩, (e.symm ⟨z, hz⟩).2, by rw [← he, e.apply_symm_apply]⟩
  obtain ⟨a, u, p, c', U, hu, hau, hpu, hpau, ⟨c, hc0, hc⟩, hc'0, hc', haff, hlev, hgt, hGO,
    -, -, -⟩ := exists_flatPoint hW oW hK hsub hG hsign him hO hne
  -- the coordinates of the facet in the boundary tetrahedron
  obtain ⟨a₀, L, hL, hLs, hpe'⟩ := exists_coordsChange (u := Fin.cons a u)
    (hasSignedVolume_self hau) one_pos hc hc0 (hpau 0) (by simpa using hpu)
  have hpe : ∀ v, simplexPoint (fun i : Fin 4 => p i.succ) v = simplexPoint u (a₀ + L v) :=
    fun v => by simpa using hpe' v
  set q : Fin 4 → E := fun i => G (p i.succ)
  set v₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun _ => 1 / 4
  have hgood : ∀ᶠ v in 𝓝 v₀,
      simplexPoint (fun i : Fin 4 => p i.succ) v ∈ convexHull ℝ (range u) ∧
      simplexPoint q v ∈ convexHull ℝ (range q) ∧
      simplexPoint q v = G (simplexPoint (fun i : Fin 4 => p i.succ) v) := by
    filter_upwards [eventually_coords_mem_stdSimplex] with v hv
    refine ⟨?_, ?_, ?_⟩
    · rw [simplexPoint_eq_sum]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => hv.1 j) hv.2 fun j _ => hpu j
    · rw [simplexPoint_eq_sum]
      exact (convex_convexHull ℝ _).sum_mem (fun j _ => hv.1 j) hv.2
        fun j _ => subset_convexHull ℝ _ (mem_range_self j)
    · rw [simplexPoint_eq_sum, simplexPoint_eq_sum]
      have := haff (Fin.cons 0 (Fin.cons (1 - ∑ i, v i) fun i => v i))
        ⟨Fin.cases le_rfl hv.1, by rw [Fin.sum_univ_succ]; simp⟩
      simpa [Fin.sum_univ_succ (n := 4), q] using this.symm
  have hbd : ∀ {z : E}, z ∈ convexHull ℝ (range u) → z ∈ (W.boundary 4).space := fun hz =>
    (W.boundary 4).convexHull_subset_space hu.2 (by simpa using hz)
  refine ⟨G ∘ p, c', v₀, hc', hc'0, hlev, hgt, hGO, hgood.mono fun v ⟨hv, hvq, hve⟩ =>
    ⟨hvq, show simplexPoint q v ∈ _ by rw [hve]; exact him ▸ mem_image_of_mem G (hbd hv)⟩,
    fun f hf => ?_⟩
  refine hs.preservingAt_simplexPoint hu hau (a₀ := a₀) hL ?_ ?_
  · refine ((isOpenMap_add_left _).comp (L.isOpenMap hLs)).nhds_le v₀ ?_
    rw [Filter.mem_map]
    exact hgood.mono fun v hv => by simpa [← hpe] using hv.1
  · filter_upwards [hf, hgood] with v hfv ⟨hv, _, hve⟩ y hy
    rw [hfv (e y) (show (e y : E) = simplexPoint q v by rw [he, hy, ← hpe, hve]),
      e.symm_apply_apply]

end Canon.ShadowRow

end
