/-
The local sign of the two sheets over a layout in strips.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripGerms
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripMarked
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Canon.Other.Proofs.Lemmas.Topology.Plane.ArcStraightening
import Canon.Other.Proofs.Lemmas.Topology.Plane.CompactUnions

/-!
# The sign of the sheets

In coordinates of the surface over the equator the two sheets are maps of the plane off the upper
arcs, which is connected.  A lift across the stub after a gap follows one sheet on one side and
the other on the other side.  So the two sheets have one local sign everywhere.  Near each
crossing, where the coordinates of its strip are affine and positive, so has the map given by a
sheet and these coordinates.

## Main results

* `FloerAnalysis.BDC.StripLayout.exists_sign_onSheet`: the common sign.
-/

open Set Metric Topology Manifold Manifold3 BranchedCover BranchedCover.BridgeModel Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

namespace StripLayout

/-- The pairs of coordinates as points of the plane. -/
def planeMap : E2 ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

theorem planeMap_re (u : E2) : (planeMap u).re = u 0 := by
  simp [planeMap, Complex.orthonormalBasisOneI]

theorem planeMap_im (u : E2) : (planeMap u).im = u 1 := by
  simp [planeMap, Complex.orthonormalBasisOneI]

/-- An affine change of the plane in coordinates. -/
theorem exists_affine {a b : ℂ} (h : 0 < a.re * b.im - a.im * b.re) (v : ℂ) :
    ∃ (M : E2 ≃L[ℝ] E2) (c : E2), 0 < LinearMap.det M.toLinearEquiv.toLinearMap ∧
      ∀ u, planeMap (M u + c) = v + (planeMap u).re • a + (planeMap u).im • b := by
  let T : E2 →L[ℝ] E2 := LinearMap.toContinuousLinearMap
    { toFun := fun u => !₂[u 0 * a.re + u 1 * b.re, u 0 * a.im + u 1 * b.im]
      map_add' := fun u w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u => by ext i; fin_cases i <;> simp <;> ring }
  have hT : ∀ u, T u 0 = u 0 * a.re + u 1 * b.re ∧ T u 1 = u 0 * a.im + u 1 * b.im := fun u => by
    simp [T]
  have hdet : T.det = a.re * b.im - a.im * b.re := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hT]
    ring
  refine ⟨T.toContinuousLinearEquivOfDetNeZero (by rw [hdet]; exact h.ne'), planeMap.symm v,
    by rw [← hdet] at h; exact h, fun u => ?_⟩
  rw [map_add, planeMap.apply_symm_apply, add_comm, add_assoc]
  congr 1
  refine Complex.ext ?_ ?_ <;>
    simp [planeMap_re, planeMap_im, (hT u).1, (hT u).2]

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {s : Fin 2 → C(L.data.upperOff, Y)}

/-- The plane off the upper arcs is connected. -/
theorem isPreconnected_compl_upper : IsPreconnected (⋃ i, L.data.upper i)ᶜ := by
  refine Canon.isPreconnected_compl_iUnion_of_disjoint
    (fun i => (L.data.isArc_upper i).isCompact) L.data.disjoint_upper fun i => ?_
  obtain ⟨γ, hc, hi, e, -⟩ := L.data.isArc_upper i
  exact e ▸ Canon.isPreconnected_compl_image_Icc hc hi

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]

/-- **The sign of the sheets.**  With positive affine coordinates near the crossings, all maps
given by a sheet and the coordinates of a strip have one local sign near the crossings, off the
upper arcs. -/
theorem exists_sign_onSheet (o : Manifold.Orientation (𝓡 2) S)
    (hπ : IsDoubleBranchedCover π L.data.carrier) (hs : ∀ i y, π (s i y) = (y : sphere _ _))
    (hne : ∀ y, s 0 y ≠ s 1 y)
    (hall : ∀ y, ∀ hy : π y ∈ L.data.upperOff, ∃ i, s i ⟨π y, hy⟩ = y) (root : X)
    (hplace : ∀ x, ∃ a b v : ℂ, 0 < a.re * b.im - a.im * b.re ∧
      ∀ z, along (L.turn x) z ≤ 20 → L.place x z = v + z.re • a + z.im • b)
    {ι : S → Y} (hι : IsEmbedding ι) (hr : range ι = π ⁻¹' equator) :
    ∃ sg : ℤ, (sg = 1 ∨ sg = -1) ∧ ∀ (i : Fin 2) (x : X) (k : E2 → S) (U : Set E2), IsOpen U →
      (∀ u ∈ U, |(planeMap u).re| + |(planeMap u).im| < 5 ∧
        planeMap u ∉ upperSet (L.turn x) (L.num x) ∧
        ι (k u) = L.onSheet s i x (planeMap u)) →
      ∀ y ∈ U, o.HasLocalSign k y sg := by
  classical
  -- the sheets in coordinates of the surface
  let e := hι.toHomeomorph
  have hrange : ∀ i w, s i w ∈ range ι := fun i w => by
    rw [hr, mem_preimage, hs]
    exact w.2.1
  have hoff : ∀ z : ℂ, z ∉ (⋃ j, L.data.upper j) → equatorPoint z ∈ L.data.upperOff := fun z hz =>
    ⟨equatorPoint_mem_equator _, fun h => hz (equatorPoint_injective.mem_set_image.1 h)⟩
  let f : Fin 2 → ℂ → S := fun i z =>
    if h : equatorPoint z ∈ L.data.upperOff then e.symm ⟨s i ⟨_, h⟩, hrange _ _⟩
    else e.symm ⟨s i ⟨_, L.pole_mem_upperOff⟩, hrange _ _⟩
  have hιe : ∀ y : range ι, ι (e.symm y) = y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  have hf : ∀ i x w, ι (f i (L.place x w)) = L.onSheet s i x w := fun i x w => by
    show ι (f i (L.place x w)) = if h : equatorPoint (L.place x w) ∈ L.data.upperOff then
      s i ⟨_, h⟩ else s i ⟨_, L.pole_mem_upperOff⟩
    simp only [f]
    split_ifs <;> rw [hιe]
  set U₀ : Set E2 := planeMap ⁻¹' (⋃ j, L.data.upper j)ᶜ with hU₀
  have hU₀o : IsOpen U₀ := (isClosed_iUnion_of_finite fun j =>
    (L.data.isArc_upper j).isCompact.isClosed).isOpen_compl.preimage planeMap.continuous
  have hU₀c : IsPreconnected U₀ := by
    have := L.isPreconnected_compl_upper.image _ planeMap.symm.continuous.continuousOn
    rwa [show (planeMap.symm : ℂ → E2) '' (⋃ j, L.data.upper j)ᶜ = U₀ from
      planeMap.symm.toEquiv.image_eq_preimage_symm _] at this
  let F : Fin 2 → E2 → S := fun i u => f i (planeMap u)
  have hFc : ∀ i, ContinuousOn (F i) U₀ := fun i => by
    rw [hι.isInducing.continuousOn_iff, continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr ((s i).continuous.comp (Continuous.subtype_mk
      ((continuous_equatorPoint.comp planeMap.continuous).comp continuous_subtype_val)
      fun u : U₀ => hoff _ u.2)) fun u => ?_
    show s i _ = ι (f i (planeMap u.1))
    simp only [f, dif_pos (hoff _ u.2), hιe]
    rfl
  have hFp : ∀ i, ∀ u ∈ U₀, π (ι (F i u)) = equatorPoint (planeMap u) := fun i u hu => by
    simp only [F, f, dif_pos (hoff _ hu), hιe, hs]
  have hFi : ∀ i, InjOn (F i) U₀ := fun i u hu w hw h => planeMap.injective
    (equatorPoint_injective ((hFp i u hu).symm.trans ((congrArg (π ∘ ι) h).trans (hFp i w hw))))
  have hconst : ∀ i, ∀ u ∈ U₀, ∀ sg, o.HasLocalSign (F i) u sg →
      ∀ w ∈ U₀, o.HasLocalSign (F i) w sg := fun i u hu sg h w hw =>
    h.of_isPreconnected le_rfl hU₀o (hFc i) (hFi i) hU₀c subset_rfl hu hw
  -- a lift across the stub after the gap of one strip
  obtain ⟨a, b, v, hdet, hplr⟩ := hplace root
  obtain ⟨M, c, hM, hMc⟩ := exists_affine (a := -a) (b := -b)
    (by simpa using hdet) (v + (2 : ℝ) • a)
  let φ : ℂ → ℂ := fun w => L.place root (2 - w)
  have hφ : IsEmbedding φ :=
    (L.place root).isEmbedding.comp (Homeomorph.subLeft (2 : ℂ)).isEmbedding
  have hnear : ∀ w ∈ ball (0 : ℂ) (7 / 4), |(2 - w).re| + |(2 - w).im| < 10 ∧
      |(2 - w).re| < 5 ∧ |(2 - w).im| < 5 ∧ |w.re| < 7 / 4 ∧ |w.im| < 7 / 4 := fun w hw => by
    rw [mem_ball_zero_iff] at hw
    have h1 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
    have h2 := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
    have h3 : |(2 - w).re| < 15 / 4 := abs_lt.2 (by simp; constructor <;> linarith [h1.1, h1.2])
    have h4 : |(2 - w).im| < 7 / 4 := abs_lt.2 (by simp; constructor <;> linarith [h2.1, h2.2])
    exact ⟨by linarith, by linarith, by linarith, abs_lt.2 h1, abs_lt.2 h2⟩
  have hU : ∀ w ∈ ball (0 : ℂ) (7 / 4),
      φ w ∈ (⋃ j, L.data.upper j) ↔ w.im = 0 ∧ 0 ≤ w.re := fun w hw => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hnear w hw
    rw [L.mem_upper_iff_upperSet (mem_strip_of_small h0.le), mem_upperSet_iff_stubs h1 h2]
    rw [abs_lt] at h3
    simp only [stubs, mem_ofPred_eq, mem_Icc, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
      Complex.im_ofNat, zero_sub, neg_eq_zero]
    constructor
    · rintro (⟨h, h' | h'⟩ | ⟨h, -⟩)
      · linarith [h'.2]
      · exact ⟨h, by linarith [h'.2]⟩
      · linarith
    · exact fun h => Or.inl ⟨h.1, Or.inr ⟨by linarith, by linarith [h.2]⟩⟩
  have hpts : ∀ w ∈ ball (0 : ℂ) (7 / 4), w ≠ 0 → dir (φ w) ∉ L.data.points := fun w hw hw0 h => by
    obtain ⟨h0, h1, h2, h3, h4⟩ := hnear w hw
    obtain ⟨q, b', hqb⟩ := L.exists_lowerEnd_of_mem_points (mem_strip_of_small h0.le) h
    rw [abs_lt] at h3
    rcases lowerEnd_near h1 h2 hqb with ⟨hi, hre⟩ | ⟨hre, -⟩
    · simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, zero_sub,
        neg_eq_zero] at hi hre
      rcases hre with e | e | e | e <;> first
        | linarith
        | exact hw0 (Complex.ext (by simpa using e) hi)
    · simp at hre
      linarith
  have h0 : dir (φ 0) ∈ L.data.points := by
    have h := L.dir_place_lowerEnd_mem_points root (.leg 0 : LowerRole (L.num root)) false
    simpa [φ, lowerEnd] using h
  set D : Set ℂ := ball ((3 / 2 : ℝ) : ℂ) (1 / 4)
  have hD : ∀ w ∈ D, w ∈ ball (0 : ℂ) (7 / 4) ∧ w ≠ 0 := fun w hw => by
    simp only [D, mem_ball, dist_eq_norm] at hw
    refine ⟨mem_ball_zero_iff.2 ?_, fun h => ?_⟩
    · have h2 := norm_le_norm_add_norm_sub' w ((3 / 2 : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h2
      linarith
    · rw [h, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hw
      linarith
  have : ContractibleSpace D :=
    (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self (by norm_num)⟩
  have : LocallyPathConnectedSpace D := isOpen_ball.locallyPathConnectedSpace
  obtain ⟨lifts, hlifts, -, -⟩ := exists_sheets_of_map hπ
    (⟨fun w : D => equatorPoint (φ w), (continuous_equatorPoint.comp hφ.continuous).comp
      continuous_subtype_val⟩ : C(_, _)) fun w h => hpts w (hD w w.2).1 (hD w w.2).2
        ((L.data.equatorPoint_mem_carrier_iff g.succ_pos _).1 h)
  let τ : ℂ → Y := fun w =>
    if h : w ∈ D then lifts 0 ⟨w, h⟩ else s 0 ⟨_, L.pole_mem_upperOff⟩
  have hτc : ContinuousOn τ D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (lifts 0).continuous.congr fun w => by simp only [Set.domRestrict_apply, τ, dif_pos w.2]
  have hτp : ∀ w ∈ D, π (τ w) = equatorPoint (φ w) := fun w hw => by
    simp only [τ, dif_pos hw]
    exact hlifts 0 _
  obtain ⟨j, hj⟩ := L.data.upperSheets_change hπ hs hne hall hφ (by norm_num : (0 : ℝ) < 7 / 4)
    h0 hpts hU (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num) hτc hτp
  let G : E2 → S := fun u =>
    if h : τ (planeMap u) ∈ range ι then e.symm ⟨_, h⟩
    else e.symm ⟨_, hrange 0 ⟨_, L.pole_mem_upperOff⟩⟩
  set V : Set E2 := planeMap ⁻¹' D
  have hV : IsOpen V := isOpen_ball.preimage planeMap.continuous
  have hVc : IsPreconnected V := ((convex_ball _ _).linear_preimage
    planeMap.toLinearEquiv.toLinearMap).isPreconnected
  have hG : ∀ u ∈ V, ι (G u) = τ (planeMap u) := fun u hu => by
    simp only [G]
    rw [dif_pos (by rw [hr, mem_preimage, hτp _ hu]; exact equatorPoint_mem_equator _), hιe]
  have hGc : ContinuousOn G V := by
    rw [hι.isInducing.continuousOn_iff]
    exact (hτc.comp planeMap.continuous.continuousOn fun u hu => hu).congr hG
  have hGi : InjOn G V := fun u hu w hw h => planeMap.injective (hφ.injective
    (equatorPoint_injective (by rw [← hτp _ hu, ← hτp _ hw, ← hG u hu, ← hG w hw, h])))
  obtain ⟨sg, hsg⟩ := Manifold.Orientation.exists_hasLocalSign le_rfl o hV hGc hGi
    (y := planeMap.symm ((3 / 2 : ℝ) : ℂ)) (by
      show planeMap (planeMap.symm _) ∈ D
      rw [planeMap.apply_symm_apply]
      exact mem_ball_self (by norm_num))
  -- the sign of the lift is that of both sheets
  have hside : ∀ η : ℝ, |η| = 1 / 8 → ∀ i, (0 < η → i = j) → (η < 0 → i = 1 - j) →
      ∀ u ∈ U₀, o.HasLocalSign (F i) u sg := fun η hη i hip him => by
    set w : E2 := planeMap.symm ⟨3 / 2, η⟩
    have hw : planeMap w = ⟨3 / 2, η⟩ := planeMap.apply_symm_apply _
    have hwV : w ∈ V := by
      show planeMap w ∈ D
      rw [hw, mem_ball, dist_eq_norm, show (⟨3 / 2, η⟩ : ℂ) - ((3 / 2 : ℝ) : ℂ) =
        (η : ℂ) * Complex.I from Complex.ext (by simp) (by simp), norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, hη]
      norm_num
    have haff : ∀ u ∈ V, φ (planeMap u) = planeMap (M u + c) := fun u hu => by
      obtain ⟨h0', h1, h2, -, -⟩ := hnear _ (hD _ hu).1
      have hal : along (L.turn root) (2 - planeMap u) ≤ 20 := by
        obtain ⟨p1, p2⟩ := abs_lt.1 h1
        obtain ⟨p3, p4⟩ := abs_lt.1 h2
        rcases across_along_cases (L.turn root) (2 - planeMap u) with ⟨-, e2⟩ | ⟨-, e2⟩ <;>
          rw [e2] <;> linarith
      simp only [φ]
      rw [hplr _ hal, hMc]
      simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
      module
    have hsame : ∀ᶠ u in 𝓝 w, G u = F i (M u + c) ∧ M u + c ∈ U₀ := by
      have him0 : η ≠ 0 := fun h => by norm_num [h] at hη
      have : ∀ᶠ u in 𝓝 w, u ∈ V ∧ 0 < η * (planeMap u).im := by
        refine (hV.eventually_mem hwV).and ((continuous_const.mul
          (Complex.continuous_im.comp planeMap.continuous)).continuousAt.eventually
            (lt_mem_nhds ?_))
        show 0 < η * (planeMap w).im
        rw [hw]
        exact mul_self_pos.2 him0
      filter_upwards [this] with u ⟨hu, hpos⟩
      have hnot : φ (planeMap u) ∉ ⋃ l, L.data.upper l := fun h => by
        have := ((hU _ (hD _ hu).1).1 h).1
        rw [this, mul_zero] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨hjp, hjm⟩ := hj _ hu (hoff _ hnot)
      refine ⟨hι.injective ?_, by show planeMap (M u + c) ∉ _; rw [← haff u hu]; exact hnot⟩
      rw [hG u hu, show F i (M u + c) = f i (φ (planeMap u)) by rw [haff u hu], hf, onSheet,
        dif_pos (show L.stripPoint root (2 - planeMap u) ∈ L.data.upperOff from hoff _ hnot)]
      rcases lt_or_gt_of_ne him0 with h | h
      · rw [hjm (by nlinarith), him h]
        rfl
      · rw [hjp (by nlinarith), hip h]
        rfl
    have hGw : o.HasLocalSign G w sg := hsg.of_isPreconnected le_rfl hV hGc hGi hVc subset_rfl
      (by show planeMap (planeMap.symm _) ∈ D
          rw [planeMap.apply_symm_apply]; exact mem_ball_self (by norm_num)) hwV
    have hu₀ : M w + c ∈ U₀ := hsame.self_of_nhds.2
    obtain ⟨sg', hsg'⟩ := Manifold.Orientation.exists_hasLocalSign le_rfl o hU₀o (hFc i) (hFi i) hu₀
    have h1 := (hsg'.comp_linear_add M c (d := 1) (Or.inl ⟨rfl, hM⟩)).congr
      (g := G) (hsame.mono fun u hu => hu.1.symm)
    rw [one_mul] at h1
    obtain rfl := h1.unique hV hGc hGi hwV hGw
    exact hconst i _ hu₀ _ hsg'
  have hboth : ∀ i, ∀ u ∈ U₀, o.HasLocalSign (F i) u sg := fun i => by
    by_cases h : i = j
    · exact hside (1 / 8) (by norm_num) i (fun _ => h) fun h' => absurd h' (by norm_num)
    · exact hside (-(1 / 8)) (by norm_num) i (fun h' => absurd h' (by norm_num))
        fun _ => eq_one_sub h
  refine ⟨sg, hsg.eq_one_or_neg_one, fun i x k U hUo hk y hy => ?_⟩
  obtain ⟨a, b, v, hdet, hpl⟩ := hplace x
  obtain ⟨M, c, hM, hMc⟩ := exists_affine hdet v
  have haff : ∀ u ∈ U, planeMap (M u + c) = L.place x (planeMap u) := fun u hu => by
    obtain ⟨h1, h2⟩ := across_along_bound (e := L.turn x) (hk u hu).1
    rw [hMc, hpl _ (by linarith [(abs_lt.1 h2).2])]
  have hmem : M y + c ∈ U₀ := by
    show planeMap (M y + c) ∉ _
    rw [haff y hy, L.mem_upper_iff_upperSet (mem_strip_of_lt (hk y hy).1)]
    exact (hk y hy).2.1
  have h1 := ((hboth i _ hmem).comp_linear_add M c (d := 1) (Or.inl ⟨rfl, hM⟩)).congr (g := k) (by
    filter_upwards [hUo.mem_nhds hy] with u hu
    refine hι.injective ?_
    rw [(hk u hu).2.2, show F i (M u + c) = f i (L.place x (planeMap u)) by rw [← haff u hu], hf])
  rwa [one_mul] at h1

end StripLayout

end FloerAnalysis.BDC

end
