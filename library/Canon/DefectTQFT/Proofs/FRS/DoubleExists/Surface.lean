/-
The level `t² = η` of a regular equation of the boundary is a closed oriented surface.
-/
import Canon.Lemmas.DefectTQFT.FRS.Filling.Manifold
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryEquation
import Canon.Lemmas.DefectTQFT.Manifold.ParamAtlas
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation

/-!
# The double exists as a surface

For an equation `η` of the boundary which is the coordinate along a collar, the level `t² = η` in
`X × ℝ` is a smooth surface: over the interior it is the graph of `±√η`, at the seam it is
parametrised by `t` and the boundary.  It is oriented as the boundary of the region `t² ≤ η`,
which is `X` above and the reverse below.

## Main results

* `DefectTQFT.FRS.exists_isDoubling`: the doubling.
* `DefectTQFT.FRS.mfderiv_height_eq`, `DefectTQFT.FRS.bijective_mfderiv_fst_of_ne_zero`: the
  differential of a surface in the level.
-/

open Set Function Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {η : X → ℝ}

section Differential

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {i : S → X × ℝ}

/-- Along the level `t² = η` the differential of `η` is `2 t` times that of `t`. -/
theorem mfderiv_height_eq (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η)
    (hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i) (hlevel : ∀ y, (i y).2 ^ 2 = η (i y).1)
    (y : S) (w : TangentSpace (𝓡 2) y) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) η (i y).1
        (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y w) =
      (2 * (i y).2) * rateAlong (fun z => (i z).2) y w := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y :=
    (contMDiff_fst.comp hi).mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, ℝ) (fun z => (i z).2) y _ :=
    ((contMDiff_snd.comp hi).mdifferentiableAt (by simp) (x := y)).hasMFDerivAt
  have h3 := ((hs.mdifferentiableAt (by simp)).hasMFDerivAt.comp y h1.hasMFDerivAt).mfderiv
  have h4 := (h2.mul h2).mfderiv
  rw [show η ∘ (fun z => (i z).1) = (fun z => (i z).2) * fun z => (i z).2 from funext fun z => by
    simp [← hlevel z, pow_two], h4] at h3
  refine (congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => T w) h3).symm.trans ?_
  show (i y).2 • rateAlong (fun z => (i z).2) y w + (i y).2 • rateAlong (fun z => (i z).2) y w = _
  simp only [smul_eq_mul]
  ring

/-- The differential of an immersion in a product is the pair of those of its components. -/
theorem mfderiv_incl_apply (hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i) (y : S)
    (w : TangentSpace (𝓡 2) y) :
    (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i y w :
        EuclideanSpace ℝ (Fin 2) × ℝ) =
      (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y w, rateAlong (fun z => (i z).2) y w) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y :=
    (contMDiff_fst.comp hi).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ) (fun z => (i z).2) y :=
    (contMDiff_snd.comp hi).mdifferentiableAt (by simp)
  exact congrArg (fun T => T w) (mfderiv_prodMk h1 h2)

/-- Off the seam the projection to the base has bijective differential. -/
theorem bijective_mfderiv_fst_of_ne_zero (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η)
    (hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ i)
    (hd : ∀ y, Injective (mfderiv (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) i y))
    (hlevel : ∀ y, (i y).2 ^ 2 = η (i y).1) {y : S} (hy : (i y).2 ≠ 0) :
    Bijective (mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y) := by
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡∂ 2) (fun z => (i z).1) y
  have hinj : Injective P := fun w w' hww' => by
    refine hd y ((mfderiv_incl_apply hi y w).trans (Eq.trans ?_ (mfderiv_incl_apply hi y w').symm))
    refine Prod.ext hww' (mul_left_cancel₀ (mul_ne_zero two_ne_zero hy) ?_)
    exact (mfderiv_height_eq hs hi hlevel y w).symm.trans
      ((congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) η (i y).1) hww').trans
        (mfderiv_height_eq hs hi hlevel y w'))
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := P.toLinearMap)).1 hinj⟩

end Differential

section Charts

variable [IsManifold (𝓡∂ 2) ∞ X]

/-- Near a point of `t² = η` off the seam the level is a graph over the interior of `X`. -/
theorem exists_paramChart_sheet (hs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η)
    (hzero : ∀ x, η x = 0 ↔ x ∈ (𝓡∂ 2).boundary X) {p : X × ℝ} (hp : p.2 ^ 2 = η p.1)
    (hp0 : p.2 ≠ 0) :
    ∃ C : ParamChart ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2))
      {q : X × ℝ | q.2 ^ 2 = η q.1}, p ∈ C.source := by
  obtain ⟨σ, hσ, hσp⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 < σ * p.2 := by
    rcases hp0.lt_or_gt with h | h
    · exact ⟨-1, by norm_num, by linarith⟩
    · exact ⟨1, by norm_num, by linarith⟩
  set e := extChartAt (𝓡∂ 2) p.1 with he
  have hW : IsOpen (e.source ∩ e ⁻¹' interior e.target) :=
    (continuousOn_extChartAt p.1).isOpen_inter_preimage (isOpen_extChartAt_source p.1)
      isOpen_interior
  have hsymm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ e.symm (interior e.target) :=
    (contMDiffOn_extChartAt_symm p.1).mono interior_subset
  let dom : Set (EuclideanSpace ℝ (Fin 2)) := interior e.target ∩ e.symm ⁻¹' {x | 0 < η x}
  have hsqrt : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ) ∞
      (fun z => σ * Real.sqrt (η (e.symm z))) dom := fun z hz =>
    ((contDiffAt_const.mul (Real.contDiffAt_sqrt (n := ∞) (ne_of_gt hz.2))).contMDiffAt.comp
      z (g := fun r => σ * Real.sqrt r) (f := fun z => η (e.symm z))
      (hs.contMDiffAt.comp z ((hsymm z hz.1).contMDiffAt
        (isOpen_interior.mem_nhds hz.1)))).contMDiffWithinAt
  refine ⟨
    { source := {q | q.1 ∈ e.source ∩ e ⁻¹' interior e.target ∧ 0 < σ * q.2}
      domain := dom
      coord := fun q => e q.1
      param := fun z => (e.symm z, σ * Real.sqrt (η (e.symm z)))
      isOpen_source := (hW.preimage continuous_fst).inter
        (isOpen_lt continuous_const (continuous_const.mul continuous_snd))
      isOpen_domain := hsymm.continuousOn.isOpen_inter_preimage isOpen_interior
        (isOpen_lt continuous_const hs.continuous)
      contMDiffOn_coord := contMDiffOn_extChartAt.comp contMDiff_fst.contMDiffOn fun q hq => by
        simpa [he, extChartAt_source] using hq.1.1
      contMDiffOn_param := (hsymm.mono inter_subset_left).prodMk hsqrt
      coord_mem := ?_
      param_mem := ?_
      param_coord := ?_
      coord_param := fun z hz => e.right_inv (interior_subset hz.1) }, ?_⟩
  · rintro q ⟨hq, ⟨hqs, hqt⟩, hqσ⟩
    refine ⟨hqt, ?_⟩
    show 0 < η (e.symm (e q.1))
    rw [e.left_inv hqs, ← (show q.2 ^ 2 = η q.1 from hq)]
    exact pow_two_pos_of_ne_zero (right_ne_zero_of_mul hqσ.ne')
  · rintro z ⟨hz, hz'⟩
    have hzt := interior_subset hz
    refine ⟨?_, ⟨e.map_target hzt, ?_⟩, ?_⟩
    · show (σ * Real.sqrt (η (e.symm z))) ^ 2 = η (e.symm z)
      rw [mul_pow, Real.sq_sqrt (le_of_lt hz'), pow_two, hσ, one_mul]
    · show e (e.symm z) ∈ interior e.target
      rw [e.right_inv hzt]
      exact hz
    · show 0 < σ * (σ * Real.sqrt (η (e.symm z)))
      rw [← mul_assoc, hσ, one_mul]
      exact Real.sqrt_pos.2 hz'
  · rintro q ⟨hq, ⟨hqs, -⟩, hqσ⟩
    show (e.symm (e q.1), σ * Real.sqrt (η (e.symm (e q.1)))) = q
    rw [e.left_inv hqs]
    refine Prod.ext rfl ?_
    show σ * Real.sqrt (η q.1) = q.2
    rw [← (show q.2 ^ 2 = η q.1 from hq), Real.sqrt_sq_eq_abs]
    have : |q.2| = σ * q.2 := by
      rw [← abs_of_pos hqσ, abs_mul]
      rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
    rw [this, ← mul_assoc, hσ, one_mul]
  · refine ⟨⟨mem_extChartAt_source p.1, ?_⟩, hσp⟩
    have hint : (𝓡∂ 2).IsInteriorPoint p.1 :=
      ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p.1).resolve_right fun h =>
        hp0 (pow_eq_zero_iff two_ne_zero |>.1 (hp.trans ((hzero _).2 h)))
    exact ModelWithCorners.isInteriorPoint_iff.1 hint

variable [ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary X)]
  [IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary X)]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- At the seam the level is parametrised by `t` and the boundary. -/
theorem exists_paramChart_seam {c : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary X → X}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hinj : Injective c)
    (hc0 : ∀ b, c (halfLineMk 0, b) = b)
    (hη : ∀ p, halfLineCoord p.1 ≤ 1 / 2 → η (c p) = halfLineCoord p.1)
    (b : (𝓡∂ 2).boundary X) :
    ∃ C : ParamChart ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2))
      {q : X × ℝ | q.2 ^ 2 = η q.1}, ((b : X), (0 : ℝ)) ∈ C.source := by
  have hloc := hc (halfLineMk 0, b)
  set Φ := hloc.localInverse with hΦ
  have hright : ∀ x ∈ Φ.source, c (Φ x) = x := fun x hx => hloc.localInverse_right_inv hx
  have hleft : ∀ p, c p ∈ Φ.source → Φ (c p) = p := fun p hp => hinj (hright _ hp)
  set φ := extChartAt (𝓡 1) b with hφ
  let L : (ℝ × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let coord : X × ℝ → EuclideanSpace ℝ (Fin 2) := fun q => L (q.2, φ (Φ q.1).2)
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 1 × (𝓡∂ 2).boundary X := fun z =>
    (halfLineMk ((L.symm z).1 ^ 2), φ.symm (L.symm z).2)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {z | (L.symm z).2 ∈ φ.target}
  have hU : IsOpen U := (isOpen_extChartAt_target b).preimage
    (continuous_snd.comp L.symm.continuous)
  have hg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 1).prod (𝓡 1)) ∞ g U := by
    refine ContMDiffOn.prodMk (ContMDiff.contMDiffOn (contMDiff_halfLineMk_comp
      (((contDiff_fst.comp L.symm.contDiff).pow 2).contMDiff) fun z => sq_nonneg _)) ?_
    exact (contMDiffOn_extChartAt_symm b).comp
      (contDiff_snd.comp L.symm.contDiff).contMDiff.contMDiffOn fun z hz => hz
  have hcg : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ (c ∘ g) U :=
    hc.contMDiff.comp_contMDiffOn hg
  let W : Set X := Φ.source ∩ Φ ⁻¹' {p | p.2 ∈ φ.source ∧ halfLineCoord p.1 < 1 / 2}
  have hΦsm : ContMDiffOn (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ Φ Φ.source :=
    hloc.contmdiffOn_localInverse
  have hW : IsOpen W := hΦsm.continuousOn.isOpen_inter_preimage hloc.localInverse_open_source
    (((isOpen_extChartAt_source b).preimage continuous_snd).inter
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const))
  have hcoordg : ∀ z, halfLineCoord (g z).1 = (L.symm z).1 ^ 2 := fun z =>
    halfLineCoord_mk_of_nonneg (sq_nonneg _)
  have hback : ∀ q : X × ℝ, q.2 ^ 2 = η q.1 → q.1 ∈ W → g (coord q) = Φ q.1 := by
    intro q hq hqW
    have h1 : halfLineCoord (Φ q.1).1 = q.2 ^ 2 := by
      rw [hq, ← hη _ (le_of_lt hqW.2.2), hright _ hqW.1]
    refine Prod.ext ?_ ?_
    · show halfLineMk ((L.symm (L _)).1 ^ 2) = _
      rw [L.symm_apply_apply, ← h1, halfLineMk_coord]
    · show φ.symm (L.symm (L _)).2 = _
      rw [L.symm_apply_apply, φ.left_inv hqW.2.1]
  refine ⟨
    { source := {q | q.1 ∈ W ∧ q.2 ^ 2 < 1 / 2}
      domain := U ∩ (c ∘ g) ⁻¹' W ∩ {z | (L.symm z).1 ^ 2 < 1 / 2}
      coord := coord
      param := fun z => (c (g z), (L.symm z).1)
      isOpen_source := (hW.preimage continuous_fst).inter
        (isOpen_lt (continuous_snd.pow 2) continuous_const)
      isOpen_domain := (hcg.continuousOn.isOpen_inter_preimage hU hW).inter
        (isOpen_lt ((continuous_fst.comp L.symm.continuous).pow 2) continuous_const)
      contMDiffOn_coord := L.contDiff.contMDiff.comp_contMDiffOn (ContMDiffOn.prodMk_space
        contMDiff_snd.contMDiffOn (contMDiffOn_extChartAt.comp (contMDiff_snd.comp_contMDiffOn
          (hΦsm.comp contMDiff_fst.contMDiffOn fun q hq => hq.1.1)) fun q hq => by
            simpa [hφ, extChartAt_source] using hq.1.2.1))
      contMDiffOn_param := ((hcg.mono fun z hz => hz.1.1).prodMk
        (contDiff_fst.comp L.symm.contDiff).contMDiff.contMDiffOn)
      coord_mem := ?_
      param_mem := ?_
      param_coord := ?_
      coord_param := ?_ }, ?_⟩
  rotate_right
  · refine ⟨⟨?_, ?_⟩, by norm_num⟩
    · rw [← hc0 b]
      exact hloc.localInverse_mem_source
    · show (Φ (b : X)).2 ∈ φ.source ∧ halfLineCoord (Φ (b : X)).1 < 1 / 2
      rw [← hc0 b, hleft _ hloc.localInverse_mem_source]
      refine ⟨mem_extChartAt_source b, ?_⟩
      show halfLineCoord (halfLineMk 0) < 1 / 2
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      norm_num
  · rintro q ⟨hq, hqW, hq2⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show (L.symm (L _)).2 ∈ φ.target
      rw [L.symm_apply_apply]
      exact φ.map_source hqW.2.1
    · show c (g (coord q)) ∈ W
      rw [hback q hq hqW, hright _ hqW.1]
      exact hqW
    · show (L.symm (L _)).1 ^ 2 < 1 / 2
      rw [L.symm_apply_apply]
      exact hq2
  · rintro z ⟨⟨-, hzW⟩, hz2⟩
    refine ⟨?_, hzW, hz2⟩
    show (L.symm z).1 ^ 2 = η (c (g z))
    rw [hη _ (by rw [hcoordg]; exact le_of_lt hz2), hcoordg]
  · rintro q ⟨hq, hqW, -⟩
    refine Prod.ext ?_ ?_
    · show c (g (coord q)) = q.1
      rw [hback q hq hqW, hright _ hqW.1]
    · show (L.symm (L _)).1 = q.2
      rw [L.symm_apply_apply]
  · rintro z ⟨⟨hzU, hzW⟩, -⟩
    show L ((L.symm z).1, φ (Φ (c (g z))).2) = z
    rw [hleft _ hzW.1]
    show L ((L.symm z).1, φ (φ.symm (L.symm z).2)) = z
    rw [φ.right_inv hzU, Prod.mk.eta, L.apply_symm_apply]

end Charts

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 2) ∞ X]

/-- **Every compact oriented surface has a double.** -/
theorem exists_isDoubling (oX : Manifold.Orientation (𝓡∂ 2) X) :
    ∃ (η : X → ℝ) (S : BordismB.ClosedOrientedManifold 2) (ι : C(S.carrier, X × ℝ)),
      IsDoubling oX η S ι := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary X) :=
    BoundaryChart.boundaryChartedSpace 2 X
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary X) := BoundaryChart.isManifold_boundary 2 X
  obtain ⟨η, c, hc, hinj, hc0, -, hs, hnn, hzero, hreg, hη⟩ := exists_boundaryEquation X
  set K : Set (X × ℝ) := {q | q.2 ^ 2 = η q.1} with hK
  have hcharts : ∀ x : K, ∃ C : ParamChart ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanSpace ℝ (Fin 2)) K,
      (x : X × ℝ) ∈ C.source := by
    rintro ⟨⟨x, t⟩, hx⟩
    by_cases ht : t = 0
    · subst ht
      have hb : x ∈ (𝓡∂ 2).boundary X := (hzero x).1 (by simpa [hK] using hx.symm)
      exact exists_paramChart_seam hc hinj hc0 hη ⟨x, hb⟩
    · exact exists_paramChart_sheet hs hzero hx ht
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) K := ParamChart.chartedSpace hcharts
  have : IsManifold (𝓡 2) ∞ K := ParamChart.isManifold hcharts
  have : CompactSpace K := by
    obtain ⟨B, hB⟩ := (isCompact_range hs.continuous).bddAbove
    refine isCompact_iff_compactSpace.1 ((isCompact_univ.prod
      (isCompact_Icc (a := -Real.sqrt B) (b := Real.sqrt B))).of_isClosed_subset
      (isClosed_eq (continuous_snd.pow 2) (hs.continuous.comp continuous_fst)) fun q hq => ?_)
    exact ⟨mem_univ _, abs_le.1 (Real.abs_le_sqrt (hq.trans_le (hB (mem_range_self q.1))))⟩
  have hi : ContMDiff (𝓡 2) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Subtype.val : K → X × ℝ) :=
    ParamChart.contMDiff_val hcharts
  have hd := ParamChart.injective_mfderiv_val hcharts
  have hlevel : ∀ y : K, y.1.2 ^ 2 = η y.1.1 := fun y => y.2
  obtain ⟨col, hcol, -, hbij, hcol0, -, hrate⟩ :=
    exists_regionCollar hs hnn hzero hreg hi Subtype.val_injective hd hlevel
  set P : Manifold.Orientation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (X × ℝ) := oX.prod realLine
  obtain ⟨R, hR⟩ := Orientation.exists_eq_prod_right BordismB.halfLine (halfLineMk 0)
    ((-P).comap col (hcol.of_le (by simp)) hbij)
  have hRcol : ∀ y, (BordismB.halfLine.prod R).PreservesAt (-P) col (halfLineMk 0, y) := fun y => by
    obtain ⟨A, hA, hAo⟩ := Orientation.preserves_comap (-P) col (hcol.of_le (by simp)) hbij
      (halfLineMk 0, y)
    exact ⟨A, hA, by rw [← hR y]; exact hAo⟩
  let S : BordismB.ClosedOrientedManifold 2 := { carrier := K, orientation := R }
  refine ⟨η, S, ⟨Subtype.val, continuous_subtype_val⟩, ⟨⟨hs, hnn, hzero, hreg⟩, hi,
    Subtype.val_injective, hd, Subtype.range_coe, fun y hy => ?_, fun y hy => ?_⟩⟩
  · have hb := bijective_mfderiv_fst_of_ne_zero hs hi hd hlevel (y := y) hy.ne'
    refine (R.preservesAt_or_neg oX hb).resolve_right fun h => ?_
    have h' := preservesAt_neg_collar_of_sheet (S := S) (ι := ⟨Subtype.val, continuous_subtype_val⟩)
      (oX := -oX) hs hi hlevel hcol hcol0 hrate (y := y) (Or.inl ⟨hy, h⟩)
    rw [Orientation.neg_prod, Orientation.neg_neg] at h'
    exact h'.not_neg (hRcol y)
  · have hb := bijective_mfderiv_fst_of_ne_zero hs hi hd hlevel (y := y) hy.ne
    refine (R.preservesAt_or_neg oX hb).resolve_left fun h => ?_
    have h' := preservesAt_neg_collar_of_sheet (S := S) (ι := ⟨Subtype.val, continuous_subtype_val⟩)
      (oX := -oX) hs hi hlevel hcol hcol0 hrate (y := y) (Or.inr ⟨hy, by rwa [Orientation.neg_neg]⟩)
    rw [Orientation.neg_prod, Orientation.neg_neg] at h'
    exact h'.not_neg (hRcol y)

end DefectTQFT.FRS

end
