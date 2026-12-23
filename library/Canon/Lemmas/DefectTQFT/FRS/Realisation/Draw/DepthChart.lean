/-
Coordinates in which a regular function is the first one, and drawn half discs.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth

/-!
# Adapted coordinates

Around an interior point where the differential of a function does not vanish there are
coordinates which begin with that function; a half disc on the boundary line of a chart is drawn
by the inverse of the chart, also after an immersion.

## Main definitions

* `DefectTQFT.FRS.chartBox δ`: open squares around the origin.
* `DefectTQFT.FRS.planeShear σ c`: the linear maps which keep the first coordinate.

## Main results

* `DefectTQFT.FRS.exists_adaptedChart`: adapted coordinates, with their inverse.
* `DefectTQFT.FRS.isDrawingMap_halfDisc`: drawn half discs.
-/

open Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane Disc upper)

/-- The open square of side `2δ` around the origin. -/
def chartBox (δ : ℝ) : Set Plane :=
  {z | z 0 ∈ Ioo (-δ) δ ∧ z 1 ∈ Ioo (-δ) δ}

theorem convex_chartBox (δ : ℝ) : Convex ℝ (chartBox δ) :=
  ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)

theorem isOpen_chartBox (δ : ℝ) : IsOpen (chartBox δ) :=
  (isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

theorem zero_mem_chartBox {δ : ℝ} (hδ : 0 < δ) : (0 : Plane) ∈ chartBox δ := by
  constructor <;> simp [hδ]

theorem chartBox_subset_chartBox {δ δ' : ℝ} (h : δ ≤ δ') : chartBox δ ⊆ chartBox δ' :=
  fun _ hz => ⟨Ioo_subset_Ioo (neg_le_neg h) h hz.1, Ioo_subset_Ioo (neg_le_neg h) h hz.2⟩

/-- Every neighbourhood of the origin holds a small square. -/
theorem exists_chartBox_subset {U : Set Plane} (hU : U ∈ 𝓝 (0 : Plane)) :
    ∃ δ > 0, chartBox δ ⊆ U := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨ε / 2, half_pos hε, fun z hz => hsub (mem_ball_zero_iff.2 ?_)⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' hε]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_lt_sq' hz.1.1 hz.1.2, sq_lt_sq' hz.2.1 hz.2.2]

/-- The linear map keeping the first coordinate, with the second stretched by `σ` and sheared
by `c`. -/
def planeShear (σ c : ℝ) : Plane →L[ℝ] Plane :=
  ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).smulRight (!₂[1, c] : Plane)) +
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).smulRight (!₂[0, σ] : Plane)

theorem planeShear_apply (σ c : ℝ) (z : Plane) :
    planeShear σ c z = !₂[z 0, σ * z 1 + c * z 0] := by
  ext i
  fin_cases i
  · simp [planeShear]
  · simp [planeShear]
    ring

theorem area_planeShear (σ c : ℝ) (a b : Plane) :
    area (planeShear σ c a) (planeShear σ c b) = σ * area a b := by
  simp only [area, planeShear_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X]

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- A map with a left inverse of injective differential is an immersion. -/
theorem injective_mfderivWithin_of_left_inverse {Φ : Plane → X} {F : X → Plane} {U : Set Plane}
    {z : Plane} (hz : z ∈ U) (hu : UniqueDiffWithinAt ℝ U z)
    (hΦ : MDifferentiableWithinAt 𝓘(ℝ, Plane) (𝓡∂ 2) Φ U z)
    (hF : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Plane) F (Φ z)) (hFΦ : ∀ w ∈ U, F (Φ w) = w) :
    Function.Injective (drawDeriv Φ U z) ∧
      ∀ a : Plane, mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F (Φ z) (drawDeriv Φ U z a) = a := by
  have h1 := hF.hasMFDerivAt.comp_hasMFDerivWithinAt z hΦ.hasMFDerivWithinAt
  have h2 := ((hasFDerivWithinAt_id (𝕜 := ℝ) z U).hasMFDerivWithinAt).congr_of_eventuallyEq
    (f₁ := F ∘ Φ) (eventually_nhdsWithin_of_forall hFΦ) (hFΦ z hz)
  have h3 : ∀ a : Plane, mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F (Φ z) (drawDeriv Φ U z a) = a := fun a =>
    congrArg (fun L : Plane →L[ℝ] Plane => L a) (hu.uniqueMDiffWithinAt.eq h1 h2)
  exact ⟨fun a b h => (h3 a).symm.trans ((congrArg _ h).trans (h3 b)), h3⟩

/-- **Adapted coordinates.** Around an interior point `p` where the differential of `f` does not
vanish, `f - f p` is the first coordinate of a drawing map of a small square. -/
theorem exists_adaptedChart {f : X → ℝ} (hf : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ f) {p : X}
    (hp : p ∈ (𝓡∂ 2).interior X) (hd : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ δ > 0, ∃ (Φ : Plane → X) (F : X → Plane) (V : Set X), IsOpen V ∧ p ∈ V ∧
      IsDrawingMap Φ (chartBox δ) ∧ Φ 0 = p ∧
      (∀ z ∈ chartBox δ, Φ z ∈ V ∧ F (Φ z) = z) ∧
      (∀ x ∈ V, F x ∈ chartBox δ ∧ Φ (F x) = x ∧ F x 0 = f x - f p ∧
        ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ F x ∧
        Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F x)) := by
  set e := extChartAt (𝓡∂ 2) p with he
  set a := e p with ha
  have hnhd : range (𝓡∂ 2) ∈ 𝓝 a := mem_interior_iff_mem_nhds.1 hp
  have htar : e.target ∈ 𝓝 a := by
    have h1 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p
    rwa [nhdsWithin_eq_nhds.2 hnhd] at h1
  -- the function in the chart
  set h : Plane → ℝ := fun w => f (e.symm w) with hh
  obtain ⟨Ω, hΩs, hΩ, haΩ⟩ := _root_.mem_nhds_iff.1 htar
  have hhs : ContDiffOn ℝ ∞ h Ω := contMDiffOn_iff_contDiffOn.1
    (hf.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).mono hΩs))
  have hha : ContDiffAt ℝ ∞ h a := hhs.contDiffAt (hΩ.mem_nhds haΩ)
  have hDh : (fderiv ℝ h a : Plane →L[ℝ] ℝ) ≠ 0 := by
    intro h0
    refine hd ?_
    rw [(hf.mdifferentiableAt (by simp)).mfderiv, fderivWithin_of_mem_nhds hnhd]
    exact h0
  set D := fderiv ℝ h a with hD
  -- a second coordinate
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, D (EuclideanSpace.single (1 - i) 1) ≠ 0 := by
    by_contra! hall
    refine hDh (ContinuousLinearMap.ext fun w => ?_)
    have hw : w = w 0 • EuclideanSpace.single 0 1 + w 1 • EuclideanSpace.single 1 1 := by
      ext j; fin_cases j <;> simp
    have h0 : D (EuclideanSpace.single 0 1) = 0 := by simpa using hall 1
    have h1 : D (EuclideanSpace.single 1 1) = 0 := by simpa using hall 0
    rw [hw, map_add, map_smul, map_smul, h0, h1]
    simp
  set g : Plane → Plane := fun w => !₂[h w - f p, w i - a i] with hg
  have hgs : ContDiffOn ℝ ∞ g Ω := by
    rw [contDiffOn_euclidean]
    intro j
    fin_cases j
    · simpa [hg] using hhs.sub contDiffOn_const
    · simpa [hg] using ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.contDiffOn.sub
        contDiffOn_const)
  have hga : ContDiffAt ℝ ∞ g a := hgs.contDiffAt (hΩ.mem_nhds haΩ)
  set L := fderiv ℝ g a with hL
  have hLinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hLd : HasFDerivAt g L a := (hga.differentiableAt (by simp)).hasFDerivAt
    have h0 : L w 0 = D w := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp a hLd).fderiv
      have h2 : fderiv ℝ (fun w => h w - f p) a = D := by rw [fderiv_sub_const]
      have h3 : ((EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) ∘ g) = fun w => h w - f p := by
        funext w; simp [hg]
      rw [h3, h2] at h1
      exact (congrArg (fun M => M w) h1).symm
    have h1 : L w 1 = w i := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp a hLd).fderiv
      have h2 : fderiv ℝ (fun w : Plane => w i - a i) a = EuclideanSpace.proj i := by
        rw [fderiv_sub_const]
        exact (EuclideanSpace.proj (𝕜 := ℝ) i).fderiv
      have h3 : ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ) ∘ g) =
          fun w => w i - a i := by
        funext w; simp [hg]
      rw [h3, h2] at h1
      exact (congrArg (fun M => M w) h1).symm
    rw [hw] at h0 h1
    have hwi : w i = 0 := by simpa using h1.symm
    have hw' : w = w (1 - i) • EuclideanSpace.single (1 - i) 1 := by
      ext j
      fin_cases i <;> fin_cases j <;> simp at hwi ⊢ <;> exact hwi
    have h2 : D w = 0 := by simpa using h0.symm
    rw [hw', map_smul, smul_eq_mul, mul_eq_zero] at h2
    rw [hw', h2.resolve_right hi, zero_smul]
  obtain ⟨M, hM⟩ : ∃ M : Plane ≃L[ℝ] Plane, (M : Plane →L[ℝ] Plane) = L :=
    ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap hLinj).toContinuousLinearEquiv, by ext v; rfl⟩
  have hd' : HasFDerivAt g (M : Plane →L[ℝ] Plane) a :=
    hM ▸ (hga.differentiableAt (by simp)).hasFDerivAt
  set e₀ := hga.toOpenPartialHomeomorph g hd' (by simp) with he₀
  -- near `a` the differential stays injective
  obtain ⟨Ω', hΩ', haΩ', hΩ's⟩ : ∃ Ω', IsOpen Ω' ∧ a ∈ Ω' ∧
      ∀ w ∈ Ω', w ∈ Ω ∧ w ∈ e₀.source ∧ Function.Injective (fderiv ℝ g w) := by
    have hc : ContinuousAt (fderiv ℝ g) a :=
      ((hgs.continuousOn_fderiv_of_isOpen hΩ (by simp)).continuousAt (hΩ.mem_nhds haΩ))
    have h1 : ∀ᶠ w in 𝓝 a, Function.Injective (fderiv ℝ g w) := by
      have h0 : range ((↑) : (Plane ≃L[ℝ] Plane) → (Plane →L[ℝ] Plane)) ∈ 𝓝 (fderiv ℝ g a) := by
        rw [← hL, ← hM]
        exact M.nhds
      filter_upwards [hc.preimage_mem_nhds h0] with w hw
      obtain ⟨N, hN⟩ := hw
      rw [← hN]
      exact N.injective
    obtain ⟨Ω', hs, ho, hm⟩ := _root_.mem_nhds_iff.1
      ((show ∀ᶠ w in 𝓝 a, w ∈ Ω from hΩ.mem_nhds haΩ).and ((show ∀ᶠ w in 𝓝 a, w ∈ e₀.source from
        e₀.open_source.mem_nhds (hga.mem_toOpenPartialHomeomorph_source hd' (by simp))).and h1))
    exact ⟨Ω', ho, hm, fun w hw => hs hw⟩
  set T := e₀ '' Ω' with hT
  have hTopen : IsOpen T := e₀.isOpen_image_of_subset_source hΩ' fun w hw => (hΩ's w hw).2.1
  have hg0 : g a = 0 := by
    ext j
    fin_cases j <;> simp [hg, hh, ha, e.left_inv (mem_extChartAt_source p)]
  obtain ⟨δ, hδ, hδT⟩ := exists_chartBox_subset
    (hTopen.mem_nhds (show (0 : Plane) ∈ T from ⟨a, haΩ', hg0⟩))
  set Φ : Plane → X := fun z => e.symm (e₀.symm z) with hΦ
  set F : X → Plane := fun x => g (e x) with hF
  set V : Set X := e.source ∩ e ⁻¹' (Ω' ∩ g ⁻¹' chartBox δ) with hV
  have hΩ'δ : IsOpen (Ω' ∩ g ⁻¹' chartBox δ) :=
    (hgs.continuousOn.mono fun w hw => (hΩ's w hw).1).isOpen_inter_preimage hΩ' (isOpen_chartBox δ)
  have hback : ∀ z ∈ chartBox δ, e₀.symm z ∈ Ω' ∧ g (e₀.symm z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := hδT hz
    rw [e₀.left_inv (hΩ's w hw).2.1]
    exact ⟨hw, rfl⟩
  have hΦe : ∀ z ∈ chartBox δ, e (Φ z) = e₀.symm z ∧ Φ z ∈ e.source := fun z hz => by
    have ht := hΩs (hΩ's _ (hback z hz).1).1
    exact ⟨e.right_inv ht, e.map_target ht⟩
  have hΦV : ∀ z ∈ chartBox δ, Φ z ∈ V ∧ F (Φ z) = z := fun z hz => by
    obtain ⟨h1, h2⟩ := hΦe z hz
    refine ⟨⟨h2, ?_⟩, by simp only [hF, h1]; exact (hback z hz).2⟩
    rw [mem_preimage, h1]
    exact ⟨(hback z hz).1, show g _ ∈ _ by rw [(hback z hz).2]; exact hz⟩
  have hFV : ∀ x ∈ V, F x ∈ chartBox δ ∧ Φ (F x) = x ∧ F x 0 = f x - f p ∧
      ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ F x ∧
      Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F x) := fun x hx => by
    obtain ⟨hxs, hxΩ, hxb⟩ := hx
    obtain ⟨hw1, hw2, hw3⟩ := hΩ's _ hxΩ
    have hsrc : x ∈ (chartAt (EuclideanHalfSpace 2) p).source := by
      rwa [← extChartAt_source (𝓡∂ 2)]
    have hgx : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ g (e x) :=
      (hgs.contDiffAt (hΩ.mem_nhds hw1)).contMDiffAt
    refine ⟨hxb, ?_, by simp [hF, hg, hh, e.left_inv hxs],
      hgx.comp x (contMDiffAt_extChartAt' hsrc), ?_⟩
    · show e.symm (e₀.symm (e₀ (e x))) = x
      rw [e₀.left_inv hw2, e.left_inv hxs]
    · show Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) (g ∘ e) x)
      rw [mfderiv_comp x (hgx.mdifferentiableAt (by simp))
        (mdifferentiableAt_extChartAt hsrc), mfderiv_eq_fderiv]
      obtain ⟨N, hN⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) (show x ∈ e.source from hxs)
      refine hw3.comp ?_
      rw [← hN]
      exact N.injective
  have hsmooth : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Φ (chartBox δ) := by
    refine (contMDiffOn_extChartAt_symm p).comp ?_ fun z hz => hΩs (hΩ's _ (hback z hz).1).1
    intro z hz
    refine ContMDiffAt.contMDiffWithinAt (ContDiffAt.contMDiffAt ?_)
    obtain ⟨hzΩ, hze⟩ := hback z hz
    obtain ⟨hw1, hw2, hw3⟩ := hΩ's _ hzΩ
    obtain ⟨N, hN⟩ : ∃ N : Plane ≃L[ℝ] Plane,
        (N : Plane →L[ℝ] Plane) = fderiv ℝ g (e₀.symm z) :=
      ⟨(LinearEquiv.ofInjectiveEndo (fderiv ℝ g (e₀.symm z)).toLinearMap hw3
        ).toContinuousLinearEquiv, by ext v; rfl⟩
    have hgz := hgs.contDiffAt (hΩ.mem_nhds hw1)
    refine e₀.contDiffAt_symm (f₀' := N) ?_ ?_ hgz
    · have := e₀.map_source hw2
      rwa [show e₀ (e₀.symm z) = z from hze] at this
    · rw [hN]
      exact (hgz.differentiableAt (by simp)).hasFDerivAt
  refine ⟨δ, hδ, Φ, F, V, ?_, ?_, ⟨convex_chartBox δ, ?_, hsmooth, ?_, ?_⟩, ?_, hΦV, hFV⟩
  · exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hΩ'δ
  · exact ⟨mem_extChartAt_source p, haΩ', show g a ∈ _ by
      rw [hg0]; exact zero_mem_chartBox hδ⟩
  · rw [(isOpen_chartBox δ).interior_eq]
    exact ⟨0, zero_mem_chartBox hδ⟩
  · intro z hz z' hz' h
    rw [← (hΦV z hz).2, ← (hΦV z' hz').2, h]
  · intro z hz
    exact (injective_mfderivWithin_of_left_inverse hz ((isOpen_chartBox δ).uniqueDiffWithinAt hz)
      ((hsmooth z hz).mdifferentiableWithinAt (by simp))
      ((hFV _ (hΦV z hz).1).2.2.2.1.mdifferentiableAt (by simp)) fun w hw => (hΦV w hw).2).1
  · show e.symm (e₀.symm 0) = p
    have h0 : (0 : Plane) = e₀ a := hg0.symm
    rw [h0, e₀.left_inv (hΩ's a haΩ').2.1]
    exact e.left_inv (mem_extChartAt_source p)

omit [IsManifold (𝓡∂ 2) ∞ X] in
/-- **A half disc, moved by an immersion, is drawn by the inverse of its coordinates.** -/
theorem isDrawingMap_halfDisc {f : X → X} (hf : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ f)
    (hfi : Function.Injective f)
    (hfd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f x)) {W : Disc X} {r : ℝ} (hr : 0 < r)
    (hrW : r ≤ W.radius) : IsDrawingMap (f ∘ W.coord.symm) (closedBall W.centre r ∩ upper) := by
  set K : Set Plane := closedBall W.centre r ∩ upper with hK
  have hKs : K ⊆ closedBall W.centre W.radius ∩ upper :=
    inter_subset_inter_left _ (closedBall_subset_closedBall hrW)
  have hKc : Convex ℝ K := (convex_closedBall _ _).inter
    ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
  have hKi : (interior K).Nonempty := by
    refine ⟨W.centre + !₂[r / 2, 0], mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_)⟩
    · refine closedBall_mem_nhds_of_mem ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [abs_of_pos hr, Real.sqrt_sq (half_pos hr).le, hr]
    · refine mem_of_superset ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt
        |>.preimage_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) <
          (EuclideanSpace.proj (0 : Fin 2)) (W.centre + !₂[r / 2, 0]) from by
            have h : 0 ≤ W.centre 0 := W.centre_mem
            simp
            linarith))) fun w hw => ?_
      exact le_of_lt (show (0 : ℝ) < w 0 from hw)
  have hs : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ W.coord.symm K :=
    (contMDiffOn_extend_symm W.chart_mem).mono fun w hw => by
      have h := W.subset_target (hKs hw)
      rwa [W.chart.extend_target, ← (𝓡∂ 2).image_eq] at h
  refine ⟨hKc, hKi, hf.comp_contMDiffOn hs, hfi.comp_injOn (W.coord.symm.injOn.mono fun w hw =>
    W.subset_target (hKs hw)), fun w hw => ?_⟩
  have hu := uniqueDiffOn_convex hKc hKi w hw
  have hd := (hs w hw).mdifferentiableWithinAt (n := ∞) (by simp)
  have hleft := injective_mfderivWithin_of_left_inverse (F := W.coord) hw hu hd
    ((W.chart.contMDiffAt_extend W.chart_mem (W.coord_source ▸ W.coord.map_target
      (W.subset_target (hKs hw)))).mdifferentiableAt (by simp))
    fun v hv => W.coord.right_inv (W.subset_target (hKs hv))
  rw [((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt w
    hd.hasMFDerivWithinAt).mfderivWithin hu.uniqueMDiffWithinAt]
  exact (hfd _).comp hleft.1

end DefectTQFT.FRS

end
