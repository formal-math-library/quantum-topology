/-
The coordinates of a collar over a piece of the boundary.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryRate

/-!
# Coordinates of collars

Over an interval of the boundary around a point, a collar is read by a positive drawing map of a
box: the first coordinate is the depth, the second runs along the boundary in the direction of its
orientation.

## Main definitions

* `DefectTQFT.FRS.collarBox η`: depths in `(0, 1]` and places in `(-η, η)`.
* `DefectTQFT.FRS.IsCollarMap o d π y₀ η Ψ`: the coordinates.

## Main results

* `DefectTQFT.FRS.exists_isCollarMap`: they exist at every boundary point.
-/

open Set Metric Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

open Net (Plane Disc upper)

/-- Depths in `(0, 1]` and places in `(-η, η)`. -/
def collarBox (η : ℝ) : Set Plane :=
  {z | z 0 ∈ Ioc (0 : ℝ) 1 ∧ z 1 ∈ Ioo (-η) η}

theorem convex_collarBox (η : ℝ) : Convex ℝ (collarBox η) :=
  ((convex_Ioc _ _).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap)

theorem nonempty_interior_collarBox {η : ℝ} (hη : 0 < η) :
    (interior (collarBox η)).Nonempty := by
  refine ⟨!₂[1 / 2, 0], mem_interior_iff_mem_nhds.2 ?_⟩
  filter_upwards [(EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show (EuclideanSpace.proj (0 : Fin 2)) (!₂[1 / 2, 0] : Plane) ∈
        Ioo (0 : ℝ) 1 from by norm_num)),
    (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousAt.preimage_mem_nhds
      (isOpen_Ioo.mem_nhds (show (EuclideanSpace.proj (1 : Fin 2)) (!₂[1 / 2, 0] : Plane) ∈
        Ioo (-η) η from by simp [hη]))] with z h₀ h₁
  exact ⟨Ioo_subset_Ioc_self h₀, h₁⟩

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

variable [IsManifold (𝓡∂ 2) ∞ X]

/-- The map `Ψ` gives the coordinates of the collar `(d, π)` over an interval of the boundary
around `y₀`: it is a positive drawing map, the first coordinate is the depth, the line over `0`
lies over `y₀`, positive places are on the positive side and at their distance along the boundary in the chart,
and it takes all points of the collar over nearby boundary points. -/
structure IsCollarMap (o : Manifold.Orientation (𝓡∂ 2) X) (d : X → ℝ) (π : X → X) (y₀ : X)
    (η : ℝ) (Ψ : Plane → X) : Prop where
  pos : 0 < η
  drawing : IsDrawingMap Ψ (collarBox η)
  positive : ∀ z ∈ collarBox η, ∀ a b : Plane,
    IsPositivePair o (Ψ z) (drawDeriv Ψ (collarBox η) z a) (drawDeriv Ψ (collarBox η) z b) ↔
      0 < area a b
  depth_eq : ∀ z ∈ collarBox η, d (Ψ z) = z 0
  proj_line : ∀ z ∈ collarBox η, z 1 = 0 → π (Ψ z) = y₀
  side : ∀ z ∈ collarBox η, ∀ v : TangentSpace (𝓡∂ 2) y₀, IsBoundaryPositive o y₀ v →
    ((0 < z 1 → 0 < (extChartAt (𝓡∂ 2) y₀ (π (Ψ z)) 1 - extChartAt (𝓡∂ 2) y₀ y₀ 1) *
      tangentCoord v 1) ∧
    (z 1 < 0 → (extChartAt (𝓡∂ 2) y₀ (π (Ψ z)) 1 - extChartAt (𝓡∂ 2) y₀ y₀ 1) *
      tangentCoord v 1 < 0))
  place : ∀ z ∈ collarBox η,
    |extChartAt (𝓡∂ 2) y₀ (π (Ψ z)) 1 - extChartAt (𝓡∂ 2) y₀ y₀ 1| = |z 1|
  mem : ∀ᶠ y in 𝓝 y₀, ∀ x, 0 < d x → d x ≤ 1 → π x = y →
    ∃ u ∈ Ioo (-η) η, x = Ψ !₂[d x, u] ∧ (y = y₀ → u = 0)

/-- **Coordinates of a collar exist over an interval around each boundary point.** -/
theorem exists_isCollarMap (o : Manifold.Orientation (𝓡∂ 2) X) {d : X → ℝ} {π : X → X}
    (hc : IsCollar d π) {y₀ : X} (hy₀ : y₀ ∈ (𝓡∂ 2).boundary X) :
    ∃ η Ψ, IsCollarMap o d π y₀ η Ψ := by
  classical
  have : Nonempty X := ⟨y₀⟩
  obtain ⟨s, hs0, hs⟩ := exists_sign_isBoundaryPositive o y₀
  set σ : ℝ := if 0 < s then 1 else -1 with hσdef
  have hσ : σ = 1 ∨ σ = -1 := by rw [hσdef]; split_ifs <;> simp
  have hsσ : 0 < s * σ := by
    rw [hσdef]
    split_ifs with h
    · linarith
    · have : s < 0 := lt_of_le_of_ne (not_lt.1 h) hs0
      linarith
  have hσσ : σ * σ = 1 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨D, hchart, hcentre, hDc⟩ := Disc.exists_centred (IsManifold.chart_mem_maximalAtlas
    (I := 𝓡∂ 2) (n := ∞) y₀) (mem_chart_source (EuclideanHalfSpace 2) y₀)
  set E := extChartAt (𝓡∂ 2) y₀ with hE
  have hEc : E y₀ = D.centre := hcentre.symm
  have hco : D.coord = E := by rw [Disc.coord, hchart]; rfl
  have hsrcE : E.source = D.chart.source := by rw [← hco, D.coord_source]
  have hc0 : D.centre 0 = 0 := D.isBoundaryPoint_centrePt_iff.1 (by rw [hDc]; exact hy₀)
  have hbd : ∀ x ∈ E.source, (x ∈ (𝓡∂ 2).boundary X ↔ E x 0 = 0) := fun x hx => by
    rw [← hco]
    exact Net.isBoundaryPoint_iff_zero D.chart (by rwa [hsrcE] at hx)
  set η := D.radius with hη
  -- the boundary points at the places
  set β : ℝ → X := fun u => E.symm (D.centre + !₂[0, σ * u]) with hβ
  have hβt : ∀ u ∈ Ioo (-η) η, D.centre + !₂[0, σ * u] ∈ E.target := fun u hu => by
    rw [← hco]
    refine D.mem_target (mem_closedBall_iff_norm.2 ?_) ?_
    · rw [add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.norm_eq_abs,
        sq_abs, Real.sqrt_sq_eq_abs]
      rcases hσ with h | h <;> simp [h] <;> exact (abs_lt.2 hu).le
    · show 0 ≤ (D.centre + !₂[0, σ * u]) 0
      simp [hc0]
  have hβs : ∀ u ∈ Ioo (-η) η, β u ∈ E.source ∧ E (β u) = D.centre + !₂[0, σ * u] ∧
      β u ∈ (𝓡∂ 2).boundary X := fun u hu => by
    have h1 := E.map_target (hβt u hu)
    have h2 := E.right_inv (hβt u hu)
    exact ⟨h1, h2, (hbd _ h1).2 (by rw [h2]; simp [hc0])⟩
  have hβ0 : β 0 = y₀ := by
    simp only [hβ]
    rw [show D.centre + !₂[0, σ * 0] = E y₀ by rw [hEc]; ext i; fin_cases i <;> simp]
    exact E.left_inv (mem_extChartAt_source y₀)
  have hback : ∀ y ∈ E.source, y ∈ (𝓡∂ 2).boundary X → σ * (E y 1 - D.centre 1) ∈ Ioo (-η) η →
      β (σ * (E y 1 - D.centre 1)) = y := fun y hy hyb _ => by
    simp only [hβ]
    rw [show D.centre + !₂[0, σ * (σ * (E y 1 - D.centre 1))] = E y from ?_, E.left_inv hy]
    ext i
    fin_cases i
    · simp [hc0, (hbd y hy).1 hyb]
    · simp [← mul_assoc, hσσ]
  -- the map
  have hbij := hc.2.2.2.2
  set Ψ : Plane → X := fun z =>
    Function.invFunOn (fun x => (π x, d x)) {x | d x ≤ 1} (β (z 1), z 0) with hΨ
  have hΨe : ∀ z ∈ collarBox η, d (Ψ z) = z 0 ∧ π (Ψ z) = β (z 1) := fun z hz => by
    have := Function.invFunOn_eq (f := fun x => (π x, d x)) (s := {x | d x ≤ 1})
      (b := (β (z 1), z 0)) (hbij.surjOn ⟨(hβs _ hz.2).2.2, hz.1.1.le, hz.1.2⟩)
    exact ⟨congrArg Prod.snd this, congrArg Prod.fst this⟩
  have hΨu : ∀ x, d x ≤ 1 → ∀ z ∈ collarBox η, z 0 = d x → β (z 1) = π x → Ψ z = x :=
    fun x hx z hz h0 h1 => hbij.injOn (show d (Ψ z) ≤ 1 by rw [(hΨe z hz).1]; exact hz.1.2) hx
      (Prod.ext ((hΨe z hz).2.trans h1) ((hΨe z hz).1.trans h0))
  -- the coordinates of the surface
  set F : X → Plane := fun x => !₂[d x, σ * (E (π x) 1 - D.centre 1)] with hF
  have hFΨ : ∀ z ∈ collarBox η, F (Ψ z) = z := fun z hz => by
    obtain ⟨h1, h2⟩ := hΨe z hz
    simp only [hF, h1, h2, (hβs _ hz.2).2.1]
    ext i
    fin_cases i <;> simp [← mul_assoc, hσσ]
  have hFs : ∀ x, d x ≤ 1 → π x ∈ E.source → ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Plane) ∞ F x := by
    intro x hx hπ
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => E (π x) 1) x :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp x
        ((contMDiffAt_extChartAt' (by rwa [hE, extChartAt_source] at hπ)).comp x (hc.2.1 x hx))
    have hL : ContDiff ℝ ∞ fun p : ℝ × ℝ => (!₂[p.1, σ * (p.2 - D.centre 1)] : Plane) := by
      rw [contDiff_euclidean]
      intro i
      fin_cases i
      · simpa using contDiff_fst
      · simpa using contDiff_const.mul (contDiff_snd.sub contDiff_const)
    exact hL.contMDiff.contMDiffAt.comp x ((hc.1.contMDiff x).prodMk_space h1)
  have hFd : ∀ x, d x ≤ 1 → 0 < d x → π x ∈ E.source →
      Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F x) := by
    intro x hx hx0 hπ
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hF' := ((hFs x hx hπ).mdifferentiableAt (by simp)).hasMFDerivAt
    set L := mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F x with hL
    have hp : ∀ i, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => F y i) x v = (show Plane from L v) i :=
      fun i => congrArg (fun M => M v)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.hasMFDerivAt.comp x hF').mfderiv
    have hv' : (show Plane from L v) = 0 := hv
    have hd0 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) d x v = 0 := by
      have := hp 0
      rw [show (fun y => F y 0) = d from funext fun y => by simp [hF]] at this
      exact this.trans (by rw [hv']; rfl)
    refine hc.2.2.2.1 x hx v hd0 ?_
    -- the differential of the chart of the boundary at the projection
    have hπd := ((hc.2.1 x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have hEd := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) (x := y₀)
      (by rwa [hE, extChartAt_source] at hπ)).hasMFDerivAt
    have hK := hEd.comp x hπd
    set w : Plane := mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) E (π x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) π x v) with hw
    have hw1 : w 1 = 0 := by
      have h1 := hp 1
      rw [show (fun y => F y 1) = fun y => σ * (E (π y) 1 - D.centre 1) from
        funext fun y => by simp [hF]] at h1
      have h2 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => σ * (E (π y) 1 - D.centre 1)) x
          (σ • (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp
            ((mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) E (π x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) π x))) := by
        have h3 := (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const
          (D.centre 1)).const_mul σ).hasMFDerivAt.comp x hK
        exact h3
      have h4 := congrArg (fun L => L v) h2.mfderiv
      have h5 : σ * w 1 = 0 := by
        have h6 : σ * w 1 = (show Plane from L v) 1 := by
          exact h4.symm.trans h1
        simpa [hv'] using h6
      rcases hσ with h | h <;> simpa [h] using h5
    have hw0 : w 0 = 0 := by
      have hxi : x ∈ (𝓡∂ 2).interior X := by
        rw [← ModelWithCorners.compl_boundary]
        exact fun hb => hx0.ne' ((hc.1.eq_zero_iff x).2 hb)
      have hnhd : range (𝓡∂ 2) ∈ 𝓝 (extChartAt (𝓡∂ 2) x x) := mem_interior_iff_mem_nhds.1 hxi
      have hg : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun y => E (π y) 0) x
          ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
            ((mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) E (π x)).comp (mfderiv (𝓡∂ 2) (𝓡∂ 2) π x))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.hasMFDerivAt.comp x hK
      have hg' := hg.2
      have hmin : IsLocalMin (writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℝ) x fun y => E (π y) 0)
          (extChartAt (𝓡∂ 2) x x) := by
        filter_upwards with z
        show E (π ((extChartAt (𝓡∂ 2) x).symm (extChartAt (𝓡∂ 2) x x))) 0 ≤
          E (π ((extChartAt (𝓡∂ 2) x).symm z)) 0
        rw [(extChartAt (𝓡∂ 2) x).left_inv (mem_extChartAt_source x),
          (hbd _ hπ).1 (hbij.mapsTo hx).1]
        exact ((chartAt (EuclideanHalfSpace 2) y₀) _).2
      exact congrArg (fun L => L v) (hmin.hasFDerivAt_eq_zero (hg'.hasFDerivAt hnhd))
    have hinj : Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) E (π x)) := by
      obtain ⟨M, hM⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) hπ
      rw [← hM]
      exact M.injective
    refine hinj ((show w = 0 from ?_).trans (map_zero _).symm)
    ext i
    fin_cases i <;> simp [hw0, hw1]
  have hsrc : ∀ z ∈ collarBox η, π (Ψ z) ∈ E.source := fun z hz => by
    rw [(hΨe z hz).2]
    exact (hβs _ hz.2).1
  have hΨd : ∀ z ∈ collarBox η, d (Ψ z) ≤ 1 ∧ 0 < d (Ψ z) := fun z hz => by
    rw [(hΨe z hz).1]
    exact ⟨hz.1.2, hz.1.1⟩
  -- smoothness through local inverses
  have hsmooth : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ (collarBox η) := by
    intro z hz
    set x := Ψ z with hx
    have hxi : x ∈ (𝓡∂ 2).interior X := by
      rw [← ModelWithCorners.compl_boundary]
      exact fun hb => (hΨd z hz).2.ne' ((hc.1.eq_zero_iff x).2 hb)
    set e := extChartAt (𝓡∂ 2) x with he
    have hnhd : range (𝓡∂ 2) ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.1 hxi
    have hFx := hFs x (hΨd z hz).1 (hsrc z hz)
    have hg : ContDiffAt ℝ ∞ (F ∘ e.symm) (e x) := by
      have := (contMDiffAt_iff.1 hFx).2
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at this
      exact this.contDiffAt hnhd
    have hd1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, Plane) F x (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F x) :=
      (hFx.mdifferentiableAt (by simp)).hasMFDerivAt
    have hd2 : HasFDerivAt (F ∘ e.symm)
        (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F x : Plane →L[ℝ] Plane) (e x) :=
      hd1.2.hasFDerivAt hnhd
    set L : Plane →L[ℝ] Plane := mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F x with hL
    obtain ⟨M, hM⟩ : ∃ M : Plane ≃L[ℝ] Plane, (M : Plane →L[ℝ] Plane) = L :=
      ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap (hFd x (hΨd z hz).1 (hΨd z hz).2 (hsrc z hz)
        )).toContinuousLinearEquiv, by ext v; rfl⟩
    rw [← hM] at hd2
    set Ei := hg.localInverse hd2 (by simp) with hEi
    have hz' : (F ∘ e.symm) (e x) = z := by
      rw [Function.comp_apply, e.left_inv (mem_extChartAt_source x), hx, hFΨ z hz]
    have hinv : ContDiffAt ℝ ∞ Ei z := hz' ▸ hg.to_localInverse hd2 (by simp)
    have hEiz : Ei z = e x := hz' ▸ hg.localInverse_apply_image hd2 (by simp)
    have hright : ∀ᶠ w in 𝓝 z, (F ∘ e.symm) (Ei w) = w :=
      hz' ▸ (hg.hasStrictFDerivAt' hd2 (by simp)).eventually_right_inverse
    have htar : e.target ∈ 𝓝 (e x) := by
      have h1 := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) x
      rwa [nhdsWithin_eq_nhds.2 hnhd] at h1
    have hcont : ContinuousAt (e.symm ∘ Ei) z := by
      refine ContinuousAt.comp ?_ hinv.continuousAt
      rw [hEiz]
      exact continuousAt_extChartAt_symm x
    have hval : (e.symm ∘ Ei) z = x := by
      rw [Function.comp_apply, hEiz, e.left_inv (mem_extChartAt_source x)]
    have hπn : ∀ᶠ w in 𝓝 z, π ((e.symm ∘ Ei) w) ∈ E.source := by
      refine (ContinuousAt.comp (g := π) ?_ hcont).preimage_mem_nhds
        ((isOpen_extChartAt_source y₀).mem_nhds ?_)
      · rw [hval]
        exact (hc.2.1 x (hΨd z hz).1).continuousAt
      · rw [Function.comp_apply, hval]
        exact hsrc z hz
    have heq : Ψ =ᶠ[𝓝[collarBox η] z] e.symm ∘ Ei := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hright, mem_nhdsWithin_of_mem_nhds hπn,
        self_mem_nhdsWithin] with w hw hwπ hwb
      simp only [Function.comp_apply, hF] at hw hwπ
      have h0 : d (e.symm (Ei w)) = w 0 := by
        simpa using congrArg (fun v : Plane => v 0) hw
      have h1 : σ * (E (π (e.symm (Ei w))) 1 - D.centre 1) = w 1 := by
        simpa using congrArg (fun v : Plane => v 1) hw
      refine hΨu _ (h0 ▸ hwb.1.2) w hwb h0.symm ?_
      rw [← h1]
      exact hback _ hwπ (hbij.mapsTo (show d _ ≤ 1 from h0 ▸ hwb.1.2)).1 (h1 ▸ hwb.2)
    refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ heq
      (by rw [hval])
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h2 : ContMDiffWithinAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ e.symm e.target (Ei z) := by
      rw [hEiz]
      exact contMDiffWithinAt_extChartAt_symm_target x (e.map_source (mem_extChartAt_source x))
    exact (h2.contMDiffAt (by rw [hEiz]; exact htar)).comp z hinv.contMDiffAt
  have hinjΨ : InjOn Ψ (collarBox η) := fun z hz z' hz' h => by
    rw [← hFΨ z hz, ← hFΨ z' hz', h]
  have hDΨ : ∀ z ∈ collarBox η, ∀ a : Plane,
      mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F (Ψ z) (drawDeriv Ψ (collarBox η) z a) = a := by
    intro z hz a
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, Plane) (collarBox η) z :=
      (uniqueDiffOn_convex (convex_collarBox η) (nonempty_interior_collarBox D.radius_pos)
        z hz).uniqueMDiffWithinAt
    have h1 := ((hFs _ (hΨd z hz).1 (hsrc z hz)).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt z
        ((hsmooth z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
    have h2 := ((hasFDerivWithinAt_id (𝕜 := ℝ) z (collarBox η)).hasMFDerivWithinAt
      ).congr_of_eventuallyEq (f₁ := F ∘ Ψ) (eventually_nhdsWithin_of_forall hFΨ) (hFΨ z hz)
    exact congrArg (fun L : Plane →L[ℝ] Plane => L a) (hu.eq h1 h2)
  have hdraw : IsDrawingMap Ψ (collarBox η) :=
    ⟨convex_collarBox η, nonempty_interior_collarBox D.radius_pos, hsmooth, hinjΨ,
      fun z hz a b h => by
        have h' := congrArg (mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F (Ψ z)) h
        exact (hDΨ z hz a).symm.trans (h'.trans (hDΨ z hz b))⟩
  obtain ⟨σ', hσ', hsign⟩ := hdraw.exists_sign o
  -- the sign, read in a half disc at the boundary point
  have hσ1 : σ' = 1 := by
    set K : Set Plane := closedBall D.centre η ∩ upper with hKdef
    have hKt : K ⊆ E.target := fun w hw => hco ▸ D.mem_target hw.1 hw.2
    have hcK : D.centre ∈ K := ⟨mem_closedBall_self D.radius_pos.le, hc0.ge⟩
    have hKc : Convex ℝ K := (convex_closedBall _ _).inter
      ((convex_Ici (0 : ℝ)).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap)
    have hKn : K ∈ 𝓝[range (𝓡∂ 2)] D.centre := by
      rw [Net.range_model]
      exact inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ D.radius_pos))
        self_mem_nhdsWithin
    have hKi : (interior K).Nonempty := by
      refine ⟨D.centre + !₂[η / 2, 0], mem_interior_iff_mem_nhds.2 (inter_mem ?_ ?_)⟩
      · refine closedBall_mem_nhds_of_mem ?_
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [abs_of_pos D.radius_pos, Real.sqrt_sq (half_pos D.radius_pos).le, D.radius_pos, hη]
      · refine mem_of_superset ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt
          |>.preimage_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) <
            (EuclideanSpace.proj (0 : Fin 2)) (D.centre + !₂[η / 2, 0]) from by
              simp [hc0, D.radius_pos, hη]))) fun w hw => ?_
        exact le_of_lt (show (0 : ℝ) < w 0 from hw)
    have hEs : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ E.symm K :=
      (contMDiffOn_extChartAt_symm y₀).mono hKt
    have hdraw₀ : IsDrawingMap E.symm K := by
      refine ⟨hKc, hKi, hEs, E.symm.injOn.mono hKt, fun w hw a b h => ?_⟩
      have hu : UniqueMDiffWithinAt 𝓘(ℝ, Plane) K w :=
        (uniqueDiffOn_convex hKc hKi w hw).uniqueMDiffWithinAt
      have h1 := (mdifferentiableAt_extChartAt (I := 𝓡∂ 2) (x := y₀) (by
        rw [← extChartAt_source (𝓡∂ 2)]; exact E.map_target (hKt hw))
        ).hasMFDerivAt.comp_hasMFDerivWithinAt w
          ((hEs w hw).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
      have h2 := ((hasFDerivWithinAt_id (𝕜 := ℝ) w K).hasMFDerivWithinAt).congr_of_eventuallyEq
        (f₁ := E ∘ E.symm) (eventually_nhdsWithin_of_forall fun v hv => E.right_inv (hKt hv))
        (E.right_inv (hKt hw))
      have he := hu.eq h1 h2
      have ha := congrArg (fun L : Plane →L[ℝ] Plane => L a) he
      have hb := congrArg (fun L : Plane →L[ℝ] Plane => L b) he
      exact ha.symm.trans ((congrArg _ h).trans hb)
    obtain ⟨σ₀, hσ₀, hsign₀⟩ := hdraw₀.exists_sign o
    -- at the centre the differential is the identity
    have hid : ∀ a : Plane, drawDeriv E.symm K D.centre a = a := fun a => by
      have h1 : mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) E.symm K D.centre =
          mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) E.symm (range (𝓡∂ 2)) D.centre := by
        refine ((mdifferentiableWithinAt_extChartAt_symm (hKt hcK)).hasMFDerivWithinAt.mono
          ?_).mfderivWithin (uniqueDiffOn_convex hKc hKi _ hcK).uniqueMDiffWithinAt
        rw [Net.range_model]
        exact inter_subset_right
      show mfderivWithin 𝓘(ℝ, Plane) (𝓡∂ 2) E.symm K D.centre a = a
      rw [h1, ← hEc, mfderivWithin_range_extChartAt_symm]
      rfl
    have hσ₀σ : σ₀ = σ := by
      obtain ⟨v, hv⟩ : ∃ v : TangentSpace (𝓡∂ 2) y₀, tangentCoord v = !₂[(0 : ℝ), σ] :=
        ⟨(!₂[(0 : ℝ), σ] : Plane), rfl⟩
      have hpos : IsBoundaryPositive o y₀ v := (hs v).2 (by rw [hv]; simp [hsσ])
      have h := hpos.2 (show TangentSpace (𝓡∂ 2) y₀ from (!₂[(1 : ℝ), 0] : Plane))
        (by simp [tangentCoord])
      have h' : IsPositivePair o (E.symm D.centre) (!₂[(1 : ℝ), 0] : Plane)
          (!₂[(0 : ℝ), σ] : Plane) := by
        have : E.symm D.centre = y₀ := by rw [← hEc]; exact E.left_inv (mem_extChartAt_source y₀)
        rw [this, ← hv]
        exact h
      have h'' := (hsign₀ D.centre hcK !₂[(1 : ℝ), 0] !₂[(0 : ℝ), σ]).1 (by
        rw [hid, hid]; exact h')
      rcases hσ₀ with rfl | rfl <;> rcases hσ with h3 | h3 <;> simp [h3, area] at h'' ⊢ <;>
        linarith
    -- near the centre
    set g : Plane → Plane := F ∘ E.symm with hg
    have hd0 : d y₀ = 0 := (hc.1.eq_zero_iff y₀).2 hy₀
    have hyc : E.symm D.centre = y₀ := by rw [← hEc]; exact E.left_inv (mem_extChartAt_source y₀)
    obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ∀ w ∈ K, dist w D.centre < ρ →
        d (E.symm w) < 1 ∧ π (E.symm w) ∈ E.source := by
      have h1 : ∀ᶠ y in 𝓝 y₀, d y < 1 ∧ π y ∈ E.source :=
        ((hc.1.contMDiff.continuous.continuousAt).eventually_lt continuousAt_const
          (by rw [hd0]; exact one_pos)).and
          ((hc.2.1 y₀ (by rw [hd0]; exact zero_le_one)).continuousAt.preimage_mem_nhds
            ((isOpen_extChartAt_source y₀).mem_nhds
              (by rw [hc.2.2.1 y₀ hy₀]; exact mem_extChartAt_source y₀)))
      have h2 := (hEs.continuousOn D.centre hcK).preimage_mem_nhdsWithin (hyc.symm ▸ h1)
      obtain ⟨ρ, hρ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h2
      exact ⟨ρ, hρ, fun w hw hd => hsub ⟨hd, hw⟩⟩
    set K' := K ∩ ball D.centre ρ with hK'
    have hK'c : Convex ℝ K' := hKc.inter (convex_ball _ _)
    have hgs : ContDiffOn ℝ ∞ g K' := fun w hw => by
      obtain ⟨h1, h2⟩ := hρK w hw.1 hw.2
      exact contMDiffWithinAt_iff_contDiffWithinAt.1
        ((hFs _ h1.le h2).comp_contMDiffWithinAt w ((hEs w hw.1).mono inter_subset_left))
    have hK'i : (interior K').Nonempty := by
      rw [hK', interior_inter, isOpen_ball.interior_eq]
      have hcl : D.centre ∈ closure (interior K) := by
        rw [hKc.closure_interior_eq_closure_of_nonempty_interior hKi]
        exact subset_closure hcK
      exact (mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hρ)).mono (by rw [inter_comm])
    have hK'u := uniqueDiffOn_convex hK'c hK'i
    have hcK' : D.centre ∈ K' := ⟨hcK, mem_ball_self hρ⟩
    set M : Plane → Plane →L[ℝ] Plane := fderivWithin ℝ g K' with hM
    set e₀ : Plane := EuclideanSpace.single 0 1
    set e₁ : Plane := EuclideanSpace.single 1 1
    have hMd : ∀ w ∈ K', ∀ a, M w a =
        mfderiv (𝓡∂ 2) 𝓘(ℝ, Plane) F (E.symm w) (drawDeriv E.symm K w a) := fun w hw a => by
      obtain ⟨h1, h2⟩ := hρK w hw.1 hw.2
      have h3 := ((hFs _ h1.le h2).mdifferentiableAt (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt
        w (((hdraw₀.hasMFDerivWithinAt hw.1)).mono (inter_subset_left : K' ⊆ K))
      have h4 := h3.mfderivWithin (hK'u w hw).uniqueMDiffWithinAt
      rw [mfderivWithin_eq_fderivWithin] at h4
      exact congrArg (fun L : Plane →L[ℝ] Plane => L a) h4
    have hline : ∀ u, D.centre + u • e₁ ∈ K' → g (D.centre + u • e₁) = !₂[0, σ * u] := by
      intro u hu
      have hb : E.symm (D.centre + u • e₁) ∈ (𝓡∂ 2).boundary X :=
        (hbd _ (E.map_target (hKt hu.1))).2 (by rw [E.right_inv (hKt hu.1)]; simp [hc0, e₁])
      simp only [hg, Function.comp_apply, hF, (hc.1.eq_zero_iff _).2 hb, hc.2.2.1 _ hb,
        E.right_inv (hKt hu.1)]
      ext i
      fin_cases i <;> simp [e₁]
    have hM1 : M D.centre e₁ = !₂[0, σ] := by
      have hev : ∀ᶠ u in 𝓝 (0 : ℝ), D.centre + u • e₁ ∈ K' := by
        have hcont : Continuous fun u : ℝ => D.centre + u • e₁ := by fun_prop
        filter_upwards [hcont.continuousAt.preimage_mem_nhds
            (ball_mem_nhds (D.centre + (0 : ℝ) • e₁) (lt_min hρ D.radius_pos))] with u hu
        have hu' : dist (D.centre + u • e₁) D.centre < min ρ η := by simpa using mem_ball.1 hu
        exact ⟨⟨mem_closedBall.2 (hu'.le.trans (min_le_right _ _)),
          show 0 ≤ (D.centre + u • e₁) 0 by simp [hc0, e₁]⟩, hu'.trans_le (min_le_left _ _)⟩
      have hl : HasDerivWithinAt (fun u : ℝ => D.centre + u • e₁) e₁
          {u | D.centre + u • e₁ ∈ K'} 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add D.centre).hasDerivWithinAt
          (s := {u | D.centre + u • e₁ ∈ K'})
      have hgd : HasFDerivWithinAt g (M D.centre) K' (D.centre + (0 : ℝ) • e₁) := by
        simpa using (hgs.differentiableOn (by simp) _ hcK').hasFDerivWithinAt
      have h1 := (hgd.comp_hasDerivWithinAt (0 : ℝ) hl fun u hu => hu).hasDerivAt hev
      have h2 : HasDerivAt (fun u : ℝ => (!₂[0, σ * u] : Plane)) !₂[0, σ] 0 := by
        rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
          hasFDerivWithinAt_euclidean]
        intro i
        fin_cases i
        · exact ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivAt.hasFDerivWithinAt).congr_fderiv
            (by ext; simp)
        · exact (((hasDerivAt_id (0 : ℝ)).const_mul σ).hasFDerivAt.hasFDerivWithinAt).congr_fderiv
            (by ext; simp)
      exact h1.unique (h2.congr_of_eventuallyEq (hev.mono fun u hu => hline u hu))
    have hM0 : 0 < (M D.centre e₀) 0 := by
      rw [hMd _ hcK', hid]
      have hF' := ((hFs _ (hρK _ hcK (by simpa using hρ)).1.le
        (hρK _ hcK (by simpa using hρ)).2).mdifferentiableAt (by simp)).hasMFDerivAt
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.hasMFDerivAt.comp
        (E.symm D.centre) hF').mfderiv
      have h2 := Manifold.HalfSpace.mfderiv_pos_of_coord_pos hc.1.contMDiff hc.1.nonneg
        (fun y hy => (hc.1.eq_zero_iff y).2 hy) hy₀ (hc.1.mfderiv_ne_zero y₀ hy₀) e₀
        (by simp [e₀])
      have h3 : (fun y => (F y) 0) = d := by funext y; simp [hF]
      have h4 := congrArg (fun L => L e₀) h1
      simp only [Function.comp_def] at h4
      rw [show (fun y => (EuclideanSpace.proj (0 : Fin 2)) (F y)) = d from h3] at h4
      refine lt_of_lt_of_eq ?_ h4
      rw [hyc]
      exact h2
    have hcontP : ContinuousWithinAt (fun w => area (M w e₀) (M w e₁)) K' D.centre := by
      have hc' : ∀ (a : Plane) (i : Fin 2), ContinuousWithinAt (fun w => M w a i) K' D.centre :=
        fun a i => ((EuclideanSpace.proj i : Plane →L[ℝ] ℝ).continuous.comp_continuousOn
          ((hgs.continuousOn_fderivWithin hK'u (by simp)).clm_apply continuousOn_const)) _ hcK'
      exact ((hc' _ 0).mul (hc' _ 1)).sub ((hc' _ 1).mul (hc' _ 0))
    have hP0 : 0 < σ * area (M D.centre e₀) (M D.centre e₁) := by
      rw [hM1]
      simp only [area, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
      nlinarith [hσσ]
    -- a point of the box near the centre
    have hgc : g D.centre = 0 := by
      have := hline 0 (by simpa using hcK')
      rw [zero_smul, add_zero, mul_zero] at this
      rw [this]
      ext i
      fin_cases i <;> simp
    obtain ⟨w, hw0, hwK, hwP, hwu⟩ : ∃ w : Plane, 0 < w 0 ∧ w ∈ K' ∧
        0 < σ * area (M w e₀) (M w e₁) ∧ g w 1 ∈ Ioo (-η) η := by
      have h1 : ∀ᶠ w in 𝓝[K'] D.centre,
          0 < σ * area (M w e₀) (M w e₁) ∧ g w 1 ∈ Ioo (-η) η :=
        ((continuousWithinAt_const.mul hcontP).eventually (lt_mem_nhds hP0)).and
          (((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous.continuousAt.comp_continuousWithinAt
            (hgs.continuousOn _ hcK')).preimage_mem_nhdsWithin
              (isOpen_Ioo.mem_nhds (by simp [hgc, D.radius_pos, hη])))
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 h1
      set m := min (δ / 2) (min (ρ / 2) (η / 2))
      have hm : 0 < m := lt_min (by linarith) (lt_min (by linarith) (half_pos D.radius_pos))
      have hd : dist (D.centre + m • e₀) D.centre = m := by
        simp [e₀, norm_smul, abs_of_pos hm]
      have hmK : D.centre + m • e₀ ∈ K' := by
        refine ⟨⟨mem_closedBall.2 ?_, show 0 ≤ (D.centre + m • e₀) 0 by simp [hc0, e₀, hm.le]⟩,
          mem_ball.2 ?_⟩
        · rw [hd]; linarith [(min_le_right (δ / 2) _).trans (min_le_right (ρ / 2) (η / 2))]
        · rw [hd]; linarith [(min_le_right (δ / 2) _).trans (min_le_left (ρ / 2) (η / 2))]
      have hmw : D.centre + m • e₀ ∈ ball D.centre δ ∩ K' :=
        ⟨mem_ball.2 (by rw [hd]; linarith [min_le_left (δ / 2) (min (ρ / 2) (η / 2))]), hmK⟩
      exact ⟨_, by simp [hc0, e₀, hm], hmK, (hsub hmw).1, (hsub hmw).2⟩
    set x := E.symm w with hx
    obtain ⟨hxd, hxπ⟩ := hρK w hwK.1 hwK.2
    have hx0 : 0 < d x := lt_of_le_of_ne (hc.1.nonneg x) fun e => hw0.ne' (by
      have := (hbd x (E.map_target (hKt hwK.1))).1 ((hc.1.eq_zero_iff x).1 e.symm)
      rwa [E.right_inv (hKt hwK.1)] at this)
    have hz : g w ∈ collarBox η := by
      refine ⟨?_, hwu⟩
      simp only [hg, hF, Function.comp_apply, ← hx, Matrix.cons_val_zero]
      exact ⟨hx0, hxd.le⟩
    have hzx : Ψ (g w) = x := by
      refine hΨu x hxd.le _ hz (by simp [hg, hF, ← hx]) ?_
      have h1 : g w 1 = σ * (E (π x) 1 - D.centre 1) := by simp [hg, hF, ← hx]
      rw [h1]
      exact hback _ hxπ (hbij.mapsTo hxd.le).1 (h1 ▸ hwu)
    have hΨM : ∀ a, drawDeriv Ψ (collarBox η) (g w) (M w a) = drawDeriv E.symm K w a := by
      intro a
      apply hFd x hxd.le hx0 hxπ
      have := hDΨ (g w) hz (M w a)
      rw [hzx] at this
      exact this.trans (hMd w hwK a)
    have hne : 0 < σ * area e₀ e₁ ∨ 0 < σ * area e₁ e₀ := by
      rcases hσ with h | h <;> simp [h, area, e₀, e₁]
    have key : ∀ a b, 0 < σ * area a b → 0 < σ' * area (M w a) (M w b) := fun a b hab => by
      have h := (hsign₀ w hwK.1 a b).2 (hσ₀σ ▸ hab)
      rw [← hΨM a, ← hΨM b, show E.symm w = Ψ (g w) from hzx.symm] at h
      exact (hsign _ hz _ _).1 h
    rcases hσ' with h | h
    · exact h
    exfalso
    rcases hne with hab | hab
    · have h3 := key e₀ e₁ hab
      rw [h] at h3
      have : σ = 1 := by
        rcases hσ with h4 | h4
        · exact h4
        · simp [h4, area, e₀, e₁] at hab
          linarith
      rw [this] at hwP
      linarith
    · have h3 := key e₁ e₀ hab
      rw [h] at h3
      have : σ = -1 := by
        rcases hσ with h4 | h4
        · simp [h4, area, e₀, e₁] at hab
          linarith
        · exact h4
      rw [this] at hwP
      simp only [area] at h3 hwP
      linarith
  refine ⟨η, Ψ, D.radius_pos, hdraw, fun z hz a b => by rw [hsign z hz, hσ1, one_mul],
    fun z hz => (hΨe z hz).1, fun z hz h => by rw [(hΨe z hz).2, h, hβ0], fun z hz v hv => ?_, fun z hz => ?_, ?_⟩
  · rw [(hΨe z hz).2, (hβs _ hz.2).2.1, hEc]
    have hv1 : 0 < σ * tangentCoord v 1 := by
      have h := ((hs v).1 hv).2
      have h' : 0 < (s * σ) * (σ * tangentCoord v 1) := by
        rw [show (s * σ) * (σ * tangentCoord v 1) = σ * σ * (s * tangentCoord v 1) by ring, hσσ,
          one_mul]
        exact h
      exact pos_of_mul_pos_right h' hsσ.le
    constructor <;> intro hz1 <;> simp <;> nlinarith
  · rw [(hΨe z hz).2, (hβs _ hz.2).2.1, hEc]
    rcases hσ with h | h <;> simp [h]
  · have h1 : ∀ᶠ y in 𝓝 y₀, y ∈ E.source ∧ σ * (E y 1 - D.centre 1) ∈ Ioo (-η) η := by
      refine (show ∀ᶠ y in 𝓝 y₀, y ∈ E.source from
        (isOpen_extChartAt_source y₀).mem_nhds (mem_extChartAt_source y₀)).and ?_
      refine ((continuousAt_const.mul (((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ
        ).continuous.continuousAt.comp (continuousAt_extChartAt y₀)).sub
          continuousAt_const))).preimage_mem_nhds (isOpen_Ioo.mem_nhds ?_)
      show σ * (E y₀ 1 - D.centre 1) ∈ Ioo (-η) η
      rw [hEc]
      simp [D.radius_pos, hη]
    filter_upwards [h1] with y hy x hx0 hx1 hxy
    refine ⟨σ * (E y 1 - D.centre 1), hy.2, (hΨu x hx1 _ ⟨⟨by simpa using hx0, by simpa using hx1⟩,
      by simpa using hy.2⟩ (by simp) ?_).symm, fun e => by rw [e, hEc]; simp⟩
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hxy]
    exact hback y hy.1 (hxy ▸ (hbij.mapsTo hx1).1) hy.2

end DefectTQFT.FRS

end
