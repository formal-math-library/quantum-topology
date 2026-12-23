/-
The two standard zeros of the bent field, and fields lifted smoothly from a chart.
-/
import Canon.Bridge.Proofs.Sutured.Moves.BendModel
import Canon.Lemmas.Manifold.InteriorFlatChart
import Canon.Sutured.Diagram

/-!
# The zeros of the bent field

In the coordinates `(w + 10, (u ∓ 1) / (u ± 1), v)` the field of the model is linear near
`(± 1, 0, 0)`, so a field that reads as `birthField` in a chart has standard zeros of index one
and two at the two points.

## Main results

* `Sutured.Moves.contMDiffOn_flatLift_comp`: a smooth field of the chart lifts to a smooth field;
* `Sutured.Moves.hasStandardZero_axisPoint`: the standard zeros.
-/

open Set Metric Filter Function Canon Canon.BirthModel Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured.Moves

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A smooth field of the chart lifts to a smooth field on its domain. -/
theorem contMDiffOn_flatLift_comp (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞)
    {W : Space → Space} (hW : ContDiff ℝ ∞ W) :
    ContMDiffOn (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun q => (⟨q, flatLift Φ q (W (Φ q))⟩ : TangentBundle (𝓡∂ 3) M)) Φ.source := by
  have h1 : ContMDiffOn (𝓡 3).tangent (𝓡∂ 3).tangent ∞
      (tangentMapWithin (𝓡 3) (𝓡∂ 3) Φ.symm Φ.target) (Bundle.TotalSpace.proj ⁻¹' Φ.target) :=
    Φ.symm.contMDiffOn.contMDiffOn_tangentMapWithin le_rfl Φ.open_target.uniqueMDiffOn
  have h2 : ContMDiffOn (𝓡∂ 3) (𝓡 3).tangent ∞
      (fun q => (⟨Φ q, W (Φ q)⟩ : TangentBundle (𝓡 3) Space)) Φ.source := by
    have hsym : ContMDiff (𝓡 3).tangent (𝓡 3).tangent ∞
        ((tangentBundleModelSpaceHomeomorph (𝓡 3)).symm) :=
      contMDiff_tangentBundleModelSpaceHomeomorph_symm
    have hpair := Φ.contMDiffOn.prodMk (hW.contMDiff.comp_contMDiffOn Φ.contMDiffOn)
    rw [chartedSpaceSelf_prod] at hpair
    exact hsym.comp_contMDiffOn hpair
  refine (h1.comp h2 fun q hq => Φ.map_source' hq).congr fun q hq => ?_
  simp only [comp_apply]
  rw [tangentMapWithin_eq_tangentMap
    (p := (⟨Φ q, W (Φ q)⟩ : TangentBundle (𝓡 3) Space))
    (Φ.open_target.uniqueMDiffWithinAt (Φ.map_source' hq))
    (Φ.symm.mdifferentiableAt (by simp) (Φ.map_source' hq))]
  refine Bundle.TotalSpace.ext (Φ.left_inv' hq).symm (heq_of_eq ?_)
  show (mfderiv (𝓡∂ 3) (𝓡 3) Φ q).inverse (W (Φ q)) =
    mfderiv (𝓡 3) (𝓡∂ 3) Φ.symm (Φ q) (W (Φ q))
  exact (congrArg _ (mfderiv_flat_symm hq (W (Φ q)))).symm.trans
    ((isInvertible_mfderiv_flat hq).inverse_apply_self _)

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- Coordinates in which the field of the model is linear near one of its zeros. -/
theorem exists_zeroCoordinates {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    ∃ Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Space Space ∞, axisPoint ε ∈ Ψ.source ∧
      (∀ z ∈ Ψ.source, ‖z‖ < 32) ∧ (∀ y ∈ Ψ.target, 0 < y 0) ∧
      ∀ z ∈ Ψ.source, (fderiv ℝ Ψ z (birthField z) : Space) =
        !₂[-(Ψ z 0 - Ψ (axisPoint ε) 0), ε * (Ψ z 1 - Ψ (axisPoint ε) 1),
          Ψ z 2 - Ψ (axisPoint ε) 2] := by
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hden : ∀ {u : ℝ}, |u - ε| < 1 / 2 → u + ε ≠ 0 := fun {u} hu h => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hu
    rcases hε with rfl | rfl <;> linarith
  have hproj : ∀ i : Fin 3, Continuous fun z : Space => z i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous
  have hprojd : ∀ i : Fin 3, ContDiff ℝ ∞ fun z : Space => z i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  set G : Space → Space := fun z => !₂[z 2 + 10, (z 0 - ε) / (z 0 + ε), z 1]
  set G' : Space → Space := fun y => !₂[ε * (1 + y 1) / (1 - y 1), y 2, y 0 - 10]
  set T : Set Space := {y | y 1 < 1} ∩
    (fun y : Space => ε * (1 + y 1) / (1 - y 1)) ⁻¹' ball ε (1 / 2) ∩
      {y | |y 0 - 10| < 5 ∧ |y 2| < 5}
  set S : Set Space := {z | |z 0 - ε| < 1 / 2 ∧ |z 2| < 5 ∧ |z 1| < 5}
  have hT : IsOpen T := by
    refine IsOpen.inter (ContinuousOn.isOpen_inter_preimage (fun y hy => ?_)
      (isOpen_lt (hproj 1) continuous_const) isOpen_ball) ?_
    · exact ((continuous_const.mul (continuous_const.add (hproj 1))).continuousAt.div
        (continuous_const.sub (hproj 1)).continuousAt
          (sub_ne_zero.2 (ne_of_gt hy))).continuousWithinAt
    · exact (isOpen_lt ((hproj 0).sub continuous_const).abs continuous_const).inter
        (isOpen_lt (hproj 2).abs continuous_const)
  have hS : IsOpen S :=
    (isOpen_lt ((hproj 0).sub continuous_const).abs continuous_const).inter
      ((isOpen_lt (hproj 2).abs continuous_const).inter
        (isOpen_lt (hproj 1).abs continuous_const))
  have hxi : ∀ z ∈ S, (z 0 - ε) / (z 0 + ε) < 1 := fun z hz => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hz.1
    rcases hε with rfl | rfl
    · rw [div_lt_one (by linarith)]; linarith
    · rw [div_lt_one_of_neg (by linarith)]; linarith
  have hinv : ∀ z ∈ S, ε * (1 + (z 0 - ε) / (z 0 + ε)) / (1 - (z 0 - ε) / (z 0 + ε)) = z 0 :=
    fun z hz => by
      have hd := hden hz.1
      rw [one_add_div hd, one_sub_div hd, div_eq_iff (div_ne_zero
        (by rw [add_sub_sub_cancel, ← two_mul]; exact mul_ne_zero two_ne_zero hεne) hd)]
      field_simp
      ring
  let Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Space Space ∞ :=
    { toFun := G
      invFun := G'
      source := S
      target := T
      map_source' := fun z hz => by
        refine ⟨⟨by simpa [G] using hxi z hz, ?_⟩, by simpa [G] using hz.2.1,
          by simpa [G] using hz.2.2⟩
        simpa [G, hinv z hz, Real.dist_eq] using hz.1
      map_target' := fun y hy => by
        obtain ⟨⟨-, hb⟩, h0, h2⟩ := hy
        exact ⟨by simpa [G', Real.dist_eq] using hb, by simpa [G'] using h0,
          by simpa [G'] using h2⟩
      left_inv' := fun z hz => by
        ext i
        fin_cases i <;> simp [G, G', hinv z hz]
      right_inv' := fun y hy => by
        have h1 : y 1 < 1 := hy.1.1
        have hd : 1 - y 1 ≠ 0 := by linarith
        ext i
        fin_cases i <;> simp [G, G']
        rw [div_sub' hd, div_add' _ _ _ hd, div_div_div_cancel_right₀ hd,
          div_eq_iff (by intro h; apply hεne; linarith)]
        ring
      open_source := hS
      open_target := hT
      contMDiffOn_toFun := fun z hz => by
        refine (ContMDiffAt.contMDiffWithinAt ?_)
        rw [contMDiffAt_iff_contDiffAt]
        refine contDiffAt_piLp' 2 fun i => ?_
        fin_cases i
        · simpa [G] using ((hprojd 2).add contDiff_const).contDiffAt
        · simpa [G, Pi.div_def] using ((hprojd 0).sub contDiff_const).contDiffAt.div
            ((hprojd 0).add contDiff_const).contDiffAt (hden hz.1)
        · simpa [G] using (hprojd 1).contDiffAt
      contMDiffOn_invFun := fun y hy => by
        refine (ContMDiffAt.contMDiffWithinAt ?_)
        rw [contMDiffAt_iff_contDiffAt]
        refine contDiffAt_piLp' 2 fun i => ?_
        fin_cases i
        · simpa [G', Pi.div_def] using (contDiff_const.mul
            (contDiff_const.add (hprojd 1))).contDiffAt.div
            (contDiff_const.sub (hprojd 1)).contDiffAt (sub_ne_zero.2 (ne_of_gt hy.1.1))
        · simpa [G'] using (hprojd 2).contDiffAt
        · simpa [G'] using ((hprojd 0).sub contDiff_const).contDiffAt }
  refine ⟨Ψ, ⟨by simp [axisPoint], by simp [axisPoint], by simp [axisPoint]⟩, fun z hz => ?_,
    fun y hy => by linarith [(abs_lt.1 hy.2.1).1], fun z hz => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hz
    obtain ⟨a1, b1⟩ := abs_lt.1 h1
    obtain ⟨a2, b2⟩ := abs_lt.1 h2
    obtain ⟨a3, b3⟩ := abs_lt.1 h3
    have hu : z 0 ^ 2 ≤ 4 := by rcases hε with rfl | rfl <;> nlinarith
    nlinarith [norm_sq_eq_sum z, norm_nonneg z]
  show fderiv ℝ G z (birthField z) = !₂[-(G z 0 - G (axisPoint ε) 0),
    ε * (G z 1 - G (axisPoint ε) 1), G z 2 - G (axisPoint ε) 2]
  have hline : HasDerivAt (fun s : ℝ => z + s • birthField z) (birthField z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (birthField z)).const_add z
  have hG : DifferentiableAt ℝ G z :=
    (contMDiffAt_iff_contDiffAt.1 (Ψ.contMDiffOn.contMDiffAt (hS.mem_nhds hz))).differentiableAt
      (by simp)
  refine (hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).unique ?_
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt 0
    (f := fun s i => G (z + s • birthField z) i) (hasDerivAt_pi.2 fun i => ?_)
  have hl : ∀ i, HasDerivAt (fun s : ℝ => (z + s • birthField z) i) (birthField z i) 0 :=
    fun i => (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hline
  fin_cases i
  · refine (((hl 2).add_const 10).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [G])
    simp [G, axisPoint, birthField]
  · refine ((((hl 0).sub_const ε).div ((hl 0).add_const ε)
      (by simpa using hden hz.1)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [G])
    have hd := hden hz.1
    simp [G, axisPoint, birthField]
    rcases hε with rfl | rfl <;> field_simp <;> ring
  · refine ((hl 1).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [G])
    simp [G, axisPoint, birthField]

/-- A field that reads as that of the model has standard zeros of index one and two at the images
of `(1, 0, 0)` and `(-1, 0, 0)`. -/
theorem hasStandardZero_axisPoint (Φ : PartialDiffeomorph (𝓡∂ 3) (𝓡 3) M Space ∞)
    {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hball : closedBall (0 : Space) 32 ⊆ Φ.target)
    (hread : ∀ z : Space, ‖z‖ < 32 → flatRead Φ w z = birthField z) {ε : ℝ} {k : ℕ}
    (hk : ε = 1 ∧ k = 1 ∨ ε = -1 ∧ k = 2) :
    HasStandardZero w (Φ.symm (axisPoint ε)) k := by
  obtain ⟨Ψ, hp, hn, hpos, hlin⟩ := exists_zeroCoordinates (ε := ε)
    (hk.elim (fun h => .inl h.1) fun h => .inr h.1)
  have hpt : axisPoint ε ∈ Φ.target := hball (mem_closedBall_zero_iff.2 (hn _ hp).le)
  obtain ⟨e, he, hes, hea, -, -⟩ :=
    exists_mem_maximalAtlas_of_flat (Φ.trans Ψ) fun y hy => hpos y hy.1
  have hep : Φ.symm (axisPoint ε) ∈ e.source := by
    rw [hes]
    refine ⟨Φ.map_target' hpt, ?_⟩
    show Φ (Φ.symm (axisPoint ε)) ∈ Ψ.source
    rwa [show Φ (Φ.symm (axisPoint ε)) = axisPoint ε from Φ.right_inv' hpt]
  refine ⟨isInteriorPoint_of_mem_flat_source (Φ.map_target' hpt), e, he, hep, fun q hq => ?_⟩
  have hq' := hes ▸ hq
  obtain ⟨hqs, hqΨ⟩ : q ∈ Φ.source ∧ Φ q ∈ Ψ.source := hq'
  have hev : (fun r => (e r).1) =ᶠ[𝓝 q] Ψ ∘ Φ := by
    filter_upwards [e.open_source.mem_nhds hq] with r hr using hea r hr
  have e1 : (show Space from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, Space) (fun r => (e r).1) q (w q)) =
      fderiv ℝ Ψ (Φ q) (birthField (Φ q)) := by
    rw [hev.mfderiv_eq, mfderiv_comp q (Ψ.mdifferentiableAt (by simp) hqΨ)
      (Φ.mdifferentiableAt (by simp) hqs)]
    show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, Space) Ψ (Φ q) (mfderiv (𝓡∂ 3) (𝓡 3) Φ q (w q)) = _
    rw [← flatRead_apply w hqs, hread _ (hn _ hqΨ), mfderiv_eq_fderiv]
    rfl
  have hv : ∀ r ∈ e.source, (e r).1 = Ψ (Φ r) := hea
  refine e1.trans ?_
  rw [hlin _ hqΨ, hv q hq, hv _ hep,
    show Φ (Φ.symm (axisPoint ε)) = axisPoint ε from Φ.right_inv' hpt]
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · ext i
    fin_cases i <;> simp

end Sutured.Moves

end
