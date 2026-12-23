/-
Positive coordinates of a symplectisation along a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.NormalMap
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Official
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity
import Canon.Lemmas.FloerApplications.Taubes.Frames.Punctures
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LiouvilleExists

/-!
# Positive coordinates along a holomorphic curve

The coordinates along a holomorphic curve in a chart of the symplectisation of a contact manifold
are coordinates of the symplectisation itself.  They keep the orientation, since they are complex on
the curve and complex lines meet positively.

## Main definitions

* `EmbeddedContact.chartPoint x₀ y`: the point with the coordinates `y` in the chart at `x₀`.

## Main results

* `EmbeddedContact.continuousAt_volume`: the volume of vectors depends on them continuously.
* `EmbeddedContact.IsNormalMap.exists_openPartialHomeomorph`: the coordinates.
-/

open Complex Filter Manifold3 Set Topology
open FarFloer.Taubes (structureInChart structureInChart_self complexStructure)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {y : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- The point of `ℝ × M` with the coordinates `y` in the chart at `x₀`. -/
def chartPoint (x₀ : M) (y : ℝ × EuclideanSpace ℝ (Fin 3)) : ℝ × M :=
  (y.1, (extChartAt (𝓡 3) x₀).symm y.2)

/-- The differential of the inverse chart at `x₀` at the point `y`. -/
def chartPointDeriv (x₀ : M) (y : ℝ × EuclideanSpace ℝ (Fin 3)) :
    ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    (tangentCoordChange (𝓡 3) x₀ (chartPoint x₀ y).2 (chartPoint x₀ y).2)

theorem hasMFDerivAt_chartPoint (hy : y.2 ∈ (extChartAt (𝓡 3) x₀).target) :
    HasMFDerivAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (chartPoint x₀) y
      (chartPointDeriv x₀ y) := by
  have h1 : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm y.2 := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 3) hy
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have h2 := Manifold.mfderiv_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
    ((extChartAt (𝓡 3) x₀).map_target hy)
  rw [(extChartAt (𝓡 3) x₀).right_inv hy] at h2
  refine ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).hasMFDerivAt.prodMk (h1.hasMFDerivAt.comp y
    (f := Prod.snd) (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).hasMFDerivAt)).congr_mfderiv ?_
  refine ContinuousLinearMap.ext fun w => Prod.ext rfl ?_
  exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => L w.2) h2

/-- At the centre of the chart the differential is the identity. -/
theorem chartPointDeriv_self (hy : y.2 = extChartAt (𝓡 3) x₀ x₀)
    (w : ℝ × EuclideanSpace ℝ (Fin 3)) : chartPointDeriv x₀ y w = w := by
  have h1 : (chartPoint x₀ y).2 = x₀ := by rw [chartPoint, hy, extChartAt_to_inv]
  refine Prod.ext rfl ?_
  change tangentCoordChange (𝓡 3) x₀ (chartPoint x₀ y).2 (chartPoint x₀ y).2 w.2 = w.2
  rw [h1]
  exact tangentCoordChange_self (mem_extChartAt_source x₀)

/-- **The volume of four vectors** in a chart depends on them continuously. -/
theorem continuousAt_volume (hα : IsContactForm o α) {X : Type*} [TopologicalSpace X]
    {y : X → ℝ × EuclideanSpace ℝ (Fin 3)} {w : Fin 4 → X → ℝ × EuclideanSpace ℝ (Fin 3)} {x : X}
    (hy : ContinuousAt y x) (hw : ∀ i, ContinuousAt (w i) x)
    (hx : (y x).2 ∈ (extChartAt (𝓡 3) x₀).target) :
    ContinuousAt (fun x => volume α (chartPoint x₀ (y x)).2
      fun i => chartPointDeriv x₀ (y x) (w i x)) x := by
  let η : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ :=
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α)
  have hη : Manifold.IsSmoothForm (𝓡 3) η := hα.1.wedgeOne _ hα.1.extDeriv
  have h1 : ContinuousAt (fun x => Manifold.formInChartB (𝓡 3) x₀ η (y x).2) x :=
    ((hη x₀).continuousOn.continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hx)).comp
      (f := fun x => (y x).2) hy.snd
  have h2 (i : Fin 4) : ContinuousAt (fun x => (-1 : ℝ) ^ (i : ℕ) * (w i x).1 *
      Manifold.formInChartB (𝓡 3) x₀ η (y x).2 fun j => (w (i.succAbove j) x).2) x :=
    (continuousAt_const.mul (hw i).fst).mul (h1.eval (continuousAt_pi.2 fun j => (hw _).snd))
  exact tendsto_finsetSum _ fun i _ => h2 i

/-- **Positive coordinates** of the symplectisation along a holomorphic curve. -/
theorem IsNormalMap.exists_openPartialHomeomorph (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) {Φ : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3)} {b : ℂ}
    (hΦ : IsNormalMap (fun y => structureInChart α J x₀ y.2) Φ b)
    (h0 : (Φ (b, 0)).2 = extChartAt (𝓡 3) x₀ x₀) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × M) (ℂ × ℂ), (b, 0) ∈ Θ.target ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ × ℂ) ∞ Θ Θ.source ∧
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Θ.symm Θ.target ∧
      (∀ q ∈ Θ.target, 0 < volume α (Θ.symm q).2 (fun i =>
        (show ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Θ.symm q)
            (![(1, 0), (I, 0), (0, 1), (0, I)] i))) ∧
      ∀ q ∈ Θ.target, (Φ q).2 ∈ (extChartAt (𝓡 3) x₀).target ∧ Θ.symm q = chartPoint x₀ (Φ q) := by
  let e : Fin 4 → ℂ × ℂ := ![(1, 0), (I, 0), (0, 1), (0, I)]
  let Λ (q : ℂ × ℂ) : ℝ × M := chartPoint x₀ (Φ q)
  have hc := hΦ.eventually_contDiffAt.self_of_nhds
  have ht : ∀ᶠ q in 𝓝 (b, (0 : ℂ)), (Φ q).2 ∈ (extChartAt (𝓡 3) x₀).target :=
    hc.continuousAt.snd.eventually_mem ((isOpen_extChartAt_target x₀).mem_nhds
      (h0 ▸ mem_extChartAt_target x₀))
  have hd {q : ℂ × ℂ} (h1 : ContDiffAt ℝ ∞ Φ q) (h2 : (Φ q).2 ∈ (extChartAt (𝓡 3) x₀).target) :
      HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Λ q
        ((chartPointDeriv x₀ (Φ q)).comp (fderiv ℝ Φ q)) :=
    (hasMFDerivAt_chartPoint h2).comp q (h1.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
  obtain ⟨e₀, he₀⟩ := hΦ.isInvertible
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Λ (b, 0) := by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hΦ.eventually_contDiffAt, ht] with q h1 h2
      exact h1.fst.contMDiffAt.prodMk (((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds h2)).comp q h1.snd.contMDiffAt)
    · have h1 : ((chartPointDeriv x₀ (Φ (b, 0))).comp (fderiv ℝ Φ (b, 0)) : ℂ × ℂ → _) = e₀ :=
        funext fun v => (chartPointDeriv_self h0 _).trans (DFunLike.congr_fun he₀ v).symm
      rw [(hd hc ht.self_of_nhds).mfderiv]
      exact h1 ▸ e₀.bijective
  obtain ⟨Φd, hb, hΦd⟩ := hloc
  have hpos : ∀ᶠ q in 𝓝 (b, (0 : ℂ)), 0 < volume α (Λ q).2 fun i =>
      chartPointDeriv x₀ (Φ q) (fderiv ℝ Φ q (e i)) := by
    refine (continuousAt_volume hα hc.continuousAt (fun i => (hc.fderiv_right (m := 0)
      (by simp)).continuousAt.clm_apply continuousAt_const) ht.self_of_nhds).eventually_const_lt ?_
    have h1 (v : ℂ × ℂ) : complexStructure α J x₀ (e₀ v) = e₀ (I • v) := by
      have h2 := hΦ.apply_fderiv.self_of_nhds v
      rw [← he₀, h0] at h2
      exact (structureInChart_self x₀ _).symm.trans h2
    have h2 : (fun i => chartPointDeriv x₀ (Φ (b, 0)) (fderiv ℝ Φ (b, 0) (e i))) =
        ![e₀ (1, 0), complexStructure α J x₀ (e₀ (1, 0)), e₀ (0, 1),
          complexStructure α J x₀ (e₀ (0, 1))] := by
      funext i
      rw [chartPointDeriv_self h0, ← he₀, h1, h1]
      fin_cases i <;> simp [e]
    dsimp only
    rw [h2, chartPoint, h0, extChartAt_to_inv]
    refine (isTamedStructure_complexStructure hα hJ).volume_pos x₀ (fun h => ?_) fun r s h => ?_
    · simpa using e₀.injective (h.trans (map_zero e₀).symm)
    · rw [h1, ← map_smul, ← map_smul, ← map_add] at h
      simpa using congrArg Prod.snd (e₀.injective h)
  obtain ⟨S, hS, hSo, hbS⟩ := eventually_nhds_iff.1 ((hΦ.eventually_contDiffAt.and ht).and hpos)
  refine ⟨(Φd.toOpenPartialHomeomorph.restrOpen S hSo).symm, ⟨hb, hbS⟩,
    Φd.contMDiffOn_invFun.mono fun _ h => h.1, Φd.contMDiffOn_toFun.mono fun _ h => h.1,
    fun q h => ?_, fun q h => ⟨(hS q h.2).1.2, (hΦd h.1).symm⟩⟩
  have h1 := (hΦd.symm.eventuallyEq_of_mem (Φd.open_source.mem_nhds h.1)).mfderiv_eq
    (I := 𝓘(ℝ, ℂ × ℂ)) (I' := 𝓘(ℝ, ℝ).prod (𝓡 3))
  rw [(hd (hS q h.2).1.1 (hS q h.2).1.2).mfderiv] at h1
  exact (hS q h.2).2.trans_eq (congrArg₂ (volume α) (congrArg Prod.snd (hΦd h.1)) (funext fun i =>
    (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L (e i)) h1).symm))

end EmbeddedContact
