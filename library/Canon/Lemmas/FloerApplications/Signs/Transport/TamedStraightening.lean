/-
Straightenings of the tori pass to every tamed path.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberJoining
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Representatives
import Canon.Lemmas.FloerAnalysis.REG.TorusChart.Tori

/-!
# Straightenings for tamed paths

Whether coordinates straighten a torus depends on the torus, up to the bound that makes it
uniformly totally real for the path.  A form that tames the path at a point and vanishes on the
tangent vectors of the torus gives this bound near the point, so the coordinates that straighten
the torus for one path give, made smaller, a straightening for every tamed path.

## Main results

* `FarFloer.Signs.exists_straightening_of_tamed`: straightenings pass to tamed paths.
* `FarFloer.Signs.isStraightJoining_of_tamed`: a tamed path is a straight joining.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.PathCoefficients FloerAnalysis
open FloerAnalysis.TorusChart

noncomputable section

namespace FarFloer.Signs

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {J J₀ : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- In straightened coordinates the kernel of the projection consists of tangent vectors of the
torus. -/
theorem fderiv_mem_tangentVectors {T : Set X} {x : X}
    {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
    (hG : IsStraightening J₀ x T (coordIm d) G) {v : Fin d → ℂ} (hv : coordIm d v = 0) :
    fderiv ℝ G 0 v ∈ tangentVectors T x := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 G.open_source 0 hG.mem
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ > (0 : ℝ), δ * ‖v‖ < ε :=
    ⟨ε / (2 * (‖v‖ + 1)), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]⟩
  set f : ℝ → ℝ := fun t => δ * Real.sin (δ⁻¹ * t) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hfd : HasDerivAt f 1 0 := by
    have h1 := ((Real.hasDerivAt_sin (δ⁻¹ * 0)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).const_mul δ⁻¹)).const_mul δ
    simpa [hf, Function.comp_def, hδ.ne'] using h1
  have hmem : ∀ t, f t • v ∈ G.source := fun t => hball (by
    rw [mem_ball_zero_iff, norm_smul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) hδv
    rw [Real.norm_eq_abs, hf, abs_mul, abs_of_pos hδ]
    exact mul_le_of_le_one_right hδ.le (Real.abs_sin_le_one _))
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) x with he
  set γ : ℝ → Fin d → ℂ := fun t => G (f t • v)
  have hγmem : ∀ t, γ t ∈ e.target := fun t => hG.target_subset (G.map_source (hmem t))
  have hγ : ContDiff ℝ ∞ γ := contDiffOn_univ.1 (hG.contDiffOn.comp
    (((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).smul
      contDiff_const).contDiffOn) fun t _ => hmem t)
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ fun t => e.symm (γ t) :=
    (contMDiffOn_extChartAt_symm (n := ∞) x).comp_contMDiff hγ.contMDiff hγmem
  have hc0 : e.symm (γ 0) = x := by
    rw [show γ 0 = e x by simp [γ, hf0, hG.apply_zero, he]]
    exact e.left_inv (mem_extChartAt_source x)
  refine ⟨fun t => e.symm (γ t), hc, ?_, hc0, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact (hG.mem_iff _ (hmem t)).2 (by rw [map_smul, hv, smul_zero])
  have h1 : HasFDerivAt γ ((fderiv ℝ G 0).comp
      ((ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).smulRight v)) 0 := by
    have hGd : HasFDerivAt G (fderiv ℝ G 0) (f 0 • v) := by
      rw [hf0, zero_smul]
      exact ((hG.contDiffOn.contDiffAt (G.open_source.mem_nhds hG.mem)).differentiableAt
        (by simp)).hasFDerivAt
    exact hGd.comp 0 (hfd.hasFDerivAt.smul_const v)
  have hsrc : e.symm (γ 0) ∈ (chartAt (Fin d → ℂ) x).source := by
    rw [hc0]
    exact mem_chart_source _ x
  have hcomp := mfderiv_comp (0 : ℝ) (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, Fin d → ℂ)) hsrc)
    ((hc 0).mdifferentiableAt (by simp))
  have hev : (e ∘ fun t => e.symm (γ t)) = γ := funext fun t => e.right_inv (hγmem t)
  rw [hev, mfderiv_eq_fderiv, h1.fderiv] at hcomp
  have h2 := congrArg (fun L : ℝ →L[ℝ] (Fin d → ℂ) => L 1) hcomp.symm
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul, mul_one, smul_eq_mul] at h2
  refine Eq.trans ?_ h2
  have key : ∀ y, y = x → ∀ w : Fin d → ℂ,
      (show Fin d → ℂ from mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e y w) = w := by
    rintro _ rfl w
    rw [he, mfderiv_extChartAt_self]
    rfl
  exact (key _ hc0 _).symm

/-- **Straightenings pass to tamed paths.**  Where a form tames the path and vanishes on the
tangent vectors of the torus, coordinates that straighten the torus for some path contain a
straightening for this one. -/
theorem exists_straightening_of_tamed {T : Set X} {x : X}
    {G : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ)}
    (hG : IsStraightening J₀ x T (coordIm d) G)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ}
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v : Fin d → ℂ, v ≠ 0 → 0 < β v (GLUB.flatPath J s x v))
    (hiso : ∀ v ∈ tangentVectors T x, ∀ w ∈ tangentVectors T x, β v w = 0) :
    ∃ G', IsStraightening J x T (coordIm d) G' := by
  set D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := fderiv ℝ G 0
  obtain ⟨_, -, c, hev⟩ := eventually_taming_and_injective hJ hG.mem hG.target_subset
    hG.contDiffOn hG.contDiffOn_symm (P := coordIm d) (β.bilinearComp D D)
    (fun v v' hv hv' => by
      rw [ContinuousLinearMap.bilinearComp_apply]
      exact hiso _ (fderiv_mem_tangentVectors hG hv) _ (fderiv_mem_tangentVectors hG hv'))
    fun s hs v hv => by
      rw [ContinuousLinearMap.bilinearComp_apply]
      have hDv : D v ≠ 0 := fun h0 => hv (by
        rw [← fderiv_symm_apply_fderiv hG.contDiffOn hG.contDiffOn_symm hG.mem v,
          show fderiv ℝ G 0 v = 0 from h0, map_zero])
      refine lt_of_lt_of_eq (hpos s hs _ hDv) (congrArg (β (D v)) ?_)
      simp only [changeCoords, ContinuousLinearMap.comp_apply]
      rw [fderiv_apply_fderiv_symm hG.contDiffOn hG.contDiffOn_symm hG.mem, hG.apply_zero,
        Orientation.coefficients_self]
  obtain ⟨N, hN, hNo, hN0⟩ := eventually_nhds_iff.1 hev
  exact ⟨G.restrOpen N hNo,
    { mem := ⟨hG.mem, hN0⟩
      apply_zero := hG.apply_zero
      target_subset := fun _ hy => hG.target_subset hy.1
      contDiffOn := hG.contDiffOn.mono fun _ hz => hz.1
      contDiffOn_symm := hG.contDiffOn_symm.mono fun _ hz => hz.1
      mem_iff := fun z hz => hG.mem_iff z hz.1
      injective_bound := ⟨c, fun t ht z hz v => (hN z hz.2 t ht v).2⟩ }⟩

/-- **A tamed path is a straight joining** when both tori have straightenings for some path. -/
theorem isStraightJoining_of_tamed [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (hα : ∀ z ∈ Tα, ∃ G, IsStraightening J₀ z Tα (coordIm d) G)
    (hβ : ∀ z ∈ Tβ, ∃ G, IsStraightening J₀ z Tβ (coordIm d) G)
    (hJ : Orientation.IsTamedPath Tα Tβ J) (T : ℝ) :
    Continuation.IsStraightJoining Tα Tβ (fun _ => J) T where
  toIsTamedJoining := hJ.isTamedJoining T
  straightα _ z hz := by
    obtain ⟨G, hG⟩ := hα z hz
    obtain ⟨β, -, hpos, hiso, -⟩ := hJ.2 z
    exact exists_straightening_of_tamed hG hJ.1 hpos (hiso hz)
  straightβ _ z hz := by
    obtain ⟨G, hG⟩ := hβ z hz
    obtain ⟨β, -, hpos, -, hiso⟩ := hJ.2 z
    exact exists_straightening_of_tamed hG hJ.1 hpos (hiso hz)

end FarFloer.Signs

end
