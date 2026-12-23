/-
The velocities of circles in coordinates of the symmetric product over disjoint pieces.
-/
import Canon.Lemmas.FloerApplications.Signs.Lens.DiagonalGauge
import Canon.Lemmas.FloerAnalysis.HS.BoxCoordinates

/-!
# Velocities in coordinates over disjoint pieces

Let disjoint open pieces of a surface lie in charts.  In the coordinates of the symmetric product
given by the charts of the points, the velocities of circles through the pieces are the standard
vectors times their velocities in the charts.

## Main results

* `FarFloer.Signs.exists_boxFrames`: the coordinates.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge SymmetricProductSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {U : Fin d → Set S} {φ : Fin d → OpenPartialHomeomorph S ℂ}

/-- The tuples with one point in each piece. -/
def boxSet (U : Fin d → Set S) : Set (SymmetricProductSpace S d) :=
  mk '' {p | ∀ k, p k ∈ U k}

/-- The derivative of the coordinates undoes that of the quotient map in the charts of the
factors. -/
theorem coordDeriv_fderiv_boxChartMap (hU : ∀ k, IsOpen (U k))
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hs : ∀ k, U k ⊆ (φ k).source)
    {e : SymmetricProductSpace S d → Fin d → ℂ} (hO : IsOpen (boxSet U))
    (heO : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e (boxSet U))
    (he : ∀ p : Fin d → S, (∀ k, p k ∈ U k) → e (mk p) = fun k => φ k (p k)) {p : Fin d → S}
    (hp : ∀ k, p k ∈ U k) (v : Fin d → ℂ) :
    coordDeriv e (mk p) (fderiv ℂ (boxChartMap φ (mk p)) (fun k => φ k (p k)) v) = v := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d) := IsManifold.real_of_complex _
  set q := (mk p : SymmetricProductSpace S d) with hq
  have hqO : q ∈ boxSet U := ⟨p, hp, rfl⟩
  set w₀ : Fin d → ℂ := fun k => φ k (p k) with hw₀
  have hps : ∀ k, p k ∈ (φ k).source := fun k => hs k (hp k)
  have hwp : (fun k => (φ k).symm (w₀ k)) = p := funext fun k => (φ k).left_inv (hps k)
  have h1 : HasFDerivAt (boxChartMap φ q)
      ((fderiv ℂ (boxChartMap φ q) w₀).restrictScalars ℝ) w₀ :=
    (((contDiffAt_boxChartMap hφ hps (mem_chart_source _ _)).differentiableAt
      one_ne_zero).hasFDerivAt).restrictScalars ℝ
  have h2 : boxChartMap φ q w₀ = extChartAt 𝓘(ℝ, Fin d → ℂ) q q := by
    rw [boxChartMap, hwp]
    rfl
  have h3 : HasFDerivAt (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) q).symm) (coordDeriv e q)
      (boxChartMap φ q w₀) := by
    rw [coordDeriv_eq_fderiv ((heO.contMDiffAt (hO.mem_nhds hqO)).mdifferentiableAt (by simp)), h2]
    exact ((contDiffAt_comp_extChartAt_symm hO heO hqO
      (mem_extChartAt_source q)).differentiableAt (by simp)).hasFDerivAt
  have hw : ∀ k, ContinuousAt (fun w : Fin d → ℂ => (φ k).symm (w k)) w₀ := fun k =>
    ((φ k).continuousAt_symm ((φ k).map_source (hps k))).comp (f := fun w : Fin d → ℂ => w k)
      (x := w₀) (continuous_apply k).continuousAt
  have h6 : ContinuousAt (fun w : Fin d → ℂ =>
      (mk fun k => (φ k).symm (w k) : SymmetricProductSpace S d)) w₀ :=
    isQuotientMap_mk.continuous.continuousAt.comp (continuousAt_pi.2 hw)
  have h5 : (e ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) q).symm) ∘ boxChartMap φ q =ᶠ[𝓝 w₀] id := by
    filter_upwards [eventually_all.2 fun k => (hw k).eventually_mem ((hU k).mem_nhds (by
        rw [(φ k).left_inv (hps k)]; exact hp k)),
      eventually_all.2 fun k => (continuous_apply k).continuousAt.eventually_mem
        ((φ k).open_target.mem_nhds ((φ k).map_source (hps k))),
      h6.eventually_mem ((chartAt (Fin d → ℂ) q).open_source.mem_nhds (by
        rw [hwp]; exact mem_chart_source _ _))] with w h7 h8 h9
    have h10 : (extChartAt 𝓘(ℝ, Fin d → ℂ) q).symm (boxChartMap φ q w) =
        mk fun k => (φ k).symm (w k) := by
      rw [extChartAt_coe_symm, Function.comp_apply, modelWithCornersSelf_coe_symm, id, boxChartMap]
      exact (chartAt (Fin d → ℂ) q).left_inv h9
    exact (congrArg e h10).trans ((he _ h7).trans (funext fun k => (φ k).right_inv (h8 k)))
  exact congrArg (fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v)
    ((h3.comp w₀ h1).unique ((hasFDerivAt_id w₀).congr_of_eventuallyEq h5))

/-- **Coordinates over disjoint pieces.** -/
theorem exists_boxFrames (hU : ∀ k, IsOpen (U k)) (hdisj : Pairwise (Function.onFun Disjoint U))
    (hφ : ∀ k, φ k ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hs : ∀ k, U k ⊆ (φ k).source) :
    ∃ e : SymmetricProductSpace S d → Fin d → ℂ, IsOpen (boxSet U) ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e (boxSet U) ∧
      (∀ q ∈ boxSet U, Function.Bijective (coordDeriv e q) ∧
        ∀ v, coordDeriv e q (Complex.I • v) = Complex.I • coordDeriv e q v) ∧
      ∀ (c : Fin d → Circle → S) (σ : Fin d → Circle), IsCurveFamily c →
        (∀ k, c k (σ k) ∈ U k) → ∀ v, coordDeriv e (mk fun k => c k (σ k)) (torusVector mk c σ v) =
          fun k => chartVelocity (φ k) (c k) (σ k) * v k := by
  obtain ⟨e, he⟩ := exists_boxCoordinates hU hdisj hφ hs
  have hbox : IsOpen {p : Fin d → S | ∀ k, p k ∈ U k} := by
    simpa [Set.pi] using isOpen_set_pi (s := U) finite_univ fun k _ => hU k
  have hO : IsOpen (boxSet U) := isOpenMap_mk _ hbox
  have heO : ContMDiffOn 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ e (boxSet U) := by
    rintro _ ⟨p, hp, rfl⟩
    exact (he p hp).2.2.contMDiffWithinAt
  have key : ∀ p : Fin d → S, (∀ k, p k ∈ U k) → ∀ v,
      coordDeriv e (mk p) (fderiv ℂ (boxChartMap φ (mk p)) (fun k => φ k (p k)) v) = v :=
    fun p hp => coordDeriv_fderiv_boxChartMap hU hφ hs hO heO (fun p hp => (he p hp).1) hp
  have hinj : ∀ p : Fin d → S, (∀ k, p k ∈ U k) → Function.Injective p := fun p hp i j hij => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hp i) (hij ▸ hp j)
  refine ⟨e, hO, heO, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hb := bijective_fderiv_boxChartMap hφ (fun k => hs k (hp k)) (hinj p hp)
    refine ⟨⟨fun v w hvw => ?_, fun v => ⟨_, key p hp v⟩⟩, fun v => ?_⟩
    · obtain ⟨v, rfl⟩ := hb.2 v
      obtain ⟨w, rfl⟩ := hb.2 w
      rw [key p hp, key p hp] at hvw
      rw [hvw]
    · obtain ⟨v, rfl⟩ := hb.2 v
      rw [← map_smul, key p hp, key p hp]
  · intro c σ hc hcU v
    rw [torusVector, quotientDeriv_eq hφ fun k => hs k (hcU k), ContinuousLinearMap.comp_apply,
      key _ hcU]
    funext k
    rw [(chartVelocity_eq (hφ k) (hc.contMDiff k) (hs k (hcU k))).2]
    simp only [ContinuousLinearMap.coe_pi', FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring

end FarFloer.Signs

end
