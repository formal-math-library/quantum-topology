/-
Real volume forms along a path of almost complex structures.
-/
import Canon.Lemmas.BareCurves.GenericPath
import Canon.Lemmas.BareCurves.Path.Conjugation

/-!
# Volume forms along a path of almost complex structures

Let a closed threefold be Lagrangian for forms that tame the almost complex structures on a path.
Then a complex volume form that is real on the threefold moves with the structure.

## Main result

* `BareCurves.exists_isRealVolumeForm`: the volume forms.
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {J : ℝ → EndoField E X} (hJ : ∀ t, IsSmoothFamily J t) {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  (hσ : ∀ t, (σ t).IsTamed (J t)) (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i)
  (hc : IsClosed (range i))

include hJ hσ hi hc

/-- **Complex volume forms that are real on the threefold move with the structure.** -/
theorem exists_isRealVolumeForm {t₀ : ℝ}
    {Ω₀ : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ} (h : IsRealVolumeForm (J t₀) i Ω₀) :
    ∃ Ω : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ, Ω t₀ = Ω₀ ∧
      ∀ t, IsRealVolumeForm (J t) i (Ω t) := by
  have : LocallyCompactSpace X := locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  have hE : Module.finrank ℝ E = 2 * Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := (hi t₀).2.1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [hE])
  have h2 (t : ℝ) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) : J t x (J t x v) = -v := by
    obtain ⟨O, hO, h1, -⟩ := hJ t
    exact congrArg (· v) ((h1 t (mem_of_mem_nhds hO)).comp_self x)
  have hJs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      fun q : ℝ × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (J (t₀ + q.1) q.2) := fun q => by
    obtain ⟨O, hO, -, h1⟩ := hJ (t₀ + q.1)
    exact (h1.contMDiffAt (x := (t₀ + q.1, q.2)) (prod_mem_nhds hO Filter.univ_mem)).comp q
      (((contDiff_const.add contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd q)
  obtain ⟨C, hC, hCJ, hCi⟩ := exists_complexConjugation (K := fun s => J (t₀ + s))
    (fun s => h2 (t₀ + s)) hJs (hi t₀).1 hc hE fun s m v w hv => by
      have h3 : mfderiv (𝓡 3) 𝓘(ℝ, E) i m w = 0 := by
        by_contra h0
        have h4 := hσ (t₀ + s) (i m) _ h0
        rw [← hv, (hi (t₀ + s)).2.2] at h4
        exact h4.false
      rw [h3, map_zero] at hv
      exact (map_eq_zero_iff _ ((hi t₀).1.injective_mfderiv m)).1 hv
  obtain ⟨T, hT, hT0, hTJ⟩ := exists_conjugation (fun s => h2 (t₀ + s)) hJs hC hCJ
  refine ⟨fun t x => (Ω₀ x).compContinuousLinearMap (T (t - t₀) x), ?_, fun t => ⟨?_, ?_, ?_, ?_⟩⟩
  · funext x
    ext v
    exact congrArg (Ω₀ x) (funext fun k =>
      (congrArg (fun s => T s x (v k)) (sub_self t₀)).trans (hT0 x (v k)))
  · exact fun a ha => h.contMDiff (fun k x => T (t - t₀) x (a k x)) fun k =>
      ContMDiff.clm_bundle_apply (hT.comp (contMDiff_const.prodMk contMDiff_id)) (ha k)
  · intro x v
    have h3 := (hTJ (t - t₀) x).2.1 (v 0)
    rw [add_sub_cancel, add_zero] at h3
    refine (congrArg (Ω₀ x) ?_).trans (h.map_structure x fun k => T (t - t₀) x (v k))
    exact (Function.comp_update (T (t - t₀) x) v 0 _).trans
      (congrArg (Function.update (fun k => T (t - t₀) x (v k)) 0) h3)
  · intro x h0
    refine h.ne_zero x (ContinuousAlternatingMap.ext fun v => ?_)
    choose w hw using fun k => (hTJ (t - t₀) x).1 (v k)
    exact (congrArg (Ω₀ x) (funext hw)).symm.trans (DFunLike.congr_fun h0 w)
  · intro m v
    refine (congrArg (fun w => (Ω₀ (i m) w).im) (funext fun k => ?_)).trans (h.im_eq_zero m v)
    exact (hTJ (t - t₀) (i m)).2.2 _ fun s => hCi s m (v k)

end BareCurves
