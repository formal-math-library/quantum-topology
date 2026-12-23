/-
The Lagrangian of a knot has Maslov class zero for the standard complex structure.
-/
import Canon.Lemmas.BareCurves.ConifoldPath
import Canon.Lemmas.BareCurves.VolumePhase
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.Lagrangian
import Canon.Lemmas.FurtherProofs.SkeinCount.ConifoldEmbedding
import Canon.Lemmas.FurtherProofs.SkeinCount.ConormalMaslov
import Canon.Lemmas.FurtherProofs.SkeinCount.TorusWall
import Canon.Lemmas.StatementNotions.HolomorphicVolumeForm.Multiples

/-!
# Real volume forms for the standard complex structure

The holomorphic volume form of the resolved conifold has an angle on the Lagrangian of a knot.  So a
multiple of it is real there.

## Main result

* `BareCurves.exists_isRealVolumeForm_standard`
-/

open ConifoldTransition Function Homfly Manifold FurtherProofs.OoguriVafa Set SkeinCount
open StatementNotions.HolomorphicVolumeForm
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Periodic functions on the solid torus are functions on the thickened annulus. -/
private theorem exists_continuous_of_periodic {Y : Type*} [TopologicalSpace Y] {θ : ℝ × ℂ → Y}
    (hθ : Continuous θ) (hp : ∀ t v, θ (t + 2 * Real.pi, v) = θ (t, v)) :
    ∃ θ' : SkeinCount.thickening Annulus.region → Y, Continuous θ' ∧
      ∀ x, θ' (torusPoint x) = θ x := by
  have h1 {x x' : ℝ × ℂ} (h : torusPoint x = torusPoint x') : θ x' = θ x :=
    apply_eq_of_periodic (G := fun q => θ q.2)
      (fun q => (congrArg (fun v => θ (q.2.1 + 2 * Real.pi, v)) (add_zero _)).trans (hp _ _)) 0 h
  refine ⟨fun m => θ (torusCoord 0 m), continuous_iff_continuousAt.2 fun m => ?_,
    fun x => h1 (torusPoint_torusCoord 0 (torusPoint x)).symm⟩
  obtain ⟨x, rfl⟩ := torusPoint_surjective m
  have h2 : (fun m : SkeinCount.thickening Annulus.region => θ (torusCoord 0 m)) =
      θ ∘ fun m : SkeinCount.thickening Annulus.region => torusCoord x.1 m := funext fun m =>
    h1 ((torusPoint_torusCoord x.1 m).trans (torusPoint_torusCoord 0 m).symm)
  rw [h2]
  exact hθ.continuousAt.comp (contMDiffAt_torusCoord x).continuousAt

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- **The Lagrangian of a knot has Maslov class zero** for the standard complex structure. -/
theorem exists_isRealVolumeForm_standard {β : Coord → Coord [⋀^Fin 2]→L[ℝ] ℝ}
    {γ w : ℝ → EuclideanSpace ℝ (Fin 4)} {e : X → Coord}
    (he : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞ e) (hr : range e = resolvedConifold)
    {i : SkeinCount.thickening Annulus.region → X} (hi : IsKnotLagrangian β γ w (e ∘ i))
    {J : EndoField E X} (hJ : IsStandard e J) :
    ∃ Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ, IsRealVolumeForm J i Ω := by
  have : T2Space X := he.isEmbedding.t2Space
  have : SigmaCompactSpace X := Topology.IsClosedEmbedding.sigmaCompactSpace
    ⟨he.isEmbedding, (isProperMap_of_isSmoothEmbedding he hr).isClosedMap.isClosed_range⟩
  have hp := hi.isProperSolidTorus.1
  obtain ⟨hβ, hinf, δ, C, F, hF, -, hFi⟩ := id hi
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_apply he hr hβ
  obtain ⟨h1, h2, -⟩ := isSmoothEmbedding_of_isKnotLagrangian
    ⟨hβ, hinf, he, hr, hσ⟩ hi
  obtain ⟨-, -, -, θ, h4, h5, h6⟩ :=
    (Supplements.IsTorusDeformation.of_isConormalDeformation hF).hasZeroMaslovClass hβ
  rw [funext hFi] at h6
  obtain ⟨θ', h7, h8⟩ := exists_continuous_of_periodic h4 h5
  have hT (x : X) (v : E) : (show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v) ∈
      resolvedConifoldTangent (e x) := (range_mfderiv_eq he hr x).le (mem_range_self v)
  let Ω (x : X) : TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ :=
    (standardVolume (e x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x)
  have hΩ (x : X) (u v w : TangentSpace 𝓘(ℝ, E) x) : Ω x ![u, v, w] = standardVolume (e x)
      ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x u, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x v,
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x w] :=
    congrArg (standardVolume (e x)) (funext fun k => by fin_cases k <;> rfl)
  refine exists_isRealVolumeForm_of_angle (Ω := Ω) (fun a x ha => ?_) (fun x v => ?_)
    (fun x h => ?_) h1 h2 h7 fun m => ?_
  · have h9 : ContDiff ℝ ∞ fun q : Coord × (Fin 3 → Coord) => standardVolume q.1 q.2 :=
      contDiffOn_univ.1 <| (ContinuousLinearMap.cpolynomialOn_uncurry_of_multilinear
        (f := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
          (Coord [⋀^Fin 3]→L[ℝ] ℂ) →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Coord) ℂ))
        (s := univ)).contDiffOn.comp
          ((contDiff_standardVolume.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
          fun _ _ => mem_univ _
    have h10 (k : Fin 3) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Coord) ∞
        (fun x => (show Coord from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Coord) e x (a k x))) x :=
      (contMDiff_snd_tangentBundle_modelSpace Coord 𝓘(ℝ, Coord)).contMDiffAt.comp x
        ((he.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffAt.comp x (ha k))
    have h11 := h9.contDiffAt.contMDiffAt.comp x
      ((he.contMDiff x).prodMk_space (contMDiffAt_pi_space.2 h10))
    exact h11
  · have h9 (w : TangentSpace 𝓘(ℝ, E) x) : update v 0 w = ![w, v 1, v 2] :=
      funext fun k => by fin_cases k <;> rfl
    have h10 : v = ![v 0, v 1, v 2] := funext fun k => by fin_cases k <;> rfl
    rw [h9, hΩ, hJ]
    conv_rhs => rw [h10, hΩ]
    exact standardVolume_complexStructure (hT x _) (hT x _) (hT x _)
  · obtain ⟨u, hu, v, hv, w, hw, h7⟩ := exists_standardVolume_ne_zero (hr ▸ mem_range_self x)
    obtain ⟨u, rfl⟩ := (range_mfderiv_eq he hr x).ge hu
    obtain ⟨v, rfl⟩ := (range_mfderiv_eq he hr x).ge hv
    obtain ⟨w, rfl⟩ := (range_mfderiv_eq he hr x).ge hw
    exact h7 ((hΩ x u v w).symm.trans (congrArg (· ![u, v, w]) h))
  · obtain ⟨x, rfl⟩ := torusPoint_surjective m
    obtain ⟨-, h9⟩ := contMDiffAt_and_mfderiv_eq hp x
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ)
      (fun m : SkeinCount.thickening Annulus.region => torusCoord x.1 m) (torusPoint x)
    have hD : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 (injective_mfderiv_torusCoord x)
    choose v hv using fun k => hD (torusFrame k)
    obtain ⟨h10, h11⟩ := h6 x
    refine ⟨v, _, norm_ne_zero_iff.2 h10, ?_⟩
    rw [h8, ← h11, ← standardVolume_apply]
    refine congrArg (standardVolume (e (i (torusPoint x)))) (funext fun k => ?_)
    have h12 := DFunLike.congr_fun (mfderiv_comp (torusPoint x) ((he.contMDiff _).mdifferentiableAt
      (by simp)) ((h1.contMDiff _).mdifferentiableAt (by simp))) (v k)
    refine h12.symm.trans ((h9 (v k)).trans ((congrArg _ (hv k)).trans ?_))
    fin_cases k <;> rfl

end BareCurves
