import Canon.CobordismLurie.FibrewiseSimplex
import Canon.Lemmas.Bordism.Higher.Trivialisation
import Canon.Lemmas.Tangle.Higher.Colimit.Family
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fibrewise bounded families are trivial families

A fibrewise bounded family of bordisms is diffeomorphic, over the extended simplex, to the product
of any of its members with the extended simplex.  Its coordinates in `ℝ^r`, pushed one by one
into the interval `(-1, 1)`, give a simplex of embedded bordisms; the trivialisation of that
simplex is carried back.

## Main results

* `CobordismLurie.FibPBordSimplex.exists_trivialization`: the family is trivial.
-/

open Set Filter Metric HigherBord
open scoped ContDiff

namespace CobordismLurie

variable {r n d l : ℕ} {k : Fin d → ℕ}

/-- **Every fibrewise bounded family is a trivial family.**  For every point `s₀` of the extended
simplex there are maps `Θ` and `Ψ` of the ambient space, smooth at the points concerned, over the
extended simplex and mutually inverse between the family and the product of its member at `s₀`
with the extended simplex. -/
theorem FibPBordSimplex.exists_trivialization (σ : FibPBordSimplex r n d k l)
    (s₀ : ExtSimplex l) :
    ∃ Θ Ψ : Ambient r d l → Ambient r d l,
      let P : Set (Ambient r d l) :=
        Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M}
      MapsTo Θ (Total.toAmbient '' σ.M) P ∧ MapsTo Ψ P (Total.toAmbient '' σ.M) ∧
        InvOn Ψ Θ (Total.toAmbient '' σ.M) P ∧
        (∀ e ∈ Total.toAmbient '' σ.M, ContDiffAt ℝ ∞ Θ e ∧ (Θ e).2.2 = e.2.2) ∧
        ∀ e ∈ P, ContDiffAt ℝ ∞ Ψ e ∧ (Ψ e).2.2 = e.2.2 := by
  let φ : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univUnitBall
  let g : (Fin r → ℝ) → Fin r → ℝ := fun v i => φ (v i)
  let h : (Fin r → ℝ) → Fin r → ℝ := fun v i => φ.symm (v i)
  have hball : ∀ y : ℝ, φ y ∈ ball (0 : ℝ) 1 := fun y => φ.map_source (mem_univ y)
  have hgh : ∀ v, h (g v) = v := fun v => funext fun i => φ.left_inv (mem_univ (v i))
  have hg : ContDiff ℝ ∞ g :=
    contDiff_pi.2 fun i => OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_apply ℝ ℝ i)
  have hh : ∀ v, ContDiffAt ℝ ∞ h (g v) := fun v => contDiffAt_pi.2 fun i =>
    ((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (isOpen_ball.mem_nhds (hball (v i))))).comp (g v) (contDiffAt_apply ℝ ℝ i _)
  have hinj : ∀ (x : Total r d l) (u : Fin r → ℝ),
      fderiv ℝ (fun e : Ambient r d l => g e.1) x.toAmbient (u, 0, 0) = 0 → u = 0 := by
    intro x u hu
    have hG : DifferentiableAt ℝ (fun e : Ambient r d l => g e.1) x.toAmbient :=
      ((hg.comp contDiff_fst).differentiable (by simp)).differentiableAt
    have hd : HasFDerivAt h (fderiv ℝ h (g x.toAmbient.1)) (g x.toAmbient.1) :=
      ((hh x.toAmbient.1).differentiableAt (by simp)).hasFDerivAt
    have h0 := hd.comp x.toAmbient hG.hasFDerivAt
    have h1 : HasFDerivAt (fun e : Ambient r d l => e.1)
        ((fderiv ℝ h (g x.toAmbient.1)).comp
          (fderiv ℝ (fun e : Ambient r d l => g e.1) x.toAmbient)) x.toAmbient :=
      h0.congr_of_eventuallyEq (Eventually.of_forall fun e => (hgh e.1).symm)
    have hu' := congrArg (fun A : Ambient r d l →L[ℝ] (Fin r → ℝ) => A (u, 0, 0))
      (h1.unique hasFDerivAt_fst)
    simp only [ContinuousLinearMap.comp_apply, hu, map_zero] at hu'
    exact hu'.symm
  have hM : IsFamily n σ.I σ.M :=
    ⟨σ.subset_box, σ.proper, σ.submersion, σ.cut_submersive⟩
  have hM' := hM.image (fun x => g x.1)
    (fun x _ => ⟨fun e => g e.1, hg.comp contDiff_fst, hinj x, Eventually.of_forall fun _ => rfl⟩)
    fun x _ y _ hxy => Prod.ext ((hgh x.1).symm.trans
      ((congrArg (fun z : Total r d l => h z.1) hxy).trans (hgh y.1)))
      (congrArg Prod.snd hxy :)
  obtain ⟨Θ, Ψ, hΘ, hΨ, ⟨hl, hr⟩, hΘs, hΨs⟩ :=
    (hM'.toPBord (isBounded_iff_forall_norm_le.2 ⟨1, by
      rintro _ ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
        (mem_ball_zero_iff.1 (hball (x.1 i))).le⟩)).exists_trivialization s₀
  let C : Ambient r d l → Ambient r d l := fun e => (g e.1, e.2)
  let U : Ambient r d l → Ambient r d l := fun e => (h e.1, e.2)
  have hUC : ∀ e, U (C e) = e := fun e => Prod.ext (hgh e.1) rfl
  have hU : ∀ e, ContDiffAt ℝ ∞ U (C e) := fun e =>
    ((hh e.1).comp (C e) contDiffAt_fst).prodMk contDiffAt_snd
  have hC : ContDiff ℝ ∞ C := (hg.comp contDiff_fst).prodMk contDiff_snd
  let P : Set (Ambient r d l) :=
    Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈ σ.M}
  let N : Set (Ambient r d l) :=
    Total.toAmbient '' ((fun x : Total r d l => ((g x.1, x.2) : Total r d l)) '' σ.M)
  let Q : Set (Ambient r d l) := Total.toAmbient '' {y | ((y.1, y.2.1, s₀) : Total r d l) ∈
    (fun x : Total r d l => ((g x.1, x.2) : Total r d l)) '' σ.M}
  have hMN : MapsTo C (Total.toAmbient '' σ.M) N := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hPQ : MapsTo C P Q := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨(g y.1, y.2), ⟨_, hy, rfl⟩, rfl⟩
  have hNM : ∀ e ∈ N, ∃ e₀ ∈ Total.toAmbient '' σ.M, C e₀ = e := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hQP : ∀ e ∈ Q, ∃ e₀ ∈ P, C e₀ = e := by
    rintro _ ⟨y, ⟨z, hz, hzy⟩, rfl⟩
    refine ⟨Total.toAmbient (z.1, y.2), ⟨(z.1, y.2), ?_, rfl⟩,
      Prod.ext (congrArg Prod.fst hzy :) rfl⟩
    show ((z.1, y.2.1, s₀) : Total r d l) ∈ σ.M
    rwa [show ((z.1, y.2.1, s₀) : Total r d l) = z from
      Prod.ext rfl (congrArg Prod.snd hzy :).symm]
  refine ⟨fun e => U (Θ (C e)), fun e => U (Ψ (C e)), fun e he => ?_, fun e he => ?_,
    ⟨fun e he => ?_, fun e he => ?_⟩, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨e₀, h₀, h₁⟩ := hQP _ (hΘ (hMN he))
    show U (Θ (C e)) ∈ P
    rwa [← h₁, hUC]
  · obtain ⟨e₀, h₀, h₁⟩ := hNM _ (hΨ (hPQ he))
    show U (Ψ (C e)) ∈ _
    rwa [← h₁, hUC]
  · obtain ⟨e₀, -, h₁⟩ := hQP _ (hΘ (hMN he))
    show U (Ψ (C (U (Θ (C e))))) = e
    rw [← h₁, hUC, h₁, hl (hMN he), hUC]
  · obtain ⟨e₀, -, h₁⟩ := hNM _ (hΨ (hPQ he))
    show U (Θ (C (U (Ψ (C e))))) = e
    rw [← h₁, hUC, h₁, hr (hPQ he), hUC]
  · obtain ⟨hs, h22⟩ := hΘs _ (hMN he)
    obtain ⟨e₀, -, h₁⟩ := hQP _ (hΘ (hMN he))
    exact ⟨ContDiffAt.comp e (h₁ ▸ hU e₀) (hs.comp e hC.contDiffAt), h22⟩
  · obtain ⟨hs, h22⟩ := hΨs _ (hPQ he)
    obtain ⟨e₀, -, h₁⟩ := hNM _ (hΨ (hPQ he))
    exact ⟨ContDiffAt.comp e (h₁ ▸ hU e₀) (hs.comp e hC.contDiffAt), h22⟩

end CobordismLurie
