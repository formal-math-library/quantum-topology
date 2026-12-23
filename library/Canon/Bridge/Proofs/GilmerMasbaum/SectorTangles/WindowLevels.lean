/-
The levels of the strips at the windows of a sector model.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.CylinderPictures
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Levels
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Skein.SkeinModule.Map

/-!
# Levels of the windows

Charts of the cylinder over a surface which carry straight lines onto the intervals of banded
points times the line make, at each point, levels of the strip of pictures: in the middle of the
strip the flat window of the chart is the strip.

## Main results

* `GilmerMasbaum.exists_pictureLevels`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace GilmerMasbaum

open BordismB (ExtendedSurface cylinder cylinderDiffeomorph)
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)

variable {S : ExtendedSurface} (P : WRT.BandedPoints S)

/-- **Levels from a sector model.**  The levels of the lines of the charts, continued to the
collars, give the strips of pictures which agree with the flat windows of the charts and meet the
charts only there. -/
theorem exists_pictureLevels
    {Φ : Fin P.count → Space → (cylinder S.surface).carrier}
    {τ : Fin P.count → ℝ → ℝ} {a b : Fin P.count → ℝ}
    (hΦ : ∀ i, IsPositiveEmbedding (cylinder S.surface).toOther.orientation
      ((cylinder S.surface).toOtherDiffeomorph ∘ Φ i))
    (hτ : ∀ i, StrictAnti (τ i) ∧ ContDiff ℝ ∞ (τ i) ∧ 0 < a i ∧ b i < 1 ∧
      range (τ i) = Ioo (a i) (b i))
    (hline : ∀ i, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ v : ℝ,
      ((cylinderDiffeomorph S.surface (Φ i !₂[3 + 3 / 2 * s, v, 1 / 2])).1 : ℝ) = τ i v ∧
      (cylinderDiffeomorph S.surface (Φ i !₂[3 + 3 / 2 * s, v, 1 / 2])).2 = P.interval i s)
    (hpoint : ∀ i j, ∀ p : Space, ∀ s ∈ Icc (-1 : ℝ) 1,
      (cylinderDiffeomorph S.surface (Φ i p)).2 = P.interval j s →
        j = i ∧ p 0 = 3 + 3 / 2 * s ∧ p 2 = 1 / 2) :
    ∃ θ : Fin P.count → ℝ → ℝ, (∀ i, IsPictureLevels (θ i) 1) ∧
      (∀ i, ∀ v ∈ Icc (-22 : ℝ) 22, θ i v = τ i v) ∧
      (∀ i, ∀ z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22,
        Φ i !₂[z.1, z.2, 1 / 2] = pictureChart P (θ i) i z) ∧
      ∀ i j, ∀ z ∈ pictureWindow, ∀ p : Space, Φ j p = pictureChart P (θ i) i z →
        j = i ∧ p 0 = z.1 ∧ p 2 = 1 / 2 ∧ θ i z.2 = τ i (p 1) := by
  have hI : ∀ i v, τ i v ∈ Ioo (0 : ℝ) 1 := fun i v => by
    obtain ⟨-, -, h0, h1, hr⟩ := hτ i
    have h := hr.subset (mem_range_self v)
    exact ⟨h0.trans h.1, h.2.trans h1⟩
  have hd : ∀ i v, deriv (τ i) v < 0 := fun i v => by
    obtain ⟨hanti, hsm, -⟩ := hτ i
    refine lt_of_le_of_ne hanti.antitone.deriv_nonpos fun h0 => ?_
    -- the chart is immersed along its middle line
    set e := (cylinder S.surface).toOtherDiffeomorph
    let line : ℝ → Space := fun v => !₂[3, v, 1 / 2]
    have hline' : HasDerivAt line (EuclideanSpace.single 1 (1 : ℝ)) v := by
      have hl : line = fun v => line 0 + v • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
        funext u
        ext k
        fin_cases k <;> simp [line]
      rw [hl]
      simpa using ((hasDerivAt_id v).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add
        (line 0)
    let H : ℝ → (cylinder S.surface).carrier := fun t =>
      (cylinderDiffeomorph S.surface).symm (projIcc 0 1 zero_le_one t, P.interval i 0)
    have heq : e ∘ Φ i ∘ line = (e ∘ H) ∘ τ i := funext fun u => congrArg e <| by
      obtain ⟨h1, h2⟩ := hline i 0 (by constructor <;> norm_num) u
      rw [mul_zero, add_zero] at h1 h2
      refine cylinder_ext ?_ ?_
      · rw [Diffeomorph.apply_symm_apply, projIcc_of_mem _ (Ioo_subset_Icc_self (hI i u))]
        exact h1
      · rw [Diffeomorph.apply_symm_apply]
        exact h2
    have hH : MDifferentiableAt 𝓘(ℝ) (Canon.collarModel 2) (e ∘ H) (τ i v) := by
      refine (e.mdifferentiable (by simp) _).comp _ (((cylinderDiffeomorph S.surface).symm.mdifferentiable
        (by simp) _).comp _ (MDifferentiableAt.prodMk ?_ mdifferentiableAt_const))
      exact ((contMDiffOn_projIcc _ (Ioo_subset_Icc_self (hI i v))).contMDiffAt
        (Icc_mem_nhds (hI i v).1 (hI i v).2)).mdifferentiableAt (n := 1) one_ne_zero
    have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (τ i) v (0 : ℝ →L[ℝ] ℝ) := by
      have h := ((hsm.differentiable (by simp)) v).hasDerivAt
      rw [h0] at h
      simpa using h.hasFDerivAt.hasMFDerivAt
    have hz := (hH.hasMFDerivAt.comp v h1).mfderiv
    rw [← heq] at hz
    have hP := ((hΦ i).2.1.mdifferentiableAt (x := line v) (by simp)).hasMFDerivAt.comp v
      hline'.hasFDerivAt.hasMFDerivAt
    obtain ⟨A, hA⟩ : ∃ A : Space →L[ℝ] (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
        A = mfderiv (𝓡 3) (Canon.collarModel 2) (e ∘ Φ i) (line v) := ⟨_, rfl⟩
    have key : A (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by
      have := congrArg
        (fun B : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) => B 1)
        (hP.mfderiv.symm.trans (hz : mfderiv 𝓘(ℝ) (Canon.collarModel 2) ((e ∘ Φ i) ∘ line) v = _))
      subst hA
      exact (((congrArg _ (one_smul ℝ _).symm).trans this).trans
        (map_zero (mfderiv 𝓘(ℝ) (Canon.collarModel 2) (e ∘ H) (τ i v))))
    subst hA
    have h : EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = (0 : Space) :=
      (hΦ i).isOrientationPreserving.injective_mfderiv (line v) (key.trans (map_zero _).symm)
    exact one_ne_zero (α := ℝ) (by simpa using congrArg (fun x : Space => x 1) h)
  choose θ hθ hθτ using fun i => exists_isPictureLevels (hτ i).2.1 (hd i) (hI i)
  refine ⟨θ, hθ, hθτ, fun i z hz => ?_, fun i j z hz p hp => ?_⟩
  · have hz2 : z.2 ∈ Icc (-24 : ℝ) 24 := ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    obtain ⟨h1, h2⟩ := hline i _ (window_arg_mem hz.1) z.2
    rw [show 3 + 3 / 2 * ((z.1 - 3) / (3 / 2)) = z.1 by ring] at h1 h2
    obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) (hθ i) i hz2
    exact cylinder_ext (h1.trans ((hθτ i _ hz.2).symm.trans c1.symm)) (h2.trans c2.symm)
  · obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) (hθ i) i hz.2
    obtain ⟨rfl, h0, h2⟩ := hpoint j i p _ (window_arg_mem hz.1) (by rw [hp]; exact c2)
    rw [show 3 + 3 / 2 * ((z.1 - 3) / (3 / 2)) = z.1 by ring] at h0
    refine ⟨rfl, h0, h2, ?_⟩
    obtain ⟨h1, -⟩ := hline i _ (window_arg_mem hz.1) (p 1)
    rw [show 3 + 3 / 2 * ((z.1 - 3) / (3 / 2)) = z.1 by ring] at h1
    have hpe : p = !₂[z.1, p 1, 1 / 2] := by
      ext k
      fin_cases k <;> simp [h0, h2]
    rw [← c1, ← hp, hpe]
    simpa using h1

end GilmerMasbaum

end
