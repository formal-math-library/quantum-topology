/-
Transversality along a strand of a crossing.
-/
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Bridge.Proofs.Skein.Marked.Subband
import Canon.Bridge.Proofs.Skein.Marked.Windows
import Canon.Other.Proofs.Lemmas.Skein.Stated.EndTime

/-!
# Transversality along a strand

A band given in a chart of space by a map along a strand of the crossing is transversal to the
verticals exactly when it has a component across the strand.  A middle line which ends over
marked points is the line of levels of its band.

## Main results

* `Skein.MarkedBridge.linearIndependent_strand_iff`: transversality in a chart.
* `Skein.MarkedBridge.coreLevel_eq_zero`: middle lines over marked points.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {B : Set F}

/-- A band read in a chart along a strand of the crossing is transversal to the vertical of the
chart exactly when it has a component across the strand. -/
theorem linearIndependent_strand_iff [IsManifold (𝓡∂ 2) ∞ F]
    {φ : EuclideanSpace ℝ (Fin 3) → F × ℝ} (hsm : ContMDiff (𝓡 3) thickeningModel ∞ φ)
    (hinj : ∀ p, Injective (mfderiv (𝓡 3) thickeningModel φ p))
    {D : Set (ℝ × ℝ)} {t : ℝ} (hD : UniqueDiffWithinAt ℝ D (t, 0))
    {G : ℝ × ℝ → F × ℝ} {g : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {t₀ v : ℝ} (hv : v ≠ 0)
    (hmem : (t, 0) ∈ D)
    (hev : G =ᶠ[𝓝[D] (t, 0)] fun p => φ (g ((p.1 - t₀) / v, p.2))) {w : Fin 2}
    (hg : DifferentiableAt ℝ g ((t - t₀) / v, 0))
    (hcore : ∀ᶠ X in 𝓝 ((t - t₀) / v), g (X, 0) = crossStrip w (X, 0))
    {d : ℝ} (hd : d ≠ 0) :
    LinearIndependent ℝ
      ![(mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) (1, 0) : Vec3),
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) (0, 1) : Vec3),
        d • (mfderiv (𝓡 3) thickeningModel φ (crossStrip w ((t - t₀) / v, 0)) vertical : Vec3)] ↔
      fderiv ℝ g ((t - t₀) / v, 0) (0, 1) (sideAxis w) ≠ 0 := by
  set X := (t - t₀) / v with hX
  set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := (v⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hA : HasFDerivAt (fun p : ℝ × ℝ => ((p.1 - t₀) / v, p.2)) A (t, 0) := by
    refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
    simpa [div_eq_inv_mul] using ((hasFDerivAt_fst (𝕜 := ℝ) (p := (t, (0 : ℝ)))).sub_const
      t₀).const_mul v⁻¹
  have hcomp : HasFDerivAt (fun p : ℝ × ℝ => g ((p.1 - t₀) / v, p.2))
      ((fderiv ℝ g (X, 0)).comp A) (t, 0) :=
    HasFDerivAt.comp (t, (0 : ℝ)) (g := g) hg.hasFDerivAt hA
  let Φ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Vec3 := mfderiv (𝓡 3) thickeningModel φ (g (X, 0))
  have hval : ∀ u, (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel G D (t, 0) u : Vec3) =
      Φ (fderiv ℝ g (X, 0) (A u)) := by
    intro u
    rw [hev.mfderivWithin_eq (hev.self_of_nhdsWithin hmem)]
    have h := ((hsm.mdifferentiableAt (by simp)).hasMFDerivAt.comp (t, (0 : ℝ))
      hcomp.hasMFDerivAt).hasMFDerivWithinAt (s := D)
    exact DFunLike.congr_fun (h.mfderivWithin hD.uniqueMDiffWithinAt) u
  have hgX : g (X, 0) = crossStrip w (X, 0) := hcore.self_of_nhds
  -- the derivative along the strand
  set a := fderiv ℝ g (X, 0) (1, 0) with ha
  set b := fderiv ℝ g (X, 0) (0, 1) with hb
  have hline : HasDerivAt (fun Y : ℝ => ((Y, 0) : ℝ × ℝ)) (1, 0) X :=
    (hasDerivAt_id X).prodMk (hasDerivAt_const X (0 : ℝ))
  have hga : HasDerivAt (fun Y => g (Y, 0)) a X := hg.hasFDerivAt.comp_hasDerivAt X hline
  have haxis : a (crossAxis w) = 1 ∧ a (sideAxis w) = 0 := by
    have h1 := fun i : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt X hga
    constructor
    · refine (h1 (crossAxis w)).unique ((hasDerivAt_id X).congr_of_eventuallyEq ?_)
      filter_upwards [hcore] with Y hY
      simp [hY]
    · refine (h1 (sideAxis w)).unique ((hasDerivAt_const X (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [hcore] with Y hY
      simp [hY]
  have hA1 : A (1, 0) = (v⁻¹, 0) := by simp [A]
  have hA2 : A (0, 1) = (0, 1) := by simp [A]
  have e1 : fderiv ℝ g (X, 0) (v⁻¹, 0) = v⁻¹ • a := by
    rw [ha, ← map_smul]; simp
  have hvert : crossAxis w ≠ 2 ∧ sideAxis w ≠ 2 := by
    fin_cases w <;> simp [crossAxis, sideAxis]
  have hv0 : ∀ i : Fin 3, i ≠ 2 → (vertical : EuclideanSpace ℝ (Fin 3)) i = 0 := fun i hi => by
    fin_cases i <;> simp [vertical] at hi ⊢
  have hind : LinearIndependent ℝ ![v⁻¹ • a, b, d • (vertical : EuclideanSpace ℝ (Fin 3))] ↔
      b (sideAxis w) ≠ 0 := by
    rw [Fintype.linearIndependent_iff]
    constructor
    · intro hlin hb0
      -- without a component across, the three vectors lie in the plane of the strand
      have := hlin ![v * b (crossAxis w), -1, (b 2 - b (crossAxis w) * a 2) / d] (by
        ext i
        have hi : i = 2 ∨ i = crossAxis w ∨ i = sideAxis w := by
          fin_cases w <;> fin_cases i <;> simp [crossAxis, sideAxis]
        have h2 : (vertical : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by simp [vertical]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        rcases hi with rfl | rfl | rfl
        · rw [h2]; field_simp; ring
        · rw [hv0 _ hvert.1, haxis.1]; field_simp; ring
        · rw [hv0 _ hvert.2, haxis.2, hb0]; ring) 1
      simp at this
    intro hside c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc
    have hx := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x (crossAxis w)) hc
    have hy := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x (sideAxis w)) hc
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, hv0 _ hvert.1,
      hv0 _ hvert.2, haxis.1, haxis.2, mul_zero, add_zero, zero_add, mul_one] at hx hy
    have c1 : c 1 = 0 := (mul_eq_zero.1 hy).resolve_right hside
    have c0 : c 0 = 0 := by simpa [c1, hv] using hx
    have hz := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hc
    simp [c0, c1, vertical] at hz
    intro i
    fin_cases i
    exacts [c0, c1, by simpa [hd] using hz]
  have v1 := hval ((1 : ℝ), (0 : ℝ))
  have v2 := hval ((0 : ℝ), (1 : ℝ))
  rw [hA1, e1] at v1
  rw [hA2] at v2
  erw [v1, v2]
  rw [← hgX]
  have hfun : (⇑Φ.toLinearMap ∘ ![v⁻¹ • a, b, d • (vertical : EuclideanSpace ℝ (Fin 3))]) =
      (![Φ (v⁻¹ • a), Φ b, d • Φ vertical] : Fin 3 → Vec3) := by
    funext i
    fin_cases i <;> simp
  rw [← hind, ← LinearMap.linearIndependent_iff Φ.toLinearMap
    (LinearMap.ker_eq_bot.2 (hinj _)), hfun]
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace F] in
/-- A middle line which ends over marked points is the line of levels of a band. -/
theorem coreLevel_eq_zero {g : ℝ × ℝ → F × ℝ}
    (huniq : ∀ t ∈ ({0, 1} : Set ℝ), ∃! p, p ∈ bandRect ∧ p.1 = t ∧ (g p).1 ∈ B)
    (hend : ∀ b, (g (endTime b, 0)).1 ∈ B) : coreLevel B g = fun _ => 0 := by
  have key : ∀ b, endLevel B g (endTime b) = 0 := fun b => by
    have hmem : endTime b ∈ ({0, 1} : Set ℝ) := by cases b <;> simp [endTime]
    obtain ⟨h1, h2⟩ := Classical.epsilon_spec
      (p := fun s => s ∈ Icc (-1 : ℝ) 1 ∧ (g (endTime b, s)).1 ∈ B) ⟨0, by norm_num, hend b⟩
    exact congrArg Prod.snd ((huniq _ hmem).unique ⟨⟨endTime_mem b, h1⟩, rfl, h2⟩
      ⟨⟨endTime_mem b, by norm_num⟩, rfl, hend b⟩)
  have e0 := key false
  have e1 := key true
  simp only [endTime, cond_false, cond_true] at e0 e1
  funext t
  simp [coreLevel, levelLine, e0, e1]

end Skein.MarkedBridge
