/-
The linearised equation of a strip read in a holomorphic coordinate of the manifold.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.HeegaardFloer.StandardDisk
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The linearised equation in holomorphic coordinates

Let `H (x, v)` be a chart family along the strip followed by a holomorphic coordinate of the
manifold.  For the complex structure the coefficients of the equation in the chart family satisfy
`∂_v H ∘ a = i ∘ ∂_v H` and `∂_v H b = ∂_s H + i ∂_t H`.  Differentiating these identities along a
section `δ` at a solution `ξ` shows that `∂_v H` carries the linearised equation at `ξ` to the
Cauchy-Riemann operator of the vector `∂_v H δ` in the coordinate: the linearised equation of a
holomorphic strip is the Cauchy-Riemann equation of its variations.

## Main results

* `FloerAnalysis.dbar_fderiv_comp`: the identity for abstract coefficients.
* `FloerAnalysis.fibreDeriv_chartA_smulI`: the two identities for a holomorphic coordinate.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- **The linearised equation in coordinates.** When `∂_v H ∘ a = L ∘ ∂_v H` and
`∂_v H b = ∂_s H + L ∂_t H` near a point of the graph of a solution `ξ` of
`ξ_s + a ξ_t + b = 0`, the derivative `∂_v H` carries the linearised equation at `δ` to
`η_s + L η_t` for the variation `η = ∂_v H δ`. -/
theorem dbar_fderiv_comp {H : (ℝ × ℝ) × E → W} {a : (ℝ × ℝ) × E → E →L[ℝ] E}
    {b : (ℝ × ℝ) × E → E} {L : W →L[ℝ] W} {ξ δ : ℝ × ℝ → E} {x : ℝ × ℝ}
    (hH : ContDiffAt ℝ 2 H (x, ξ x))
    (ha : ∀ᶠ v in 𝓝 (ξ x), ∀ w, fderiv ℝ H (x, v) (0, a (x, v) w) = L (fderiv ℝ H (x, v) (0, w)))
    (hb : ∀ᶠ v in 𝓝 (ξ x), fderiv ℝ H (x, v) (0, b (x, v)) =
      fderiv ℝ H (x, v) ((1, 0), 0) + L (fderiv ℝ H (x, v) ((0, 1), 0)))
    (had : DifferentiableAt ℝ (fun v => a (x, v)) (ξ x))
    (hbd : DifferentiableAt ℝ (fun v => b (x, v)) (ξ x))
    (hξ : DifferentiableAt ℝ ξ x) (hδ : DifferentiableAt ℝ δ x)
    (hzero : fderiv ℝ ξ x (1, 0) + a (x, ξ x) (fderiv ℝ ξ x (0, 1)) + b (x, ξ x) = 0) :
    fderiv ℝ (fun y => fderiv ℝ H (y, ξ y) (0, δ y)) x (1, 0) +
        L (fderiv ℝ (fun y => fderiv ℝ H (y, ξ y) (0, δ y)) x (0, 1)) =
      fderiv ℝ H (x, ξ x) (0, fderiv ℝ δ x (1, 0) + a (x, ξ x) (fderiv ℝ δ x (0, 1)) +
        fderiv ℝ (fun v => a (x, v)) (ξ x) (δ x) (fderiv ℝ ξ x (0, 1)) +
        fderiv ℝ (fun v => b (x, v)) (ξ x) (δ x)) := by
  set G := fderiv ℝ H (x, ξ x) with hG
  set G₂ := fderiv ℝ (fderiv ℝ H) (x, ξ x) with hG₂
  have hd : HasFDerivAt (fderiv ℝ H) G₂ (x, ξ x) :=
    ((hH.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hsymm : ∀ u w, G₂ u w = G₂ w u := fun u w =>
    (hH.isSymmSndFDerivAt (by simp)).eq u w
  -- the variation in coordinates
  have hη : ∀ e : ℝ × ℝ, fderiv ℝ (fun y => fderiv ℝ H (y, ξ y) (0, δ y)) x e =
      G₂ (e, fderiv ℝ ξ x e) (0, δ x) + G (0, fderiv ℝ δ x e) := by
    intro e
    have h := (hd.comp x ((hasFDerivAt_id x).prodMk hξ.hasFDerivAt)).clm_apply
      ((hasFDerivAt_const (0 : ℝ × ℝ) x).prodMk hδ.hasFDerivAt)
    simp only [Function.comp_def, id_eq] at h
    rw [h.fderiv]
    simp [hG, add_comm]
  -- the two identities differentiated along the fibre at the section
  have hin : HasFDerivAt (fun v : E => (x, v)) (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E) (ξ x) :=
    hasFDerivAt_prodMk_right x (ξ x)
  have hdv := hd.comp (ξ x) hin
  have e₁ : ∀ v w, G₂ (0, v) (0, a (x, ξ x) w) + G (0, fderiv ℝ (fun v => a (x, v)) (ξ x) v w) =
      L (G₂ (0, v) (0, w)) := by
    intro v w
    have h₁ := hdv.clm_apply ((hasFDerivAt_const (0 : ℝ × ℝ) (ξ x)).prodMk
      (had.hasFDerivAt.clm_apply (hasFDerivAt_const w (ξ x))))
    have h₂ : HasFDerivAt (fun u => fderiv ℝ H (x, u) (0, a (x, u) w)) _ (ξ x) :=
      (L.hasFDerivAt.comp (ξ x) (hdv.clm_apply (hasFDerivAt_const ((0 : ℝ × ℝ), w) (ξ x)))
        ).congr_of_eventuallyEq (ha.mono fun u hu => hu w)
    have := DFunLike.congr_fun (h₁.unique h₂) v
    simpa [hG, add_comm] using this
  have e₂ : ∀ v, G₂ (0, v) (0, b (x, ξ x)) + G (0, fderiv ℝ (fun v => b (x, v)) (ξ x) v) =
      G₂ (0, v) ((1, 0), 0) + L (G₂ (0, v) ((0, 1), 0)) := by
    intro v
    have h₁ := hdv.clm_apply ((hasFDerivAt_const (0 : ℝ × ℝ) (ξ x)).prodMk hbd.hasFDerivAt)
    have h₂ : HasFDerivAt (fun u => fderiv ℝ H (x, u) (0, b (x, u))) _ (ξ x) :=
      ((hdv.clm_apply (hasFDerivAt_const (((1, 0) : ℝ × ℝ), (0 : E)) (ξ x))).add
        (L.hasFDerivAt.comp (ξ x) (hdv.clm_apply
          (hasFDerivAt_const (((0, 1) : ℝ × ℝ), (0 : E)) (ξ x))))).congr_of_eventuallyEq hb
    have := DFunLike.congr_fun (h₁.unique h₂) v
    simpa [hG, add_comm] using this
  have hLG : ∀ w, G (0, a (x, ξ x) w) = L (G (0, w)) := fun w => ha.self_of_nhds w
  have hbz : b (x, ξ x) = -(fderiv ℝ ξ x (1, 0) + a (x, ξ x) (fderiv ℝ ξ x (0, 1))) :=
    eq_neg_of_add_eq_zero_right hzero
  have hsplit : ∀ (e : ℝ × ℝ) (u : E), ((e, u) : (ℝ × ℝ) × E) = (e, 0) + (0, u) := fun e u => by
    simp
  have hz : ∀ u u' : E, ((0 : ℝ × ℝ), u + u') = ((0 : ℝ × ℝ), u) + ((0 : ℝ × ℝ), u') :=
    fun u u' => by simp
  have hn : ∀ u : E, ((0 : ℝ × ℝ), -u) = -((0 : ℝ × ℝ), u) := fun u => by simp
  have h₁ := e₁ (δ x) (fderiv ℝ ξ x (0, 1))
  have h₂ := e₂ (δ x)
  rw [hbz, hn, map_neg, hz, map_add] at h₂
  rw [hη, hη, map_add, hsymm _ (0, δ x), hsymm _ (0, δ x), hsplit ((1, 0) : ℝ × ℝ),
    hsplit ((0, 1) : ℝ × ℝ), map_add, map_add, map_add, hz, hz, hz, map_add, map_add, map_add,
    hLG]
  linear_combination (norm := abel) -(h₁ + h₂)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {X : Type*} [TopologicalSpace X]
  [ChartedSpace F X]

/-- For the complex structure the coefficients of the equation in a chart family satisfy, in a
holomorphic coordinate `e` of the manifold, the two identities of `dbar_fderiv_comp`. -/
theorem fibreDeriv_chartA_smulI {Φ : (ℝ × ℝ) × F → X} {q : (ℝ × ℝ) × F} {e : X → F}
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × F) 𝓘(ℝ, F) Φ q)
    (he : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, F) e (Φ q))
    (hf : (GLUB.fibreDeriv Φ q).IsInvertible) :
    (∀ w, fderiv ℝ (e ∘ Φ) q (0, GLUB.chartA Φ HeegaardFloer.StandardDisk.smulI q w) =
      ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F)
        (fderiv ℝ (e ∘ Φ) q (0, w))) ∧
    fderiv ℝ (e ∘ Φ) q (0, GLUB.chartB Φ HeegaardFloer.StandardDisk.smulI q) =
      fderiv ℝ (e ∘ Φ) q ((1, 0), 0) +
        ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F)
          (fderiv ℝ (e ∘ Φ) q ((0, 1), 0)) := by
  obtain ⟨hec, hed⟩ := he.hasMFDerivAt
  have her : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, F) e (Φ q) :=
    HasMFDerivAt.mdifferentiableAt
      (f' := (mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) e (Φ q)).restrictScalars ℝ)
      ⟨hec, hed.restrictScalars ℝ⟩
  set De : F →L[ℝ] F := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) e (Φ q) with hDe
  have hw : ∀ w, fderiv ℝ (e ∘ Φ) q w = De (GLUB.flatDeriv Φ q w) := fun w => by
    have h := mfderiv_comp (I := 𝓘(ℝ, (ℝ × ℝ) × F)) (I' := 𝓘(ℝ, F)) (I'' := 𝓘(ℝ, F)) q her hΦ
    rw [mfderiv_eq_fderiv] at h
    exact ContinuousLinearMap.ext_iff.1 h w
  have hI : ∀ v, De (((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F) v) =
      ((Complex.I • ContinuousLinearMap.id ℂ F).restrictScalars ℝ : F →L[ℝ] F) (De v) := fun v =>
    HeegaardFloer.ModuliTransport.mfderiv_real_smul_I he v
  refine ⟨fun w => ?_, ?_⟩
  · rw [hw, hw]
    show De (GLUB.fibreDeriv Φ q (GLUB.chartA Φ HeegaardFloer.StandardDisk.smulI q w)) = _
    simp only [GLUB.chartA, ContinuousLinearMap.comp_apply, hf.self_apply_inverse]
    exact hI _
  · rw [hw, hw, hw]
    show De (GLUB.fibreDeriv Φ q (GLUB.chartB Φ HeegaardFloer.StandardDisk.smulI q)) = _
    rw [GLUB.chartB, hf.self_apply_inverse, map_add]
    exact congrArg _ (hI _)

end FloerAnalysis
