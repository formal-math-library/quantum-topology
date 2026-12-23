/-
The integral of three differentials over a coordinate box.
-/
import Canon.Lemmas.FloerAnalysis.SpinPairing.BoxIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A coordinate box

Let the functions `F`, `P`, `Q` on a closed oriented three-manifold be read in a chart box, `P`
there a function of the second coordinate, `Q` of the third, and `F` with constant values on each
of the two faces across the first.  Then the integral of `φ det (e k F, e k P, e k Q)` for the
volume of a positive frame, for `φ` supported in the box and `1` where the product of the three
derivatives is not zero, is the product of the three differences of values and the sign of the
chart (`HeegaardFloer.integral_det_box`).
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module MeasureTheory

noncomputable section

namespace HeegaardFloer

/-- The closed box with the corners `a` and `b`. -/
def coordBox (a b : Fin 3 → ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {z | ∀ i, z i ∈ Icc (a i) (b i)}

/-- The box is compact. -/
theorem isCompact_coordBox (a b : Fin 3 → ℝ) : IsCompact (coordBox a b) := by
  have : coordBox a b = (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' Icc a b := by
    ext z
    simp [coordBox, Pi.le_def, forall_and]
  rw [this]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isClosedEmbedding.isCompact_preimage
    isCompact_Icc

/-- The integral over a box is an iterated integral. -/
theorem integral_coordBox {G : EuclideanSpace ℝ (Fin 3) → ℝ} {a b : Fin 3 → ℝ}
    (hab : ∀ i, a i ≤ b i) (hG : ContinuousOn G (coordBox a b)) :
    ∫ z in coordBox a b, G z =
      ∫ y in a 2..b 2, ∫ x in a 1..b 1, ∫ t in a 0..b 0, G !₂[t, x, y] := by
  set ν : Fin 3 → Measure ℝ := fun i => volume.restrict (Icc (a i) (b i)) with hν
  have hfin : ∀ i, IsFiniteMeasure (ν i) := fun i => ⟨by simp [hν]⟩
  have hint : IntegrableOn G (coordBox a b) volume :=
    hG.integrableOn_compact (isCompact_coordBox a b)
  have hpre : coordBox a b = (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ) ⁻¹'
      (Set.pi univ fun i => Icc (a i) (b i)) := by
    ext z
    simp only [coordBox, mem_preimage, mem_univ_pi]
    rfl
  have hb : (volume : Measure (Fin 3 → ℝ)).restrict (Set.pi univ fun i => Icc (a i) (b i)) =
      Measure.pi ν := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hmp : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
      (volume.restrict (coordBox a b)) (Measure.pi ν) := by
    rw [← hb, hpre]
    exact (PiLp.volume_preserving_ofLp (Fin 3)).restrict_preimage_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding _
  have h2 := measurePreserving_piFinSuccAbove ν 2
  have h1 := measurePreserving_piFinTwo fun j : Fin 2 => ν ((2 : Fin 3).succAbove j)
  let Ψ : ℝ × ℝ × ℝ → ℝ := fun p => G !₂[p.2.1, p.2.2, p.1]
  have hall : MeasurePreserving
      ((Prod.map id (MeasurableEquiv.piFinTwo fun _ => ℝ)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ∘
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ))
      (volume.restrict (coordBox a b)) ((ν 2).prod ((ν 0).prod (ν 1))) :=
    ((MeasurePreserving.id (ν 2)).prod h1).comp (h2.comp hmp)
  have hemb : MeasurableEmbedding
      ((Prod.map id (MeasurableEquiv.piFinTwo fun _ => ℝ)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ∘
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo fun _ => ℝ)).measurableEmbedding
      |>.comp (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)).measurableEmbedding.comp
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding)
  have hG' : ∀ z : EuclideanSpace ℝ (Fin 3), Ψ (((Prod.map id (MeasurableEquiv.piFinTwo fun _ => ℝ)) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ∘
        (WithLp.ofLp : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)) z) = G z := by
    intro z
    refine congrArg G ?_
    ext i
    fin_cases i <;> rfl
  have hΨ : Integrable Ψ ((ν 2).prod ((ν 0).prod (ν 1))) := by
    rw [← hall.integrable_comp_emb hemb]
    exact hint.congr (Filter.Eventually.of_forall fun z => (hG' z).symm)
  have e : ∀ i, ∀ f : ℝ → ℝ, ∫ t, f t ∂ν i = ∫ t in a i..b i, f t := fun i f => by
    rw [intervalIntegral.integral_of_le (hab i), hν, integral_Icc_eq_integral_Ioc]
  calc ∫ z in coordBox a b, G z = ∫ p, Ψ p ∂(ν 2).prod ((ν 0).prod (ν 1)) := by
        rw [← hall.integral_comp hemb]
        simp only [hG']
    _ = ∫ y, ∫ q, Ψ (y, q) ∂(ν 0).prod (ν 1) ∂ν 2 := integral_prod _ hΨ
    _ = ∫ y, ∫ x, ∫ t, G !₂[t, x, y] ∂ν 0 ∂ν 1 ∂ν 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hΨ.prod_right_ae] with y hy
        exact integral_prod_symm _ hy
    _ = _ := by simp only [e]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Three differentials over a box.**  In the box `F` is `f₀` on the face `z 0 = a 0` and `f₁`
on the face `z 0 = b 0`, and `P`, `Q` are `p (z 1)`, `q (z 2)`; `φ` vanishes off the box and is
`1` where the three derivatives are not all zero. -/
theorem integral_det_box (o : Manifold.Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {φ F P Q : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hF : ContMDiff I 𝓘(ℝ) ∞ F)
    (hP : ContMDiff I 𝓘(ℝ) ∞ P) (hQ : ContMDiff I 𝓘(ℝ) ∞ Q)
    {g : EuclideanSpace ℝ (Fin 3) → M} {a b : Fin 3 → ℝ} (hab : ∀ i, a i ≤ b i)
    (hg : ∀ z ∈ coordBox a b,
      ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ g z) (hinj : InjOn g (coordBox a b))
    (hsupp : ∀ x, φ x ≠ 0 → x ∈ g '' coordBox a b) {σ : ℝ}
    (hσ : ∀ z ∈ coordBox a b, 0 < σ * (he.toBasisAt (mem_univ (g z))).det fun k =>
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I g z (EuclideanSpace.single k 1))
    (hσ1 : σ = 1 ∨ σ = -1) {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q)
    (hPg : ∀ z ∈ coordBox a b, P ∘ g =ᶠ[𝓝 z] fun z => p (z 1))
    (hQg : ∀ z ∈ coordBox a b, Q ∘ g =ᶠ[𝓝 z] fun z => q (z 2))
    (hφ1 : ∀ z ∈ coordBox a b,
      fderiv ℝ (F ∘ g) z (EuclideanSpace.single 0 1) * deriv p (z 1) * deriv q (z 2) ≠ 0 →
        φ (g z) = 1)
    {f₀ f₁ : ℝ} (hf₀ : ∀ z ∈ coordBox a b, z 0 = a 0 → F (g z) = f₀)
    (hf₁ : ∀ z ∈ coordBox a b, z 0 = b 0 → F (g z) = f₁) :
    ∫ x, φ x * (Matrix.of fun j k => frameDeriv e k (![F, P, Q] j) x).det ∂frameVolume e =
      σ * ((f₁ - f₀) * (p (b 1) - p (a 1)) * (q (b 2) - q (a 2))) := by
  have hh : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (![F, P, Q] j) := by
    intro j
    fin_cases j <;> assumption
  rw [integral_det_frameDeriv_eq o he ho hφ hh (isCompact_coordBox a b).measurableSet
    (fun z hz => (hg z hz).mdifferentiableAt (by simp)) hinj hsupp hσ hσ1]
  congr 1
  set D : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z => fderiv ℝ (F ∘ g) z (EuclideanSpace.single 0 1) with hDdef
  have hcoord : ∀ (r : ℝ → ℝ), ContDiff ℝ ∞ r → ∀ (i : Fin 3) (z : EuclideanSpace ℝ (Fin 3))
      (k : Fin 3), fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) => r (w i)) z
        (EuclideanSpace.single k 1) = if i = k then deriv r (z i) else 0 := by
    intro r hr i z k
    have h := (hr.differentiable (by simp) (z i)).hasDerivAt.comp_hasFDerivAt z
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [show (fun w : EuclideanSpace ℝ (Fin 3) => r (w i)) =
      r ∘ ⇑(EuclideanSpace.proj (𝕜 := ℝ) i) from rfl, h.fderiv]
    by_cases hik : i = k
    · subst hik
      simp
    · simp [hik]
  have hpt : ∀ z ∈ coordBox a b, φ (g z) * (Matrix.of fun j k =>
      fderiv ℝ (![F, P, Q] j ∘ g) z (EuclideanSpace.single k 1)).det =
      D z * deriv p (z 1) * deriv q (z 2) := by
    intro z hz
    have h1 : ∀ k, fderiv ℝ (P ∘ g) z (EuclideanSpace.single k 1) =
        if (1 : Fin 3) = k then deriv p (z 1) else 0 := fun k => by
      rw [(hPg z hz).fderiv_eq]
      exact hcoord p hp 1 z k
    have h2 : ∀ k, fderiv ℝ (Q ∘ g) z (EuclideanSpace.single k 1) =
        if (2 : Fin 3) = k then deriv q (z 2) else 0 := fun k => by
      rw [(hQg z hz).fderiv_eq]
      exact hcoord q hq 2 z k
    have hdet : (Matrix.of fun j k =>
        fderiv ℝ (![F, P, Q] j ∘ g) z (EuclideanSpace.single k 1)).det =
        D z * deriv p (z 1) * deriv q (z 2) := by
      rw [Matrix.det_fin_three]
      simp [h1, h2, hDdef]
    rw [hdet]
    by_cases h0 : D z * deriv p (z 1) * deriv q (z 2) = 0
    · rw [h0, mul_zero]
    · rw [hφ1 z hz h0, one_mul]
  have hFg : ∀ z ∈ coordBox a b, ContDiffAt ℝ ∞ (F ∘ g) z := fun z hz =>
    ((hF (g z)).comp z (hg z hz)).contDiffAt
  have hcont : ContinuousOn (fun z => D z * deriv p (z 1) * deriv q (z 2)) (coordBox a b) := by
    refine ((ContinuousOn.mul (fun z hz => ?_) ?_).mul ?_)
    · exact ((((hFg z hz).fderiv_right (m := 0) (by simp)).continuousAt).clm_apply
        continuousAt_const).continuousWithinAt
    · exact ((hp.continuous_deriv (by simp)).comp (by fun_prop)).continuousOn
    · exact ((hq.continuous_deriv (by simp)).comp (by fun_prop)).continuousOn
  rw [setIntegral_congr_fun (isCompact_coordBox a b).measurableSet hpt,
    integral_coordBox hab hcont]
  have hinner : ∀ y ∈ Icc (a 2) (b 2), ∀ x ∈ Icc (a 1) (b 1),
      ∫ t in a 0..b 0, D !₂[t, x, y] = f₁ - f₀ := by
    intro y hy x hx
    have hmem : ∀ t ∈ Icc (a 0) (b 0), !₂[t, x, y] ∈ coordBox a b := fun t ht i => by
      fin_cases i <;> simp_all
    have hd : ∀ t ∈ Icc (a 0) (b 0),
        HasDerivAt (fun t => (F ∘ g) !₂[t, x, y]) (D !₂[t, x, y]) t := fun t ht => by
      have hline : HasDerivAt (fun t : ℝ => (!₂[t, x, y] : EuclideanSpace ℝ (Fin 3)))
          (EuclideanSpace.single 0 1) t := by
        have hl : HasDerivAt (fun t : ℝ => (!₂[0, x, y] : EuclideanSpace ℝ (Fin 3)) +
            t • EuclideanSpace.single 0 (1 : ℝ)) (EuclideanSpace.single 0 1) t := by
          simpa using ((hasDerivAt_id t).smul_const
            (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add !₂[0, x, y]
        refine hl.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        ext i
        fin_cases i <;> simp
      exact ((hFg _ (hmem t ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline
    have hc : ContinuousOn (fun t => D !₂[t, x, y]) (Icc (a 0) (b 0)) := fun t ht =>
      ((((hFg _ (hmem t ht)).fderiv_right (m := 0) (by simp)).continuousAt.comp
        (f := fun t : ℝ => (!₂[t, x, y] : EuclideanSpace ℝ (Fin 3))) (by fun_prop)).clm_apply
        continuousAt_const).continuousWithinAt
    rw [← uIcc_of_le (hab 0)] at hd hc
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    show F (g _) - F (g _) = _
    rw [hf₁ _ (hmem _ (right_mem_Icc.2 (hab 0))) (by simp),
      hf₀ _ (hmem _ (left_mem_Icc.2 (hab 0))) (by simp)]
  have hder : ∀ (r : ℝ → ℝ), ContDiff ℝ ∞ r → ∀ c d, ∫ t in c..d, deriv r t = r d - r c :=
    fun r hr c d => intervalIntegral.integral_deriv_eq_sub
      (fun t _ => hr.differentiable (by simp) t)
      ((hr.continuous_deriv (by simp)).intervalIntegrable c d)
  calc ∫ y in a 2..b 2, ∫ x in a 1..b 1, ∫ t in a 0..b 0,
        D !₂[t, x, y] * deriv p ((!₂[t, x, y] : EuclideanSpace ℝ (Fin 3)) 1) *
          deriv q ((!₂[t, x, y] : EuclideanSpace ℝ (Fin 3)) 2) =
      ∫ y in a 2..b 2, ∫ x in a 1..b 1, (f₁ - f₀) * deriv p x * deriv q y := by
        refine intervalIntegral.integral_congr fun y hy => intervalIntegral.integral_congr
          fun x hx => ?_
        rw [uIcc_of_le (hab _)] at hy hx
        simp only [Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero,
          intervalIntegral.integral_mul_const, hinner y hy x hx]
        simp
    _ = _ := by
        simp only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          hder p hp, hder q hq]

end HeegaardFloer
