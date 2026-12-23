/-
The form of the complex connection of a changed trivialisation in a frame.
-/
import Canon.Lemmas.Bordism.P1.TwistParallel
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.CollarForm

/-!
# The complex connection in the frame of the collar

Let the outward normal and the frame `τ` be parallel near the boundary for a connection `∇`.  In the
frame `τ` the connection `∇` changed by `g⁻¹ dg` has as form the cut-off times `g⁻¹ dg`, and so its
Pontryagin integrand is a multiple of the trace of the cube of `g⁻¹ dg`.

## Main definitions

* `BordismB.chartTwist`: the form `g⁻¹ dg` in a chart.

## Main results

* `BordismB.complexForm_twist_gauge`: the form of the connection in the frame.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

open Manifold3.KKT

/-- The commutator with the multiplication by `i`. -/
def commutatorI (n : ℕ) : ComplexEnd n →L[ℝ] ComplexEnd n :=
  ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ) (mulI n) -
    (ContinuousLinearMap.compL ℝ (Fin n → ℂ) (Fin n → ℂ) (Fin n → ℂ)).flip (mulI n)

/-- An endomorphism is complex linear when its commutator vanishes. -/
theorem commutatorI_eq_zero_iff {n : ℕ} {X : ComplexEnd n} :
    commutatorI n X = 0 ↔ Commute (mulI n) X := sub_eq_zero

/-- The derivative of a family of complex-linear endomorphisms is complex linear. -/
theorem commute_mvfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Q : Type*} [TopologicalSpace Q]
    [ChartedSpace H Q] {n : ℕ} {T : Q → ComplexEnd n} {q : Q}
    (hT : MDifferentiableAt I 𝓘(ℝ, ComplexEnd n) T q) (h : ∀ᶠ y in 𝓝 q, Commute (mulI n) (T y))
    (v : TangentSpace I q) : Commute (mulI n) (show ComplexEnd n from mvfderiv I T q v) := by
  rw [← commutatorI_eq_zero_iff]
  have h1 := (commutatorI n).hasFDerivAt.hasMFDerivAt.comp q hT.hasMFDerivAt
  have h2 : (commutatorI n ∘ T) =ᶠ[𝓝 q] fun _ => (0 : ComplexEnd n) :=
    h.mono fun y hy => commutatorI_eq_zero_iff.2 hy
  have h3 := h1.mfderiv.symm.trans (h2.mfderiv_eq.trans mfderiv_const)
  exact DFunLike.congr_fun h3 v

/-- A common factor and a common multiple of two terms. -/
theorem smul_mul_add_smul_mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] (r : ℝ) (s x y : R) :
    r • (s * x) + r • (s * y) = s * r • (x + y) := by
  rw [mul_smul_comm, mul_add, smul_add]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  (W : BordismB.Bounding (𝓡 3) M o)
  {τ : (x : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) x}
  {g : M → ComplexEnd 3}
  {cov : CovariantDerivative boundingCorners BoundingModel
    (fun x : W.carrier => TangentSpace boundingCorners x)}

variable (g) in
/-- The form `g⁻¹ dg` in the chart at `c`. -/
def chartTwist (c : W.carrier) (y : BoundingModel) : BoundingModel →L[ℝ] ComplexEnd 4 :=
  (ContinuousLinearMap.compL ℝ (Fin 4 → ℂ) (Fin 4 → ℂ) (Fin 4 → ℂ)
    (Ring.inverse (twistLift W g ((extChartAt boundingCorners c).symm y)))).comp
    (fderivWithin ℝ (twistLift W g ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) y)

/-- The form `g⁻¹ dg` in a chart and at a point. -/
theorem chartTwist_eq (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) {c : W.carrier}
    {p : EuclideanHalfSpace 1 × M} (hc : W.collar p ∈ (extChartAt boundingCorners c).source)
    (w : BoundingModel) :
    chartTwist W g c (extChartAt boundingCorners c (W.collar p)) w =
      twistForm W g (W.collar p)
        (tangentCoordChange boundingCorners c (W.collar p) (W.collar p) w) := by
  have h := mvfderiv_tangentCoordChange hc
    ((contMDiffAt_twistLift W hg p).mdifferentiableAt (by simp)) w
  refine Eq.trans ?_ (congrArg (Ring.inverse (twistLift W g (W.collar p)) * ·) h.symm)
  show Ring.inverse (twistLift W g ((extChartAt boundingCorners c).symm
    (extChartAt boundingCorners c (W.collar p)))) * _ = _
  rw [(extChartAt boundingCorners c).left_inv hc]
  rfl

/-- The form `g⁻¹ dg` is complex linear. -/
theorem commute_twistForm (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
    (hgc : ∀ x, Commute (mulI 3) (g x)) (p : EuclideanHalfSpace 1 × M) (v : BoundingModel) :
    Commute (mulI 4) (twistForm W g (W.collar p) v) := by
  have h : ∀ᶠ y in 𝓝 (W.collar p), Commute (mulI 4) (twistLift W g y) := by
    filter_upwards [(isOpen_range_collar W).mem_nhds (mem_range_self p)] with y ⟨a, ha⟩
    rw [← ha, twistLift, collarLift_collar]
    exact commute_extendEnd (hgc a.2)
  have hinv : Commute (mulI 4) (Ring.inverse (twistLift W g (W.collar p))) := by
    obtain ⟨u, hu⟩ := isUnit_twistLift W hgu p
    have h1 := h.self_of_nhds
    rw [← hu] at h1 ⊢
    rw [Ring.inverse_unit]
    exact h1.units_inv_right
  exact hinv.mul_right
    (commute_mvfderiv ((contMDiffAt_twistLift W hg p).mdifferentiableAt (by simp)) h v)

/-- The field of bilinear maps on a vector given in the frame. -/
theorem twistField_frame (φ : ℂ →L[ℝ] ℝ) (ε : ℝ) (p : EuclideanHalfSpace 1 × M)
    (w : TangentSpace boundingCorners (W.collar p)) (u : BoundingModel) :
    twistField W τ g φ ε (W.collar p) w (collarFrameMap W τ (W.collar p) u) =
      collarFrameMap W τ (W.collar p)
        (collarCut W ε (W.collar p) • partEnd φ (twistForm W g (W.collar p) w) u) :=
  (congrArg (fun z => collarCut W ε (W.collar p) • collarFrameMap W τ (W.collar p)
      (partEnd φ (twistForm W g (W.collar p) w) z))
    (ringInverse_apply (isUnit_of_bijective
      (bijective_collarFrameMap W τ (mem_range_self p))) u)).trans
      (map_smul (collarFrameMap W τ (W.collar p)) _ _).symm

/-- **The complex connection in the frame `τ`.** -/
theorem complexForm_twist_gauge
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => τ x (EuclideanSpace.single i 1)) univ)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ComplexEnd 3) ∞ g) (hgu : ∀ x, IsUnit (g x))
    (hgc : ∀ x, Commute (mulI 3) (g x)) {δ : ℝ}
    (hpar : ∀ (i : Fin 4) (s : (x : W.carrier) → TangentSpace boundingCorners x),
      (∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ →
        s (W.collar p) =
          mfderiv boundingCorners boundingCorners W.collar p (collarFrame τ p i)) →
      ∀ p : EuclideanHalfSpace 1 × M, p.1.1 0 < δ → cov s (W.collar p) = 0)
    {c : W.carrier} {p : EuclideanHalfSpace 1 × M} (hp : p.1.1 0 < δ)
    (hc : W.collar p ∈ (extChartAt boundingCorners c).source) (w : BoundingModel) :
    fderivWithin ℝ (fun y => complexify (frameCoord W τ c ((extChartAt boundingCorners c).symm y)))
        (range boundingCorners) (extChartAt boundingCorners c (W.collar p)) w +
      complexForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
          (twistField W τ g Complex.imCLM δ) c (extChartAt boundingCorners c (W.collar p)) w *
        complexify (frameCoord W τ c (W.collar p)) =
      complexify (frameCoord W τ c (W.collar p)) *
        (collarCut W δ (W.collar p) •
          chartTwist W g c (extChartAt boundingCorners c (W.collar p)) w) := by
  set q := W.collar p with hq
  set S := frameCoord W τ c q with hS
  set X := twistForm W g q (tangentCoordChange boundingCorners c q q w) with hX
  have hfield : ∀ (φ : ℂ →L[ℝ] ℝ) (u : BoundingModel), tangentCoordChange boundingCorners q c q
      (twistField W τ g φ δ q (tangentCoordChange boundingCorners c q q w)
        (coordField c (S u) q)) = collarCut W δ q • (S * partEnd φ X) u := fun φ u => by
    have h1 : coordField c (S u) q = collarFrameMap W τ q u := (frameField_eq_coord W hc u).symm
    refine (congrArg (fun z : BoundingModel => tangentCoordChange boundingCorners q c q
      (twistField W τ g φ δ q (tangentCoordChange boundingCorners c q q w) z)) h1).trans ?_
    refine (congrArg (tangentCoordChange boundingCorners q c q)
      (twistField_frame W φ δ p (tangentCoordChange boundingCorners c q q w) u)).trans ?_
    exact map_smul S _ _
  have hA : connectionForm (addBilinear cov (twistField W τ g Complex.reCLM δ)) c
      (extChartAt boundingCorners c q) w * S =
      connectionForm cov c (extChartAt boundingCorners c q) w * S +
        collarCut W δ q • (S * partEnd Complex.reCLM X) := by
    refine ContinuousLinearMap.ext fun u => ?_
    rw [mul_apply_eq_comp, add_apply, mul_apply_eq_comp, smul_apply,
      connectionForm_addBilinear_apply cov _ hc w (S u), hfield Complex.reCLM u]
  have hb : bilinearForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
      (twistField W τ g Complex.imCLM δ) c (extChartAt boundingCorners c q) w * S =
      collarCut W δ q • (S * partEnd Complex.imCLM X) := by
    refine ContinuousLinearMap.ext fun u => ?_
    rw [mul_apply_eq_comp, smul_apply, bilinearForm_apply _ _ hc w (S u), hfield Complex.imCLM u]
  have hC : complexForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
      (twistField W τ g Complex.imCLM δ) c (extChartAt boundingCorners c q) w * complexify S =
      complexify (connectionForm cov c (extChartAt boundingCorners c q) w * S) +
        complexify S * (collarCut W δ q • X) := by
    have h1 : complexForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
        (twistField W τ g Complex.imCLM δ) c (extChartAt boundingCorners c q) w =
        complexify (connectionForm (addBilinear cov (twistField W τ g Complex.reCLM δ)) c
          (extChartAt boundingCorners c q) w) + complexifyMul Complex.I
            (bilinearForm (addBilinear cov (twistField W τ g Complex.reCLM δ))
              (twistField W τ g Complex.imCLM δ) c (extChartAt boundingCorners c q) w) := rfl
    rw [h1, add_mul, ← complexifyMul_mul, ← complexifyMul_mul, hA, hb, map_add, map_smul, map_smul,
      complexify_mul_complexifyMul _ S, complexify_mul_complexifyMul _ S, add_assoc,
      smul_mul_add_smul_mul, complexify_partEnd (commute_twistForm W hg hgu hgc p _)]
  have hmem := (extChartAt boundingCorners c).map_source hc
  have hSd : DifferentiableWithinAt ℝ (frameCoord W τ c ∘ (extChartAt boundingCorners c).symm)
      (range boundingCorners) (extChartAt boundingCorners c q) :=
    (contDiffWithinAt_comp_symm W hc (contMDiffAt_frameCoord W hτ hc)).differentiableWithinAt
      (by simp)
  have hd := fderivWithin_clm_comp (boundingCorners.uniqueDiffOn _
    (extChartAt_target_subset_range c hmem)) hSd complexify w
  have hflat := frameCoord_parallel W hτ hpar hp hc w
  rw [hC, chartTwist_eq W hg hc, ← add_assoc]
  refine (congrArg (· + complexify S * (collarCut W δ q • X)) ?_).trans (zero_add _)
  refine (congrArg (· + _) hd).trans ((map_add complexify _ _).symm.trans ?_)
  exact (congrArg complexify hflat).trans (map_zero complexify)

end BordismB

end
