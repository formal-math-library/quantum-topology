/-
The spin-c connections of a spinor bundle are the gauge fields of the frame model.
-/
import Canon.Lemmas.Checks.SeibergWitten.DiracBundle
import Canon.Lemmas.SeibergWitten.Compactness.SpinorSquare
import Canon.Lemmas.SeibergWitten.GaugeGroup.Action

/-!
# Gauge fields and spin-c connections

On a three-manifold with an orthonormal frame let `S` be a spinor bundle and `u` a vector field
whose spinor bundle in the frame model is `S`.  The connections that make `S` a Dirac bundle are
the spin-c connections; in the frame model each of them is `SeibergWitten.spinorDeriv` for exactly
one smooth real one-form `a`, and its Dirac operator is `SeibergWitten.dirac`.

## Main definitions and results

* `Checks.SeibergWitten.IsGaugeField he u Φ cov a`: the gauge field `a` of the connection `cov`.
* `Checks.SeibergWitten.IsDiracConnection.existsUnique_gaugeField`: there is exactly one.
* `Checks.SeibergWitten.IsGaugeField.sum_clifford_eq_dirac`: the Dirac operator.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

/-- A quaternion `s` without real part is determined by its commutator with an imaginary unit `n`
and by its product with it. -/
theorem eq_of_commutator_eq {s n d : ℍ[ℝ]} (hs : s.re = 0) (hn : n.re = 0) (hn1 : n * n = -1)
    (h : s * n - n * s = d) :
    s = -((1 / 2 : ℝ) • (d * n)) - ((2 * (s * n).re) / 2) • n := by
  have h1 : s * n + n * s = ((2 * (s * n).re : ℝ) : ℍ[ℝ]) := by
    ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, hs, hn] <;> ring
  have h2 : (2 : ℝ) • (s * n) = d + ((2 * (s * n).re : ℝ) : ℍ[ℝ]) := by
    rw [← h, ← h1, two_smul]
    abel
  have h3 := congrArg (· * n) h2
  simp only [smul_mul_assoc, mul_assoc, hn1, add_mul, coe_mul_eq_smul] at h3
  simp only [mul_neg, mul_one] at h3
  linear_combination (norm := module) (-1 / 2 : ℝ) • h3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {lc : CovariantDerivative I E (fun x : M => TangentSpace I x)}
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x} {cov : ComplexVectorBundle.Connection I F S}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

/-- The real one-form `a`, given by its components in the frame, is the gauge field of the
connection `cov` of the spinor bundle: it is smooth, and in the frame model the covariant
derivative is the one of the gauge field `A₀ + i a`. -/
structure IsGaugeField (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x) (cov : ComplexVectorBundle.Connection I F S)
    (a : M → Fin 3 → ℝ) : Prop where
  /-- The one-form is smooth. -/
  contMDiff : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a
  /-- The covariant derivative in the frame model. -/
  apply_frame : ∀ ψ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → ∀ x i,
    cov.toFun (fun y => Φ y (ψ y)) x (e i x) =
      Φ x (spinorDeriv he u x (a x) (ψ x) (fun j => frameDeriv e j ψ x) i)

/-- **The spin-c connections are the gauge fields of the frame model.**  A connection which makes
the spinor bundle a Dirac bundle has exactly one gauge field. -/
theorem IsDiracConnection.existsUnique_gaugeField (hD : IsDiracConnection lc c cov)
    (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (h : IsFrameModel F he c u Φ) : ∃! a : M → Fin 3 → ℝ, IsGaugeField he u Φ cov a := by
  have hσ : ∀ q : ℍ[ℝ], CMDiff ∞ (T% fun y => Φ y q) := fun q =>
    (h.contMDiff_iff fun _ => q).2 contMDiff_const
  have hE : ∀ j, CMDiff ∞ (T% (e j)) := fun j => contMDiffOn_univ.1 (he.contMDiffOn j)
  set n : M → ℍ[ℝ] := fun x => imQ (direction he u x) with hn
  have hns : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ n :=
    contMDiff_imQ_direction ⟨h.contMDiff_field, h.field_ne_zero⟩ he
  have hmul : ∀ x q, Complex.I • Φ x q = Φ x (-(q * n x)) := fun x q => by
    rw [← h.map_spinorSMul, spinorSMul, Complex.I_re, Complex.I_im, one_smul, coe_zero, zero_sub,
      mul_neg]
  have hn1 : ∀ x, n x * n x = -1 := fun x => by
    have h1 := hmul x (-(1 * n x))
    rw [← hmul, smul_smul, Complex.I_mul_I, neg_one_smul, ← map_neg, one_mul, neg_mul,
      neg_neg] at h1
    exact ((Φ x).injective h1).symm
  set r : Fin 3 → M → ℍ[ℝ] := fun i x => (Φ x).symm (cov.toFun (fun y => Φ y 1) x (e i x)) with hr
  have hr' : ∀ i x, cov.toFun (fun y => Φ y 1) x (e i x) = Φ x (r i x) := fun i x => by
    rw [hr, LinearEquiv.apply_symm_apply]
  have hrs : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (r i) := fun i => by
    rw [← h.contMDiff_iff]
    simp only [← hr']
    exact (contMDiffOn_univ.1 (cov.contMDiff.contMDiff.contMDiff (σ := fun y => Φ y 1)
      (hσ 1).contMDiffOn)).clm_bundle_apply (hE i)
  have hre : ∀ i x, (r i x).re = 0 := fun i x => by
    have h1 := hD.mfderiv_inner (hσ 1) (hσ 1) x (e i x)
    have h2 : (fun y => ⟪Φ y 1, Φ y 1⟫_ℂ) = fun _ => (1 : ℂ) := funext fun y => by
      rw [h.inner_map]
      exact Complex.ext (by simp [spinorInner]) (by simp [spinorInner, spinorSMul, imQ_re])
    rw [h2, mfderiv_const] at h1
    simp only [hr', h.inner_map] at h1
    have h3 : (0 : ℝ) = (spinorInner (direction he u x) 1 (r i x) +
      spinorInner (direction he u x) (r i x) 1).re := congrArg Complex.re h1
    simp [spinorInner] at h3
    linarith
  have hcomm : ∀ i x, (r i x - (1 / 2 : ℝ) • spinCoeff he i x) * n x -
      n x * (r i x - (1 / 2 : ℝ) • spinCoeff he i x) = frameDeriv e i n x := fun i x => by
    have h1 := hD.apply_frame hlc ho h hns.neg x i
    have h2 : (fun y => Φ y (-n y)) = (fun _ => Complex.I) • fun y => Φ y 1 := funext fun y => by
      rw [Pi.smul_apply', hmul, one_mul]
    have h3 := congrArg (fun T => T (e i x)) (cov.leibniz_complex (f := fun _ => Complex.I) (x := x)
      ((hσ 1 x).mdifferentiableAt (by simp)) mdifferentiableAt_const)
    rw [← h2, mvfderiv_const] at h3
    have h4 : frameDeriv e i (fun y => -n y) x = -frameDeriv e i n x :=
      congrArg (fun T => T (e i x)) (mfderiv_neg (f := n) (x := x))
    have h5 : Φ x (-(r i x * n x)) = Φ x (-frameDeriv e i n x +
        (1 / 2 : ℝ) • (spinCoeff he i x * -n x) +
          -n x * (r i x - (1 / 2 : ℝ) • spinCoeff he i x)) := by
      rw [← hmul, ← hr', ← h4]
      refine Eq.trans ?_ h1
      rw [h3]
      simp
    have h6 := (Φ x).injective h5
    simp only [mul_neg, neg_mul, smul_neg] at h6
    rw [sub_mul, smul_mul_assoc]
    linear_combination (norm := module) -h6
  have hs : ∀ i x, (r i x - (1 / 2 : ℝ) • spinCoeff he i x).re = 0 := fun i x => by
    have h1 : (spinCoeff he i x).re = 0 := rfl
    simp [hre, h1]
  have hform : ∀ ψ : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → ∀ x i,
      cov.toFun (fun y => Φ y (ψ y)) x (e i x) =
        Φ x (spinorDeriv he u x (fun i => 2 * ((r i x - (1 / 2 : ℝ) • spinCoeff he i x) * n x).re)
          (ψ x) (fun j => frameDeriv e j ψ x) i) := fun ψ hψ x i => by
    have h1 := eq_of_commutator_eq (hs i x) (imQ_re _) (hn1 x) (hcomm i x)
    rw [hD.apply_frame hlc ho h hψ]
    refine congrArg (Φ x) ?_
    change _ + ψ x * (r i x - (1 / 2 : ℝ) • spinCoeff he i x) = _
    rw [h1, spinorDeriv]
    simp only [mul_sub, mul_neg, mul_smul_comm, mul_assoc]
    module
  refine ⟨fun x i => 2 * ((r i x - (1 / 2 : ℝ) • spinCoeff he i x) * n x).re, ⟨?_, hform⟩,
    fun a ha => ?_⟩
  · have hss : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => r i x - (1 / 2 : ℝ) • spinCoeff he i x :=
      fun i => by
        have h1 : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => (1 / 2 : ℝ) := contMDiff_const
        exact (hrs i).sub (h1.smul (contMDiff_spinCoeff i))
    exact contMDiff_pi_space.2 fun i => contMDiff_const.mul
      (contMDiff_quaternion_iff.1 (contMDiff_quaternion_mul (hss i) hns)).1
  · funext x i
    have h1 := (Φ x).injective ((ha.apply_frame _ contMDiff_const x i).symm.trans
      (hform (fun _ => 1) contMDiff_const x i))
    have hn0 : n x ≠ 0 := fun h0 => by simpa [h0] using hn1 x
    rw [spinorDeriv, spinorDeriv, sub_right_inj, one_mul] at h1
    have h2 : a x i / 2 = 2 * ((r i x - (1 / 2 : ℝ) • spinCoeff he i x) * n x).re / 2 :=
      smul_left_injective ℝ hn0 h1
    change a x i = 2 * ((r i x - (1 / 2 : ℝ) • spinCoeff he i x) * n x).re
    linarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- **The Dirac operators agree.**  The operator `∑ c(e i) ∇_{e i}` of a connection with the gauge
field `a` is `SeibergWitten.dirac`. -/
theorem IsGaugeField.sum_clifford_eq_dirac {a : M → Fin 3 → ℝ} (ha : IsGaugeField he u Φ cov a)
    (h : IsFrameModel F he c u Φ) {ψ : M → ℍ[ℝ]} (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (x : M) :
    ∑ i, c x (e i x) (cov.toFun (fun y => Φ y (ψ y)) x (e i x)) =
      Φ x (dirac he u x (a x) (ψ x) fun j => frameDeriv e j ψ x) := by
  rw [dirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ha.apply_frame ψ hψ, h.map_clifford]
  simp [Pi.single_apply, ite_smul]

end Checks.SeibergWitten
