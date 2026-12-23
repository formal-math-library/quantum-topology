/-
The connections that make a spinor bundle a Dirac bundle, in an orthonormal frame.
-/
import Canon.Geometry.Manifold.VectorBundle.ComplexConnection
import Canon.Lemmas.Checks.SeibergWitten.SpinorBundle
import Canon.Lemmas.Manifold.FrameStokes
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-!
# Dirac bundles in an orthonormal frame

A spinor bundle `S` with a connection that is compatible with the Hermitian metric and with
Clifford multiplication, for the Levi-Civita connection of the tangent bundle, is a Dirac bundle.
In the frame model the covariant derivative of the spinor `ψ` along the field `e i` is
`e i ψ + (1/2) Γ_i ψ + ψ s_i`, with the spin connection `Γ_i` of the frame and a function `s_i`
that depends on the connection.

## Main definitions and results

* `Checks.SeibergWitten.IsLeviCivita g lc`: the Levi-Civita connection.
* `Checks.SeibergWitten.IsDiracConnection lc c cov`: the connections of Dirac bundles.
* `Checks.SeibergWitten.IsLeviCivita.apply_frame`: the Levi-Civita connection in a frame.
* `Checks.SeibergWitten.IsDiracConnection.apply_frame`: the formula for the covariant derivative.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)] [FiberBundle F S] [VectorBundle ℝ F S] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]

/-- The covariant derivative `lc` of vector fields is the one of Levi-Civita for the metric `g`. -/
structure IsLeviCivita (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (lc : CovariantDerivative I E (fun x : M => TangentSpace I x)) : Prop where
  /-- It has no torsion. -/
  torsion_eq_zero : lc.torsion = 0
  /-- It is compatible with the metric. -/
  mvfderiv_inner : ∀ {Y Z : (x : M) → TangentSpace I x} {x : M}, MDiffAt (T% Y) x →
    MDiffAt (T% Z) x → ∀ v, mvfderiv I (fun y => g.inner y (Y y) (Z y)) x v =
      g.inner x (lc Y x v) (Z x) + g.inner x (Y x) (lc Z x v)

/-- The connection `cov` of the spinor bundle makes it a Dirac bundle: it is compatible with the
Hermitian metric, and `∇(c(Y) s) = c(Y) ∇s + c(∇Y) s` for the covariant derivative `lc` of vector
fields. -/
structure IsDiracConnection (lc : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x)
    (cov : ComplexVectorBundle.Connection I F S) : Prop where
  /-- It is compatible with the Hermitian metric. -/
  mfderiv_inner : ∀ {s t : (x : M) → S x}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) → ∀ x v,
    mfderiv I 𝓘(ℝ, ℂ) (fun y => ⟪s y, t y⟫_ℂ) x v =
      ⟪cov.toFun s x v, t x⟫_ℂ + ⟪s x, cov.toFun t x v⟫_ℂ
  /-- It is compatible with Clifford multiplication. -/
  map_clifford : ∀ {Y : (x : M) → TangentSpace I x} {s : (x : M) → S x}, CMDiff ∞ (T% Y) →
    CMDiff ∞ (T% s) → ∀ x v, cov.toFun (fun y => c y (Y y) (s y)) x v =
      c x (Y x) (cov.toFun s x v) + c x (lc Y x v) (s x)

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The components of a vector in an orthonormal frame. -/
theorem inner_frame_eq_coeff [IsManifold I ∞ M]
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (x : M)
    (v : TangentSpace I x) (k : Fin 3) : g.inner x v (e k x) = he.coeff k x v := by
  conv_lhs => rw [he.coeff_sum_eq (fun _ => v) (mem_univ x)]
  simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, ho, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The connection matrix of the Levi-Civita connection in an orthonormal frame is skew. -/
theorem frameLeviCivitaCoeff_swap {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (i j k : Fin 3) (x : M) :
    frameLeviCivitaCoeff he i j k x = -frameLeviCivitaCoeff he i k j x := by
  have hs := fun a b l => Manifold.structureFunction_swap he a b l x
  rw [frameLeviCivitaCoeff, frameLeviCivitaCoeff, hs j k i, hs k i j, hs j i k]
  ring

/-- **The Levi-Civita connection in an orthonormal frame.** -/
theorem IsLeviCivita.apply_frame
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {lc : CovariantDerivative I E (fun x : M => TangentSpace I x)} (h : IsLeviCivita g lc)
    {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (x : M) (i j : Fin 3) :
    lc (e j) x (e i x) = ∑ k, frameLeviCivitaCoeff he i j k x • e k x := by
  have hE : ∀ i, MDiffAt (T% (e i)) x := fun i =>
    ((contMDiffOn_univ.1 (he.contMDiffOn i)) x).mdifferentiableAt (by simp)
  have hskew : ∀ i j k, he.coeff k x (lc (e j) x (e i x)) = -he.coeff j x (lc (e k) x (e i x)) :=
    fun i j k => by
      have h1 := h.mvfderiv_inner (hE j) (hE k) (e i x)
      rw [inner_frame_eq_coeff he ho, g.symm x (e j x), inner_frame_eq_coeff he ho] at h1
      have h2 : (fun y => g.inner y (e j y) (e k y)) = fun _ => if j = k then (1 : ℝ) else 0 :=
        funext fun y => ho y j k
      rw [h2, mvfderiv_const, _root_.zero_apply] at h1
      linarith
  have htor : ∀ i j k, he.coeff k x (lc (e j) x (e i x)) - he.coeff k x (lc (e i) x (e j x)) =
      structureFunction he i j k x := fun i j k => by
    rw [structureFunction, ← (lc.torsion_eq_zero_iff.1 h.torsion_eq_zero) (hE i) (hE j), map_sub]
  conv_lhs => rw [he.coeff_sum_eq (fun _ => lc (e j) x (e i x)) (mem_univ x)]
  refine Finset.sum_congr rfl fun k _ => congrArg (· • e k x) ?_
  rw [frameLeviCivitaCoeff, ← htor, ← htor, ← htor]
  have h1 := hskew i j k
  have h2 := hskew j k i
  have h3 := hskew k i j
  linarith

variable {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {lc : CovariantDerivative I E (fun x : M => TangentSpace I x)}
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x} {cov : ComplexVectorBundle.Connection I F S}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [VectorBundle ℝ F S] [VectorBundle ℂ F S] [ContMDiffVectorBundle ∞ F S I] in
/-- The fields of the frame act by the imaginary units. -/
theorem IsFrameModel.clifford_frame (h : IsFrameModel F he c u Φ) (x : M) (i : Fin 3)
    (q : ℍ[ℝ]) : c x (e i x) (Φ x q) = Φ x (imQ (Pi.single i 1) * q) := by
  simpa [Pi.single_apply, ite_smul, clifford] using (h.map_clifford x (Pi.single i 1) q).symm

/-- The covariant derivative of the section `Φ ψ` along the frame, up to a term `ψ s` which depends
on the connection. -/
theorem IsDiracConnection.apply_frame (hD : IsDiracConnection lc c cov) (hlc : IsLeviCivita g lc)
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0)
    (h : IsFrameModel F he c u Φ) {ψ : M → ℍ[ℝ]} (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (x : M)
    (i : Fin 3) :
    cov.toFun (fun y => Φ y (ψ y)) x (e i x) =
      Φ x (frameDeriv e i ψ x + (1 / 2 : ℝ) • (spinCoeff he i x * ψ x) +
        ψ x * ((Φ x).symm (cov.toFun (fun y => Φ y 1) x (e i x)) -
          (1 / 2 : ℝ) • spinCoeff he i x)) := by
  have hσ : ∀ q : ℍ[ℝ], CMDiff ∞ (T% fun y => Φ y q) := fun q =>
    (h.contMDiff_iff fun _ => q).2 contMDiff_const
  have hI : ∀ j, (fun y => Φ y (imQ (Pi.single j 1))) = fun y => c y (e j y) (Φ y 1) := fun j =>
    funext fun y => by rw [h.clifford_frame, mul_one]
  have hE : ∀ j, CMDiff ∞ (T% (e j)) := fun j => contMDiffOn_univ.1 (he.contMDiffOn j)
  set r : ℍ[ℝ] := (Φ x).symm (cov.toFun (fun y => Φ y 1) x (e i x)) with hr
  have hr' : cov.toFun (fun y => Φ y 1) x (e i x) = Φ x r := by
    rw [hr, LinearEquiv.apply_symm_apply]
  have hcov : ∀ j, cov.toFun (fun y => Φ y (imQ (Pi.single j 1))) x (e i x) =
      Φ x (imQ (Pi.single j 1) * r +
        ∑ k, frameLeviCivitaCoeff he i j k x • imQ (Pi.single k 1)) := fun j => by
    rw [hI, hD.map_clifford (hE j) (hσ 1), hlc.apply_frame he ho, hr', h.clifford_frame, map_add]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, h.clifford_frame,
      mul_one]
  have hdec : (fun y => Φ y (ψ y)) = (fun y => (ψ y).re) • (fun y => Φ y 1) +
      ((fun y => (ψ y).imI) • (fun y => Φ y (imQ (Pi.single 0 1))) +
        ((fun y => (ψ y).imJ) • (fun y => Φ y (imQ (Pi.single 1 1))) +
          (fun y => (ψ y).imK) • fun y => Φ y (imQ (Pi.single 2 1)))) := by
    funext y
    simp only [Pi.add_apply, Pi.smul_apply', ← map_smul, ← map_add]
    congr 1
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  obtain ⟨h0, h1, h2, h3⟩ := contMDiff_quaternion_iff.1 hψ
  have hL : ∀ {f : M → ℝ} {s : (y : M) → S y}, ContMDiff I 𝓘(ℝ) ∞ f → CMDiff ∞ (T% s) →
      cov.toFun (f • s) x (e i x) = f x • cov.toFun s x (e i x) + frameDeriv e i f x • s x :=
    fun hf hs => by
      rw [cov.isCovariantDerivativeOnUniv.leibniz ((hs x).mdifferentiableAt (by simp))
        ((hf x).mdifferentiableAt (by simp))]
      rfl
  have hA : ∀ {s t : (y : M) → S y}, CMDiff ∞ (T% s) → CMDiff ∞ (T% t) →
      cov.toFun (s + t) x (e i x) = cov.toFun s x (e i x) + cov.toFun t x (e i x) :=
    fun hs ht => by
      rw [cov.isCovariantDerivativeOnUniv.add ((hs x).mdifferentiableAt (by simp))
        ((ht x).mdifferentiableAt (by simp))]
      rfl
  have hS : ∀ {f : M → ℝ} (q : ℍ[ℝ]), ContMDiff I 𝓘(ℝ) ∞ f → CMDiff ∞ (T% (f • fun y => Φ y q)) :=
    fun q hf => hf.smul_section (hσ q)
  rw [hdec, hA (hS 1 h0) ((hS _ h1).add_section ((hS _ h2).add_section (hS _ h3))),
    hA (hS _ h1) ((hS _ h2).add_section (hS _ h3)), hA (hS _ h2) (hS _ h3), hL h0 (hσ _),
    hL h1 (hσ _), hL h2 (hσ _), hL h3 (hσ _), hcov, hcov, hcov, hr']
  have hcomp : ∀ L : ℍ[ℝ] →L[ℝ] ℝ, frameDeriv e i (fun y => L (ψ y)) x = L (frameDeriv e i ψ x) :=
    fun L => frameDeriv_clm_apply e i L ((hψ x).mdifferentiableAt (by simp))
  have c0 : frameDeriv e i (fun y => (ψ y).re) x = (frameDeriv e i ψ x).re :=
    hcomp (LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ _ _ _))
  have c1 : frameDeriv e i (fun y => (ψ y).imI) x = (frameDeriv e i ψ x).imI :=
    hcomp (LinearMap.toContinuousLinearMap (QuaternionAlgebra.imIₗ _ _ _))
  have c2 : frameDeriv e i (fun y => (ψ y).imJ) x = (frameDeriv e i ψ x).imJ :=
    hcomp (LinearMap.toContinuousLinearMap (QuaternionAlgebra.imJₗ _ _ _))
  have c3 : frameDeriv e i (fun y => (ψ y).imK) x = (frameDeriv e i ψ x).imK :=
    hcomp (LinearMap.toContinuousLinearMap (QuaternionAlgebra.imKₗ _ _ _))
  have hsk := fun j k => frameLeviCivitaCoeff_swap he i j k x
  rw [c0, c1, c2, c3]
  simp only [← map_smul, ← map_add]
  congr 1
  have d : ∀ j, frameLeviCivitaCoeff he i j j x = 0 := fun j => self_eq_neg.1 (hsk j j)
  have s0 : (spinCoeff he i x).re = 0 := rfl
  have s1 : (spinCoeff he i x).imI = frameLeviCivitaCoeff he i 1 2 x := rfl
  have s2 : (spinCoeff he i x).imJ = frameLeviCivitaCoeff he i 2 0 x := rfl
  have s3 : (spinCoeff he i x).imK = frameLeviCivitaCoeff he i 0 1 x := rfl
  ext <;> simp [Fin.sum_univ_three, re_mul, imI_mul, imJ_mul, imK_mul, imQ_re, imQ_imI,
    imQ_imJ, imQ_imK, d, hsk 1 0, hsk 2 1, hsk 0 2, s0, s1, s2, s3] <;> ring

end Checks.SeibergWitten
