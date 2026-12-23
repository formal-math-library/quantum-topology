/-
Every smooth real one-form is the gauge field of a spin-c connection.
-/
import Canon.Lemmas.Checks.SeibergWitten.FrameSections
import Canon.Lemmas.Checks.SeibergWitten.GaugeField
import Canon.Lemmas.SeibergWitten.DirectionHomotopy

/-!
# The spin-c connection of a gauge field

In the frame model the gauge field `a`, a smooth real one-form, stands for the connection
`A₀ + i a`.  On the spinor bundle it gives the covariant derivative `SeibergWitten.spinorDeriv`,
which makes this bundle a Dirac bundle.  With
`Checks.SeibergWitten.IsDiracConnection.existsUnique_gaugeField` the spin-c connections and the
smooth real one-forms correspond to each other.

## Main results

* `Checks.SeibergWitten.IsFrameModel.exists_isDiracConnection`: the connection.
-/

open Bundle Set Module Quaternion Manifold SeibergWitten
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Checks.SeibergWitten

/-- The Hermitian scalar product as a product of quaternions. -/
theorem spinorInner_eq (v : Fin 3 → ℝ) (p q : ℍ[ℝ]) :
    spinorInner v p q = ⟨(p * star q).re, (p * (imQ v * star q)).re⟩ := by
  refine Complex.ext rfl ?_
  simp [spinorInner, spinorSMul, re_mul, imI_mul, imJ_mul, imK_mul, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK]
  ring

/-- The metric compatibility of the covariant derivative, in quaternions. -/
theorem spinorInner_add_spinorInner (v : Fin 3 → ℝ) {s G : ℍ[ℝ]} (hs : s.re = 0) (hG : G.re = 0)
    (p q p' q' : ℍ[ℝ]) :
    spinorInner v p (q' + (1 / 2 : ℝ) • (G * q) + q * s) +
      spinorInner v (p' + (1 / 2 : ℝ) • (G * p) + p * s) q =
    ⟨(p * star q' + p' * star q).re, (p * (imQ v * star q' +
      (s * imQ v - imQ v * s) * star q) + p' * (imQ v * star q)).re⟩ := by
  rw [spinorInner_eq, spinorInner_eq]
  refine Complex.ext ?_ ?_ <;>
    simp [re_mul, imI_mul, imJ_mul, imK_mul, hs, hG, imQ_re] <;> ring

section Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- The Leibniz rule for the Hermitian scalar product of spinors. -/
theorem frameDeriv_spinorInner (e : Fin 3 → (x : M) → TangentSpace I x) (i : Fin 3)
    {v : M → Fin 3 → ℝ} {p q : M → ℍ[ℝ]} {x : M}
    (hn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (v y)) x)
    (hp : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) p x) (hq : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) q x) :
    frameDeriv e i (fun y => spinorInner (v y) (p y) (q y)) x =
      ⟨(p x * star (frameDeriv e i q x) + frameDeriv e i p x * star (q x)).re,
        (p x * (imQ (v x) * star (frameDeriv e i q x) +
          frameDeriv e i (fun y => imQ (v y)) x * star (q x)) +
            frameDeriv e i p x * (imQ (v x) * star (q x))).re⟩ := by
  let T : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
    { toFun := star, map_add' := star_add, map_smul' := fun r q => by simp }
  let R : ℍ[ℝ] →L[ℝ] ℂ := Complex.ofRealCLM.comp
    (LinearMap.toContinuousLinearMap (QuaternionAlgebra.reₗ _ _ _))
  have hT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => T (q y)) x := T.mdifferentiableAt.comp x hq
  have hnT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (v y) * T (q y)) x := hn.mul hT
  have hpT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => p y * T (q y)) x := hp.mul hT
  have hpnT : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => p y * (imQ (v y) * T (q y))) x := hp.mul hnT
  have hA : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun y => R (p y * T (q y))) x :=
    R.mdifferentiableAt.comp x hpT
  have hB : MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun y => (Complex.I • R) (p y * (imQ (v y) * T (q y)))) x :=
    (Complex.I • R).mdifferentiableAt.comp x hpnT
  have hR : ∀ a b : ℍ[ℝ], R a + (Complex.I • R) b = ⟨a.re, b.re⟩ := fun a b => by
    refine Complex.ext ?_ ?_ <;> simp [R] <;> rfl
  have h1 : (fun y => spinorInner (v y) (p y) (q y)) = fun y => R (p y * T (q y)) +
      (Complex.I • R) (p y * (imQ (v y) * T (q y))) := funext fun y => by
    rw [spinorInner_eq, hR]
    rfl
  rw [h1, frameDeriv_fun_add e i hA hB, frameDeriv_clm_apply e i R hpT,
    frameDeriv_clm_apply e i (Complex.I • R) hpnT, frameDeriv_fun_mul e i hp hT,
    frameDeriv_fun_mul e i hp hnT, frameDeriv_fun_mul e i hn hT, frameDeriv_clm_apply e i T hq, hR]
  rfl

/-- The factor `s_i` of the term `ψ s_i` in the covariant derivative of the spinor `ψ` for the
gauge field `a`. -/
def gaugeTerm (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (a : Fin 3 → ℝ) (i : Fin 3) (x : M) : ℍ[ℝ] :=
  baseConnection he u i x - (a i / 2) • imQ (direction he u x)

/-- The covariant derivative of the frame model. -/
theorem spinorDeriv_eq_add_gaugeTerm (x : M) (a : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ])
    (i : Fin 3) : spinorDeriv he u x a ψ dψ i =
      dψ i + (1 / 2 : ℝ) • (spinCoeff he i x * ψ) + ψ * gaugeTerm he u a i x :=
  spinorDeriv_eq_covariantJet x a ψ dψ i

/-- The commutator of the spin connection with an imaginary quaternion. -/
theorem spinCoeff_commutator (i : Fin 3) (x : M) (v : Fin 3 → ℝ) :
    (1 / 2 : ℝ) • (spinCoeff he i x * imQ v - imQ v * spinCoeff he i x) =
      imQ fun k => ∑ j, v j * frameLeviCivitaCoeff he i j k x := by
  have hsk := fun j k => frameLeviCivitaCoeff_swap he i j k x
  have d : ∀ j, frameLeviCivitaCoeff he i j j x = 0 := fun j => self_eq_neg.1 (hsk j j)
  have s0 : (spinCoeff he i x).re = 0 := rfl
  have s1 : (spinCoeff he i x).imI = frameLeviCivitaCoeff he i 1 2 x := rfl
  have s2 : (spinCoeff he i x).imJ = frameLeviCivitaCoeff he i 2 0 x := rfl
  have s3 : (spinCoeff he i x).imK = frameLeviCivitaCoeff he i 0 1 x := rfl
  ext <;> simp [Fin.sum_univ_three, re_mul, imI_mul, imJ_mul, imK_mul, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK, d, hsk 1 0, hsk 2 1, hsk 0 2, s0, s1, s2, s3] <;> ring

/-- The factor is imaginary, and its commutator with the direction is the derivative of the
direction. -/
theorem gaugeTerm_relations (hu : CMDiff ∞ (T% u)) (hu0 : ∀ x, u x ≠ 0) (a : Fin 3 → ℝ)
    (i : Fin 3) (x : M) : (gaugeTerm he u a i x).re = 0 ∧
      gaugeTerm he u a i x * imQ (direction he u x) -
        imQ (direction he u x) * gaugeTerm he u a i x =
          frameDeriv e i (fun y => imQ (direction he u y)) x := by
  obtain ⟨h1, h2⟩ := direction_relations (contMDiff_direction he u hu hu0) (fun y => by
    simpa [dotProduct, Fin.sum_univ_three, sq] using dotProduct_direction_self he u (hu0 y)) x
  refine ⟨by simp [gaugeTerm, (h2 i).2, imQ_re], ?_⟩
  rw [gaugeTerm, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, sub_sub_sub_cancel_right]
  exact cross_term_connection h1 (h2 i).1

end Terms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {S : M → Type*} [TopologicalSpace (TotalSpace F S)] [∀ x, NormedAddCommGroup (S x)]
  [∀ x, InnerProductSpace ℂ (S x)]
  {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
  {lc : CovariantDerivative I E (fun x : M => TangentSpace I x)}
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {c : (x : M) → TangentSpace I x →ₗ[ℝ] S x →ₗ[ℂ] S x}
  {u : (x : M) → TangentSpace I x} {Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x}

/-- The covariant derivative of sections of `S` that belongs to the one-form `a`. -/
def covariantDerivative (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (Φ : (x : M) → ℍ[ℝ] ≃ₗ[ℝ] S x) (a : M → Fin 3 → ℝ) (σ : (x : M) → S x) (x : M) :
    TangentSpace I x →L[ℝ] S x :=
  (LinearMap.toContinuousLinearMap (Φ x : ℍ[ℝ] →ₗ[ℝ] S x)).comp
    (mvfderiv I (fun y => (Φ y).symm (σ y)) x + ∑ i,
      (g.inner x (e i x)).smulRight (spinorDeriv he u x (a x) ((Φ x).symm (σ x)) 0 i))

/-- Its values on the frame. -/
theorem covariantDerivative_frame
    (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (a : M → Fin 3 → ℝ)
    (σ : (x : M) → S x) (x : M) (i : Fin 3) : covariantDerivative g he u Φ a σ x (e i x) =
      Φ x (spinorDeriv he u x (a x) ((Φ x).symm (σ x))
        (fun j => frameDeriv e j (fun y => (Φ y).symm (σ y)) x) i) := by
  simp only [covariantDerivative, ContinuousLinearMap.comp_apply, _root_.add_apply,
    _root_.sum_apply, ContinuousLinearMap.smulRight_apply, ho, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine congrArg (Φ x) ?_
  rw [spinorDeriv_eq_add_gaugeTerm, spinorDeriv_eq_add_gaugeTerm, Pi.zero_apply, zero_add,
    add_assoc]
  rfl

/-- Linear maps on a tangent space agree when they agree on a frame. -/
theorem ext_of_frame (he : IsLocalFrameOn I E ∞ e univ) {x : M} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A B : TangentSpace I x →L[ℝ] W}
    (h : ∀ i, A (e i x) = B (e i x)) : A = B :=
  ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ x)).ext fun i => by simpa using h i)

variable [FiberBundle F S]

/-- Clifford multiplication in the frame model. -/
theorem IsFrameModel.clifford_map (h : IsFrameModel F he c u Φ) (x : M)
    (v : TangentSpace I x) (q : ℍ[ℝ]) :
    c x v (Φ x q) = Φ x (imQ (fun k => he.coeff k x v) * q) := by
  have h1 := h.map_clifford x (fun k => he.coeff k x v) q
  rw [← he.coeff_sum_eq (fun _ => v) (mem_univ x)] at h1
  exact h1.symm

/-- Smooth sections are the images of smooth functions. -/
theorem IsFrameModel.contMDiff_symm (h : IsFrameModel F he c u Φ) {σ : (x : M) → S x}
    (hσ : CMDiff ∞ (T% σ)) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (Φ x).symm (σ x) :=
  (h.contMDiff_iff _).1 (by simpa using hσ)

variable [VectorBundle ℝ F S] (h : IsFrameModel F he c u Φ)
  (ho : ∀ x i j, g.inner x (e i x) (e j x) = if i = j then 1 else 0) (a : M → Fin 3 → ℝ)
include h ho

/-- The rules of a covariant derivative. -/
theorem isCovariantDerivativeOn_covariantDerivative :
    IsCovariantDerivativeOn F (covariantDerivative g he u Φ a) univ := by
  have hσ' : ∀ {σ : (x : M) → S x} {x : M}, MDiffAt (T% σ) x →
      MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (Φ y).symm (σ y)) x := fun hσ =>
    mdifferentiableAt_symm_of_section (fun q => (h.contMDiff_iff fun _ => q).2 contMDiff_const) hσ
  refine ⟨fun {σ τ x} hσ hτ _ => ext_of_frame he fun i => ?_,
    fun {σ f x} hσ hf _ => ext_of_frame he fun i => ?_⟩
  · rw [_root_.add_apply, covariantDerivative_frame ho, covariantDerivative_frame ho,
      covariantDerivative_frame ho, ← map_add]
    refine congrArg (Φ x) ?_
    simp only [spinorDeriv_eq_add_gaugeTerm, frameDeriv_fun_add e i (hσ' hσ) (hσ' hτ),
      Pi.add_apply, map_add, mul_add, add_mul, smul_add]
    abel
  · rw [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
      covariantDerivative_frame ho, covariantDerivative_frame ho]
    refine (Φ x).symm.injective ?_
    simp only [map_add, map_smul, LinearEquiv.symm_apply_apply, spinorDeriv_eq_add_gaugeTerm,
      Pi.smul_apply', frameDeriv_fun_smul e i hf (hσ' hσ), mul_smul_comm, smul_mul_assoc, smul_add]
    change _ = _ + frameDeriv e i f x • (Φ x).symm (σ x)
    module

/-- The Leibniz rule for complex functions. -/
theorem covariantDerivative_complex_smul {σ : (x : M) → S x} {f : M → ℂ} {x : M}
    (hσ : MDiffAt (T% σ) x) (hf : MDifferentiableAt I 𝓘(ℝ, ℂ) f x) :
    covariantDerivative g he u Φ a (f • σ) x =
      f x • covariantDerivative g he u Φ a σ x + (mvfderiv I f x).smulRight (σ x) := by
  refine ext_of_frame he fun i => ?_
  have hψ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (Φ y).symm (σ y)) x :=
    mdifferentiableAt_symm_of_section (fun q => (h.contMDiff_iff fun _ => q).2 contMDiff_const) hσ
  have hn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x :=
    (contMDiff_imQ_direction ⟨h.contMDiff_field, h.field_ne_zero⟩ he x).mdifferentiableAt (by simp)
  have hψn : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun y => (Φ y).symm (σ y) * imQ (direction he u y)) x := hψ.mul hn
  have hre : MDifferentiableAt I 𝓘(ℝ) (fun y => (f y).re) x :=
    Complex.reCLM.mdifferentiableAt.comp x hf
  have him : MDifferentiableAt I 𝓘(ℝ) (fun y => -(f y).im) x :=
    (-Complex.imCLM).mdifferentiableAt.comp x hf
  have hA : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (f y).re • (Φ y).symm (σ y)) x :=
    hre.smul hψ
  have hB : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ])
      (fun y => (-(f y).im) • ((Φ y).symm (σ y) * imQ (direction he u y))) x := him.smul hψn
  have hs : ∀ (z : ℂ) y q, (Φ y).symm (z • Φ y q) = z.re • q +
      (-z.im) • (q * imQ (direction he u y)) := fun z y q => by
    rw [← h.map_spinorSMul, LinearEquiv.symm_apply_apply, spinorSMul, mul_sub, mul_smul_comm,
      mul_coe_eq_smul, sub_eq_add_neg, neg_smul]
  have hs' : ∀ (z : ℂ) y, (Φ y).symm (z • σ y) = z.re • (Φ y).symm (σ y) +
      (-z.im) • ((Φ y).symm (σ y) * imQ (direction he u y)) := fun z y => by
    rw [← hs, LinearEquiv.apply_symm_apply]
  have h1 : frameDeriv e i (fun y => (f y).re) x = (frameDeriv e i f x).re :=
    frameDeriv_clm_apply e i Complex.reCLM hf
  have h2 : frameDeriv e i (fun y => -(f y).im) x = -(frameDeriv e i f x).im :=
    frameDeriv_clm_apply e i (-Complex.imCLM) hf
  have h3 := (gaugeTerm_relations (he := he) h.contMDiff_field h.field_ne_zero (a x) i x).2
  rw [_root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    covariantDerivative_frame ho, covariantDerivative_frame ho]
  refine (Φ x).symm.injective ?_
  rw [map_add, hs, LinearEquiv.symm_apply_apply]
  simp only [Pi.smul_apply', hs']
  rw [spinorDeriv_eq_add_gaugeTerm, frameDeriv_fun_add e i hA hB,
    frameDeriv_fun_smul e i hre hψ, frameDeriv_fun_smul e i him hψn,
    frameDeriv_fun_mul e i hψ hn, h1, h2, ← h3, spinorDeriv_eq_add_gaugeTerm]
  change _ = _ + ((frameDeriv e i f x).re • _ + -(frameDeriv e i f x).im • _)
  simp only [mul_add, add_mul, mul_sub, smul_add, smul_sub, mul_smul_comm, smul_mul_assoc,
    mul_assoc]
  module

variable [FiniteDimensional ℝ E]

omit ho [VectorBundle ℝ F S] in
/-- The derivatives of the spinors in the frame model are smooth. -/
theorem contMDiff_spinorDeriv {a : M → Fin 3 → ℝ} (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
    {ψ : M → ℍ[ℝ]} (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (i : Fin 3) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞
      fun x => spinorDeriv he u x (a x) (ψ x) (fun j => frameDeriv e j ψ x) i := by
  have hn := contMDiff_imQ_direction ⟨h.contMDiff_field, h.field_ne_zero⟩ he
  have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i f) := fun hf =>
    contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hf
  have hc : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => (1 / 2 : ℝ) := contMDiff_const
  have h2 : ∀ {f : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (1 / 2 : ℝ) • f x := fun hf => hc.smul hf
  exact (((hd hψ).add (h2 (contMDiff_quaternion_mul (contMDiff_spinCoeff i) hψ))).sub
    (h2 (contMDiff_quaternion_mul (contMDiff_quaternion_mul hψ (hd hn)) hn))).sub
      (((contMDiff_pi_space.1 ha i).div_const 2).smul (contMDiff_quaternion_mul hψ hn))

variable [CompleteSpace E] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F S]
  [ContMDiffVectorBundle ∞ F S I]

/-- The connection that belongs to the smooth one-form `a`. -/
def connection (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) : ComplexVectorBundle.Connection I F S where
  toFun := covariantDerivative g he u Φ a
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_covariantDerivative h ho a
  leibniz_complex := covariantDerivative_complex_smul h ho a
  contMDiff := ⟨⟨fun {σ} hσ => contMDiffOn_univ.2 (contMDiff_hom_of_frame he fun i => by
    simp only [covariantDerivative_frame ho]
    exact (h.contMDiff_iff _).2
      (contMDiff_spinorDeriv h ha (h.contMDiff_symm (contMDiffOn_univ.1 hσ)) i))⟩⟩

/-- **Every smooth one-form gives a Dirac bundle.** -/
theorem isDiracConnection_connection (hlc : IsLeviCivita g lc)
    (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    IsDiracConnection lc c (connection h ho a ha) := by
  have hψ : ∀ {σ : (x : M) → S x}, CMDiff ∞ (T% σ) → ∀ x,
      MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (Φ y).symm (σ y)) x := fun hσ x =>
    (h.contMDiff_symm hσ x).mdifferentiableAt (by simp)
  have hn : ∀ x, MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (direction he u y)) x := fun x =>
    (contMDiff_imQ_direction ⟨h.contMDiff_field, h.field_ne_zero⟩ he x).mdifferentiableAt (by simp)
  constructor
  · intro s t hs ht x v
    have h0 : ∀ {x : M} {A B : S x}, ⟪A, B⟫_ℂ =
        spinorInner (direction he u x) ((Φ x).symm B) ((Φ x).symm A) := fun {x A B} => by
      rw [← h.inner_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    have h3 : (fun y => ⟪s y, t y⟫_ℂ) = fun y =>
        spinorInner (direction he u y) ((Φ y).symm (t y)) ((Φ y).symm (s y)) := funext fun y => h0
    have hfr : ∀ i, frameDeriv e i (fun y => ⟪s y, t y⟫_ℂ) x =
        ⟪(connection h ho a ha).toFun s x (e i x), t x⟫_ℂ +
          ⟪s x, (connection h ho a ha).toFun t x (e i x)⟫_ℂ := fun i => by
      have hcov : ∀ σ : (x : M) → S x, (Φ x).symm ((connection h ho a ha).toFun σ x (e i x)) =
          frameDeriv e i (fun y => (Φ y).symm (σ y)) x +
            (1 / 2 : ℝ) • (spinCoeff he i x * (Φ x).symm (σ x)) +
              (Φ x).symm (σ x) * gaugeTerm he u (a x) i x := fun σ =>
        (congrArg (Φ x).symm (covariantDerivative_frame ho a σ x i)).trans
          (by rw [LinearEquiv.symm_apply_apply, spinorDeriv_eq_add_gaugeTerm])
      obtain ⟨h1, h2⟩ := gaugeTerm_relations (he := he) h.contMDiff_field h.field_ne_zero (a x) i x
      rw [h3, frameDeriv_spinorInner e i (hn x) (hψ ht x) (hψ hs x), h0, h0, hcov, hcov, ← h2,
        spinorInner_add_spinorInner _ h1 rfl]
    change mvfderiv I (fun y => ⟪s y, t y⟫_ℂ) x v = _
    conv_lhs => rw [he.coeff_sum_eq (fun _ => v) (mem_univ x)]
    conv_rhs => rw [he.coeff_sum_eq (fun _ => v) (mem_univ x)]
    simp only [map_sum, map_smul, sum_inner, inner_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_left_eq_smul, inner_smul_right_eq_smul, ← smul_add, ← hfr]
    rfl
  · intro Y s hY hs x v
    set V : M → Fin 3 → ℝ := fun y k => he.coeff k y (Y y) with hV
    have hVs : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ V := Manifold.contMDiff_frame_coeff he hY
    have hQ : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => imQ (V y)) x :=
      (imQCLM.contMDiff.comp hVs x).mdifferentiableAt (by simp)
    have hcov : ∀ (σ : (x : M) → S x) i, (connection h ho a ha).toFun σ x (e i x) =
        Φ x (frameDeriv e i (fun y => (Φ y).symm (σ y)) x +
          (1 / 2 : ℝ) • (spinCoeff he i x * (Φ x).symm (σ x)) +
            (Φ x).symm (σ x) * gaugeTerm he u (a x) i x) := fun σ i =>
      (covariantDerivative_frame ho a σ x i).trans (by rw [spinorDeriv_eq_add_gaugeTerm])
    have hlcY : ∀ i, imQ (fun k => he.coeff k x (lc Y x (e i x))) =
        frameDeriv e i (fun y => imQ (V y)) x +
          (1 / 2 : ℝ) • (spinCoeff he i x * imQ (V x) - imQ (V x) * spinCoeff he i x) := fun i => by
      have hVx : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) V x := (hVs x).mdifferentiableAt (by simp)
      rw [spinCoeff_commutator]
      simp only [← imQCLM_apply]
      rw [frameDeriv_clm_apply e i imQCLM hVx, ← map_add]
      refine congrArg imQCLM (funext fun k => ?_)
      have h1 := hlc.mvfderiv_inner ((hY x).mdifferentiableAt (by simp))
        ((contMDiffOn_univ.1 (he.contMDiffOn k) x).mdifferentiableAt (by simp)) (e i x)
      have h2 : (fun y => g.inner y (Y y) (e k y)) = fun y => V y k := funext fun y =>
        inner_frame_eq_coeff he ho y (Y y) k
      have h3 : mvfderiv I (fun y => V y k) x (e i x) = frameDeriv e i V x k :=
        frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) hVx
      rw [h2, h3, inner_frame_eq_coeff he ho, hlc.apply_frame he ho] at h1
      simp only [map_sum, map_smul, inner_frame_eq_coeff he ho, smul_eq_mul] at h1
      have h4 : ∀ j, frameLeviCivitaCoeff he i k j x * V x j +
          V x j * frameLeviCivitaCoeff he i j k x = 0 := fun j => by
        rw [frameLeviCivitaCoeff_swap he i k j]
        ring
      rw [Pi.add_apply, h1, add_assoc, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_const_zero, add_zero]
    have hcl : ∀ y q, c y (Y y) (Φ y q) = Φ y (imQ (V y) * q) := fun y q =>
      h.clifford_map y (Y y) q
    have hcY : (fun y => (Φ y).symm (c y (Y y) (s y))) = fun y => imQ (V y) * (Φ y).symm (s y) :=
      funext fun y => by rw [LinearEquiv.symm_apply_eq, ← hcl, LinearEquiv.apply_symm_apply]
    have hfr : ∀ i, (connection h ho a ha).toFun (fun y => c y (Y y) (s y)) x (e i x) =
        c x (Y x) ((connection h ho a ha).toFun s x (e i x)) + c x (lc Y x (e i x)) (s x) :=
      fun i => by
        have h1 := h.clifford_map x (lc Y x (e i x)) ((Φ x).symm (s x))
        rw [LinearEquiv.apply_symm_apply, hlcY] at h1
        rw [h1, hcov, hcov, hcl, ← map_add, hcY, frameDeriv_fun_mul e i hQ (hψ hs x),
          show (Φ x).symm (c x (Y x) (s x)) = _ from congrFun hcY x]
        refine congrArg (Φ x) ?_
        simp only [mul_add, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
        abel
    conv_lhs => rw [he.coeff_sum_eq (fun _ => v) (mem_univ x)]
    conv_rhs => rw [he.coeff_sum_eq (fun _ => v) (mem_univ x)]
    simp only [map_sum, map_smul, LinearMap.map_smul_of_tower, LinearMap.sum_apply,
      LinearMap.smul_apply, hfr, smul_add, Finset.sum_add_distrib]

/-- **Every smooth real one-form is the gauge field of a spin-c connection.** -/
theorem IsFrameModel.exists_isDiracConnection (hlc : IsLeviCivita g lc)
    (ha : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ a) : ∃ cov : ComplexVectorBundle.Connection I F S,
      IsDiracConnection lc c cov ∧ IsGaugeField he u Φ cov a := by
  refine ⟨connection h ho a ha, isDiracConnection_connection h ho a hlc ha, ha, fun ψ _ x i => ?_⟩
  exact (covariantDerivative_frame ho a _ x i).trans (by simp only [LinearEquiv.symm_apply_apply])

end Checks.SeibergWitten
