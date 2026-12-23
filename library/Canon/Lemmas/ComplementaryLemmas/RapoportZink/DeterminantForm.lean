import Canon.AlgebraicGeometry.RapoportZink.ReducedNorm
import Canon.Lemmas.ComplementaryLemmas.RapoportZink.MatrixQuotient
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Determinant forms on free modules

On a free module the determinant form of a family of endomorphisms is given by their determinants.
-/

open TensorProduct

noncomputable section

universe u

namespace ComplementaryLemmas

/-- On the top exterior power of a free module an endomorphism is multiplication by its
determinant. -/
theorem exteriorPower_map_eq_det_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {r : ℕ} (b : Module.Basis (Fin r) R M) (g : M →ₗ[R] M) :
    exteriorPower.map r g = LinearMap.det g • LinearMap.id := by
  have h : exteriorPower.ιMulti R r = (LinearMap.toSpanSingleton R (⋀[R]^r M)
      (exteriorPower.ιMulti R r b)).compAlternatingMap b.det := by
    refine b.ext_alternating fun σ hσ => ?_
    have e : (fun i => b (σ i)) = b ∘ Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ) :=
      rfl
    rw [LinearMap.compAlternatingMap_apply, e, AlternatingMap.map_perm, AlternatingMap.map_perm,
      b.det_self, LinearMap.toSpanSingleton_apply, smul_assoc, one_smul]
  refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
  have hv (v : Fin r → M) : exteriorPower.ιMulti R r v = b.det v • exteriorPower.ιMulti R r b :=
    congrArg (fun φ : M [⋀^Fin r]→ₗ[R] ⋀[R]^r M => φ v) h
  rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
    exteriorPower.map_apply_ιMulti, hv, b.det_comp, LinearMap.smul_apply, LinearMap.id_apply, hv v,
    smul_smul]

/-- The determinant of an endomorphism of a free module, from its action on the top exterior
power. -/
theorem det_eq_of_exteriorPower_map {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}
    (b : Module.Basis (Fin r) R M) {g : M →ₗ[R] M} {c : R}
    (h : exteriorPower.map r g = c • LinearMap.id) : LinearMap.det g = c := by
  have h1 := congrArg (exteriorPower.alternatingMapLinearEquiv b.det)
    (LinearMap.congr_fun h (exteriorPower.ιMulti R r b))
  rwa [exteriorPower.map_apply_ιMulti, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    LinearMap.smul_apply, LinearMap.id_apply, map_smul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, b.det_self, smul_eq_mul, mul_one,
    b.det_comp, b.det_self, mul_one] at h1

/-- The determinant of a linear combination of matrices under a homomorphism. -/
theorem map_det_sum_smul {R S B : Type*} [CommRing R] [CommRing S] [CommRing B] {m n : ℕ}
    (φ : S →+* B) (ψ : R →+* S) (c : Fin m → S) (M : Fin m → Matrix (Fin n) (Fin n) R) :
    φ (∑ i, c i • (M i).map ψ).det = (∑ i, φ (c i) • (M i).map (φ.comp ψ)).det := by
  rw [RingHom.map_det, map_sum]
  refine congrArg Matrix.det (Finset.sum_congr rfl fun i _ => Matrix.ext fun j l => ?_)
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.map_apply, smul_eq_mul, smul_eq_mul, map_mul, RingHom.comp_apply]

/-- The determinant of a linear combination of matrices with coefficients in an algebra. -/
theorem det_sum_smul_baseChange {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {m n : ℕ}
    (M : Fin m → Matrix (Fin n) (Fin n) R) (c : Fin m → A) :
    LinearMap.det (∑ i, c i • (M i).toLin'.baseChange A) =
      (∑ i, c i • (M i).map (algebraMap R A)).det := by
  rw [← LinearMap.det_toMatrix (Algebra.TensorProduct.basis A (Pi.basisFun R (Fin n))), map_sum]
  simp only [map_smul, LinearMap.toMatrix_baseChange, LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_toLin']

variable {R : Type u} [CommRing R] {m n : ℕ}

/-- The determinant form of a family of matrices. -/
theorem hasDeterminantForm_toLin' (M : Fin m → Matrix (Fin n) (Fin n) R) :
    HasDeterminantForm n (fun i => (M i).toLin')
      (∑ i, (MvPolynomial.X i : MvPolynomial (Fin m) R) • (M i).map MvPolynomial.C).det := by
  intro A _ _ c
  have h : (MvPolynomial.eval c).comp ((MvPolynomial.map (algebraMap R A)).comp MvPolynomial.C) =
      algebraMap R A := RingHom.ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C]
  rw [exteriorPower_map_eq_det_smul (Algebra.TensorProduct.basis A (Pi.basisFun R (Fin n))),
    det_sum_smul_baseChange, map_det_sum_smul, map_det_sum_smul, h]
  simp only [MvPolynomial.map_X, MvPolynomial.eval_X]

/-- If a family of matrices has a determinant form, its values are the determinants. -/
theorem HasDeterminantForm.det_eq_eval {M : Fin m → Matrix (Fin n) (Fin n) R}
    {P : MvPolynomial (Fin m) R} (h : HasDeterminantForm n (fun i => (M i).toLin') P)
    (c : Fin m → R) :
    (∑ i, c i • M i).det = MvPolynomial.eval c P := by
  have h1 := det_eq_of_exteriorPower_map (Algebra.TensorProduct.basis R (Pi.basisFun R (Fin n)))
    (h R c)
  rwa [det_sum_smul_baseChange, Algebra.algebraMap_self, MvPolynomial.map_id] at h1

/-- The determinant form of left multiplication on a quotient that is given by matrices. -/
theorem MatrixQuotient.hasDeterminantForm_iff {O D : Type*} [CommRing O] [Ring D] [Algebra O D]
    [Algebra O R] {ρ : D → Matrix (Fin n) (Fin n) R} {f : D →ₗ[O] (Fin n → R)}
    (h : ∀ d x, f (d * x) = (ρ d).mulVec (f x)) (hf : Function.Surjective (f.liftBaseChange R))
    (b : Fin m → D) (P : MvPolynomial (Fin m) R) :
    HasDeterminantForm n (fun i => (kernel hf).toSubmodule.mapQ (kernel hf).toSubmodule
      (LinearMap.mulLeft R (1 ⊗ₜ b i)) fun x hx => liftBaseChange_mul_eq_zero h (1 ⊗ₜ b i) x hx) P ↔
        HasDeterminantForm n (fun i => (ρ (b i)).toLin') P := by
  let e : (R ⊗[O] D ⧸ (kernel hf).toSubmodule) ≃ₗ[R] (Fin n → R) :=
    (f.liftBaseChange R).quotKerEquivOfSurjective hf
  have he (i : Fin m) (x : R ⊗[O] D ⧸ (kernel hf).toSubmodule) :
      e ((kernel hf).toSubmodule.mapQ (kernel hf).toSubmodule (LinearMap.mulLeft R (1 ⊗ₜ b i))
        (fun x hx => liftBaseChange_mul_eq_zero h (1 ⊗ₜ b i) x hx) x) = (ρ (b i)).toLin' (e x) := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact liftBaseChange_one_tmul_mul h (b i) x
  refine ⟨fun h' => h'.of_equiv e.symm fun i x => ?_, fun h' => h'.of_equiv e he⟩
  rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]

end ComplementaryLemmas
