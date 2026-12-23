import Canon.AlgebraicTopology.TQFT.Spin
import Canon.Lemmas.ComplementaryLemmas.SpinTheory.EtaModule
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Tests for spin structures and two-dimensional spin theories

**Spin^c structures on a Riemann surface.** The surface is the plane `ℂ`. Its tangent bundle and
the trivial line bundle carry the A-model structure `(ℂ, TΣ)`, the B-model structure `(TΣ, ℂ)` and,
with both line bundles trivial, a spin structure. The zero pairing and a pairing that is an
isomorphism on every fibre but does not depend holomorphically on the point are not spin^c
structures.

**Closed states.** The functions on a finite set and the sections of a line bundle on it form a
semisimple spin theory; with one point and an odd fibre its Euler elements are `1` and `-1`. There
are as many Ramond states as Neveu–Schwarz states. A theory with one Neveu–Schwarz state and no
Ramond states does not exist.

**Boundary conditions.** The free modules over `K[η]`, `η` odd of square `1`, are an example. Traces
vanish on odd states, so that the trace which reads off the coefficient of `η` is not allowed.
Isomorphic boundary conditions carry the same action of the closed states.
-/

namespace SpinCStructureSanity

open Bundle Complex ComplexConjugate
open scoped Manifold TensorProduct

noncomputable section

/-- Scalar multiplication `ℂ ⊗ ℂ → ℂ` is bijective. -/
theorem bijective_lift_lsmul :
    Function.Bijective (TensorProduct.lift (LinearMap.lsmul ℂ ℂ) : ℂ ⊗[ℂ] ℂ → ℂ) := by
  have h : (TensorProduct.lift (LinearMap.lsmul ℂ ℂ) : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ) =
      (TensorProduct.lid ℂ ℂ).toLinearMap :=
    TensorProduct.ext' fun a b => by simp
  rw [h]
  exact (TensorProduct.lid ℂ ℂ).bijective

/-- Scalar multiplication `ℂ ⊗ ℂ → ℂ` with the scalar in the second factor is bijective. -/
theorem bijective_lift_lsmul_flip :
    Function.Bijective (TensorProduct.lift (LinearMap.lsmul ℂ ℂ).flip : ℂ ⊗[ℂ] ℂ → ℂ) := by
  have h : (TensorProduct.lift (LinearMap.lsmul ℂ ℂ).flip : ℂ ⊗[ℂ] ℂ →ₗ[ℂ] ℂ) =
      (TensorProduct.lid ℂ ℂ).toLinearMap :=
    TensorProduct.ext' fun a b => by simp [mul_comm]
  rw [h]
  exact (TensorProduct.lid ℂ ℂ).bijective

/-- The linear map out of a tensor product induced by the zero pairing is zero. -/
theorem lift_zero_apply {V W X : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [AddCommGroup X] [Module ℂ X] (t : V ⊗[ℂ] W) :
    TensorProduct.lift (0 : V →ₗ[ℂ] W →ₗ[ℂ] X) t = 0 := by
  have h : TensorProduct.lift (0 : V →ₗ[ℂ] W →ₗ[ℂ] X) = 0 :=
    TensorProduct.ext' fun _ _ => by simp
  rw [h, LinearMap.zero_apply]

/-- A constant section of the tangent bundle of the plane is holomorphic. -/
theorem contMDiffOn_tangent_const (U : Set ℂ) (c : ℂ) :
    ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1
      (fun x : ℂ => TotalSpace.mk' ℂ (E := TangentSpace 𝓘(ℂ)) x c) U :=
  (contMDiffOn_vectorSpace_iff_contDiffOn (𝕜 := ℂ) (E := ℂ) (V := fun _ => c) (s := U)).2
    contDiffOn_const

/-- A section of the trivial line bundle over the plane is holomorphic on a set exactly when it
is so as a function. -/
theorem contMDiffOn_trivial_iff (U : Set ℂ) (σ : ℂ → ℂ) :
    ContMDiffOn 𝓘(ℂ) (𝓘(ℂ).prod 𝓘(ℂ)) 1
      (fun x => TotalSpace.mk' ℂ (E := Bundle.Trivial ℂ ℂ) x (σ x)) U ↔ ContDiffOn ℂ 1 σ U := by
  rw [← contMDiffOn_iff_contDiffOn]
  refine forall₂_congr fun x hx => ?_
  rw [contMDiffWithinAt_section]
  rfl

/-- Complex conjugation is nowhere complex differentiable. -/
theorem not_differentiableAt_conj (z : ℂ) : ¬ DifferentiableAt ℂ (conj : ℂ → ℂ) z := by
  intro h
  have h1 : HasFDerivAt (conj : ℂ → ℂ) ((fderiv ℂ conj z).restrictScalars ℝ) z :=
    h.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (conj : ℂ → ℂ) (conjCLE : ℂ →L[ℝ] ℂ) z := conjCLE.hasFDerivAt
  have h3 := h1.unique h2
  have h4 := congrArg (fun f : ℂ →L[ℝ] ℂ => f I) h3
  have h5 := congrArg (fun f : ℂ →L[ℝ] ℂ => f 1) h3
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, conj_I, map_one] at h4 h5
  have h6 : fderiv ℂ conj z I = I * fderiv ℂ conj z 1 := by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  rw [h6, h5, mul_one] at h4
  have h7 := congrArg Complex.im h4
  simp only [I_im, neg_im] at h7
  norm_num at h7

/-- The function `x ↦ 1 + x x̄` is not complex differentiable at `1`. -/
theorem not_differentiableAt_one_add_mul_conj :
    ¬ DifferentiableAt ℂ (fun x : ℂ => 1 + x * conj x) 1 := by
  intro h
  refine not_differentiableAt_conj 1 ?_
  have h1 : DifferentiableAt ℂ (fun x : ℂ => (1 + x * conj x - 1) / x) 1 :=
    (h.sub_const 1).div differentiableAt_id one_ne_zero
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with x hx
  field_simp
  ring

/-- The A-model spin^c structure `(ℂ, TΣ)` on `Σ = ℂ`: `L₁` is the trivial line bundle,
`L₂ = TΣ`, and the isomorphism `L₁ ⊗ L₂ ≅ TΣ` is `a ⊗ v ↦ a • v`. -/
def aModel : SpinCStructure (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)) where
  pairing _ := LinearMap.lsmul ℂ ℂ
  bijective _ := bijective_lift_lsmul
  holomorphic U σ₁ σ₂ h₁ h₂ := by
    rw [contMDiffOn_trivial_iff] at h₁
    rw [contMDiffOn_vectorSpace_iff_contDiffOn] at h₂ ⊢
    exact h₁.smul h₂

/-- The pairing of the A-model structure is scalar multiplication of tangent vectors. -/
theorem aModel_pairing (x a : ℂ) (v : TangentSpace 𝓘(ℂ) x) : aModel.pairing x a v = a • v :=
  rfl

/-- The B-model spin^c structure `(TΣ, ℂ)` on `Σ = ℂ`: `L₁ = TΣ`, `L₂` is the trivial line
bundle, and the isomorphism `L₁ ⊗ L₂ ≅ TΣ` is `v ⊗ a ↦ a • v`. -/
def bModel : SpinCStructure (M := ℂ) (TangentSpace 𝓘(ℂ)) (Bundle.Trivial ℂ ℂ) where
  pairing _ := (LinearMap.lsmul ℂ ℂ).flip
  bijective _ := bijective_lift_lsmul_flip
  holomorphic U σ₁ σ₂ h₁ h₂ := by
    rw [contMDiffOn_trivial_iff] at h₂
    rw [contMDiffOn_vectorSpace_iff_contDiffOn] at h₁ ⊢
    exact h₂.smul h₁

/-- The pairing of the B-model structure is scalar multiplication of tangent vectors. -/
theorem bModel_pairing (x a : ℂ) (v : TangentSpace 𝓘(ℂ) x) : bModel.pairing x v a = a • v :=
  rfl

/-- A spin structure on `Σ = ℂ`: `L₁ = L₂` is the trivial line bundle and the isomorphism
`L ⊗ L ≅ TΣ` is `a ⊗ b ↦ a b`. -/
def spinModel : SpinBundle (M := ℂ) (Bundle.Trivial ℂ ℂ) where
  pairing _ := LinearMap.lsmul ℂ ℂ
  bijective _ := bijective_lift_lsmul
  holomorphic U σ₁ σ₂ h₁ h₂ := by
    rw [contMDiffOn_trivial_iff] at h₁ h₂
    rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact h₁.smul h₂
  symm _ l l' := mul_comm l l'

/-- The pairing of the spin structure `spinModel` is the product. -/
theorem spinModel_pairing (x a b : ℂ) : spinModel.pairing x a b = a * b :=
  rfl

/-- The A-model structure exists over the model `𝓘(ℂ)` as well. -/
theorem exists_spinCStructureOn_smul :
    ∃ S : SpinCStructureOn 𝓘(ℂ) (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)),
      ∀ (x a : ℂ) (v : TangentSpace 𝓘(ℂ) x), S.pairing x a v = a • v :=
  ⟨⟨aModel.pairing, aModel.bijective, aModel.holomorphic⟩, fun _ _ _ => rfl⟩

/-- The zero pairing is not a spin^c structure: it is not an isomorphism on the fibres. -/
theorem not_exists_pairing_eq_zero :
    ¬ ∃ S : SpinCStructure (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)),
      ∀ x, S.pairing x = 0 := by
  rintro ⟨S, hS⟩
  obtain ⟨t, ht⟩ := (S.bijective 0).2 (1 : ℂ)
  rw [hS 0, lift_zero_apply] at ht
  exact (zero_ne_one : (0 : ℂ) ≠ 1) ht

/-- The zero pairing is not a spin^c structure over the model `𝓘(ℂ)` either. -/
theorem not_exists_spinCStructureOn_pairing_eq_zero :
    ¬ ∃ S : SpinCStructureOn 𝓘(ℂ) (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)),
      ∀ x, S.pairing x = 0 := by
  rintro ⟨S, hS⟩
  obtain ⟨t, ht⟩ := (S.bijective 0).2 (1 : ℂ)
  rw [hS 0, lift_zero_apply] at ht
  exact (zero_ne_one : (0 : ℂ) ≠ 1) ht

/-- The pairing `a ⊗ v ↦ (1 + x x̄) a v` is an isomorphism on every fibre, but it is not a
spin^c structure: it does not vary holomorphically with the point `x`. -/
theorem not_exists_pairing_eq_one_add_mul_conj :
    ¬ ∃ S : SpinCStructure (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)),
      ∀ (x a : ℂ) (v : TangentSpace 𝓘(ℂ) x), S.pairing x a v = ((1 + x * conj x) * a) • v := by
  rintro ⟨S, hS⟩
  have h := S.holomorphic Set.univ (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
    ((contMDiffOn_trivial_iff _ _).2 contDiffOn_const)
    (contMDiffOn_tangent_const _ _)
  rw [contMDiffOn_vectorSpace_iff_contDiffOn] at h
  refine not_differentiableAt_one_add_mul_conj ?_
  have h' := (h.differentiableOn one_ne_zero).differentiableAt (x := (1 : ℂ)) Filter.univ_mem
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  have hx : S.pairing x 1 (1 : ℂ) = (1 + x * conj x) * 1 * (1 : ℂ) := hS x 1 (1 : ℂ)
  rw [mul_one, mul_one] at hx
  exact hx.symm

/-- The same pairing is not a spin^c structure over the model `𝓘(ℂ)` either. -/
theorem not_exists_spinCStructureOn_pairing_eq_one_add_mul_conj :
    ¬ ∃ S : SpinCStructureOn 𝓘(ℂ) (M := ℂ) (Bundle.Trivial ℂ ℂ) (TangentSpace 𝓘(ℂ)),
      ∀ (x a : ℂ) (v : TangentSpace 𝓘(ℂ) x), S.pairing x a v = ((1 + x * conj x) * a) • v := by
  rintro ⟨S, hS⟩
  have h := S.holomorphic Set.univ (fun _ => (1 : ℂ)) (fun _ => (1 : ℂ))
    ((contMDiffOn_trivial_iff _ _).2 contDiffOn_const)
    (contMDiffOn_tangent_const _ _)
  rw [contMDiffOn_vectorSpace_iff_contDiffOn] at h
  refine not_differentiableAt_one_add_mul_conj ?_
  have h' := (h.differentiableOn one_ne_zero).differentiableAt (x := (1 : ℂ)) Filter.univ_mem
  refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  have hx : S.pairing x 1 (1 : ℂ) = (1 + x * conj x) * 1 * (1 : ℂ) := hS x 1 (1 : ℂ)
  rw [mul_one, mul_one] at hx
  exact hx.symm

section General

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  {L₁ L₂ : M → Type*} [∀ x, AddCommGroup (L₁ x)] [∀ x, Module ℂ (L₁ x)]
  [∀ x, AddCommGroup (L₂ x)] [∀ x, Module ℂ (L₂ x)] [∀ x, TopologicalSpace (L₁ x)]
  [∀ x, TopologicalSpace (L₂ x)] [TopologicalSpace (TotalSpace ℂ L₁)]
  [TopologicalSpace (TotalSpace ℂ L₂)] [FiberBundle ℂ L₁] [FiberBundle ℂ L₂]
  [VectorBundle ℂ ℂ L₁] [VectorBundle ℂ ℂ L₂] [ContMDiffVectorBundle 1 ℂ L₁ 𝓘(ℂ)]
  [ContMDiffVectorBundle 1 ℂ L₂ 𝓘(ℂ)]

/-- A spin^c structure identifies `L₁ ⊗ L₂` with the tangent bundle on every fibre, by an
isomorphism that sends `l₁ ⊗ l₂` to the pairing of `l₁` and `l₂`. -/
theorem exists_linearEquiv_tmul (S : SpinCStructure L₁ L₂) (x : M) :
    ∃ e : L₁ x ⊗[ℂ] L₂ x ≃ₗ[ℂ] TangentSpace 𝓘(ℂ) x,
      ∀ (l₁ : L₁ x) (l₂ : L₂ x), e (l₁ ⊗ₜ[ℂ] l₂) = S.pairing x l₁ l₂ :=
  ⟨LinearEquiv.ofBijective (TensorProduct.lift (S.pairing x)) (S.bijective x), fun _ _ => by simp⟩

/-- Over the model `𝓘(ℂ)` of a Riemann surface, the pairings of the spin^c structures of
`SpinCStructureOn` are those of `SpinCStructure`. -/
theorem exists_spinCStructureOn_iff (p : ∀ x : M, L₁ x →ₗ[ℂ] L₂ x →ₗ[ℂ] TangentSpace 𝓘(ℂ) x) :
    (∃ S : SpinCStructureOn 𝓘(ℂ) L₁ L₂, S.pairing = p) ↔
      ∃ S : SpinCStructure L₁ L₂, S.pairing = p :=
  ⟨fun ⟨S, hS⟩ => ⟨⟨S.pairing, S.bijective, S.holomorphic⟩, hS⟩,
    fun ⟨S, hS⟩ => ⟨⟨S.pairing, S.bijective, S.holomorphic⟩, hS⟩⟩

end General

end

end SpinCStructureSanity

noncomputable section

namespace ComplementaryLemmas.SpinTheorySanity

open CategoryTheory

section Closed

variable {K V A : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
  [AddCommGroup A] [Module K A]

/-- The Euler element may be computed in any basis. -/
theorem eulerElement_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (m : V →ₗ[K] V →ₗ[K] A)
    (θ : A →ₗ[K] K) (g : V →ₗ[K] V) (h : (m.compr₂ θ).Nondegenerate) (b : Module.Basis ι K V) :
    m.eulerElement θ g h =
      ∑ i, m (g (LinearMap.BilinForm.dualBasis (m.compr₂ θ) h b i)) (b i) := by
  set d := LinearMap.BilinForm.dualBasis (m.compr₂ θ) h b with hd
  set b' := Module.finBasis K V with hb'
  set d' := LinearMap.BilinForm.dualBasis (m.compr₂ θ) h b' with hd'
  have h1 : ∀ j, d' j = ∑ i, m.compr₂ θ (d' j) (b i) • d i := fun j => by
    conv_lhs => rw [← d.sum_repr (d' j)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [hd, LinearMap.BilinForm.dualBasis_repr_apply]
  have h2 : ∀ i, ∑ j, m.compr₂ θ (d' j) (b i) • b' j = b i := fun i => by
    conv_rhs => rw [← b'.sum_repr (b i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    conv_lhs => rw [← b'.sum_repr (b i)]
    simp only [map_sum, map_smul, hd', LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  calc m.eulerElement θ g h = ∑ j, m (g (d' j)) (b' j) := rfl
    _ = ∑ j, ∑ i, m.compr₂ θ (d' j) (b i) • m (g (d i)) (b' j) :=
      Finset.sum_congr rfl fun j _ => by
        conv_lhs => rw [h1 j]
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    _ = ∑ i, m (g (d i)) (∑ j, m.compr₂ θ (d' j) (b i) • b' j) := by
      rw [Finset.sum_comm]
      simp only [map_sum, map_smul]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [h2 i]

/-- The trace of the Euler element is the dimension of the space. -/
theorem trace_eulerElement (m : V →ₗ[K] V →ₗ[K] A) (θ : A →ₗ[K] K)
    (h : (m.compr₂ θ).Nondegenerate) :
    θ (m.eulerElement θ LinearMap.id h) = Module.finrank K V := by
  have h1 : ∀ i, θ (m (LinearMap.BilinForm.dualBasis (m.compr₂ θ) h (Module.finBasis K V) i)
      (Module.finBasis K V i)) = 1 := fun i =>
    (LinearMap.BilinForm.apply_dualBasis_left h (Module.finBasis K V) i i).trans (if_pos rfl)
  rw [LinearMap.eulerElement, map_sum]
  simp only [LinearMap.id_apply, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

variable [NeZero (2 : K)] {Cns Cr : Type*} [CommRing Cns] [Algebra K Cns] [AddCommGroup Cr]
  [Module K Cr] [Module Cns Cr] [IsScalarTower K Cns Cr]

/-- The Euler elements of a spin theory for even spin structures are equal. -/
theorem eulerNS_eq_eulerR (C : SpinClosedAlgebra K Cns Cr) : C.eulerNS = C.eulerR := C.euler_eq

/-- In characteristic zero there are as many Neveu–Schwarz states as Ramond states. -/
theorem finrank_eq [CharZero K] (C : SpinClosedAlgebra K Cns Cr) :
    Module.finrank K Cns = Module.finrank K Cr := by
  have := C.finite_ns
  have := C.finite_r
  have h := congrArg C.traceMap C.euler_eq
  rwa [trace_eulerElement, trace_eulerElement, Nat.cast_inj] at h

/-- **Non-example.**  There is no theory with one Neveu–Schwarz state and no Ramond states. -/
theorem isEmpty_spinClosedAlgebra_unit : IsEmpty (SpinClosedAlgebra ℂ ℂ Unit) := ⟨fun C => by
  have h := finrank_eq C
  rw [Module.finrank_self, Module.finrank_zero_of_subsingleton] at h
  exact one_ne_zero h⟩

end Closed

section Semisimple

variable {K X : Type*} [Field K] [Fintype X]

/-- The trace `f ↦ ∑ₓ θₓ f(x)` on the functions on a finite set. -/
def sumTrace (θ : X → K) : (X → K) →ₗ[K] K := ∑ x, θ x • LinearMap.proj x

theorem sumTrace_apply (θ f : X → K) : sumTrace θ f = ∑ x, θ x * f x := by
  simp [sumTrace]

variable [DecidableEq X]

theorem sumTrace_mul_single (θ f : X → K) (x : X) :
    sumTrace θ (f * Pi.single x 1) = θ x * f x := by
  rw [sumTrace_apply, Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (by simp)]
  simp

/-- The trace form of non-zero weights is non-degenerate. -/
theorem nondegenerate_sumTrace {θ : X → K} (hθ : ∀ x, θ x ≠ 0) :
    ((LinearMap.mul K (X → K)).compr₂ (sumTrace θ)).Nondegenerate := by
  have key : ∀ f : X → K, (∀ g : X → K, sumTrace θ (f * g) = 0) → f = 0 := fun f hf =>
    funext fun x => by simpa [sumTrace_mul_single, hθ x] using hf (Pi.single x 1)
  exact ⟨fun f hf => key f hf, fun f hf => key f fun g => by rw [mul_comm]; exact hf g⟩

/-- The Euler element of the functions on a finite set, twisted by a function `ε`, is `ε / θ`. -/
theorem eulerElement_sumTrace {θ : X → K} (hθ : ∀ x, θ x ≠ 0) (ε : X → K) :
    (LinearMap.mul K (X → K)).eulerElement (sumTrace θ) (LinearMap.mulLeft K ε)
      (nondegenerate_sumTrace hθ) = fun x => ε x / θ x := by
  have h1 : ∀ i x, LinearMap.BilinForm.dualBasis _ (nondegenerate_sumTrace hθ)
      (Pi.basisFun K X) i x = if x = i then (θ x)⁻¹ else 0 := fun i x => by
    have h := LinearMap.BilinForm.apply_dualBasis_left (nondegenerate_sumTrace hθ)
      (Pi.basisFun K X) i x
    rw [LinearMap.compr₂_apply, LinearMap.mul_apply', Pi.basisFun_apply, sumTrace_mul_single] at h
    rw [← mul_right_inj' (hθ x), h]
    split_ifs <;> simp [hθ x]
  rw [eulerElement_eq_sum _ _ _ _ (Pi.basisFun K X)]
  funext x
  simp only [Finset.sum_apply, LinearMap.mul_apply', LinearMap.mulLeft_apply, Pi.mul_apply, h1,
    Pi.basisFun_apply]
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp [div_eq_mul_inv]

variable [NeZero (2 : K)]

/-- **Example.**  The semisimple theory on a finite set `X` with dilaton field `θ`: the
Neveu–Schwarz states are the functions on `X` and the Ramond states the sections of a line bundle,
whose fibre at `x` is even if `ε x = 1` and odd if `ε x = -1`. -/
def semisimple (θ : X → K) (hθ : ∀ x, θ x ≠ 0) (ε : X → K) (hε : ∀ x, ε x * ε x = 1) :
    SpinClosedAlgebra K (X → K) (X → K) where
  traceMap := sumTrace θ
  grading := LinearMap.mulLeft (X → K) ε
  pairing := LinearMap.mul K (X → K)
  finite_ns := inferInstance
  finite_r := inferInstance
  nondegenerate_ns := nondegenerate_sumTrace hθ
  grading_grading f := funext fun x => by
    simp only [LinearMap.mulLeft_apply, Pi.mul_apply, ← mul_assoc, hε, one_mul]
  pairing_grading f g := funext fun x => by
    simp only [LinearMap.mulLeft_apply, LinearMap.mul_apply', Pi.mul_apply]
    linear_combination f x * g x * hε x
  pairing_smul a f g := by simp [mul_assoc]
  pairing_smul_right a f g := by simp [mul_left_comm]
  pairing_assoc f g h := by simp only [LinearMap.mul_apply', smul_eq_mul]; ring
  pairing_comm f g := mul_comm f g
  nondegenerate_r := nondegenerate_sumTrace hθ
  euler_eq := rfl

/-- The Euler elements of the semisimple theory: `1 / θ` for the even spin structures of the torus
and `ε / θ` for the odd one. -/
theorem semisimple_euler (θ : X → K) (hθ : ∀ x, θ x ≠ 0) (ε : X → K) (hε : ∀ x, ε x * ε x = 1) :
    (semisimple θ hθ ε hε).eulerNS = (fun x => 1 / θ x) ∧
      (semisimple θ hθ ε hε).eulerR = (fun x => 1 / θ x) ∧
        (semisimple θ hθ ε hε).eulerOdd = fun x => ε x / θ x := by
  have h1 : (LinearMap.mulLeft K (1 : X → K)) = LinearMap.id := LinearMap.ext fun f => one_mul f
  have h2 := eulerElement_sumTrace hθ 1
  rw [h1] at h2
  exact ⟨h2, h2, eulerElement_sumTrace hθ ε⟩

/-- **Example.**  One point with an odd fibre and `θ = 1`: the theory `K ⊕ Kη`, `η ^ 2 = 1`.  Its
Euler elements are `1` for even and `-1` for odd spin structures. -/
theorem odd_point_euler :
    (semisimple (fun _ : Unit => (1 : K)) (by simp) (fun _ => -1) (by simp)).eulerNS = 1 ∧
      (semisimple (fun _ : Unit => (1 : K)) (by simp) (fun _ => -1) (by simp)).eulerOdd = -1 := by
  obtain ⟨h1, -, h3⟩ := semisimple_euler (fun _ : Unit => (1 : K)) (by simp) (fun _ => -1) (by simp)
  rw [h1, h3]
  exact ⟨funext fun _ => by simp, funext fun _ => by simp⟩

end Semisimple

section Boundary

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- The trace vanishes on the odd open states. -/
theorem trace_eq_zero_of_odd {O : Type*} [Category O] [Preadditive O] [Linear K O]
    (T : SpinBoundaryCategory K O) {a : O} (f : a ⟶ a) (hf : T.grading a a f = -f) :
    T.traceMap a f = 0 := by
  have h := T.traceMap_grading f
  rw [hf, map_neg, neg_eq_iff_add_eq_zero, ← two_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (NeZero.ne 2)

/-- **Example.**  The free modules over `K[η]`, `η ^ 2 = 1`, with `η` odd and the trace
`f + g η ↦ c tr f`. -/
def etaModules (c : K) (hc : c ≠ 0) : SpinBoundaryCategory K (EtaModule K) where
  grading := EtaModule.parity
  traceMap a := c • EtaModule.evenTrace a
  finite := EtaModule.finite_hom
  grading_grading := EtaModule.parity_parity
  grading_comp := EtaModule.parity_comp
  traceMap_grading _ := rfl
  traceMap_comm f g := congrArg (c * ·) (EtaModule.evenTrace_comm f g)
  nondegenerate f h := EtaModule.eq_zero_of_evenTrace f fun g =>
    (mul_eq_zero.1 (h g)).resolve_left hc

/-- **Non-example.**  The same modules with the trace `f + g η ↦ tr g`, which is odd, are not the
boundary conditions of a theory. -/
theorem not_exists_trace_eq_oddTrace : ¬ ∃ T : SpinBoundaryCategory ℂ (EtaModule ℂ),
    T.grading = EtaModule.parity ∧ T.traceMap = EtaModule.oddTrace := by
  rintro ⟨T, hg, ht⟩
  have h := trace_eq_zero_of_odd T (a := ⟨1⟩) ((0, 1) : Matrix _ _ ℂ × Matrix _ _ ℂ)
    (by rw [hg]; exact Prod.ext neg_zero.symm rfl)
  rw [ht, EtaModule.oddTrace_apply] at h
  simp at h

end Boundary

section Maps

variable {K Cns Cr O : Type*} [Field K] [NeZero (2 : K)] [CommRing Cns] [Algebra K Cns]
  [AddCommGroup Cr] [Module K Cr] [Module Cns Cr] [IsScalarTower K Cns Cr] [Category O]
  [Preadditive O] [Linear K O]

/-- Isomorphic boundary conditions carry the same action of the Neveu–Schwarz states: an isomorphism
is a string between them, and the states act on it in the same way from either end. -/
theorem toNS_eq_conj {A : SpinClosedAlgebra K Cns Cr} {T : SpinBoundaryCategory K O}
    (ι : A.BoundaryMaps T) {a b : O} (e : a ≅ b) (φ : Cns) :
    ι.toNS b φ = e.inv ≫ ι.toNS a φ ≫ e.hom := by
  rw [ι.central_ns, e.inv_hom_id_assoc]

end Maps

end ComplementaryLemmas.SpinTheorySanity

end
