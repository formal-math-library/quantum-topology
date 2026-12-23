/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing
import Canon.Lemmas.KTheory.Banach.Action
import Canon.Lemmas.KTheory.FHT.Product
import Canon.Lemmas.KTheory.FHT.PushOpen
import Canon.Lemmas.KTheory.PauliTwisting
import Canon.Lemmas.KTheory.ScalarPairing
import Canon.Lemmas.KTheory.ScalarTwisting
import Canon.Lemmas.KTheory.TensorHilbert
import Canon.Lemmas.KTheory.TwistingFibre
import Canon.Lemmas.KTheory.TwistingTorsion
import Canon.Lemmas.KTheory.UnitalSections
import Canon.Lemmas.FurtherNotions.TwistedPairing.PushOpenValues
import Canon.Lemmas.FurtherNotions.TwistedPairing.TensorPairing
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Tests for `Canon.KTheory.TwistedPairing`

The Hilbert space of the third twisting of a pairing is the completed tensor product of the others,
and a group that moves two frames by representations moves their product by the tensor product of
these.  The twistings by two projective representations pair with that by their tensor product: that
of the Pauli matrices with itself to one by a representation, which two twistings by representations
never give back.  Classes of rank zero have exactly one exterior product over a homeomorphism, and
ranks multiply; over a point the square of the class of the unit is itself, and the classes of two
characters have that of their product as product.  Over the half-open interval wound around the
circle, a continuous bijection, nothing is a product.  Extension by zero keeps the values on the
open set, and its values are the sections that vanish off it; the push-forward is functorial, keeps
the rank zero and takes the class of one of the natural numbers to that of this point of their
compactification.
-/

noncomputable section

open Topology Module UniformSpace
open scoped TensorProduct

namespace KTheory.TwistedPairingSanity

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section tensor

variable (E₁ E₂ : Type*)
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [Nontrivial E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [Nontrivial E₂]

/-- The Hilbert tensor product. -/
abbrev HilbertTensor : Type _ :=
  Completion (E₁ ⊗[ℂ] E₂)

/-- The Hilbert tensor product of two nonzero spaces is not zero. -/
theorem nontrivial_hilbertTensor : Nontrivial (HilbertTensor E₁ E₂) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E₁)
  obtain ⟨y, hy⟩ := exists_ne (0 : E₂)
  refine ⟨((x ⊗ₜ[ℂ] y : E₁ ⊗[ℂ] E₂) : HilbertTensor E₁ E₂), 0, fun h => ?_⟩
  have h' := congrArg norm h
  rw [Completion.norm_coe, TensorProduct.norm_tmul, norm_zero] at h'
  exact mul_ne_zero (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy) h'

/-- The tensor of two vectors in the Hilbert tensor product. -/
def hilbertTmul : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] HilbertTensor E₁ E₂ :=
  (TensorProduct.mk ℂ E₁ E₂).compr₂ (Completion.toComplL (𝕜 := ℂ) (E := E₁ ⊗[ℂ] E₂)).toLinearMap

omit [Nontrivial E₁] [Nontrivial E₂] in
/-- Its inner products. -/
theorem inner_hilbertTmul (v v' : E₁) (w w' : E₂) :
    inner ℂ (hilbertTmul E₁ E₂ v w) (hilbertTmul E₁ E₂ v' w') = inner ℂ v v' * inner ℂ w w' :=
  (Completion.inner_coe _ _).trans (TensorProduct.inner_tmul ℂ v v' w w')

omit [Nontrivial E₁] [Nontrivial E₂] in
/-- Its values span a dense subspace. -/
theorem dense_hilbertTmul : (Submodule.span ℂ (Set.range fun q : E₁ × E₂ =>
    hilbertTmul E₁ E₂ q.1 q.2)).topologicalClosure = ⊤ := by
  refine Submodule.dense_iff_topologicalClosure_eq_top.1 (Completion.denseRange_coe.mono ?_)
  rintro _ ⟨t, rfl⟩
  induction t with
  | zero => exact Completion.coe_zero (α := E₁ ⊗[ℂ] E₂) ▸ Submodule.zero_mem _
  | tmul x y => exact Submodule.subset_span ⟨(x, y), rfl⟩
  | add a b ha hb => exact (Completion.coe_add a b).symm ▸ Submodule.add_mem _ ha hb

end tensor

attribute [local instance] nontrivial_hilbertTensor

section general

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]
  {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

/-- The norm of a tensor is the product of the norms. -/
theorem norm_tensor (v : H₁) (w : H₂) : ‖μ.tensor v w‖ = ‖v‖ * ‖w‖ := by
  have h := μ.inner_tensor v v w w
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by exact_mod_cast h)

/-- Every point of the image of `f` has a product of frames over it. -/
theorem exists_frame_proj (x₁ : X₁) (x₂ : X₂) :
    ∃ p q, τ₁.proj p = x₁ ∧ τ₂.proj q = x₂ ∧ τ.proj (μ.frame p q) = f.1 (x₁, x₂) := by
  obtain ⟨p, rfl⟩ := τ₁.surjective_proj x₁
  obtain ⟨q, rfl⟩ := τ₂.surjective_proj x₂
  exact ⟨p, q, rfl, rfl, μ.proj_frame p q⟩

/-- `T ⊗ T'` takes `v ⊗ w` to `T v ⊗ T' w`, in either order. -/
theorem left_right_tensor (T : H₁ →L[ℂ] H₁) (T' : H₂ →L[ℂ] H₂) (v : H₁) (w : H₂) :
    μ.left T (μ.right T' (μ.tensor v w)) = μ.tensor (T v) (T' w) ∧
      μ.right T' (μ.left T (μ.tensor v w)) = μ.tensor (T v) (T' w) := by
  constructor
  · rw [μ.right_tensor, μ.left_tensor]
  · rw [μ.left_tensor, μ.right_tensor]

/-- The Hilbert space of the third twisting is the completed tensor product of the others. -/
theorem exists_tensorEquiv : ∃ e : HilbertTensor H₁ H₂ ≃ₗᵢ[ℂ] H,
    ∀ v w, e (v ⊗ₜ[ℂ] w : H₁ ⊗[ℂ] H₂) = μ.tensor v w := by
  let T : H₁ ⊗[ℂ] H₂ →ₗ[ℂ] H := TensorProduct.lift μ.tensor
  have hT : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y := fun x y => by
    induction x with
    | zero => simp
    | add a b ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]
    | tmul v w =>
      induction y with
      | zero => simp
      | add a b ha hb => rw [map_add, inner_add_right, inner_add_right, ha, hb]
      | tmul v' w' =>
        exact (μ.inner_tensor v v' w w').trans (TensorProduct.inner_tmul ℂ v v' w w').symm
  have hd : DenseRange T := by
    refine (Submodule.dense_iff_topologicalClosure_eq_top.2 μ.dense_tensor).mono ?_
    exact Submodule.span_le (p := LinearMap.range T).2
      (Set.range_subset_iff.2 fun q => ⟨q.1 ⊗ₜ q.2, rfl⟩)
  refine ⟨(LinearEquiv.refl ℂ (H₁ ⊗[ℂ] H₂)).extendOfIsometry
    (Completion.toComplL (𝕜 := ℂ) (E := H₁ ⊗[ℂ] H₂)).toLinearMap T Completion.denseRange_coe hd
      fun x => ?_, fun v w => ?_⟩
  · have h := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (T x)).symm.trans
      ((hT x x).trans (inner_self_eq_norm_sq_to_K x))
    exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
      (by exact_mod_cast h)).trans (Completion.norm_coe x).symm
  · exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ (v ⊗ₜ[ℂ] w)

/-- Each frame over `f (x₁, x₂)` is a product of frames over `x₁` and `x₂`, moved by a unitary
operator. -/
theorem exists_act_frame_eq (p : P₁) (q : P₂) (r : P)
    (hr : τ.proj r = f.1 (τ₁.proj p, τ₂.proj q)) : ∃ w, τ.act (μ.frame p q) w = r :=
  τ.exists_act_eq _ _ ((μ.proj_frame p q).trans hr.symm)

/-- The tensors of two orthonormal bases are one. -/
theorem exists_tensorBasis {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (b₁ : OrthonormalBasis ι₁ ℂ H₁) (b₂ : OrthonormalBasis ι₂ ℂ H₂) :
    ∃ b : OrthonormalBasis (ι₁ × ι₂) ℂ H, ∀ i, b i = μ.tensor (b₁ i.1) (b₂ i.2) := by
  classical
  have hv : Orthonormal ℂ fun i : ι₁ × ι₂ => μ.tensor (b₁ i.1) (b₂ i.2) :=
    orthonormal_iff_ite.2 fun i j => by
      rw [μ.inner_tensor, orthonormal_iff_ite.1 b₁.orthonormal,
        orthonormal_iff_ite.1 b₂.orthonormal]
      by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;> simp [h₁, h₂, Prod.ext_iff]
  have hs : ∀ x y, μ.tensor x y ∈ Submodule.span ℂ (Set.range fun i : ι₁ × ι₂ =>
      μ.tensor (b₁ i.1) (b₂ i.2)) := fun x y => by
    rw [← b₁.sum_repr x, ← b₂.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, map_sum, LinearMap.sum_apply]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
    rw [map_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i : ι₁ × ι₂ =>
      μ.tensor (b₁ i.1) (b₂ i.2))) := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  refine ⟨OrthonormalBasis.mk hv ?_, fun i => congrFun (OrthonormalBasis.coe_mk hv _) i⟩
  rw [← μ.dense_tensor]
  exact Submodule.topologicalClosure_minimal _
    (Submodule.span_le.2 (Set.forall_mem_range.2 fun q => hs q.1 q.2))
    (Submodule.closed_of_finiteDimensional _)

include μ in
/-- The dimension of the fibre is the product of the dimensions. -/
theorem finrank_eq_mul [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] :
    finrank ℂ H = finrank ℂ H₁ * finrank ℂ H₂ := by
  obtain ⟨b, -⟩ := exists_tensorBasis μ (stdOrthonormalBasis ℂ H₁) (stdOrthonormalBasis ℂ H₂)
  rw [finrank_eq_card_basis b.toBasis, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Where the group moves two frames by representations `φ` and `ψ`, it moves their product by
`φ ⊗ ψ`. -/
theorem exists_smul_frame_eq {p : P₁} {q : P₂} {φ : G →* unitary (H₁ →L[ℂ] H₁)}
    {ψ : G →* unitary (H₂ →L[ℂ] H₂)} (hφ : ∀ g, g • p = τ₁.act p (φ g))
    (hψ : ∀ g, g • q = τ₂.act q (ψ g)) :
    ∃ χ : G →* unitary (H →L[ℂ] H), (∀ g, g • μ.frame p q = τ.act (μ.frame p q) (χ g)) ∧
      ∀ g v w, (χ g : H →L[ℂ] H) (μ.tensor v w) =
        μ.tensor ((φ g : H₁ →L[ℂ] H₁) v) ((ψ g : H₂ →L[ℂ] H₂) w) := by
  obtain ⟨θ, hθ, -⟩ := exists_tensorUnitary μ.inner_tensor μ.dense_tensor
  refine ⟨θ.comp (φ.prod ψ), fun g => ?_, fun g v w => hθ _ _ _ _⟩
  obtain ⟨u, hu, h₁⟩ := μ.frame_act_left p (τ₂.act q (ψ g)) (φ g)
  obtain ⟨w, hw, h₂⟩ := μ.frame_act_right p q (ψ g)
  rw [← μ.frame_smul, hφ, hψ, h₁, h₂, τ.act_mul]
  refine congrArg _ (Subtype.ext (μ.ext_of_tensor fun x y => ?_))
  change (w : H →L[ℂ] H) ((u : H →L[ℂ] H) _) = (θ (φ g, ψ g) : H →L[ℂ] H) _
  rw [hθ, hu, hw, μ.left_tensor, μ.right_tensor]

end general

section projective

variable {G E₁ E₂ X₁ X₂ X : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [Nontrivial E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [Nontrivial E₂]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

/-- Example. The twistings by two projective representations pair with that by their tensor
product. -/
theorem exists_projectivePairing
    (s₁ : ProjectiveRep G E₁) (hs₁ : Continuous fun q : G × Frame E₁ => q.2.conj (s₁.1 q.1))
    (s₂ : ProjectiveRep G E₂) (hs₂ : Continuous fun q : G × Frame E₂ => q.2.conj (s₂.1 q.1))
    (f : EquivariantMap G (X₁ × X₂) X) :
    ∃ (s : ProjectiveRep G (HilbertTensor E₁ E₂))
      (hs : Continuous fun q : G × Frame (HilbertTensor E₁ E₂) => q.2.conj (s.1 q.1)),
      (∀ g v w, (s.1 g : HilbertTensor E₁ E₂ →L[ℂ] HilbertTensor E₁ E₂) (hilbertTmul E₁ E₂ v w) =
        hilbertTmul E₁ E₂ ((s₁.1 g : E₁ →L[ℂ] E₁) v) ((s₂.1 g : E₂ →L[ℂ] E₂) w)) ∧
      Nonempty (Pairing (s₁.twisting (X := X₁) hs₁) (s₂.twisting (X := X₂) hs₂)
        (s.twisting (X := X) hs) f) := by
  obtain ⟨s, hs, h, hμ⟩ := FurtherNotions.TwistedPairing.exists_tensorPairing (X₁ := X₁) (X₂ := X₂)
    (X := X) (inner_hilbertTmul E₁ E₂) (dense_hilbertTmul E₁ E₂) s₁ hs₁ s₂ hs₂
  exact ⟨s, hs, h, (hμ f).nonempty⟩

end projective

section pauli

/-- The plane. -/
abbrev Plane : Type :=
  EuclideanSpace ℂ (Fin 2)

variable {X₁ X₂ X H₁ H₂ P₁ P₂ : Type*}
  [TopologicalSpace X₁] [MulAction (ℤˣ × ℤˣ) X₁] [ContinuousSMul (ℤˣ × ℤˣ) X₁]
  [TopologicalSpace X₂] [MulAction (ℤˣ × ℤˣ) X₂] [ContinuousSMul (ℤˣ × ℤˣ) X₂]
  [TopologicalSpace X] [MulAction (ℤˣ × ℤˣ) X] [ContinuousSMul (ℤˣ × ℤˣ) X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [TopologicalSpace P₁] [MulAction (ℤˣ × ℤˣ) P₁] [TopologicalSpace P₂] [MulAction (ℤˣ × ℤˣ) P₂]

/-- Non-example. Where the group moves a frame of each factor by a representation, the factors do
not pair with the twisting by the Pauli matrices. -/
theorem isEmpty_pairing_pauliTwisting {τ₁ : CompactOperatorBundle (ℤˣ × ℤˣ) X₁ H₁ P₁}
    {τ₂ : CompactOperatorBundle (ℤˣ × ℤˣ) X₂ H₂ P₂} (f : EquivariantMap (ℤˣ × ℤˣ) (X₁ × X₂) X)
    {p : P₁} {q : P₂} {φ : ℤˣ × ℤˣ →* unitary (H₁ →L[ℂ] H₁)}
    {ψ : ℤˣ × ℤˣ →* unitary (H₂ →L[ℂ] H₂)} (hφ : ∀ g, g • p = τ₁.act p (φ g))
    (hψ : ∀ g, g • q = τ₂.act q (ψ g)) : IsEmpty (Pairing τ₁ τ₂ (pauliTwisting X) f) :=
  ⟨fun μ => by
    obtain ⟨χ, hχ, -⟩ := exists_smul_frame_eq μ hφ hψ
    exact not_exists_smul_eq_pauliTwisting_act X _ ⟨χ, hχ⟩⟩

/-- Value. The twisting by the Pauli matrices pairs with itself to the twisting by a
representation. -/
theorem exists_pauliPairing (f : EquivariantMap (ℤˣ × ℤˣ) (X₁ × X₂) X) :
    ∃ (s : ProjectiveRep (ℤˣ × ℤˣ) (HilbertTensor Plane Plane))
      (hs : Continuous fun q : (ℤˣ × ℤˣ) × Frame (HilbertTensor Plane Plane) => q.2.conj (s.1 q.1)),
      (∀ g h, s.1 (g * h) = s.1 g * s.1 h) ∧
      Nonempty (Pairing (pauliTwisting X₁) (pauliTwisting X₂) (s.twisting (X := X) hs) f) := by
  obtain ⟨s, hs, φ, hφ, hμ⟩ := FurtherNotions.TwistedPairing.exists_pauliPairing
    (inner_hilbertTmul _ _) (dense_hilbertTmul _ _) f
  exact ⟨s, hs, fun g h => by simp only [hφ, map_mul], hμ⟩

end pauli

/-- A trace that is multiplicative on the commuting images is multiplicative on products. -/
theorem traceHom_cross {G R S D : Type*} [Group G] [TopologicalSpace G] [Semiring R] [Algebra ℂ R]
    [Semiring S] [Algebra ℂ S] [Semiring D] [Algebra ℂ D] {α : G →* (R →ₐ[ℂ] R)}
    {β : G →* (S →ₐ[ℂ] S)} {δ : G →* (D →ₐ[ℂ] D)} (i : CommutingMaps α β δ) {T : D →ₗ[ℂ] ℂ}
    {t : R →ₗ[ℂ] ℂ} {u : S →ₗ[ℂ] ℂ} (hT : ∀ a b, T (a * b) = T (b * a))
    (ht : ∀ a b, t (a * b) = t (b * a)) (hu : ∀ a b, u (a * b) = u (b * a))
    (h : ∀ r s, T (i.left r * i.right s) = t r * u s) (x : equivariantK0 α) (y : equivariantK0 β) :
    equivariantK0.traceHom T hT (equivariantK0.cross i x y) =
      equivariantK0.traceHom t ht x * equivariantK0.traceHom u hu y := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.traceHom T hT).comp (equivariantK0.cross i x))
    (ψ := (AddMonoidHom.mulLeft (equivariantK0.traceHom t ht x)).comp
      (equivariantK0.traceHom u hu)) fun Q => ?_) y
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.traceHom T hT).comp ((equivariantK0.cross i).flip (equivariantK0.of Q)))
    (ψ := (AddMonoidHom.mulRight (equivariantK0.traceHom u hu (equivariantK0.of Q))).comp
      (equivariantK0.traceHom t ht)) fun P => ?_) x
  have hc : equivariantK0.cross i (equivariantK0.of P) (equivariantK0.of Q) =
      equivariantK0.of (i.prod P Q) :=
    (DFunLike.congr_fun (equivariantK0.lift_of _ _ _ P) _).trans (equivariantK0.lift_of _ _ _ Q)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, hc, equivariantK0.traceHom_of,
    AddMonoidHom.mulRight_apply]
  have hm : Matrix.trace (i.prod P Q).matrix =
      i.left (Matrix.trace P.matrix) * i.right (Matrix.trace Q.matrix) := by
    rw [AddMonoidHom.map_trace, AddMonoidHom.map_trace, ← Matrix.trace_kronecker]
    exact Equiv.sum_comp finProdFinEquiv.symm fun k =>
      Matrix.kroneckerMap (· * ·) (P.matrix.map i.left) (Q.matrix.map i.right) k k
  rw [hm, h]

section product

variable {G X₁ X₂ X H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P]

/-- The trace of the operator at a frame, the scalar part included. -/
def fullTrace (τ : CompactOperatorBundle G X H P) (p : P) :
    Unitization ℂ τ.sectionAlgebra →ₗ[ℂ] ℂ where
  toFun a := LinearMap.trace ℂ H ((a.fst • 1 + a.snd.1 p : H →L[ℂ] H) : H →ₗ[ℂ] H)
  map_add' a b := by
    rw [← map_add, ← ContinuousLinearMap.toLinearMap_add]
    congr 2
    simp only [Unitization.fst_add, Unitization.snd_add, NonUnitalSubalgebra.coe_add, Pi.add_apply,
      add_smul]
    abel
  map_smul' c a := by
    rw [← map_smul, ← ContinuousLinearMap.toLinearMap_smul]
    congr 2
    simp only [Unitization.fst_smul, Unitization.snd_smul, NonUnitalSubalgebra.coe_smul,
      Pi.smul_apply, RingHom.id_apply, smul_add, smul_smul, smul_eq_mul]

/-- It is a trace. -/
theorem fullTrace_mul_comm (τ : CompactOperatorBundle G X H P) (p : P)
    (a b : Unitization ℂ τ.sectionAlgebra) : fullTrace τ p (a * b) = fullTrace τ p (b * a) := by
  have h : ∀ a b : Unitization ℂ τ.sectionAlgebra,
      ((a * b).fst • 1 + (a * b).snd.1 p : H →L[ℂ] H) =
        (a.fst • 1 + a.snd.1 p) * (b.fst • 1 + b.snd.1 p) := fun a b => by
    simp only [Unitization.fst_mul, Unitization.snd_mul, NonUnitalSubalgebra.coe_add,
      NonUnitalSubalgebra.coe_smul, NonUnitalSubalgebra.coe_mul, Pi.add_apply, Pi.smul_apply,
      Pi.mul_apply, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul, mul_comm b.fst a.fst]
    abel
  change LinearMap.trace ℂ H _ = LinearMap.trace ℂ H _
  rw [h, h, ContinuousLinearMap.toLinearMap_mul, ContinuousLinearMap.toLinearMap_mul,
    LinearMap.trace_mul_comm]

/-- On classes of rank zero it is the trace of the section part. -/
theorem traceHom_fullTrace (τ : CompactOperatorBundle G X H P) (p : P)
    {x : equivariantK0 τ.action} (hx : τ.augmentation x = 0) :
    equivariantK0.traceHom (fullTrace τ p) (fullTrace_mul_comm τ p) x =
      equivariantK0.traceHom (τ.traceAt p) (τ.traceAt_mul_comm p) x := by
  have h : ∀ x, equivariantK0.traceHom (fullTrace τ p) (fullTrace_mul_comm τ p) x =
      equivariantK0.character 1 (τ.augmentation x) * LinearMap.trace ℂ H 1 +
        equivariantK0.traceHom (τ.traceAt p) (τ.traceAt_mul_comm p) x := fun x => by
    refine DFunLike.congr_fun (AlgAction.k0_hom_ext
      (φ := equivariantK0.traceHom (fullTrace τ p) (fullTrace_mul_comm τ p))
      (ψ := (AddMonoidHom.mulRight (LinearMap.trace ℂ H 1)).comp
        ((equivariantK0.character (1 : G)).comp τ.augmentation) +
          equivariantK0.traceHom (τ.traceAt p) (τ.traceAt_mul_comm p)) fun P => ?_) x
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, equivariantK0.traceHom_of,
      augmentation, equivariantK0.map, equivariantK0.lift_of, equivariantK0.character_of]
    have h : Matrix.trace ((P.map (Unitization.fstHom ℂ τ.sectionAlgebra) τ.fstHom_action).rep 1 *
        (P.map (Unitization.fstHom ℂ τ.sectionAlgebra) τ.fstHom_action).matrix) =
        (Matrix.trace P.matrix).fst := by
      rw [map_one, Matrix.one_mul]
      exact (AddMonoidHom.map_trace (Unitization.fstHom ℂ τ.sectionAlgebra) P.matrix).symm
    rw [h, AddMonoidHom.mulRight_apply]
    change LinearMap.trace ℂ H _ = _
    rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul,
      map_smul]
    rfl
  rw [h, hx, map_zero, zero_mul, zero_add]

variable {τ₁ : CompactOperatorBundle G X₁ H₁ P₁} {τ₂ : CompactOperatorBundle G X₂ H₂ P₂}
  {τ : CompactOperatorBundle G X H P} {f : EquivariantMap G (X₁ × X₂) X}
  (μ : Pairing τ₁ τ₂ τ f)

/-- Two products of the same classes are equal. -/
theorem isProduct_unique {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action}
    {z z' : equivariantK0 τ.action} (h : μ.IsProduct x y z) (h' : μ.IsProduct x y z') : z = z' :=
  h.unique h'

/-- Over a homeomorphism the relation is the exterior product of the twisted groups: two classes of
rank zero have exactly one product. -/
theorem existsUnique_exteriorProduct (hf : IsHomeomorph f.1) {x : equivariantK0 τ₁.action}
    {y : equivariantK0 τ₂.action} (hx : τ₁.augmentation x = 0) (hy : τ₂.augmentation y = 0) :
    ∃! z, μ.IsProduct x y z :=
  μ.existsUnique_isProduct hf hx hy

/-- The product with zero is zero. -/
theorem isProduct_zero (hf : IsHomeomorph f.1) {x : equivariantK0 τ₁.action}
    (hx : τ₁.augmentation x = 0) : μ.IsProduct x 0 0 :=
  ⟨hf, hx, map_zero _, map_zero _, by simp⟩

/-- The trace of `T ⊗ T'` is the product of the traces. -/
theorem trace_left_right [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂] (T : H₁ →L[ℂ] H₁)
    (T' : H₂ →L[ℂ] H₂) : LinearMap.trace ℂ H ((μ.left T * μ.right T' : H →L[ℂ] H) : H →ₗ[ℂ] H) =
      LinearMap.trace ℂ H₁ (T : H₁ →ₗ[ℂ] H₁) * LinearMap.trace ℂ H₂ (T' : H₂ →ₗ[ℂ] H₂) := by
  obtain ⟨b, hb⟩ := exists_tensorBasis μ (stdOrthonormalBasis ℂ H₁) (stdOrthonormalBasis ℂ H₂)
  rw [LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H₁),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ H₂), Finset.sum_mul_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hb, ← μ.inner_tensor]
  congr 1
  change μ.left T (μ.right T' _) = _
  rw [μ.right_tensor, μ.left_tensor]
  rfl

/-- Value. The rank of a product at a product of frames is the product of the ranks. -/
theorem rank_of_isProduct [FiniteDimensional ℂ H₁] [FiniteDimensional ℂ H₂]
    {x : equivariantK0 τ₁.action} {y : equivariantK0 τ₂.action} {z : equivariantK0 τ.action}
    (h : μ.IsProduct x y z) (p : P₁) (q : P₂) :
    equivariantK0.traceHom (τ.traceAt (μ.frame p q)) (τ.traceAt_mul_comm _) z =
      equivariantK0.traceHom (τ₁.traceAt p) (τ₁.traceAt_mul_comm p) x *
        equivariantK0.traceHom (τ₂.traceAt q) (τ₂.traceAt_mul_comm q) y := by
  let T : μ.productAlgebra →ₗ[ℂ] ℂ :=
    { toFun := fun r => LinearMap.trace ℂ H ((r.1.2.2 p q : H →L[ℂ] H) : H →ₗ[ℂ] H)
      map_add' := fun r s => map_add (LinearMap.trace ℂ H) _ _
      map_smul' := fun c r => map_smul (LinearMap.trace ℂ H) _ _ }
  have hT : ∀ r s, T (r * s) = T (s * r) := fun r s => LinearMap.trace_mul_comm ℂ _ _
  have h₁ := congrArg (equivariantK0.traceHom T hT) h.map_eq_cross
  rw [traceHom_cross μ.commutingMaps hT (fullTrace_mul_comm τ₁ p) (fullTrace_mul_comm τ₂ q),
    traceHom_fullTrace τ₁ p h.augmentation_left, traceHom_fullTrace τ₂ q h.augmentation_right] at h₁
  · rw [← h₁, ← traceHom_fullTrace τ _ h.augmentation_product]
    refine DFunLike.congr_fun (AlgAction.k0_hom_ext
      (φ := equivariantK0.traceHom (fullTrace τ (μ.frame p q)) (fullTrace_mul_comm τ _))
      (ψ := (equivariantK0.traceHom T hT).comp
        (equivariantK0.map μ.targetMap μ.targetMap_action)) fun R => ?_) z
    simp only [AddMonoidHom.comp_apply, equivariantK0.map, equivariantK0.lift_of,
      equivariantK0.traceHom_of]
    have hm : Matrix.trace (R.map μ.targetMap μ.targetMap_action).matrix =
        μ.targetMap (Matrix.trace R.matrix) := (AddMonoidHom.map_trace μ.targetMap R.matrix).symm
    rw [hm]
    refine congrArg (fun A : H →L[ℂ] H => LinearMap.trace ℂ H (A : H →ₗ[ℂ] H)) ?_
    change _ = (Unitization.lift μ.ofTarget (Matrix.trace R.matrix)).2.2 p q
    rw [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply]
    exact congrArg (· + _) (Algebra.algebraMap_eq_smul_one _).symm
  · intro r s
    have hl : (Unitization.lift μ.ofLeft r).2.2 p q = μ.left (r.fst • 1 + r.snd.1 p) := by
      have h₁ : μ.left (r.fst • 1) = algebraMap ℂ (H →L[ℂ] H) r.fst := by
        rw [← Algebra.algebraMap_eq_smul_one, AlgHom.commutes]
      rw [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, map_add μ.left, h₁]
      rfl
    have hr : (Unitization.lift μ.ofRight s).2.2 p q = μ.right (s.fst • 1 + s.snd.1 q) := by
      have h₁ : μ.right (s.fst • 1) = algebraMap ℂ (H →L[ℂ] H) s.fst := by
        rw [← Algebra.algebraMap_eq_smul_one, AlgHom.commutes]
      rw [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, map_add μ.right, h₁]
      rfl
    exact (congrArg (fun A : H →L[ℂ] H => LinearMap.trace ℂ H (A : H →ₗ[ℂ] H))
      (congrArg₂ (· * ·) hl hr)).trans (trace_left_right μ _ _)

end product

section point

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- A point with trivial action. -/
abbrev Point : Type :=
  WithTrivialAction G PUnit.{1}

local instance compactSpace_point : CompactSpace (Point G) :=
  inferInstanceAs (CompactSpace PUnit)

/-- The untwisted twisting of a point with fibre the operators of `K`. -/
abbrev pointTwisting (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K] :
    CompactOperatorBundle G (Point G) K ((trivialProjectiveRep G K).Frames (Point G)) :=
  trivialTwisting G (Point G) K

/-- The map of a pair of points to the point. -/
def pointMap : EquivariantMap G (Point G × Point G) (Point G) :=
  ⟨ContinuousMap.const _ default, fun _ _ => rfl⟩

omit [TopologicalSpace G] in
/-- It is a homeomorphism. -/
theorem isHomeomorph_pointMap : IsHomeomorph (pointMap G).1 :=
  ⟨(pointMap G).1.continuous, fun _ _ => isOpen_discrete _, fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

/-- The frames of the algebra `ℂ` over a point are one. -/
local instance subsingleton_frames : Subsingleton ((trivialProjectiveRep G ℂ).Frames (Point G)) :=
  ⟨fun _ _ => ((pointTwisting G ℂ).bijective_proj_of_finrank_eq_one (Module.finrank_self ℂ)).1
    (Subsingleton.elim _ _)⟩

/-- The operators of `ℂ` are multiplications, so commute. -/
theorem apply_mul (T : ℂ →L[ℂ] ℂ) (v w : ℂ) : T (v * w) = v * T w := by
  rw [← smul_eq_mul, map_smul, smul_eq_mul]

/-- The multiplication of `ℂ` pairs the twisting of a point with itself. -/
def pointPairing :
    Pairing (pointTwisting G ℂ) (pointTwisting G ℂ) (pointTwisting G ℂ) (pointMap G) where
  tensor := LinearMap.mul ℂ ℂ
  inner_tensor v v' w w' := by simp; ring
  dense_tensor := by
    rw [eq_top_iff]
    refine fun z _ => Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(z, 1), ?_⟩)
    simp
  left := AlgHom.id ℂ _
  left_tensor T v w := by
    change T (v * w) = T v * w
    rw [mul_comm v w, apply_mul, mul_comm]
  right := AlgHom.id ℂ _
  right_tensor T v w := apply_mul T v w
  frame p _ := p
  continuous_frame := continuous_fst
  proj_frame _ _ := Subsingleton.elim _ _
  frame_smul _ _ _ := rfl
  frame_act_left _ _ u := ⟨u, rfl, rfl⟩
  frame_act_right _ _ v := ⟨v, rfl, Subsingleton.elim _ _⟩

/-- Non-example. The plane times the line is not the line. -/
theorem not_nonempty_pairing :
    ¬ Nonempty (Pairing (pointTwisting G ℂ) (pointTwisting G Plane)
      (pointTwisting G ℂ) (pointMap G)) := fun ⟨μ⟩ => by
  have h : ∀ i j : Fin 2, starRingEnd ℂ (μ.tensor 1 (EuclideanSpace.single i 1)) *
      μ.tensor 1 (EuclideanSpace.single j 1) = if i = j then 1 else 0 := fun i j => by
    have := μ.inner_tensor 1 1 (EuclideanSpace.single i (1 : ℂ)) (EuclideanSpace.single j 1)
    simpa [mul_comm, EuclideanSpace.inner_single_left, Pi.single_apply] using this
  rcases mul_eq_zero.1 ((h 0 1).trans (if_neg (by decide))) with h0 | h1
  · have := h 0 0
    rw [h0, zero_mul] at this
    simp at this
  · have := h 1 1
    rw [h1, mul_zero] at this
    simp at this

/-- The class of the unit of the twisting of a point. -/
def pointUnit : equivariantK0 (pointTwisting G ℂ).action :=
  equivariantK0.of ((pointTwisting G ℂ).idempotentOfSection
    ⟨1, (pointTwisting G ℂ).isSection_one⟩ (Subtype.ext (one_mul _)) fun _ => rfl)

/-- The class of the unit is not zero. -/
theorem pointUnit_ne_zero : pointUnit G ≠ 0 := fun h => by
  let p₀ : (trivialProjectiveRep G ℂ).Frames (Point G) := (default, Frame.one)
  have h' := congrArg (equivariantK0.traceHom ((pointTwisting G ℂ).traceAt p₀)
    ((pointTwisting G ℂ).traceAt_mul_comm p₀)) h
  replace h' := ((pointTwisting G ℂ).traceHom_of_idempotentOfSection p₀
    ⟨1, (pointTwisting G ℂ).isSection_one⟩ (Subtype.ext (one_mul _)) fun _ => rfl).symm.trans
      (h'.trans (map_zero _))
  exact one_ne_zero (α := ℂ) (((LinearMap.trace_one ℂ ℂ).trans (by simp)).symm.trans h')

/-- The section of the twisting of a point with value one. -/
abbrev pointSection : (pointTwisting G ℂ).sectionAlgebra :=
  ⟨1, (pointTwisting G ℂ).isSection_one⟩

/-- The class over a point of a representation of dimension one. -/
def pointCharacter (χ : G →* ℂ) (hχ : Continuous χ) : equivariantK0 (pointTwisting G ℂ).action :=
  equivariantK0.of
    { rank := 1
      rep := (Matrix.scalar (Fin 1)).toMonoidHom.comp χ
      continuous_rep := (continuous_pi fun _ => hχ).matrix_diagonal
      matrix := Matrix.of fun _ _ => (pointSection G : Unitization ℂ _)
      isIdempotentElem := Matrix.ext fun _ _ => by
        rw [Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
        exact (Unitization.inr_mul ℂ _ _).symm.trans (congrArg _ (Subtype.ext (one_mul _)))
      equivariant := fun g => by
        change (Matrix.diagonal fun _ => χ g).map _ * _ = _ * (Matrix.diagonal fun _ => χ g).map _
        rw [Matrix.diagonal_map (map_zero _)]
        exact Matrix.ext fun i j => by
          rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply, Matrix.of_apply,
            action_inr]
          exact Algebra.commutes _ _ }

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The class of the unit has rank zero. -/
theorem pointUnit_mem : pointUnit G ∈ (pointTwisting G ℂ).twistedK :=
  (pointTwisting G ℂ).of_idempotentOfSection_mem_twistedK _ _ _

/-- Value. The square of the class of the unit is itself. -/
theorem isProduct_pointUnit :
    (pointPairing G).IsProduct (pointUnit G) (pointUnit G) (pointUnit G) := by
  refine ⟨isHomeomorph_pointMap G, pointUnit_mem G, pointUnit_mem G, pointUnit_mem G, ?_⟩
  simp only [pointUnit, equivariantK0.map, equivariantK0.lift_of]
  have hc : ∀ P Q, equivariantK0.cross (pointPairing G).commutingMaps (equivariantK0.of P)
      (equivariantK0.of Q) = equivariantK0.of ((pointPairing G).commutingMaps.prod P Q) :=
    fun P Q => (DFunLike.congr_fun (equivariantK0.lift_of _ _ _ P) _).trans
      (equivariantK0.lift_of _ _ _ Q)
  rw [hc]
  refine equivariantK0.of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex
    (finCongr (mul_one 1).symm) ?_ fun g => ?_)
  · refine Matrix.ext fun _ _ => Subtype.ext ?_
    let e : (pointTwisting G ℂ).sectionAlgebra := ⟨1, (pointTwisting G ℂ).isSection_one⟩
    change Unitization.lift (pointPairing G).ofLeft (e : Unitization ℂ _) *
      Unitization.lift (pointPairing G).ofRight (e : Unitization ℂ _) =
        Unitization.lift (pointPairing G).ofTarget (e : Unitization ℂ _)
    simp only [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr,
      map_zero, Unitization.snd_inr, zero_add]
    exact Prod.ext (mul_zero _) (Prod.ext (zero_mul _)
      (funext fun _ => funext fun _ => one_mul (1 : ℂ →L[ℂ] ℂ)))
  · refine Matrix.ext fun a b => ?_
    simp [CommutingMaps.prod, CommutingMaps.prodRep, CompactOperatorBundle.idempotentOfSection,
      EquivariantIdempotent.map]
    rfl

/-- The square of the class of the unit is not zero. -/
theorem not_isProduct_pointUnit_zero :
    ¬ (pointPairing G).IsProduct (pointUnit G) (pointUnit G) 0 := fun h =>
  pointUnit_ne_zero G (isProduct_unique (pointPairing G) (isProduct_pointUnit G) h)

/-- Non-example. The free module of rank one over the sections with a unit is not in the twisted
group: it has no product, even with zero. -/
theorem not_isProduct_freeModule (z : equivariantK0 (pointTwisting G ℂ).action) :
    ¬ (pointPairing G).IsProduct (equivariantK0.of (EquivariantIdempotent.ofRep
      (pointTwisting G ℂ).action (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const)) 0 z :=
  fun h => (pointTwisting G ℂ).of_ofRep_one_notMem_twistedK h.augmentation_left

/-- Non-example. Nor has it a product as the second factor. -/
theorem not_isProduct_freeModule_right (z : equivariantK0 (pointTwisting G ℂ).action) :
    ¬ (pointPairing G).IsProduct 0 (equivariantK0.of (EquivariantIdempotent.ofRep
      (pointTwisting G ℂ).action (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) continuous_const)) z :=
  fun h => (pointTwisting G ℂ).of_ofRep_one_notMem_twistedK h.augmentation_right

/-- The class of a character has rank zero. -/
theorem pointCharacter_mem (χ : G →* ℂ) (hχ : Continuous χ) :
    pointCharacter G χ hχ ∈ (pointTwisting G ℂ).twistedK := by
  change (pointTwisting G ℂ).augmentation (pointCharacter G χ hχ) = 0
  rw [augmentation, pointCharacter, equivariantK0.map, equivariantK0.lift_of]
  exact equivariantK0.of_eq_zero_of_matrix_eq_zero _ (Matrix.ext fun i j =>
    Unitization.fst_inr ℂ (pointSection G))

/-- Value. The group acts on the product of two classes through both factors: the product of the
classes of two characters is the class of their product. -/
theorem isProduct_pointCharacter {χ ψ : G →* ℂ} (hχ : Continuous χ) (hψ : Continuous ψ) :
    (pointPairing G).IsProduct (pointCharacter G χ hχ) (pointCharacter G ψ hψ)
      (pointCharacter G (χ * ψ) (hχ.mul hψ)) := by
  refine ⟨isHomeomorph_pointMap G, pointCharacter_mem G .., pointCharacter_mem G ..,
    pointCharacter_mem G .., ?_⟩
  simp only [pointCharacter, equivariantK0.map, equivariantK0.lift_of]
  have hc : ∀ P Q, equivariantK0.cross (pointPairing G).commutingMaps (equivariantK0.of P)
      (equivariantK0.of Q) = equivariantK0.of ((pointPairing G).commutingMaps.prod P Q) :=
    fun P Q => (DFunLike.congr_fun (equivariantK0.lift_of _ _ _ P) _).trans
      (equivariantK0.lift_of _ _ _ Q)
  rw [hc]
  refine equivariantK0.of_eq_of_equivalent (EquivariantIdempotent.equivalent_of_reindex
    (finCongr (mul_one 1).symm) ?_ fun g => ?_)
  · refine Matrix.ext fun _ _ => Subtype.ext ?_
    change Unitization.lift (pointPairing G).ofLeft (pointSection G : Unitization ℂ _) *
      Unitization.lift (pointPairing G).ofRight (pointSection G : Unitization ℂ _) =
        Unitization.lift (pointPairing G).ofTarget (pointSection G : Unitization ℂ _)
    simp only [Unitization.lift_apply, NonUnitalAlgHom.toAlgHom_apply, Unitization.fst_inr,
      map_zero, Unitization.snd_inr, zero_add]
    exact Prod.ext (mul_zero _) (Prod.ext (zero_mul _)
      (funext fun _ => funext fun _ => one_mul (1 : ℂ →L[ℂ] ℂ)))
  · have hd (c : ℂ) (i j : Fin 1) : Matrix.diagonal (fun _ => c) i j = c := by
      rw [Subsingleton.elim i j, Matrix.diagonal_apply_eq]
    exact Matrix.ext fun _ _ => (congrArg₂ (· * ·) (hd _ _ _) (hd _ _ _)).trans (hd _ _ _).symm

/-- The class of no other character is the product. -/
theorem isProduct_pointCharacter_iff {χ ψ φ : G →* ℂ} (hχ : Continuous χ) (hψ : Continuous ψ)
    (hφ : Continuous φ) : (pointPairing G).IsProduct (pointCharacter G χ hχ) (pointCharacter G ψ hψ)
      (pointCharacter G φ hφ) ↔ φ = χ * ψ := by
  refine ⟨fun h => MonoidHom.ext fun g => ?_, ?_⟩
  · let r := (equivariantK0.character g).comp ((pointTwisting G ℂ).restrictPoint
      (default, Frame.one) fun _ => Subsingleton.elim _ _)
    have key (θ : G →* ℂ) (hθ : Continuous θ) : r (pointCharacter G θ hθ) = θ g := by
      refine (congrArg (equivariantK0.character g) (equivariantK0.map_of _ _ _)).trans
        ((equivariantK0.character_of g _).trans ?_)
      have h1 : (Matrix.of fun _ _ : Fin 1 => (pointSection G : Unitization ℂ _)).map
          ((pointTwisting G ℂ).valueAt (default, Frame.one)) = 1 := Matrix.ext fun i j => by
        rw [Subsingleton.elim i j, Matrix.one_apply_eq]
        exact (valueAt_apply _ _ _).trans (zero_add _)
      have h2 : Matrix.trace (Matrix.diagonal (fun _ : Fin 1 => θ g) * 1) = θ g := by
        rw [mul_one, Matrix.trace_fin_one, Matrix.diagonal_apply_eq]
      rwa [← h1] at h2
    rw [← key φ hφ, isProduct_unique (pointPairing G) h (isProduct_pointCharacter G hχ hψ), key]
  · rintro rfl
    exact isProduct_pointCharacter G hχ hψ

end point

section winding

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The half-open interval. -/
abbrev Interval : Type :=
  WithTrivialAction G (Set.Ico (0 : ℝ) (0 + 1))

/-- The half-open interval wound around the circle: a continuous bijection. -/
def windingMap : EquivariantMap G (Interval G × Point G) (WithTrivialAction G UnitAddCircle) :=
  ⟨⟨fun x => .mk ((AddCircle.equivIco 1 0).symm x.1.out),
    (AddCircle.continuous_equivIco_symm 1 0).comp continuous_fst⟩, fun _ _ => rfl⟩

omit [TopologicalSpace G] in
/-- It is no homeomorphism. -/
theorem not_isHomeomorph_windingMap : ¬ IsHomeomorph (windingMap G).1 := fun h => by
  have h₁ : CompactSpace (WithTrivialAction G UnitAddCircle) :=
    inferInstanceAs (CompactSpace UnitAddCircle)
  have h₂ := h.homeomorph.symm.compactSpace
  have h₃ : CompactSpace (Interval G) :=
    Function.Surjective.compactSpace continuous_fst (Prod.fst_surjective (β := Point G))
  exact (isCompact_Ico_iff.1 (isCompact_iff_compactSpace.2 h₃)).not_gt (by simp)

/-- Non-example. The untwisted twistings pair over the winding, but nothing is a product. -/
theorem exists_pairing_windingMap : ∃ μ : Pairing (trivialTwisting G (Interval G) ℂ)
    (pointTwisting G ℂ) (trivialTwisting G (WithTrivialAction G UnitAddCircle) ℂ) (windingMap G),
      ∀ x y z, ¬ μ.IsProduct x y z :=
  ⟨scalarPairingTo _ _ _, fun _ _ _ h => not_isHomeomorph_windingMap G h.isHomeomorph⟩

end winding

section openEmbedding

variable {G X Y Z H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [T2Space Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] (τ : CompactOperatorBundle G X H P)
  (a : EquivariantMap G Y X) (b : EquivariantMap G Z X) (j : EquivariantMap G Y Z)
  (hab : ∀ y, b.1 (j.1 y) = a.1 y) (hj : IsOpenEmbedding j.1)

/-- An extension has the values of the section on the open set. -/
theorem extendByZero_apply (s : (τ.pullback a).sectionAlgebra) (q : τ.PullbackFrames a)
    (r : τ.PullbackFrames b) (hr : r.1 = (j.1 q.1.1, q.1.2)) :
    (τ.extendByZero a b j hab hj s).1 r = s.1 q := by
  have : τ.frameMap a b j hab q = r := Subtype.ext hr.symm
  subst this
  exact (τ.isOpenEmbedding_frameMap a b j hab hj).injective.extend_apply _ _ _

/-- An extension vanishes off the open set. -/
theorem extendByZero_of_notMem (s : (τ.pullback a).sectionAlgebra) (r : τ.PullbackFrames b)
    (hr : r.1.1 ∉ Set.range j.1) : (τ.extendByZero a b j hab hj s).1 r = 0 :=
  Function.extend_apply' _ _ _ fun ⟨q, hq⟩ =>
    hr ⟨q.1.1, congrArg (fun r : τ.PullbackFrames b => r.1.1) hq⟩

/-- The extensions are the sections that vanish off the open set. -/
theorem exists_extendByZero_eq_iff (t : (τ.pullback b).sectionAlgebra) :
    (∃ s, τ.extendByZero a b j hab hj s = t) ↔
      ∀ r : τ.PullbackFrames b, r.1.1 ∉ Set.range j.1 → t.1 r = 0 := by
  refine ⟨?_, fun ht => ?_⟩
  · rintro ⟨s, rfl⟩ r hr
    exact extendByZero_of_notMem τ a b j hab hj s r hr
  have he := τ.isOpenEmbedding_frameMap a b j hab hj
  obtain ⟨hc, hk, hu, hv⟩ := t.2
  refine ⟨⟨t.1 ∘ τ.frameMap a b j hab, hc.comp he.continuous, fun q => hk _, 
    fun q u => hu (τ.frameMap a b j hab q) u, fun ε hε => ?_⟩, Subtype.ext (funext fun r => ?_)⟩
  · obtain ⟨K, hK, hKε⟩ := hv ε hε
    have hC : IsClosed ((τ.pullback b).proj '' {r | ‖t.1 r‖ < ε})ᶜ :=
      ((τ.pullback b).isOpenMap_proj _ (isOpen_lt hc.norm continuous_const)).isClosed_compl
    refine ⟨_, (hj.isInducing.isCompact_preimage_iff ?_).2 (hK.inter_right hC), fun q hq => ?_⟩
    · rintro z ⟨-, hz⟩
      by_contra hj'
      obtain ⟨r, rfl⟩ := (τ.pullback b).surjective_proj z
      exact hz ⟨r, by rwa [Set.mem_ofPred_eq, ht r hj', norm_zero], rfl⟩
    · by_cases h : j.1 q.1.1 ∈ K
      · obtain ⟨r, hr, hrq⟩ := not_not.1 fun h' => hq ⟨h, h'⟩
        obtain ⟨u, hu'⟩ := (τ.pullback b).exists_act_eq r (τ.frameMap a b j hab q) hrq
        rw [Function.comp_apply, ← hu', hu, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star,
          CStarRing.norm_coe_unitary_mul]
        exact hr
      · exact hKε _ h
  · by_cases h : ∃ q, τ.frameMap a b j hab q = r
    · obtain ⟨q, rfl⟩ := h
      exact he.injective.extend_apply _ _ q
    · refine (Function.extend_apply' _ _ _ h).trans (ht r fun ⟨y, hy⟩ => h ?_).symm
      exact ⟨⟨(y, r.1.2), ((hab y).symm.trans (congrArg b.1 hy)).trans r.2⟩,
        Subtype.ext (Prod.ext hy rfl)⟩

omit [T2Space Z] in
/-- Two extensions in a row are one extension. -/
theorem extendByZero_comp {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    [T2Space W] [T2Space Z] (c : EquivariantMap G W X) (k : EquivariantMap G Z W)
    (hbc : ∀ z, c.1 (k.1 z) = b.1 z) (hk : IsOpenEmbedding k.1)
    (s : (τ.pullback a).sectionAlgebra) :
    τ.extendByZero b c k hbc hk (τ.extendByZero a b j hab hj s) =
      τ.extendByZero a c ⟨k.1.comp j.1, fun g y => (congrArg k.1 (j.2 g y)).trans (k.2 g _)⟩
        (fun y => (hbc _).trans (hab y)) (hk.comp hj) s := by
  refine Subtype.ext (funext fun r => ?_)
  by_cases h : r.1.1 ∈ Set.range k.1
  · obtain ⟨z, hz⟩ := h
    let r' : τ.PullbackFrames b :=
      ⟨(z, r.1.2), (hbc z).symm.trans ((congrArg c.1 hz).trans r.2)⟩
    rw [extendByZero_apply τ b c k hbc hk _ r' r (Prod.ext hz.symm rfl)]
    by_cases h' : z ∈ Set.range j.1
    · obtain ⟨y, hy⟩ := h'
      let q : τ.PullbackFrames a :=
        ⟨(y, r.1.2), (hab y).symm.trans ((congrArg b.1 hy).trans r'.2)⟩
      rw [extendByZero_apply τ a b j hab hj s q r' (Prod.ext hy.symm rfl)]
      refine (extendByZero_apply τ a c _ _ _ s q r (Prod.ext ?_ rfl)).symm
      exact hz.symm.trans (congrArg k.1 hy.symm)
    · rw [extendByZero_of_notMem τ a b j hab hj s r' h']
      refine (extendByZero_of_notMem τ a c _ _ _ s r ?_).symm
      rintro ⟨y, hy⟩
      exact h' ⟨y, hk.injective (hy.trans hz.symm)⟩
  · rw [extendByZero_of_notMem τ b c k hbc hk _ r h]
    refine (extendByZero_of_notMem τ a c _ _ _ s r ?_).symm
    rintro ⟨y, hy⟩
    exact h ⟨j.1 y, hy⟩

omit [ContinuousSMul G Y] in
/-- Along the identity the extension changes nothing. -/
theorem extendByZero_id (s : (τ.pullback b).sectionAlgebra) :
    τ.extendByZero b b ⟨ContinuousMap.id Z, fun _ _ => rfl⟩ (fun _ => rfl) IsOpenEmbedding.id s =
      s :=
  Subtype.ext (funext fun r => extendByZero_apply τ b b _ _ _ s r r rfl)

/-- Along the identity the push-forward changes nothing. -/
theorem pushOpen_id (x : equivariantK0 (τ.pullback b).action) :
    τ.pushOpen b b ⟨ContinuousMap.id Z, fun _ _ => rfl⟩ (fun _ => rfl) IsOpenEmbedding.id x =
      x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := τ.pushOpen b b ⟨ContinuousMap.id Z, fun _ _ => rfl⟩ (fun _ => rfl) IsOpenEmbedding.id)
    (ψ := AddMonoidHom.id _) fun Q => ?_) x
  simp only [pushOpen, equivariantK0.map, equivariantK0.lift_of, AddMonoidHom.id_apply]
  congr 1
  simp only [EquivariantIdempotent.map]
  congr 1
  refine Matrix.ext fun i j => ?_
  refine DFunLike.congr_fun (Unitization.algHom_ext'' (φ := τ.extendUnit b b
    ⟨ContinuousMap.id Z, fun _ _ => rfl⟩ (fun _ => rfl) IsOpenEmbedding.id)
    (ψ := AlgHom.id ℂ _) fun s => ?_) (Q.matrix i j)
  simp [extendUnit, extendByZero_id]

/-- The push-forward keeps the rank, so it takes the twisted group, the classes of rank zero, to
the twisted group. -/
theorem augmentation_pushOpen (x : equivariantK0 (τ.pullback a).action) :
    (τ.pullback b).augmentation (τ.pushOpen a b j hab hj x) = (τ.pullback a).augmentation x := by
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (τ.pullback b).augmentation.comp (τ.pushOpen a b j hab hj))
    (ψ := (τ.pullback a).augmentation) fun Q => ?_) x
  simp only [pushOpen, augmentation, equivariantK0.map, AddMonoidHom.comp_apply,
    equivariantK0.lift_of]
  congr 1
  simp only [EquivariantIdempotent.map]
  congr 1
  refine Matrix.ext fun i k => ?_
  refine DFunLike.congr_fun (Unitization.algHom_ext''
    (φ := (Unitization.fstHom ℂ (τ.pullback b).sectionAlgebra).comp (τ.extendUnit a b j hab hj))
    (ψ := Unitization.fstHom ℂ (τ.pullback a).sectionAlgebra) fun s => ?_) (Q.matrix i k)
  simp [extendUnit]

/-- So the push-forward restricts to the twisted groups. -/
theorem pushOpen_mem_twistedK [IsTopologicalGroup G] [CompactSpace G]
    {x : equivariantK0 (τ.pullback a).action} (hx : x ∈ (τ.pullback a).twistedK) :
    τ.pushOpen a b j hab hj x ∈ (τ.pullback b).twistedK :=
  (augmentation_pushOpen τ a b j hab hj x).trans hx

/-- Over the open set the push-forward of a class has the rank of the class. -/
theorem rank_pushOpen (q : τ.PullbackFrames a) (x : equivariantK0 (τ.pullback a).action) :
    equivariantK0.traceHom ((τ.pullback b).traceAt (τ.frameMap a b j hab q))
        ((τ.pullback b).traceAt_mul_comm _) (τ.pushOpen a b j hab hj x) =
      equivariantK0.traceHom ((τ.pullback a).traceAt q) ((τ.pullback a).traceAt_mul_comm q) x :=
  FurtherNotions.TwistedPairing.traceHom_pushOpen τ a b j hab hj q x

/-- Off the open set it has rank zero. -/
theorem rank_pushOpen_of_notMem (r : τ.PullbackFrames b) (hr : r.1.1 ∉ Set.range j.1)
    (x : equivariantK0 (τ.pullback a).action) :
    equivariantK0.traceHom ((τ.pullback b).traceAt r) ((τ.pullback b).traceAt_mul_comm _)
      (τ.pushOpen a b j hab hj x) = 0 :=
  FurtherNotions.TwistedPairing.traceHom_pushOpen_of_notMem τ a b j hab hj r hr x

/-- Two push-forwards in a row are one. -/
theorem pushOpen_comp {W : Type*} [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
    [T2Space W] (c : EquivariantMap G W X) (k : EquivariantMap G Z W)
    (hbc : ∀ z, c.1 (k.1 z) = b.1 z) (hk : IsOpenEmbedding k.1)
    (x : equivariantK0 (τ.pullback a).action) :
    τ.pushOpen b c k hbc hk (τ.pushOpen a b j hab hj x) =
      τ.pushOpen a c ⟨k.1.comp j.1, fun g y => (congrArg k.1 (j.2 g y)).trans (k.2 g _)⟩
        (fun y => (hbc _).trans (hab y)) (hk.comp hj) x :=
  τ.pushOpen_pushOpen a b c j k hab hbc hj hk _ (fun _ => rfl) _ _ x

end openEmbedding

section isolatedPoint

/-- The characteristic function of a compact open set is a section, for fibres of finite
dimension. -/
theorem isSection_indicator {G X H P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] [FiniteDimensional ℂ H] [TopologicalSpace P] [MulAction G P]
    (τ : CompactOperatorBundle G X H P) {U : Set X} (hU : IsClopen U) (hc : IsCompact U) :
    τ.IsSection ((τ.proj ⁻¹' U).indicator 1) := by
  refine ⟨continuous_const.indicator fun p hp => ?_, fun p => ?_, fun p u => ?_,
    fun ε hε => ⟨U, hc, fun p hp => ?_⟩⟩
  · rw [(hU.preimage τ.continuous_proj).frontier_eq] at hp
    exact hp.elim
  · have := FiniteDimensional.proper ℂ H
    exact isCompactOperator_of_locallyCompactSpace_dom _
  · by_cases hp : τ.proj p ∈ U
    · have hu : τ.proj (τ.act p u) ∈ U := by rwa [τ.proj_act]
      rw [Set.indicator_of_mem (s := τ.proj ⁻¹' U) hu, Set.indicator_of_mem (s := τ.proj ⁻¹' U) hp,
        Pi.one_apply, Pi.one_apply, mul_one, Unitary.star_mul_self_of_mem u.2]
    · have hu : τ.proj (τ.act p u) ∉ U := by rwa [τ.proj_act]
      rw [Set.indicator_of_notMem (s := τ.proj ⁻¹' U) hu,
        Set.indicator_of_notMem (s := τ.proj ⁻¹' U) hp, mul_zero, zero_mul]
  · rwa [Set.indicator_of_notMem (show p ∉ _ from hp), norm_zero]

variable (G : Type*) [Group G] [TopologicalSpace G]

/-- The natural numbers in their one-point compactification: an open set that is not closed. -/
def numbersMap : EquivariantMap G (WithTrivialAction G ℕ) (WithTrivialAction G (OnePoint ℕ)) :=
  ⟨⟨fun n => .mk (n.out : OnePoint ℕ), OnePoint.continuous_coe⟩, fun _ _ => rfl⟩

/-- The map of a space to the point. -/
def toPoint (X : Type*) [TopologicalSpace X] : EquivariantMap G (WithTrivialAction G X) (Point G) :=
  ⟨ContinuousMap.const _ default, fun _ _ => rfl⟩

omit [TopologicalSpace G] in
/-- The maps to the point agree. -/
theorem toPoint_numbersMap (n : WithTrivialAction G ℕ) :
    (toPoint G (OnePoint ℕ)).1 ((numbersMap G).1 n) = (toPoint G ℕ).1 n :=
  rfl

omit [TopologicalSpace G] in
/-- The natural numbers are open in their compactification. -/
theorem isOpenEmbedding_numbersMap : IsOpenEmbedding (numbersMap G).1 :=
  OnePoint.isOpenEmbedding_coe

/-- The untwisted twisting of the natural numbers. -/
abbrev numbersTwisting := (trivialTwisting G (Point G) ℂ).pullback (toPoint G ℕ)

/-- The untwisted twisting of their compactification. -/
abbrev compactTwisting := (trivialTwisting G (Point G) ℂ).pullback (toPoint G (OnePoint ℕ))

/-- The characteristic function of the number zero. -/
def zeroSection : (numbersTwisting G).sectionAlgebra :=
  ⟨_, isSection_indicator (numbersTwisting G) (U := {.mk 0}) (isClopen_discrete (X := ℕ) {0})
    isCompact_singleton⟩

/-- It is idempotent. -/
theorem zeroSection_mul_self : zeroSection G * zeroSection G = zeroSection G :=
  Subtype.ext (funext fun q => by
    by_cases hq : q.1.1 = .mk 0 <;> simp [zeroSection, Set.indicator])

/-- Value. The class of the number zero, pushed forward to the compactification, has rank one at
this number and zero at the others and at infinity. -/
theorem rank_pushOpen_zeroSection
    (r : (trivialTwisting G (Point G) ℂ).PullbackFrames (toPoint G (OnePoint ℕ))) :
    equivariantK0.traceHom ((compactTwisting G).traceAt r) ((compactTwisting G).traceAt_mul_comm r)
      ((trivialTwisting G (Point G) ℂ).pushOpen _ _ (numbersMap G) (toPoint_numbersMap G)
        (isOpenEmbedding_numbersMap G) (equivariantK0.of ((numbersTwisting G).idempotentOfSection
          (zeroSection G) (zeroSection_mul_self G) fun _ => rfl))) =
      Set.indicator {.mk ((0 : ℕ) : OnePoint ℕ)} 1 r.1.1 := by
  by_cases hr : r.1.1 ∈ Set.range (numbersMap G).1
  · obtain ⟨⟨x, p⟩, hp⟩ := r
    obtain ⟨n, rfl⟩ := hr
    have hn : (n, p) ∈ (trivialTwisting G (Point G) ℂ).pullbackSet (toPoint G ℕ) := hp
    refine (FurtherNotions.TwistedPairing.traceHom_pushOpen _ _ _ _ _ _ ⟨(n, p), hn⟩ _).trans ?_
    refine (traceHom_of_idempotentOfSection _ _ _ _ _).trans ?_
    by_cases h : n = .mk 0
    · subst h
      have h₁ : (zeroSection G).1 ⟨(.mk 0, p), hn⟩ = 1 := Set.indicator_of_mem (by exact rfl) _
      rw [h₁, Set.indicator_of_mem (by exact rfl)]
      exact (LinearMap.trace_one ℂ ℂ).trans (by simp)
    · have h₀ : (zeroSection G).1 ⟨(n, p), hn⟩ = 0 := Set.indicator_of_notMem (by exact h) _
      rw [h₀, Set.indicator_of_notMem]
      · exact map_zero _
      · exact fun h' => h (OnePoint.coe_injective h')
  · rw [FurtherNotions.TwistedPairing.traceHom_pushOpen_of_notMem _ _ _ _ _ _ _ hr]
    rw [Set.indicator_of_notMem]
    exact fun h => hr ⟨.mk 0, h.symm⟩

end isolatedPoint

end KTheory.TwistedPairingSanity

end
