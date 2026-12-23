/-
The braiding of comodules given by an r-form.
-/
import Canon.Lemmas.Comodule.Dual
import Canon.Lemmas.Comodule.FunctionalAction
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.Coalgebra.Convolution

/-!
# The braiding of comodules given by an r-form

An r-form on a bialgebra `A` over a field `k` is a form `r : A ⊗ A → k`, here the linear map
`b ↦ r(-, b)`, with
`r(a a', b) = ∑ r(a, b₁) r(a', b₂)`, `r(a, b b') = ∑ r(a₁, b') r(a₂, b)` and
`∑ b₁ a₁ r(a₂, b₂) = ∑ r(a₁, b₁) a₂ b₂`; the second law says that `b ↦ r(-, b)` is an algebra
homomorphism to the opposite of the convolution algebra.

* `FDComod.RForm`: the structure, with the laws read on matrices of coefficients.
* `FDComod.RForm.braidMap`: `x ⊗ y ↦ ∑ y₀ ⊗ x₀ r(x₁, y₁)`.
* `FDComod.RForm.braidedCategory`: over a Hopf algebra these maps form a braiding of the
  finite-dimensional comodules.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory WithConv

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k]

section Coalgebra

variable [AddCommMonoid A] [Module k A] [Coalgebra k A]

/-- `φ ↦ ∑ a₁ φ(a₂)`. -/
noncomputable def hitL (a : A) : (A →ₗ[k] k) →ₗ[k] A where
  toFun φ := TensorProduct.rid k A (φ.lTensor A (Coalgebra.comul a))
  map_add' φ ψ := by simp [LinearMap.lTensor_add]
  map_smul' s φ := by simp [LinearMap.lTensor_smul]

/-- `φ ↦ ∑ φ(a₁) a₂`. -/
noncomputable def hitR (a : A) : (A →ₗ[k] k) →ₗ[k] A where
  toFun φ := TensorProduct.lid k A (φ.rTensor A (Coalgebra.comul a))
  map_add' φ ψ := by simp [LinearMap.rTensor_add]
  map_smul' s φ := by simp [LinearMap.rTensor_smul]

theorem hitL_apply (a : A) (φ : A →ₗ[k] k) :
    hitL a φ = TensorProduct.rid k A (φ.lTensor A (Coalgebra.comul a)) := rfl

theorem hitR_apply (a : A) (φ : A →ₗ[k] k) :
    hitR a φ = TensorProduct.lid k A (φ.rTensor A (Coalgebra.comul a)) := rfl

/-- The action of linear forms on a comodule, linear in the form. -/
noncomputable def actLin (M : FDComod k A) : (A →ₗ[k] k) →ₗ[k] M →ₗ[k] M where
  toFun φ := act φ M
  map_add' φ ψ := act_add φ ψ M
  map_smul' s φ := by simp [act, LinearMap.lTensor_smul, LinearMap.smul_comp, LinearMap.comp_smul]

@[simp]
theorem actLin_apply (M : FDComod k A) (φ : A →ₗ[k] k) : actLin M φ = act φ M := rfl

end Coalgebra

section Bialgebra

variable [Semiring A] [Bialgebra k A] {d : ℕ}

/-- A linear form acts on a basis vector by the values of the form on the matrix of
coefficients. -/
theorem act_basis (φ : A →ₗ[k] k) (M : FDComod k A) (b : Module.Basis (Fin d) k M) (j : Fin d) :
    act φ M (b j) = ∑ i, φ (coeff M b i j) • b i := by
  rw [act_apply, coact_basis M b]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- The coaction of a tensor product on a tensor of basis vectors. -/
theorem tensor_coact_basis {e : ℕ} (M N : FDComod k A) (b : Module.Basis (Fin d) k M)
    (b' : Module.Basis (Fin e) k N) (j : Fin d) (l : Fin e) :
    (M ⊗ N).coact (b j ⊗ₜ[k] b' l) =
      ∑ i, ∑ m, (b i ⊗ₜ[k] b' m) ⊗ₜ[k] (coeff M b i j * coeff N b' m l) := by
  change tensorCoact M N (b j ⊗ₜ[k] b' l) = _
  rw [tensorCoact_tmul, coact_basis M b, coact_basis N b']
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, mulTensor_tmul]
  exact Finset.sum_comm

/-- A linear form acts on a tensor of basis vectors by its values on the products of the
matrices of coefficients. -/
theorem act_tensor_basis {e : ℕ} (φ : A →ₗ[k] k) (M N : FDComod k A)
    (b : Module.Basis (Fin d) k M) (b' : Module.Basis (Fin e) k N) (j : Fin d) (l : Fin e) :
    act φ (M ⊗ N) (b j ⊗ₜ[k] b' l) =
      ∑ i, ∑ m, φ (coeff M b i j * coeff N b' m l) • (b i ⊗ₜ[k] b' m) := by
  rw [act_apply]
  erw [tensor_coact_basis M N b b' j l]
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]

/-- An r-form on a bialgebra: a linear map `b ↦ r(-, b)` to the linear forms which is an
algebra homomorphism to the opposite convolution algebra, with
`r(a a', b) = ∑ r(a, b₁) r(a', b₂)`, `r(1, b) = ε b` and
`∑ b₁ a₁ r(a₂, b₂) = ∑ r(a₁, b₁) a₂ b₂`. -/
structure RForm (k : Type u) (A : Type v) [Field k] [Semiring A] [Bialgebra k A] where
  /-- `b ↦ r(-, b)`. -/
  pair : A →ₐ[k] (WithConv (A →ₗ[k] k))ᵐᵒᵖ
  /-- `r(a a', b) = ∑ r(a, b₁) r(a', b₂)`. -/
  apply_mul : ∀ a a' b : A, (pair b).unop.ofConv (a * a') =
    LinearMap.mul' k k (TensorProduct.map
      (LinearMap.applyₗ a ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap ∘ₗ
        (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ pair.toLinearMap)
      (LinearMap.applyₗ a' ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap ∘ₗ
        (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ pair.toLinearMap)
      (Coalgebra.comul b))
  /-- `r(1, b) = ε b`. -/
  apply_one : ∀ b : A, (pair b).unop.ofConv 1 = Coalgebra.counit b
  /-- `∑ b₁ a₁ r(a₂, b₂) = ∑ r(a₁, b₁) a₂ b₂`. -/
  exchange : ∀ a b : A,
    LinearMap.mul' k A (TensorProduct.map LinearMap.id
      (hitL a ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap ∘ₗ
        (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ pair.toLinearMap)
      (Coalgebra.comul b)) =
    LinearMap.mul' k A (TensorProduct.map
      (hitR a ∘ₗ (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap ∘ₗ
        (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ pair.toLinearMap)
      LinearMap.id (Coalgebra.comul b))

namespace RForm

variable (r : RForm k A)

/-- The linear map `b ↦ r(-, b)`. -/
noncomputable def form : A →ₗ[k] A →ₗ[k] k :=
  (WithConv.linearEquiv k (A →ₗ[k] k)).toLinearMap ∘ₗ
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ r.pair.toLinearMap

theorem form_eq (b : A) : r.form b = (r.pair b).unop.ofConv := rfl

theorem form_apply_one (b : A) : r.form b 1 = Coalgebra.counit b := r.apply_one b

theorem form_one (a : A) : r.form 1 a = Coalgebra.counit a := by
  rw [form_eq, map_one]
  exact LinearMap.convOne_apply a

/-- The second law of an r-form on matrices of coefficients. -/
theorem form_mul {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c) (b b' : A) (i j : Fin d) :
    r.form (b * b') (c i j) = ∑ p, r.form b' (c i p) * r.form b (c p j) := by
  rw [form_eq, map_mul, MulOpposite.unop_mul]
  change ((r.pair b').unop * (r.pair b).unop) (c i j) = _
  rw [LinearMap.convMul_apply, hc.1]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

/-- The first law of an r-form on matrices of coefficients. -/
theorem form_apply_mul {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c) (a a' : A)
    (i j : Fin d) :
    r.form (c i j) (a * a') = ∑ p, r.form (c i p) a * r.form (c p j) a' := by
  rw [form_eq, r.apply_mul, hc.1]
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
  rfl

/-- The third law of an r-form on two matrices of coefficients. -/
theorem exchange_comatrix {e : ℕ} {c : Fin d → Fin d → A} {c' : Fin e → Fin e → A}
    (hc : IsComatrix (k := k) c) (hc' : IsComatrix (k := k) c') (i j : Fin d) (m l : Fin e) :
    ∑ p, ∑ s, r.form (c' p l) (c s j) • (c' m p * c i s) =
      ∑ p, ∑ s, r.form (c' m p) (c i s) • (c s j * c' p l) := by
  have hL : ∀ φ : A →ₗ[k] k, hitL (c i j) φ = ∑ s, φ (c s j) • c i s := fun φ => by
    rw [hitL_apply, hc.1]
    simp
  have hR : ∀ φ : A →ₗ[k] k, hitR (c i j) φ = ∑ s, φ (c i s) • c s j := fun φ => by
    rw [hitR_apply, hc.1]
    simp
  have h := r.exchange (c i j) (c' m l)
  rw [hc'.1] at h
  simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.id_apply,
    LinearMap.comp_apply, hL, hR, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc] at h
  exact h

/-- The braid relation of an r-form: `r₁₂ r₁₃ r₂₃ = r₂₃ r₁₃ r₁₂` on three matrices of
coefficients. -/
theorem yangBaxter {e f : ℕ} {c : Fin d → Fin d → A} {c' : Fin e → Fin e → A}
    {c'' : Fin f → Fin f → A} (hc : IsComatrix (k := k) c) (hc' : IsComatrix (k := k) c')
    (hc'' : IsComatrix (k := k) c'') (i j : Fin d) (m l : Fin e) (g h : Fin f) :
    ∑ s, ∑ p, ∑ u, r.form (c' m p) (c i s) * (r.form (c'' g u) (c s j) *
        r.form (c'' u h) (c' p l)) =
      ∑ s, ∑ p, ∑ u, r.form (c'' g u) (c' m p) * (r.form (c'' u h) (c i s) *
        r.form (c' p l) (c s j)) := by
  have e1 := congrArg (r.form (c'' g h)) (r.exchange_comatrix hc hc' i j m l)
  simp only [map_sum, map_smul, smul_eq_mul, form_apply_mul r hc'', Finset.mul_sum] at e1
  rw [Finset.sum_comm] at e1
  conv at e1 => rhs; rw [Finset.sum_comm]
  calc
    _ = ∑ s, ∑ p, ∑ u, r.form (c' m p) (c i s) * (r.form (c'' g u) (c s j) *
        r.form (c'' u h) (c' p l)) := rfl
    _ = ∑ s, ∑ p, ∑ u, r.form (c' p l) (c s j) * (r.form (c'' g u) (c' m p) *
        r.form (c'' u h) (c i s)) := e1.symm
    _ = _ := by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun u _ => ?_
      ring

/-- The braiding map `x ⊗ y ↦ ∑ y₀ ⊗ x₀ r(x₁, y₁)`. -/
noncomputable def braidMap (X Y : FDComod k A) : X ⊗[k] Y →ₗ[k] Y ⊗[k] X :=
  TensorProduct.lift (LinearMap.lcomp k _ Y.coact ∘ₗ LinearMap.lTensorHom Y ∘ₗ
    (actLin X ∘ₗ r.form).flip)

theorem braidMap_tmul (X Y : FDComod k A) (x : X) (y : Y) :
    r.braidMap X Y (x ⊗ₜ[k] y) = ((actLin X ∘ₗ r.form).flip x).lTensor Y (Y.coact y) := rfl

/-- The braiding map on a tensor of basis vectors. -/
theorem braidMap_basis {e : ℕ} (X Y : FDComod k A) (b : Module.Basis (Fin d) k X)
    (b' : Module.Basis (Fin e) k Y) (j : Fin d) (l : Fin e) :
    r.braidMap X Y (b j ⊗ₜ[k] b' l) =
      ∑ m, ∑ i, r.form (coeff Y b' m l) (coeff X b i j) • (b' m ⊗ₜ[k] b i) := by
  rw [braidMap_tmul, coact_basis Y b']
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.comp_apply,
    actLin_apply, act_basis _ X b, TensorProduct.tmul_sum, TensorProduct.tmul_smul]

/-- Two linear maps out of a tensor product agree when they agree on basis vectors. -/
theorem ext_basis_tmul {M N P : Type*} [AddCommMonoid M] [Module k M] [AddCommMonoid N]
    [Module k N] [AddCommMonoid P] [Module k P] {ι κ : Type*} (b : Module.Basis ι k M)
    (b' : Module.Basis κ k N) {f g : M ⊗[k] N →ₗ[k] P}
    (h : ∀ i j, f (b i ⊗ₜ[k] b' j) = g (b i ⊗ₜ[k] b' j)) : f = g :=
  TensorProduct.ext (b.ext fun i => b'.ext fun j => h i j)

/-- The braiding map is a map of comodules. -/
theorem braidMap_comm (X Y : FDComod k A) :
    (Y ⊗ X).coact ∘ₗ r.braidMap X Y = (r.braidMap X Y).rTensor A ∘ₗ (X ⊗ Y).coact := by
  let b := Module.finBasis k X
  let b' := Module.finBasis k Y
  refine ext_basis_tmul b b' fun j l => ?_
  simp only [LinearMap.comp_apply]
  erw [tensor_coact_basis X Y b b' j l]
  rw [r.braidMap_basis X Y b b']
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, r.braidMap_basis X Y b b',
    TensorProduct.sum_tmul]
  erw [Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
    congrArg (r.form (coeff Y b' m l) (coeff X b i j) • ·) (tensor_coact_basis Y X b' b m i)]
  simp only [Finset.smul_sum, ← TensorProduct.tmul_smul]
  have h := fun m i => congrArg (fun a => (b' m ⊗ₜ[k] b i) ⊗ₜ[k] a)
    (r.exchange_comatrix (isComatrix_coeff X b) (isComatrix_coeff Y b') i j m l)
  simp only [TensorProduct.tmul_sum] at h
  calc
    _ = ∑ m, ∑ i, ∑ p, ∑ s, (b' m ⊗ₜ[k] b i) ⊗ₜ[k]
        (r.form (coeff Y b' p l) (coeff X b s j) • (coeff Y b' m p * coeff X b i s)) := by
      rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => h m i]
      rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
        Finset.sum_comm, Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- The braiding map is natural in its first argument. -/
theorem braidMap_naturality_left {X X' : FDComod k A} (f : X ⟶ X') (Y : FDComod k A) :
    r.braidMap X' Y ∘ₗ (Hom.toLinearMap f).rTensor Y =
      (Hom.toLinearMap f).lTensor Y ∘ₗ r.braidMap X Y := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, braidMap_tmul]
  rw [← LinearMap.comp_apply ((Hom.toLinearMap f).lTensor Y), ← LinearMap.lTensor_comp]
  congr 2
  exact LinearMap.ext fun b => (LinearMap.congr_fun (act_comm (r.form b) f) x).symm

/-- The braiding map is natural in its second argument. -/
theorem braidMap_naturality_right (X : FDComod k A) {Y Y' : FDComod k A} (g : Y ⟶ Y') :
    r.braidMap X Y' ∘ₗ (Hom.toLinearMap g).lTensor X =
      (Hom.toLinearMap g).rTensor X ∘ₗ r.braidMap X Y := by
  apply TensorProduct.ext'
  intro x y
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, braidMap_tmul, Hom.comm_apply]
  exact (LinearMap.congr_fun (LinearMap.lTensor_comp_rTensor _ (Hom.toLinearMap g)
    ((actLin X ∘ₗ r.form).flip x)) _).trans
    (LinearMap.congr_fun (LinearMap.rTensor_comp_lTensor _ (Hom.toLinearMap g)
    ((actLin X ∘ₗ r.form).flip x)) _).symm

/-- The hexagon identity in the second argument. -/
theorem braidMap_tensor_right (X Y Z : FDComod k A) :
    (TensorProduct.assoc k Y Z X).toLinearMap ∘ₗ r.braidMap X (Y ⊗ Z) ∘ₗ
        (TensorProduct.assoc k X Y Z).toLinearMap =
      (r.braidMap X Z).lTensor Y ∘ₗ (TensorProduct.assoc k Y X Z).toLinearMap ∘ₗ
        (r.braidMap X Y).rTensor Z := by
  let b := Module.finBasis k X
  let b' := Module.finBasis k Y
  let b'' := Module.finBasis k Z
  refine TensorProduct.ext (TensorProduct.ext (b.ext fun j => b'.ext fun l => b''.ext fun h => ?_))
  change TensorProduct.assoc k Y Z X (r.braidMap X (Y ⊗ Z) (b j ⊗ₜ[k] (b' l ⊗ₜ[k] b'' h))) =
    (r.braidMap X Z).lTensor Y (TensorProduct.assoc k Y X Z
      ((r.braidMap X Y).rTensor Z ((b j ⊗ₜ[k] b' l) ⊗ₜ[k] b'' h)))
  rw [r.braidMap_tmul]
  erw [tensor_coact_basis Y Z b' b'' l h]
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.comp_apply,
    actLin_apply, act_basis _ X b, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_smul,
    r.form_mul (isComatrix_coeff X b), TensorProduct.assoc_tmul, LinearMap.rTensor_tmul,
    r.braidMap_basis X Y b b', r.braidMap_basis X Z b b'', TensorProduct.sum_tmul,
    ← TensorProduct.smul_tmul', Finset.smul_sum, smul_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  rfl

/-- The hexagon identity in the first argument. -/
theorem braidMap_tensor_left (X Y Z : FDComod k A) :
    (TensorProduct.assoc k Z X Y).symm.toLinearMap ∘ₗ r.braidMap (X ⊗ Y) Z ∘ₗ
        (TensorProduct.assoc k X Y Z).symm.toLinearMap =
      (r.braidMap X Z).rTensor Y ∘ₗ (TensorProduct.assoc k X Z Y).symm.toLinearMap ∘ₗ
        (r.braidMap Y Z).lTensor X := by
  let b := Module.finBasis k X
  let b' := Module.finBasis k Y
  let b'' := Module.finBasis k Z
  refine TensorProduct.ext (b.ext fun j => ?_)
  refine ext_basis_tmul b' b'' fun l h => ?_
  change (TensorProduct.assoc k Z X Y).symm (r.braidMap (X ⊗ Y) Z ((b j ⊗ₜ[k] b' l) ⊗ₜ[k] b'' h)) =
    (r.braidMap X Z).rTensor Y ((TensorProduct.assoc k X Z Y).symm
      ((r.braidMap Y Z).lTensor X (b j ⊗ₜ[k] (b' l ⊗ₜ[k] b'' h))))
  rw [r.braidMap_tmul, coact_basis Z b'']
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.comp_apply,
    actLin_apply, act_tensor_basis _ X Y b b', TensorProduct.tmul_sum, TensorProduct.tmul_smul,
    map_smul, r.form_apply_mul (isComatrix_coeff Z b''), TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, r.braidMap_basis X Z b b'', r.braidMap_basis Y Z b' b'',
    TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', Finset.smul_sum, smul_smul,
    Finset.sum_smul]
  symm
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  rfl

end RForm

end Bialgebra

section Hopf

variable [Semiring A] [HopfAlgebra k A]

namespace RForm

variable (r : RForm k A)

/-- The inverse braiding map `y ⊗ x ↦ ∑ x₀ r(S x₁, y₁) ⊗ y₀`. -/
noncomputable def braidInvMap (X Y : FDComod k A) : Y ⊗[k] X →ₗ[k] X ⊗[k] Y :=
  (TensorProduct.comm k Y X).toLinearMap ∘ₗ TensorProduct.lift ((LinearMap.lcomp k _ Y.coact ∘ₗ
    LinearMap.lTensorHom Y ∘ₗ (actLin X ∘ₗ (HopfAlgebra.antipode k (A := A)).lcomp k k ∘ₗ
      r.form).flip).flip)

/-- The inverse braiding map on a tensor of basis vectors. -/
theorem braidInvMap_basis {d e : ℕ} (X Y : FDComod k A) (b : Module.Basis (Fin d) k X)
    (b' : Module.Basis (Fin e) k Y) (j : Fin d) (l : Fin e) :
    r.braidInvMap X Y (b' l ⊗ₜ[k] b j) = ∑ m, ∑ i,
      r.form (coeff Y b' m l) (HopfAlgebra.antipode k (coeff X b i j)) • (b i ⊗ₜ[k] b' m) := by
  change TensorProduct.comm k Y X (((actLin X ∘ₗ (HopfAlgebra.antipode k (A := A)).lcomp k k ∘ₗ
    r.form).flip (b j)).lTensor Y (Y.coact (b' l))) = _
  rw [coact_basis Y b']
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.flip_apply, LinearMap.comp_apply,
    actLin_apply, act_basis _ X b, TensorProduct.tmul_sum, TensorProduct.tmul_smul, map_smul,
    TensorProduct.comm_tmul, LinearMap.lcomp_apply]

theorem braidInvMap_comp_braidMap (X Y : FDComod k A) :
    r.braidInvMap X Y ∘ₗ r.braidMap X Y = LinearMap.id := by
  let b := Module.finBasis k X
  let b' := Module.finBasis k Y
  refine ext_basis_tmul b b' fun j l => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, r.braidMap_basis X Y b b', map_sum,
    map_smul, r.braidInvMap_basis X Y b b', Finset.smul_sum, smul_smul]
  have key : ∀ p q : Fin _, ∑ m, ∑ i, r.form (coeff Y b' m l) (coeff X b i j) *
      r.form (coeff Y b' q m) (HopfAlgebra.antipode k (coeff X b p i)) =
      if p = j ∧ q = l then 1 else 0 := by
    intro p q
    have h := congrArg (r.form (coeff Y b' q l))
      ((isComatrix_coeff X b).sum_antipode_mul p j)
    rw [map_sum] at h
    simp only [r.form_apply_mul (isComatrix_coeff Y b')] at h
    rw [Finset.sum_comm]
    refine ((Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
      mul_comm _ _).trans h).trans ?_
    by_cases hp : p = j
    · rw [if_pos hp, r.form_apply_one, (isComatrix_coeff Y b').2]
      simp [hp]
    · simp [hp]
  calc
    _ = ∑ q, ∑ p, (∑ m, ∑ i, r.form (coeff Y b' m l) (coeff X b i j) *
        r.form (coeff Y b' q m) (HopfAlgebra.antipode k (coeff X b p i))) •
          (b p ⊗ₜ[k] b' q) := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
      simp only [key, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single l (fun q _ hq => Finset.sum_eq_zero fun p _ =>
        if_neg fun hh => hq hh.2) (fun h => absurd (Finset.mem_univ l) h)]
      simp

theorem braidMap_comp_braidInvMap (X Y : FDComod k A) :
    r.braidMap X Y ∘ₗ r.braidInvMap X Y = LinearMap.id := by
  let b := Module.finBasis k X
  let b' := Module.finBasis k Y
  refine ext_basis_tmul b' b fun l j => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, r.braidInvMap_basis X Y b b', map_sum,
    map_smul, r.braidMap_basis X Y b b', Finset.smul_sum, smul_smul]
  have key : ∀ p q : Fin _, ∑ m, ∑ i,
      r.form (coeff Y b' m l) (HopfAlgebra.antipode k (coeff X b i j)) *
      r.form (coeff Y b' q m) (coeff X b p i) =
      if p = j ∧ q = l then 1 else 0 := by
    intro p q
    have h := congrArg (r.form (coeff Y b' q l))
      ((isComatrix_coeff X b).sum_mul_antipode p j)
    rw [map_sum] at h
    simp only [r.form_apply_mul (isComatrix_coeff Y b')] at h
    rw [Finset.sum_comm]
    refine ((Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ =>
      mul_comm _ _).trans h).trans ?_
    by_cases hp : p = j
    · rw [if_pos hp, r.form_apply_one, (isComatrix_coeff Y b').2]
      simp [hp]
    · simp [hp]
  calc
    _ = ∑ q, ∑ p, (∑ m, ∑ i,
        r.form (coeff Y b' m l) (HopfAlgebra.antipode k (coeff X b i j)) *
        r.form (coeff Y b' q m) (coeff X b p i)) • (b' q ⊗ₜ[k] b p) := by
      simp only [Finset.sum_smul]
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm, Finset.sum_comm]
    _ = _ := by
      simp only [key, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_eq_single l (fun q _ hq => Finset.sum_eq_zero fun p _ =>
        if_neg fun hh => hq hh.2) (fun h => absurd (Finset.mem_univ l) h)]
      simp

/-- The braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` of an r-form. -/
noncomputable def braidIso (X Y : FDComod k A) : X ⊗ Y ≅ Y ⊗ X :=
  FDComod.isoOfLinearEquiv
    (LinearEquiv.ofLinearMap (r.braidMap X Y) (r.braidInvMap X Y)
      (r.braidMap_comp_braidInvMap X Y) (r.braidInvMap_comp_braidMap X Y))
    (r.braidMap_comm X Y)

theorem toLinearMap_braidIso_hom (X Y : FDComod k A) :
    Hom.toLinearMap (r.braidIso X Y).hom = r.braidMap X Y := rfl

/-- The finite-dimensional comodules over a Hopf algebra with an r-form are braided by
`x ⊗ y ↦ ∑ y₀ ⊗ x₀ r(x₁, y₁)`. -/
@[instance_reducible]
noncomputable def braidedCategory : BraidedCategory (FDComod k A) where
  braiding := r.braidIso
  braiding_naturality_right X {_ _} f := hom_ext (r.braidMap_naturality_right X f)
  braiding_naturality_left f Z := hom_ext (r.braidMap_naturality_left f Z)
  hexagon_forward X Y Z := hom_ext (r.braidMap_tensor_right X Y Z)
  hexagon_reverse X Y Z := hom_ext (r.braidMap_tensor_left X Y Z)

end RForm

end Hopf

end FDComod
