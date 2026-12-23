/-
Comodules given by a matrix of coefficients, duals of finite-dimensional comodules, and the
rigidity of the category of finite-dimensional comodules over a Hopf algebra.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.TensorExact
import Canon.Lemmas.Hopf.Antipode
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Duals of comodules

Let `A` be a bialgebra over a field `k`.

* `FDComod.IsComatrix c`: the square matrix `c` with entries in `A` is comultiplicative,
  `Δ (c i j) = ∑ l, c i l ⊗ c l j`, and counital, `ε (c i j) = δ i j`.
* `FDComod.ofMatrix c hc`: the comodule `kᵈ` whose coaction sends the `j`-th basis vector `e j`
  to `∑ i, e i ⊗ c i j`.
* `FDComod.coeff M b`: the matrix of coefficients of a comodule `M` in a basis `b`, and
  `FDComod.isoOfMatrix M b`: the isomorphism of `M` with the comodule of that matrix.
* `FDComod.exactPairingOfMatrix`: two matrices `c`, `c'` with `∑ i, c a i * c' b i = δ a b` and
  `∑ a, c' a i * c a j = δ i j` give an exact pairing of their comodules.
* `FDComod.IsCoopAntipode σ`: the linear map `σ` reverses the comultiplication, preserves the
  counit and satisfies `∑ σ a₂ * a₁ = ε a = ∑ a₂ * σ a₁`; the inverse of a bijective antipode is
  such a map.
* `FDComod.nonempty_rigidCategory`: over a Hopf algebra with a skew antipode, every
  finite-dimensional comodule has a right dual and a left dual.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [Bialgebra k A]

section Matrix

variable {d : ℕ}

/-- A square matrix `c` with entries in a coalgebra is a matrix of coefficients when
`Δ (c i j) = ∑ l, c i l ⊗ c l j` and `ε (c i j) = δ i j`. -/
def IsComatrix (c : Fin d → Fin d → A) : Prop :=
  (∀ i j, Coalgebra.comul (R := k) (c i j) = ∑ l, c i l ⊗ₜ[k] c l j) ∧
    ∀ i j, Coalgebra.counit (R := k) (c i j) = if i = j then 1 else 0

/-- The coaction on `kᵈ` given by a matrix `c`: the `j`-th basis vector `e j` goes to
`∑ i, e i ⊗ c i j`. -/
noncomputable def matrixCoact (c : Fin d → Fin d → A) : (Fin d → k) →ₗ[k] (Fin d → k) ⊗[k] A :=
  (Pi.basisFun k (Fin d)).constr k fun j => ∑ i, Pi.single i (1 : k) ⊗ₜ[k] c i j

/-- The coaction given by a matrix on a basis vector. -/
theorem matrixCoact_single (c : Fin d → Fin d → A) (j : Fin d) :
    matrixCoact (k := k) c (Pi.single j 1) = ∑ i, Pi.single i (1 : k) ⊗ₜ[k] c i j := by
  have h := (Pi.basisFun k (Fin d)).constr_basis k
    (fun j => ∑ i, Pi.single i (1 : k) ⊗ₜ[k] c i j) j
  rwa [Pi.basisFun_apply] at h

/-- The comodule `kᵈ` of a matrix of coefficients `c`: its coaction sends the `j`-th basis
vector `e j` to `∑ i, e i ⊗ c i j`. -/
@[reducible]
noncomputable def ofMatrix (c : Fin d → Fin d → A) (hc : IsComatrix (k := k) c) :
    FDComod k A where
  carrier := Fin d → k
  coact := matrixCoact c
  coassoc := by
    refine (Pi.basisFun k (Fin d)).ext fun j => ?_
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, matrixCoact_single, map_sum,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, hc.1]
    exact Finset.sum_comm
  counit := by
    refine (Pi.basisFun k (Fin d)).ext fun j => ?_
    simp [matrixCoact_single, hc.2, TensorProduct.tmul_ite]

/-- The coaction of the comodule of a matrix on a basis vector. -/
theorem ofMatrix_coact_single (c : Fin d → Fin d → A) (hc : IsComatrix (k := k) c) (j : Fin d) :
    (ofMatrix c hc).coact (Pi.single j (1 : k)) = ∑ i, Pi.single i (1 : k) ⊗ₜ[k] c i j :=
  matrixCoact_single c j

end Matrix

section Coeff

variable {d : ℕ} {M : FDComod k A} {N : Type*} [AddCommMonoid N] [Module k N]

/-- The `i`-th coordinate, in a basis `b` of `M`, of an element of `M ⊗ N`: the linear map
`M ⊗ N → N` with `m ⊗ x ↦ (b.coord i m) • x`. -/
noncomputable def coordTensor (b : Module.Basis (Fin d) k M) (N : Type*) [AddCommMonoid N]
    [Module k N] (i : Fin d) : M ⊗[k] N →ₗ[k] N :=
  (TensorProduct.lid k N).toLinearMap ∘ₗ (b.coord i).rTensor N

/-- The coordinate of a pure tensor. -/
theorem coordTensor_tmul (b : Module.Basis (Fin d) k M) (i : Fin d) (m : M) (x : N) :
    coordTensor b N i (m ⊗ₜ[k] x) = b.repr m i • x := by
  simp [coordTensor]

/-- The coordinate of `b j ⊗ x` is `x` if `i = j` and `0` otherwise. -/
theorem coordTensor_basis_tmul (b : Module.Basis (Fin d) k M) (i j : Fin d) (x : N) :
    coordTensor b N i (b j ⊗ₜ[k] x) = if i = j then x else 0 := by
  rw [coordTensor_tmul, b.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rw [one_smul]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [zero_smul]

/-- An element of `M ⊗ N` is the sum of the basis vectors tensored with its coordinates. -/
theorem sum_basis_tmul_coordTensor (b : Module.Basis (Fin d) k M) (t : M ⊗[k] N) :
    ∑ i, b i ⊗ₜ[k] coordTensor b N i t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m x =>
    simp only [coordTensor_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    rw [← TensorProduct.sum_tmul, b.sum_repr]
  | add t₁ t₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, h₁, h₂]

/-- The matrix of coefficients of a comodule `M` in a basis `b`: the entry `(i, j)` is the
`i`-th coordinate of the coaction on the `j`-th basis vector, so that
`coact (b j) = ∑ i, b i ⊗ coeff M b i j`. -/
noncomputable def coeff (M : FDComod k A) (b : Module.Basis (Fin d) k M) (i j : Fin d) : A :=
  coordTensor b A i (M.coact (b j))

/-- The coaction on a basis vector in terms of the matrix of coefficients. -/
theorem coact_basis (M : FDComod k A) (b : Module.Basis (Fin d) k M) (j : Fin d) :
    M.coact (b j) = ∑ i, b i ⊗ₜ[k] coeff M b i j :=
  (sum_basis_tmul_coordTensor b (M.coact (b j))).symm

/-- The matrix of coefficients of a comodule is comultiplicative and counital. -/
theorem isComatrix_coeff (M : FDComod k A) (b : Module.Basis (Fin d) k M) :
    IsComatrix (k := k) (coeff M b) := by
  constructor
  · intro i j
    have h := congrArg (coordTensor b (A ⊗[k] A) i) (M.coassoc_apply (b j))
    simp only [coact_basis M b, map_sum, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.sum_tmul, TensorProduct.assoc_tmul, coordTensor_basis_tmul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h.symm
  · intro i j
    have h := congrArg (coordTensor b k i) (M.counit_apply (b j))
    simp only [coact_basis M b, map_sum, LinearMap.lTensor_tmul, coordTensor_basis_tmul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h

/-- A comodule with a basis is isomorphic to the comodule of its matrix of coefficients in
that basis, by the coordinates. -/
noncomputable def isoOfMatrix (M : FDComod k A) (b : Module.Basis (Fin d) k M) :
    M ≅ ofMatrix (coeff M b) (isComatrix_coeff M b) :=
  isoOfLinearEquiv (N := ofMatrix (coeff M b) (isComatrix_coeff M b)) b.equivFun (by
    refine b.ext fun j => ?_
    have hb : ∀ i, b.equivFun (b i) = Pi.single i (1 : k) := fun i => by
      ext l
      rw [b.equivFun_self, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hb]
    rw [ofMatrix_coact_single, coact_basis M b]
    simp only [map_sum, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hb])

end Coeff

section Pairing

variable {d : ℕ}

/-- Two linear maps out of `kᵈ ⊗ kᵈ` that agree on the tensors of basis vectors are equal. -/
theorem ext_single_tmul_single {P : Type*} [AddCommMonoid P] [Module k P]
    {f g : (Fin d → k) ⊗[k] (Fin d → k) →ₗ[k] P}
    (h : ∀ i j, f (Pi.single i (1 : k) ⊗ₜ[k] Pi.single j (1 : k)) =
      g (Pi.single i (1 : k) ⊗ₜ[k] Pi.single j (1 : k))) : f = g := by
  apply TensorProduct.ext
  refine (Pi.basisFun k (Fin d)).ext fun i => ?_
  refine (Pi.basisFun k (Fin d)).ext fun j => ?_
  simpa using h i j

/-- Two linear maps out of `k ⊗ kᵈ` that agree on the tensors `1 ⊗ e j` are equal. -/
theorem ext_one_tmul_single {P : Type*} [AddCommMonoid P] [Module k P]
    {f g : k ⊗[k] (Fin d → k) →ₗ[k] P}
    (h : ∀ j, f ((1 : k) ⊗ₜ[k] Pi.single j (1 : k)) = g ((1 : k) ⊗ₜ[k] Pi.single j (1 : k))) :
    f = g := by
  apply TensorProduct.ext
  apply LinearMap.ext_ring
  refine (Pi.basisFun k (Fin d)).ext fun j => ?_
  simpa using h j

/-- Two linear maps out of `kᵈ ⊗ k` that agree on the tensors `e j ⊗ 1` are equal. -/
theorem ext_single_tmul_one {P : Type*} [AddCommMonoid P] [Module k P]
    {f g : (Fin d → k) ⊗[k] k →ₗ[k] P}
    (h : ∀ j, f (Pi.single j (1 : k) ⊗ₜ[k] (1 : k)) = g (Pi.single j (1 : k) ⊗ₜ[k] (1 : k))) :
    f = g := by
  apply TensorProduct.ext
  refine (Pi.basisFun k (Fin d)).ext fun j => ?_
  apply LinearMap.ext_ring
  simpa using h j

/-- The element `∑ i, e i ⊗ e i` of `kᵈ ⊗ kᵈ`. -/
noncomputable def coevVec (k : Type u) [Field k] (d : ℕ) : (Fin d → k) ⊗[k] (Fin d → k) :=
  ∑ i, Pi.single i (1 : k) ⊗ₜ[k] Pi.single i (1 : k)

/-- The linear form on `kᵈ ⊗ kᵈ` with `e i ⊗ e j ↦ δ i j`. -/
noncomputable def evLin (k : Type u) [Field k] (d : ℕ) : (Fin d → k) ⊗[k] (Fin d → k) →ₗ[k] k :=
  TensorProduct.lift (Pi.basisFun k (Fin d)).toDual

/-- The form `evLin` on the tensors of basis vectors. -/
theorem evLin_single_tmul_single (i j : Fin d) :
    evLin k d (Pi.single i (1 : k) ⊗ₜ[k] Pi.single j (1 : k)) = if i = j then 1 else 0 := by
  have h := (Pi.basisFun k (Fin d)).toDual_apply i j
  simpa [evLin] using h

/-- The coaction of the tensor product of the comodules of two matrices on a tensor of basis
vectors. -/
theorem tensor_ofMatrix_coact (c c' : Fin d → Fin d → A) (hc : IsComatrix (k := k) c)
    (hc' : IsComatrix (k := k) c') (a b : Fin d) :
    (ofMatrix c hc ⊗ ofMatrix c' hc').coact (Pi.single a (1 : k) ⊗ₜ[k] Pi.single b (1 : k)) =
      ∑ i, ∑ j, (Pi.single i (1 : k) ⊗ₜ[k] Pi.single j (1 : k)) ⊗ₜ[k] (c i a * c' j b) := by
  change tensorCoact (ofMatrix c hc) (ofMatrix c' hc') _ = _
  rw [tensorCoact_tmul, ofMatrix_coact_single, ofMatrix_coact_single]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, mulTensor_tmul]
  exact Finset.sum_comm

/-- The coevaluation of two matrices with `∑ i, c a i * c' b i = δ a b`: the map of comodules
from the unit comodule to the tensor product of their comodules with `1 ↦ ∑ i, e i ⊗ e i`. -/
noncomputable def coevOfMatrix (c c' : Fin d → Fin d → A) (hc : IsComatrix (k := k) c)
    (hc' : IsComatrix (k := k) c')
    (h1 : ∀ a b, ∑ i, c a i * c' b i = if a = b then 1 else 0) :
    𝟙_ (FDComod k A) ⟶ ofMatrix c hc ⊗ ofMatrix c' hc' :=
  ofHom (M := 𝟙_ (FDComod k A)) (N := ofMatrix c hc ⊗ ofMatrix c' hc')
    (LinearMap.toSpanSingleton k _ (coevVec k d)) (by
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply, one_smul]
      have hu : (𝟙_ (FDComod k A)).coact (1 : k) = (1 : k) ⊗ₜ[k] (1 : A) := rfl
      rw [hu, LinearMap.rTensor_tmul]
      erw [LinearMap.toSpanSingleton_apply]
      rw [one_smul, coevVec, map_sum]
      refine (Finset.sum_congr rfl fun x _ => tensor_ofMatrix_coact c c' hc hc' x x).trans ?_
      rw [Finset.sum_comm, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      simp only [← TensorProduct.tmul_sum, h1]
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg (Ne.symm hb), TensorProduct.tmul_zero]
      · intro h
        exact absurd (Finset.mem_univ a) h)

/-- The evaluation of two matrices with `∑ a, c' a i * c a j = δ i j`: the map of comodules
from the tensor product of the comodules of `c'` and `c` to the unit comodule with
`e i ⊗ e j ↦ δ i j`. -/
noncomputable def evOfMatrix (c c' : Fin d → Fin d → A) (hc : IsComatrix (k := k) c)
    (hc' : IsComatrix (k := k) c')
    (h2 : ∀ i j, ∑ a, c' a i * c a j = if i = j then 1 else 0) :
    ofMatrix c' hc' ⊗ ofMatrix c hc ⟶ 𝟙_ (FDComod k A) :=
  ofHom (M := ofMatrix c' hc' ⊗ ofMatrix c hc) (N := 𝟙_ (FDComod k A)) (evLin k d) (by
    apply ext_single_tmul_single
    intro i j
    simp only [LinearMap.comp_apply]
    rw [evLin_single_tmul_single]
    refine Eq.trans ?_
      (congrArg ((evLin k d).rTensor A) (tensor_ofMatrix_coact c' c hc' hc i j)).symm
    simp only [map_sum, LinearMap.rTensor_tmul, evLin_single_tmul_single]
    have hu : ∀ x : k, (𝟙_ (FDComod k A)).coact x = x ⊗ₜ[k] (1 : A) := fun _ => rfl
    rw [hu]
    have h3 : ∀ a : Fin d, ∑ b, (if a = b then (1 : k) else 0) ⊗ₜ[k] (c' a i * c b j) =
        (1 : k) ⊗ₜ[k] (c' a i * c a j) := by
      intro a
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg (Ne.symm hb), TensorProduct.zero_tmul]
      · intro h
        exact absurd (Finset.mem_univ a) h
    simp only [h3]
    rw [← TensorProduct.tmul_sum, h2]
    split_ifs
    · rfl
    · rw [TensorProduct.zero_tmul, TensorProduct.tmul_zero])

/-- Two matrices of coefficients `c`, `c'` with `∑ i, c a i * c' b i = δ a b` and
`∑ a, c' a i * c a j = δ i j` give an exact pairing of their comodules: the comodule of `c'` is a
right dual of the comodule of `c`. -/
@[instance_reducible]
noncomputable def exactPairingOfMatrix (c c' : Fin d → Fin d → A) (hc : IsComatrix (k := k) c)
    (hc' : IsComatrix (k := k) c')
    (h1 : ∀ a b, ∑ i, c a i * c' b i = if a = b then 1 else 0)
    (h2 : ∀ i j, ∑ a, c' a i * c a j = if i = j then 1 else 0) :
    ExactPairing (ofMatrix c hc) (ofMatrix c' hc') where
  coevaluation' := coevOfMatrix c c' hc hc' h1
  evaluation' := evOfMatrix c c' hc hc' h2
  coevaluation_evaluation' := by
    apply hom_ext
    change (evLin k d).rTensor (Fin d → k) ∘ₗ
        (TensorProduct.assoc k (Fin d → k) (Fin d → k) (Fin d → k)).symm.toLinearMap ∘ₗ
          (LinearMap.toSpanSingleton k _ (coevVec k d)).lTensor (Fin d → k) =
      (TensorProduct.lid k (Fin d → k)).symm.toLinearMap ∘ₗ
        (TensorProduct.rid k (Fin d → k)).toLinearMap
    apply ext_single_tmul_one
    intro j
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply,
      one_smul, coevVec, TensorProduct.tmul_sum, map_sum, LinearEquiv.coe_coe,
      TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, evLin_single_tmul_single,
      TensorProduct.rid_tmul, TensorProduct.lid_symm_apply]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (Ne.symm hb), TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.mem_univ j) h
  evaluation_coevaluation' := by
    apply hom_ext
    change (evLin k d).lTensor (Fin d → k) ∘ₗ
        (TensorProduct.assoc k (Fin d → k) (Fin d → k) (Fin d → k)).toLinearMap ∘ₗ
          (LinearMap.toSpanSingleton k _ (coevVec k d)).rTensor (Fin d → k) =
      (TensorProduct.rid k (Fin d → k)).symm.toLinearMap ∘ₗ
        (TensorProduct.lid k (Fin d → k)).toLinearMap
    apply ext_one_tmul_single
    intro j
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply,
      one_smul, coevVec, TensorProduct.sum_tmul, map_sum, LinearEquiv.coe_coe,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, evLin_single_tmul_single,
      TensorProduct.lid_tmul, TensorProduct.rid_symm_apply]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg hb, TensorProduct.tmul_zero]
    · intro h
      exact absurd (Finset.mem_univ j) h

end Pairing

section Transpose

variable {d : ℕ}

/-- If the linear map `σ` reverses the comultiplication and preserves the counit, then the
transpose of a matrix of coefficients with `σ` applied to its entries is again a matrix of
coefficients. -/
theorem IsComatrix.transpose_map {c : Fin d → Fin d → A} (hc : IsComatrix (k := k) c)
    {σ : A →ₗ[k] A}
    (hΔ : ∀ a, Coalgebra.comul (R := k) (σ a) =
      TensorProduct.map σ σ (TensorProduct.comm k A A (Coalgebra.comul (R := k) a)))
    (hε : ∀ a, Coalgebra.counit (R := k) (σ a) = Coalgebra.counit (R := k) a) :
    IsComatrix (k := k) fun i j => σ (c j i) := by
  constructor
  · intro i j
    rw [hΔ, hc.1]
    simp
  · intro i j
    rw [hε, hc.2]
    exact if_congr eq_comm rfl rfl

end Transpose

end FDComod

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A]

/-- An antipode of the co-opposite bialgebra (a skew antipode): a linear map `σ` that reverses
the comultiplication, `Δ (σ a) = ∑ σ a₂ ⊗ σ a₁`, preserves the counit, and satisfies
`∑ σ a₂ * a₁ = ε a = ∑ a₂ * σ a₁`. The inverse of a bijective antipode is such a map. -/
structure IsCoopAntipode (σ : A →ₗ[k] A) : Prop where
  /-- `Δ (σ a) = ∑ σ a₂ ⊗ σ a₁`. -/
  comul_apply : ∀ a, Coalgebra.comul (R := k) (σ a) =
    TensorProduct.map σ σ (TensorProduct.comm k A A (Coalgebra.comul (R := k) a))
  /-- `ε (σ a) = ε a`. -/
  counit_apply : ∀ a, Coalgebra.counit (R := k) (σ a) = Coalgebra.counit (R := k) a
  /-- `∑ σ a₂ * a₁ = ε a`. -/
  mul_left : ∀ a, LinearMap.mul' k A
    (σ.rTensor A (TensorProduct.comm k A A (Coalgebra.comul (R := k) a))) =
      algebraMap k A (Coalgebra.counit (R := k) a)
  /-- `∑ a₂ * σ a₁ = ε a`. -/
  mul_right : ∀ a, LinearMap.mul' k A
    (σ.lTensor A (TensorProduct.comm k A A (Coalgebra.comul (R := k) a))) =
      algebraMap k A (Coalgebra.counit (R := k) a)

section Rigid

variable {d : ℕ} {c : Fin d → Fin d → A}

/-- For a matrix of coefficients `c` over a Hopf algebra, `∑ i, c a i * S (c i b) = δ a b`. -/
theorem IsComatrix.sum_mul_antipode (hc : IsComatrix (k := k) c) (a b : Fin d) :
    ∑ i, c a i * HopfAlgebra.antipode k (c i b) = if a = b then 1 else 0 := by
  have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) (c a b)
  rw [hc.1, hc.2] at h
  simp only [map_sum, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at h
  rw [h]
  split_ifs <;> simp

/-- For a matrix of coefficients `c` over a Hopf algebra, `∑ a, S (c i a) * c a j = δ i j`. -/
theorem IsComatrix.sum_antipode_mul (hc : IsComatrix (k := k) c) (i j : Fin d) :
    ∑ a, HopfAlgebra.antipode k (c i a) * c a j = if i = j then 1 else 0 := by
  have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) (c i j)
  rw [hc.1, hc.2] at h
  simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h
  rw [h]
  split_ifs <;> simp

/-- For a matrix of coefficients `c` and a skew antipode `σ`,
`∑ i, σ (c i a) * c b i = δ a b`. -/
theorem IsComatrix.sum_skew_mul (hc : IsComatrix (k := k) c) {σ : A →ₗ[k] A}
    (hσ : IsCoopAntipode σ) (a b : Fin d) :
    ∑ i, σ (c i a) * c b i = if a = b then 1 else 0 := by
  have h := hσ.mul_left (c b a)
  rw [hc.1, hc.2] at h
  simp only [map_sum, TensorProduct.comm_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply] at h
  rw [h]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- For a matrix of coefficients `c` and a skew antipode `σ`,
`∑ a, c a i * σ (c j a) = δ i j`. -/
theorem IsComatrix.sum_mul_skew (hc : IsComatrix (k := k) c) {σ : A →ₗ[k] A}
    (hσ : IsCoopAntipode σ) (i j : Fin d) :
    ∑ a, c a i * σ (c j a) = if i = j then 1 else 0 := by
  have h := hσ.mul_right (c j i)
  rw [hc.1, hc.2] at h
  simp only [map_sum, TensorProduct.comm_tmul, LinearMap.lTensor_tmul, LinearMap.mul'_apply] at h
  rw [h]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- The transpose of a matrix of coefficients with the antipode applied to its entries is a
matrix of coefficients. -/
theorem IsComatrix.transpose_antipode (hc : IsComatrix (k := k) c) :
    IsComatrix (k := k) fun i j => HopfAlgebra.antipode k (c j i) :=
  hc.transpose_map (Hopf.comul_antipode (R := k)) HopfAlgebra.counit_antipode

/-- Every finite-dimensional comodule over a Hopf algebra has a right dual: in a basis, the
comodule of the transposed matrix of coefficients with the antipode applied to its entries. -/
theorem nonempty_hasRightDual (M : FDComod k A) : Nonempty (HasRightDual M) := by
  let b := Module.finBasis k M
  have hc := isComatrix_coeff M b
  let p : ExactPairing (ofMatrix (coeff M b) hc)
      (ofMatrix (fun i j => HopfAlgebra.antipode k (coeff M b j i)) hc.transpose_antipode) :=
    exactPairingOfMatrix _ _ hc hc.transpose_antipode hc.sum_mul_antipode hc.sum_antipode_mul
  exact ⟨{
    rightDual := ofMatrix (fun i j => HopfAlgebra.antipode k (coeff M b j i))
      hc.transpose_antipode
    exact := exactPairingCongrLeft (isoOfMatrix M b) }⟩

/-- Every finite-dimensional comodule over a Hopf algebra with a skew antipode `σ` has a left
dual: in a basis, the comodule of the transposed matrix of coefficients with `σ` applied to its
entries. -/
theorem nonempty_hasLeftDual {σ : A →ₗ[k] A} (hσ : IsCoopAntipode σ) (M : FDComod k A) :
    Nonempty (HasLeftDual M) := by
  let b := Module.finBasis k M
  have hc := isComatrix_coeff M b
  have hc' := hc.transpose_map hσ.comul_apply hσ.counit_apply
  let p : ExactPairing (ofMatrix (fun i j => σ (coeff M b j i)) hc') (ofMatrix (coeff M b) hc) :=
    exactPairingOfMatrix _ _ hc' hc (hc.sum_skew_mul hσ) (hc.sum_mul_skew hσ)
  exact ⟨{
    leftDual := ofMatrix (fun i j => σ (coeff M b j i)) hc'
    exact := exactPairingCongrRight (isoOfMatrix M b) }⟩

/-- The category of finite-dimensional comodules over a Hopf algebra with a skew antipode is
rigid: every object has a right dual and a left dual. -/
theorem nonempty_rigidCategory {σ : A →ₗ[k] A} (hσ : IsCoopAntipode σ) :
    Nonempty (RigidCategory (FDComod k A)) :=
  ⟨{ rightDual := fun M => (nonempty_hasRightDual M).some
     leftDual := fun M => (nonempty_hasLeftDual hσ M).some }⟩

end Rigid

end FDComod
