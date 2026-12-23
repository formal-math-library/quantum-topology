import Canon.Lemmas.Comodule.RFormTrace
import Mathlib.LinearAlgebra.Trace

/-!
# The kink form of an r-form and duals

Let `r` be an r-form on a Hopf algebra with a pivot `π`, and `ϑ` the kink form. The coefficients on
which `ϑ` is invariant under the antipode are closed under products, and on a comodule with such
coefficients the traces weighted by the pivot and by its inverse agree.

## Main results

* `FDComod.evaluation_act`: the action of a linear form slides through an evaluation by the antipode.
* `FDComod.RForm.kinkForm_antipode_mul`: the kink form and products of matrices of coefficients.
* `FDComod.RForm.trace_act_antipode`: the two traces.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u v

namespace FDComod

variable {k : Type u} {A : Type v} [Field k] [Semiring A] [HopfAlgebra k A] {d e : ℕ}

/-- A linear form `φ` that acts on the first factor of an evaluation `D ⊗ X ⟶ 𝟙` acts on the second
factor by the composite of `φ` with the antipode. -/
theorem evaluation_act (φ : A →ₗ[k] k) {D X : FDComod k A} (ε : D ⊗ X ⟶ 𝟙_ (FDComod k A)) :
    Hom.toLinearMap ε ∘ₗ (act φ D).rTensor X =
      Hom.toLinearMap ε ∘ₗ (act (φ ∘ₗ HopfAlgebra.antipode k) X).lTensor D := by
  let b' := Module.finBasis k D
  let b := Module.finBasis k X
  let E (m : Fin _) (i : Fin _) : k := Hom.toLinearMap ε (b' m ⊗ₜ[k] b i)
  have hc := isComatrix_coeff X b
  have hE : ∀ l j, ∑ m, ∑ i, E m i • (coeff D b' m l * coeff X b i j) = E l j • (1 : A) := by
    intro l j
    have h := congrArg (TensorProduct.lid k A) (Hom.comm_apply ε (b' l ⊗ₜ[k] b j))
    erw [tensor_coact_basis D X b' b l j] at h
    simp only [map_sum, LinearMap.rTensor_tmul] at h
    exact h.symm
  refine RForm.ext_basis_tmul b' b fun l j => ?_
  have h1 : ∑ m, E m j • coeff D b' m l =
      ∑ i, E l i • HopfAlgebra.antipode k (coeff X b i j) := by
    symm
    calc ∑ i, E l i • HopfAlgebra.antipode k (coeff X b i j)
        = ∑ i, (E l i • (1 : A)) * HopfAlgebra.antipode k (coeff X b i j) := by
          simp only [smul_mul_assoc, one_mul]
      _ = ∑ m, ∑ p, E m p • (coeff D b' m l *
            ∑ i, coeff X b p i * HopfAlgebra.antipode k (coeff X b i j)) := by
          simp only [← hE, Finset.sum_mul, smul_mul_assoc, mul_assoc, Finset.mul_sum,
            Finset.smul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m, E m j • coeff D b' m l := by
          simp only [hc.sum_mul_antipode, mul_ite, mul_one, mul_zero, smul_ite, smul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have h2 := congrArg φ h1
  simp only [map_sum, map_smul, smul_eq_mul] at h2
  have h3 (ε' : D ⊗[k] X →ₗ[k] k) (h : ∀ m i, ε' (b' m ⊗ₜ[k] b i) = E m i) :
      ε' (act φ D (b' l) ⊗ₜ[k] b j) =
        ε' (b' l ⊗ₜ[k] act (φ ∘ₗ HopfAlgebra.antipode k) X (b j)) := by
    simp only [act_basis _ D b', act_basis _ X b, TensorProduct.sum_tmul, TensorProduct.tmul_sum,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_sum, map_smul, h, smul_eq_mul,
      LinearMap.comp_apply]
    simpa only [mul_comm] using h2
  exact h3 (Hom.toLinearMap ε) fun _ _ => rfl

/-- The trace of the action of a linear form after an endomorphism. -/
theorem trace_act_comp (φ : A →ₗ[k] k) {X : FDComod k A} (b : Module.Basis (Fin d) k X)
    (f : X →ₗ[k] X) : LinearMap.trace k X (act φ X ∘ₗ f) =
      ∑ i, ∑ j, φ (coeff X b i j) * b.repr (f (b i)) j := by
  rw [LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
  conv_lhs => rw [← b.sum_repr (f (b i)), map_sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, act_basis φ X b, map_smul, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, mul_comm]

namespace RForm

variable (r : RForm k A) (π : A →ₐ[k] k)
  (hπ : ∀ a, HopfAlgebra.antipode k (HopfAlgebra.antipode k (hitL a π.toLinearMap)) =
    hitR a π.toLinearMap)
  {c : Fin d → Fin d → A} {c' : Fin e → Fin e → A} (hc : IsComatrix (k := k) c)
  (hc' : IsComatrix (k := k) c')

include hπ hc hc'

/-- The kink forms of two matrices of coefficients commute with every bilinear form. -/
theorem sum_kinkForm_mul_kinkForm_mul (f : A →ₗ[k] A →ₗ[k] k) (i j : Fin d) (m l : Fin e) :
    ∑ x, ∑ y, r.kinkForm π (c i x) * r.kinkForm π (c' m y) * f (c x j) (c' y l) =
      ∑ x, ∑ y, r.kinkForm π (c x j) * r.kinkForm π (c' y l) * f (c i x) (c' m y) := by
  calc ∑ x, ∑ y, r.kinkForm π (c i x) * r.kinkForm π (c' m y) * f (c x j) (c' y l)
      = ∑ x, r.kinkForm π (c i x) * ∑ y, r.kinkForm π (c' y l) * f (c x j) (c' m y) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← sum_kinkForm_mul_apply r π hπ hc' m l (f (c x j)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => mul_assoc _ _ _
    _ = ∑ y, r.kinkForm π (c' y l) * ∑ x, r.kinkForm π (c i x) * f.flip (c' m y) (c x j) := by
        simp only [Finset.mul_sum, LinearMap.flip_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
    _ = ∑ y, r.kinkForm π (c' y l) * ∑ x, r.kinkForm π (c x j) * f (c i x) (c' m y) :=
        Finset.sum_congr rfl fun y _ => congrArg _
          (sum_kinkForm_mul_apply r π hπ hc i j (f.flip (c' m y)))
    _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [← mul_assoc, mul_comm (r.kinkForm π (c' y l))]

/-- The kink form is invariant under the antipode on the products of two matrices of coefficients,
if it is so on both of them. -/
theorem kinkForm_antipode_mul
    (h : ∀ i j, r.kinkForm π (HopfAlgebra.antipode k (c i j)) = r.kinkForm π (c i j))
    (h' : ∀ m l, r.kinkForm π (HopfAlgebra.antipode k (c' m l)) = r.kinkForm π (c' m l))
    (i j : Fin d) (m l : Fin e) :
    r.kinkForm π (HopfAlgebra.antipode k (c i j * c' m l)) = r.kinkForm π (c i j * c' m l) := by
  rw [HopfAlgebra.antipode_mul_antidistrib,
    r.kinkForm_mul π hπ hc'.transpose_antipode hc.transpose_antipode l m j i,
    r.kinkForm_mul π hπ hc hc' i j m l]
  simp only [h, h', r.form_antipode_antipode hc' hc, r.form_antipode_antipode hc hc']
  let T : Matrix (Fin d × Fin e) (Fin d × Fin e) k := fun a b =>
    r.kinkForm π (c a.1 b.1) * r.kinkForm π (c' a.2 b.2)
  let R (f : A →ₗ[k] A →ₗ[k] k) : Matrix (Fin d × Fin e) (Fin d × Fin e) k := fun a b =>
    f (c a.1 b.1) (c' a.2 b.2)
  have hT : ∀ f, Commute T (R f) := by
    intro f
    ext ⟨i, m⟩ ⟨j, l⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine (sum_kinkForm_mul_kinkForm_mul r π hπ hc hc' f i j m l).trans ?_
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _
  have h1 : (T * (R r.form * R r.form.flip)) (i, m) (j, l) =
      ((R r.form * R r.form.flip) * T) (i, m) (j, l) := by
    rw [((hT r.form).mul_right (hT r.form.flip)).eq]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type] at h1
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_).trans
    (h1.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_))
  · rw [mul_comm (r.kinkForm π (c' m y))]
    rfl
  · rw [mul_comm, Finset.sum_comm]
    exact congrArg _ (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun v _ => mul_comm _ _)

omit hc' in
/-- On a comodule on whose coefficients the kink form is invariant under the antipode, the traces of
the endomorphisms weighted by the pivot and by its inverse agree. -/
theorem sum_apply_antipode_mul
    (h : ∀ i j, r.kinkForm π (HopfAlgebra.antipode k (c i j)) = r.kinkForm π (c i j))
    (g : Fin d → Fin d → k) (hg : ∀ i j, ∑ a, g a j • c i a = ∑ a, g i a • c a j) :
    ∑ i, ∑ j, π (HopfAlgebra.antipode k (c i j)) * g j i = ∑ i, ∑ j, π (c i j) * g j i := by
  have h1 : ∀ l a, π (HopfAlgebra.antipode k (c l a)) =
      ∑ j, ∑ i, r.form (HopfAlgebra.antipode k (c i a)) (c j i) * r.kinkForm π (c l j) := by
    intro l a
    rw [← r.sum_drinfeld_mul_kinkForm π hπ hc.transpose_antipode a l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h, drinfeldMatrix, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => congrArg (· * _)
      (r.form_antipode_antipode hc hc.transpose_antipode j i a i)
  have h2 : ∀ i j l, ∑ a, r.form (HopfAlgebra.antipode k (c i a)) (c j i) * g a l =
      ∑ a, r.form (HopfAlgebra.antipode k (c a l)) (c j i) * g i a := by
    intro i j l
    have h0 := congrArg (fun x => r.form (HopfAlgebra.antipode k x) (c j i)) (hg i l)
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h0
    simpa only [mul_comm] using h0
  calc ∑ l, ∑ a, π (HopfAlgebra.antipode k (c l a)) * g a l
      = ∑ l, ∑ j, ∑ i, r.kinkForm π (c l j) *
          ∑ a, r.form (HopfAlgebra.antipode k (c i a)) (c j i) * g a l := by
        simp only [h1, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
        ring
    _ = ∑ i, ∑ a, g i a * ∑ l, ∑ j, r.kinkForm π (c l j) *
          r.form (HopfAlgebra.antipode k (c a l)) (c j i) := by
        simp only [h2, Finset.mul_sum]
        rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ i, ∑ a, g i a * π (c a i) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => congrArg _ ?_
        rw [← r.sum_drinfeld_mul_kinkForm π hπ hc a i]
        simp only [drinfeldMatrix, Finset.sum_mul]
        refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) Finset.sum_comm
        exact (sum_kinkForm_mul_apply r π hπ hc l i _).trans
          (Finset.sum_congr rfl fun j _ => mul_comm _ _)
    _ = ∑ i, ∑ j, π (c i j) * g j i := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit hc hc' in
/-- On a comodule with a kink form that is invariant under the antipode, the traces weighted by the
pivot and by its inverse agree. -/
theorem trace_act_antipode (h : ∀ a, r.kinkForm π (HopfAlgebra.antipode k a) = r.kinkForm π a)
    {X : FDComod k A} (f : X ⟶ X) :
    LinearMap.trace k X (act (π.toLinearMap ∘ₗ HopfAlgebra.antipode k) X ∘ₗ Hom.toLinearMap f) =
      LinearMap.trace k X (act π.toLinearMap X ∘ₗ Hom.toLinearMap f) := by
  let b := Module.finBasis k X
  rw [trace_act_comp _ b, trace_act_comp _ b]
  refine r.sum_apply_antipode_mul π hπ (isComatrix_coeff X b) (fun i j => h _)
    (fun j i => b.repr (Hom.toLinearMap f (b i)) j) fun i j => ?_
  have h1 := congrArg (coordTensor b A i) (Hom.comm_apply f (b j))
  rw [coact_basis X b] at h1
  conv at h1 => lhs; rw [← b.sum_repr (Hom.toLinearMap f (b j))]
  simp only [map_sum, map_smul, LinearMap.rTensor_tmul, coordTensor_tmul] at h1
  exact h1

end RForm

end FDComod
