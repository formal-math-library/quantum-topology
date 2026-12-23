import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Lemmas.TensorCat.Conformed
import Canon.Lemmas.TensorCat.GaussSumPositive

/-!
# Conformed categories by their transparent objects

The values `a₊`, `a₋`, `b` and `N` of the unknots and of the Hopf link that Crane, Kauffman and
Yetter label by `ω_C = ∑ (dim s) s` are sums over all simple objects of a pre-modular category. This
file computes them by the transparent simple objects alone, those whose double braidings are all
trivial.

* `hopfValue_eq`: `b` is `N` times the sum of `(dim s)²` over the transparent simple objects.
* `gaussSum_mul_gaussSum`: `a₊ a₋` is `N` times the sum of `θ_s (dim s)²` over the same objects.
* `isFourConformed`: in characteristic zero every pre-modular category is 4-conformed.
* `isThreeConformed_iff`: it is 3-conformed exactly when the twists of the transparent simple
  objects are trivial, so that none is a fermion.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

noncomputable section

namespace Checks.StateSums

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Sums

variable [Fintype (SimpleClass C)]

/-- The value of the Hopf link labelled by `ω_C` and a simple object is `N` times the dimension of
the object if it is transparent, and zero if it is not. -/
theorem sum_mul_sMatrix (h : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) (a : SimpleClass C)
    [Decidable (mugerCenter C a.out)] :
    ∑ b : SimpleClass C, ribbonScalarDim k θ b.out * sMatrix k θ a b =
      if mugerCenter C a.out then ribbonScalarDim k θ a.out * premodularDim k θ else 0 := by
  classical
  rw [h.premodularDim_eq, premodularDimAux, finsum_eq_sum_of_fintype]
  exact (h.sum_ribbonScalarDim_mul_sMatrix_eq k hsplit ⊤ (fun _ _ => trivial) Finset.univ
    (fun _ => ⟨fun _ => trivial, fun _ => Finset.mem_univ _⟩) a).trans (if_congr Iff.rfl rfl rfl)

open Classical in
/-- **The value `b` of the Hopf link** is `N` times the dimension of the transparent part. -/
theorem hopfValue_eq (h : IsPremodular k θ)
    (hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X))) :
    hopfValue k θ = premodularDim k θ *
      ∑ a : SimpleClass C with mugerCenter C a.out, ribbonScalarDim k θ a.out ^ 2 := by
  rw [h.hopfValue_eq_sum, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [sum_mul_sMatrix k h hsplit]
  split_ifs
  · ring
  · rw [mul_zero]

variable [IsAlgClosed k]

open Classical in
/-- **The values `a₊` and `a₋` of the unknots with framings `1` and `-1`**: their product is `N`
times the Gauss sum of the transparent part. -/
theorem gaussSum_mul_gaussSum (h : IsPremodular k θ) :
    gaussSum k θ 1 * gaussSum k θ (-1) = premodularDim k θ *
      ∑ a : SimpleClass C with mugerCenter C a.out,
        twistScalar k θ a.out * ribbonScalarDim k θ a.out ^ 2 := by
  have := h.1
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  have h₁ : gaussSum k θ (-1) =
      ∑ a : SimpleClass C, (twistScalar k θ a.out)⁻¹ * ribbonScalarDim k θ a.out ^ 2 := by
    rw [h.gaussSum_eq_sum k]
    simp
  calc gaussSum k θ 1 * gaussSum k θ (-1)
      = ∑ b : SimpleClass C, ribbonScalarDim k θ b.out *
          ∑ a : SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out *
            sMatrix k θ a b := by
        rw [h₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [h.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix]
        ring
    _ = ∑ a : SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out *
          ∑ b : SimpleClass C, ribbonScalarDim k θ b.out * sMatrix k θ a b := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_mul_sMatrix k h hsplit]
        split_ifs
        · ring
        · rw [mul_zero]

end Sums

section CharZero

variable [IsAlgClosed k] [CharZero k]

open Classical in
/-- The transparent simple objects have a dimension that is not zero. -/
theorem sum_transparent_ne_zero [Fintype (SimpleClass C)] (h : IsPremodular k θ) :
    ∑ a : SimpleClass C with mugerCenter C a.out, ribbonScalarDim k θ a.out ^ 2 ≠ 0 := by
  have := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  exact HandleCalculus.sum_sq_ribbonScalarDim_ne_zero k h (centralizer ⊤)
    fun _ hX => centralizer_of_exactPairing hX

/-- **Every pre-modular category is 4-conformed** in characteristic zero. -/
theorem isFourConformed (h : IsPremodular k θ) : IsFourConformed k θ := by
  classical
  have := h.1
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hN := HandleCalculus.premodularDim_ne_zero k h
  refine ⟨h, ?_, hN⟩
  rw [hopfValue_eq k h fun X _ => IsLocallyFinite.bijective_algebraMap_end k X]
  exact mul_ne_zero hN (sum_transparent_ne_zero k h)

/-- **The 3-conformed categories** are, in characteristic zero, the pre-modular categories whose
transparent simple objects have the trivial twist. -/
theorem isThreeConformed_iff (h : IsPremodular k θ) :
    IsThreeConformed k θ ↔ ∀ X : C, Simple X → mugerCenter C X → θ.hom.app X = 𝟙 X := by
  classical
  have := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (SimpleClass C)
  have hsplit : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)) := fun X _ =>
    IsLocallyFinite.bijective_algebraMap_end k X
  rw [TensorCat.isThreeConformed_iff]
  constructor
  · rintro ⟨-, -, h₁, -⟩ X hX hM
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    have hM' : mugerCenter C (SimpleClass.mk X).out :=
      (centralizer ⊤).prop_of_iso e.symm hM
    have hS : ∀ a : SimpleClass C, sMatrix k θ a (SimpleClass.mk X) =
        ribbonScalarDim k θ a.out * ribbonScalarDim k θ (SimpleClass.mk X).out := fun a => by
      rw [mul_comm, ← h.2.1.ribbonScalarDim_tensor k IsTensor.unit_end, sMatrix_symm]
      change endScalar k (ribbonTrace θ ((β_ _ _).hom ≫ (β_ _ _).hom)) = _
      rw [hM' _ trivial]
      rfl
    have hg : TensorCat.gaussSum k θ 1 =
        ∑ a : SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out ^ 2 := by
      rw [h.gaussSum_eq_sum k]
      simp
    have h₂ := h.sum_twistScalar_mul_ribbonScalarDim_mul_sMatrix (SimpleClass.mk X)
    have h₃ : ∑ a : SimpleClass C, twistScalar k θ a.out * ribbonScalarDim k θ a.out *
        sMatrix k θ a (SimpleClass.mk X) =
          ribbonScalarDim k θ (SimpleClass.mk X).out * TensorCat.gaussSum k θ 1 := by
      rw [hg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [hS]; ring
    have h₄ : (twistScalar k θ (SimpleClass.mk X).out)⁻¹ = 1 := by
      rw [h₃, mul_assoc] at h₂
      exact (mul_eq_right₀ h₁).1 (mul_left_cancel₀ (ribbonScalarDim_ne_zero k θ _) h₂).symm
    rw [← twistScalar_smul_id k θ (hsplit X hX), ← twistScalar_eq_of_iso k θ e, inv_eq_one.1 h₄,
      one_smul]
  · intro h₁
    have h₂ : TensorCat.gaussSum k θ 1 * TensorCat.gaussSum k θ (-1) ≠ 0 := by
      rw [gaussSum_mul_gaussSum k h]
      refine mul_ne_zero (HandleCalculus.premodularDim_ne_zero k h) fun h₃ =>
        sum_transparent_ne_zero k h ((Finset.sum_congr rfl fun a ha => ?_).trans h₃)
      rw [twistScalar, h₁ a.out inferInstance (Finset.mem_filter.1 ha).2,
        endScalar_id k (id_nonzero a.out), one_mul]
    exact ⟨h, hsplit, left_ne_zero_of_mul h₂, right_ne_zero_of_mul h₂⟩

end CharZero

end Checks.StateSums
