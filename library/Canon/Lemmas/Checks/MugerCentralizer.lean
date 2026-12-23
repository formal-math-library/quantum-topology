/-
Centralizers of simple objects, read from the S-matrix.
-/
import Canon.Lemmas.HandleCalculus.Dichromatic.Dimensions
import Canon.Lemmas.TensorCat.CentralizerSum
import Canon.Lemmas.TensorCat.RibbonDimSum
import Canon.Lemmas.TensorCat.TwistCentralize
import Canon.Lemmas.TensorCat.TwistFiniteOrder
import Canon.TensorCat.GaussSum

/-!
# Centralizers and the S-matrix

Whether two objects centralize each other is a question about their double braiding, which has to be
trivial.  For simple objects `X` and `Y` its trace is the entry `s_{X,Y}` of the S-matrix, and Müger
reads the centralizer from these entries alone:

* `centralize_iff_sMatrix_eq`: when all dimensions are positive, `X` and `Y` centralize each other
  exactly when `s_{X,Y} = d(X) d(Y)` (*On the structure of modular categories*, Proposition 2.5).
* `centralizer_iff_forall_sMatrix_eq`: with no positivity, `X` lies in the centralizer of a fusion
  subcategory `D` exactly when `s_{X,Y} = d(X) d(Y)` for every simple object `Y` of `D`; for the
  Müger centre see `Checks.mugerCenter_iff_sMatrix_eq`.
-/

open CategoryTheory MonoidalCategory TensorCat

universe w v u

namespace Checks.MugerCentralizer

section Field

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [IsAlgClosed k] in
/-- If two simple objects centralize each other, the entry of the S-matrix is the product of the
dimensions. -/
theorem sMatrix_eq_of_centralize (hC : IsPremodular k θ) {a b : SimpleClass C}
    (h : Centralize a.out b.out) :
    sMatrix k θ a b = ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out := by
  have := hC.1
  rw [← hC.2.1.ribbonScalarDim_tensor k IsTensor.unit_end, sMatrix, sPairing, h]
  rfl

variable [CharZero k]

/-- A simple object of a pre-modular category lies in the centralizer of a fusion subcategory `D`
exactly when its entries of the S-matrix at the simple objects of `D` are the products of the
dimensions. -/
theorem centralizer_iff_forall_sMatrix_eq (hC : IsPremodular k θ) (D : ObjectProperty C)
    [IsThickMonoidal D] (hD : ∀ X : C, D X → D Xᘁ) (a : SimpleClass C) :
    centralizer D a.out ↔ ∀ b : SimpleClass C, D b.out →
      sMatrix k θ a b = ribbonScalarDim k θ a.out * ribbonScalarDim k θ b.out := by
  classical
  refine ⟨fun h b hb => sMatrix_eq_of_centralize k hC (h _ hb), fun h => ?_⟩
  have := hC.1
  have := SimpleClass.finite_of_isFiniteAbelian k (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  have hsum := hC.sum_ribbonScalarDim_mul_sMatrix_eq k
    (fun X hX => IsLocallyFinite.bijective_algebraMap_end k X) D hD
    (Finset.univ.filter fun b : SimpleClass C => D b.out) (by simp) a
  by_contra hcon
  rw [if_neg hcon] at hsum
  refine mul_ne_zero (ribbonScalarDim_ne_zero k θ a.out)
    (HandleCalculus.sum_sq_ribbonScalarDim_ne_zero k hC D hD) ?_
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [h b (Finset.mem_filter.1 hb).2]
  ring

end Field

section Twist

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- An automorphism of the identity functor of a fusion category is the scalar `c` on an object when
it is `c` on every simple object with a non-zero morphism to that object. -/
theorem app_eq_smul_of_forall_simple {θ : 𝟭 C ≅ 𝟭 C} {X : C} {c : k}
    (h : ∀ z : SimpleClass C, (∃ f : z.out ⟶ X, f ≠ 0) → θ.hom.app z.out = c • 𝟙 z.out) :
    θ.hom.app X = c • 𝟙 X := by
  obtain ⟨D⟩ := nonempty_decomposition_out k X
  have hj (j : Fin D.n) : D.ι j ≫ θ.hom.app X = c • D.ι j := by
    have hz := h _ ⟨D.ι j, fun h0 => id_nonzero (D.idx j).out (by
      rw [← D.ι_π j, h0, Limits.zero_comp])⟩
    exact (θ.hom.naturality (D.ι j)).trans (by
      rw [hz, Linear.smul_comp, Functor.id_map]
      exact congrArg _ (Category.id_comp _))
  refine (D.total_comp (θ.hom.app X)).symm.trans ?_
  simp only [hj, Linear.comp_smul, ← Finset.smul_sum, D.total]

end Twist

section Positive

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A complex number of norm `1` with real part at least `1` is `1`. -/
theorem eq_one_of_norm_eq_one {u : ℂ} (h : ‖u‖ = 1) (hre : u.re = 1) : u = 1 := by
  have h1 := Complex.sq_norm u
  rw [h, Complex.normSq_apply, hre] at h1
  exact Complex.ext hre (mul_self_eq_zero.1 (by simpa using h1))

/-- **Müger's Proposition 2.5.** In a pre-modular category over `ℂ` in which the simple objects have
positive dimensions, two simple objects `X` and `Y` centralize each other exactly when
`s_{X,Y} = d(X) d(Y)`. -/
theorem centralize_iff_sMatrix_eq (hC : IsPositiveTwist (RingHom.id ℂ) θ) (a b : SimpleClass C) :
    Centralize a.out b.out ↔
      sMatrix ℂ θ a b = ribbonScalarDim ℂ θ a.out * ribbonScalarDim ℂ θ b.out := by
  obtain ⟨hP, hpos⟩ := hC
  refine ⟨sMatrix_eq_of_centralize ℂ hP, fun h => ?_⟩
  have := hP.1
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := SimpleClass.finite_of_isFiniteAbelian ℂ (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  choose r hr hd using hpos
  have hd' (z : SimpleClass C) : ribbonScalarDim ℂ θ z.out = r z := hd z
  set t := twistScalar ℂ θ a.out * twistScalar ℂ θ b.out with ht
  have htn : ‖t‖ = 1 := by
    rw [ht, norm_mul, (hP.isOfFinOrder_twistScalar ℂ a).norm_eq_one,
      (hP.isOfFinOrder_twistScalar ℂ b).norm_eq_one, one_mul]
  have ht0 : t ≠ 0 := norm_ne_zero_iff.1 (by rw [htn]; exact one_ne_zero)
  have h1 := hP.2.1.twistScalar_mul_twistScalar_mul_sMatrix ℂ a b
  have h2 := ribbonScalarDim_eq_sum ℂ θ (a.out ⊗ b.out)
  rw [hP.2.1.ribbonScalarDim_tensor ℂ IsTensor.unit_end, ← h] at h2
  have hu (z : SimpleClass C) : ‖twistScalar ℂ θ z.out / t‖ = 1 := by
    rw [norm_div, htn, (hP.isOfFinOrder_twistScalar ℂ z).norm_eq_one, div_one]
  have hsum : ∑ z : SimpleClass C, (fusionCoeff ℂ a.out b.out z.out : ℝ) * r z *
      (1 - (twistScalar ℂ θ z.out / t).re) = 0 := by
    have h3 : ∑ z : SimpleClass C, ((fusionCoeff ℂ a.out b.out z.out : ℝ) * r z : ℝ) *
        (1 - twistScalar ℂ θ z.out / t) = 0 := by
      have h4 : t * ∑ z : SimpleClass C, ((fusionCoeff ℂ a.out b.out z.out : ℝ) * r z : ℝ) *
          (1 - twistScalar ℂ θ z.out / t) = 0 := by
        rw [← sub_self (t * sMatrix ℂ θ a b)]
        nth_rw 1 [h2]
        rw [ht, h1, ← ht, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hd', fusionCoeff]
        push_cast
        field_simp
      exact (mul_eq_zero.1 h4).resolve_left ht0
    have h5 := congrArg Complex.re h3
    rw [Complex.re_sum] at h5
    simpa only [Complex.re_ofReal_mul, Complex.sub_re, Complex.one_re, Complex.zero_re] using h5
  have hone (z : SimpleClass C) (hz : ∃ f : z.out ⟶ a.out ⊗ b.out, f ≠ 0) :
      twistScalar ℂ θ z.out = t := by
    have hle (z : SimpleClass C) : 0 ≤ 1 - (twistScalar ℂ θ z.out / t).re :=
      sub_nonneg.2 ((Complex.re_le_norm _).trans (hu z).le)
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun z _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr z).le) (hle z)).1 hsum z (Finset.mem_univ z)
    have hN : (fusionCoeff ℂ a.out b.out z.out : ℝ) ≠ 0 := by
      obtain ⟨f, hf⟩ := hz
      have := IsLocallyFinite.finite_hom (k := ℂ) z.out (a.out ⊗ b.out)
      have : Nontrivial (z.out ⟶ a.out ⊗ b.out) := ⟨f, 0, hf⟩
      exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have h7 := (mul_eq_zero.1 h6).resolve_left (mul_ne_zero hN (hr z).ne')
    exact (div_eq_one_iff_eq ht0).1 (eq_one_of_norm_eq_one (hu z) (sub_eq_zero.1 h7).symm)
  have hb (z : SimpleClass C) : twistScalar ℂ θ z.out • 𝟙 z.out = θ.hom.app z.out :=
    twistScalar_smul_id ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ z.out)
  refine (hP.2.1.app_tensor_eq_iff_centralize _ _).1 ?_
  rw [app_eq_smul_of_forall_simple ℂ fun z hz => (hone z hz ▸ hb z).symm, ← hb, ← hb]
  simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm, ht]

end Positive

end Checks.MugerCentralizer
