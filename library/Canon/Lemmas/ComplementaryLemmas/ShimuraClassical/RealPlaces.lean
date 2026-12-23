import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Extension of scalars of a field that splits

If a finite extension `E` of `k` has `[E : k]` embeddings in a field `L`, then `E ⊗ R` is the
product of copies of `R` over these embeddings, for every commutative `L`-algebra `R`. For a
totally real number field `F` this gives `F ⊗ R = ∏ᵥ R` over the real places `v`, for every
commutative `ℝ`-algebra `R`.
-/

open TensorProduct Module

namespace ComplementaryLemmas.ShimuraClassical

section Split

variable (k E L : Type*) [Field k] [Field E] [Field L] [Algebra k E] [Algebra k L]

/-- The map `E ⊗ R → R^{Hom_k(E, L)}`, `x ⊗ r ↦ (σ(x) r)_σ`. -/
noncomputable def evalEmbeddings (R : Type*) [CommRing R] [Algebra k R] [Algebra L R]
    [IsScalarTower k L R] : E ⊗[k] R →ₐ[k] ((E →ₐ[k] L) → R) :=
  AlgHom.pi fun σ => Algebra.TensorProduct.lift
    (((Algebra.ofId L R).restrictScalars k).comp σ) (AlgHom.id k R) fun _ _ => Commute.all _ _

variable {k E L}

/-- `evalEmbeddings` on a pure tensor. -/
@[simp]
theorem evalEmbeddings_tmul (R : Type*) [CommRing R] [Algebra k R] [Algebra L R]
    [IsScalarTower k L R] (x : E) (r : R) (σ : E →ₐ[k] L) :
    evalEmbeddings k E L R (x ⊗ₜ r) σ = algebraMap L R (σ x) * r := by
  simp [evalEmbeddings, Algebra.ofId_apply]

/-- The map `L ⊗ E → L^{Hom_k(E, L)}`, `c ⊗ x ↦ (c σ(x))_σ`, as an `L`-linear map. -/
noncomputable def evalEmbeddingsBase (k E L : Type*) [Field k] [Field E] [Field L] [Algebra k E]
    [Algebra k L] : L ⊗[k] E →ₗ[L] ((E →ₐ[k] L) → L) :=
  LinearMap.pi fun σ => (σ.toLinearMap.liftBaseChange L)

/-- `evalEmbeddingsBase` on a pure tensor. -/
theorem evalEmbeddingsBase_tmul (c : L) (x : E) (σ : E →ₐ[k] L) :
    evalEmbeddingsBase k E L (c ⊗ₜ x) σ = c * σ x := by
  simp [evalEmbeddingsBase]

/-- The embeddings of `E` in `L` are linearly independent over `L`, so `L ⊗ E → L^{Hom_k(E, L)}` is
surjective. -/
theorem range_evalEmbeddingsBase [FiniteDimensional k E] :
    LinearMap.range (evalEmbeddingsBase k E L) = ⊤ := by
  classical
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  refine hf (LinearMap.pi_ext' fun σ => LinearMap.ext_ring ?_)
  have hind := linearIndependent_toLinearMap k E L
  rw [Fintype.linearIndependent_iff] at hind
  have h0 : ∑ σ : E →ₐ[k] L, f (Pi.single σ 1) • σ.toLinearMap = 0 := by
    ext x
    have hx := hle ⟨1 ⊗ₜ x, rfl⟩
    rw [LinearMap.mem_ker, pi_eq_sum_univ' (evalEmbeddingsBase k E L (1 ⊗ₜ x)), map_sum] at hx
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply,
      smul_eq_mul, LinearMap.zero_apply]
    rw [← hx]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, evalEmbeddingsBase_tmul, one_mul, smul_eq_mul, mul_comm]
  simpa using hind _ h0 σ

/-- If `E` has `[E : k]` embeddings in `L`, then `L ⊗ E → L^{Hom_k(E, L)}` is bijective. -/
theorem bijective_evalEmbeddingsBase [FiniteDimensional k E]
    (h : Fintype.card (E →ₐ[k] L) = finrank k E) :
    Function.Bijective (evalEmbeddingsBase k E L) := by
  have hs := LinearMap.range_eq_top.1 (range_evalEmbeddingsBase (k := k) (E := E) (L := L))
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hs, hs⟩
  rw [finrank_baseChange, finrank_fintype_fun_eq_card, h]

/-- If `E` has `[E : k]` embeddings in `L`, then `E ⊗ R = ∏_σ R` for every commutative
`L`-algebra `R`. -/
theorem bijective_evalEmbeddings [FiniteDimensional k E]
    (h : Fintype.card (E →ₐ[k] L) = finrank k E) (R : Type*) [CommRing R] [Algebra k R]
    [Algebra L R] [IsScalarTower k L R] : Function.Bijective (evalEmbeddings k E L R) := by
  classical
  let e : E ⊗[k] R ≃+ ((E →ₐ[k] L) → R) :=
    (TensorProduct.comm k E R).toAddEquiv.trans <|
      (AlgebraTensorModule.cancelBaseChange k L L R E).symm.toAddEquiv.trans <|
        (LinearEquiv.lTensor R (LinearEquiv.ofBijective _
          (bijective_evalEmbeddingsBase h))).toAddEquiv.trans
          (TensorProduct.piScalarRight L L R (E →ₐ[k] L)).toAddEquiv
  have he : ⇑(evalEmbeddings k E L R) = e := by
    funext y
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul x r =>
      funext σ
      simp [e, evalEmbeddingsBase_tmul, Algebra.smul_def]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [he]
  exact e.bijective

end Split

section TotallyReal

variable (F : Type*) [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A totally real number field `F` has `[F : ℚ]` real embeddings. -/
theorem card_realEmbeddings : Fintype.card (F →ₐ[ℚ] ℝ) = finrank ℚ F := by
  rw [← NumberField.Embeddings.card F ℂ]
  refine Fintype.card_congr
    { toFun := fun v => Complex.ofRealHom.comp v
      invFun := fun φ => (NumberField.IsTotallyReal.complexEmbedding_isReal φ).embedding.toRatAlgHom
      left_inv := fun v => ?_
      right_inv := fun φ => ?_ }
  · ext x
    apply Complex.ofReal_injective
    simp
  · ext x
    simp

/-- For a totally real number field `F` and a commutative `ℝ`-algebra `R`, `F ⊗ R` is the product
of copies of `R` over the real places: `x ⊗ r ↦ (v(x) r)ᵥ`. -/
noncomputable def realPlaces (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℝ R] :
    F ⊗[ℚ] R ≃ₐ[ℚ] ((F →+* ℝ) → R) :=
  (AlgEquiv.ofBijective (evalEmbeddings ℚ F ℝ R)
    (bijective_evalEmbeddings (card_realEmbeddings F) R)).trans
    (AlgEquiv.piCongrLeft' ℚ (fun _ => R) (RingHom.equivRatAlgHom F ℝ).symm)

/-- `realPlaces` on a pure tensor. -/
@[simp]
theorem realPlaces_tmul (R : Type*) [CommRing R] [Algebra ℚ R] [Algebra ℝ R] (x : F) (r : R)
    (v : F →+* ℝ) : realPlaces F R (x ⊗ₜ r) v = algebraMap ℝ R (v x) * r := by
  simp [realPlaces]

end TotallyReal

end ComplementaryLemmas.ShimuraClassical
