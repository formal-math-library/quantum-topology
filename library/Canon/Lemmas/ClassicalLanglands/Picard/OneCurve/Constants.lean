import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Sections

/-!
# The functions regular on both charts are the constants

The functions on the overlap coming from both charts form a finite dimensional algebra without
zero divisors, so they are the constants when the ground field is algebraically closed; over an
extension field the same follows coefficientwise.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.h0_trivial`.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] [IsAlgClosed k] (C : TwoChartCurve k)

/-- A function coming from both charts is constant. -/
theorem mem_range_algebraMap_of_mem_range {a : C.A} (h₀ : a ∈ C.i₀.range) (h₁ : a ∈ C.i₁.range) :
    a ∈ Set.range (algebraMap k C.A) := by
  let S : Subalgebra k C.A := C.i₀.range ⊓ C.i₁.range
  let e : S →ₗ[k] (Bundle.trivial C k).sections :=
    (((TensorProduct.lid k C.A).symm : C.A ≃ₗ[k] k ⊗[k] C.A).toLinearMap.comp
      S.val.toLinearMap).codRestrict (Bundle.trivial C k).sections fun x ↦ by
        obtain ⟨⟨b, hb⟩, c, hc⟩ := x.2
        refine ⟨⟨((1 : k) ⊗ₜ[k] b : k ⊗[k] C.A₀), ?_⟩, ((1 : k) ⊗ₜ[k] c : k ⊗[k] C.A₁), ?_⟩
        · change C.res₀ k (1 ⊗ₜ b) = (1 : k) ⊗ₜ[k] (x : C.A)
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
          exact congrArg _ hb
        · change C.res₁ k (1 ⊗ₜ c) = (1 : k) ⊗ₜ[k] (x : C.A)
          simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq]
          exact congrArg _ hc
  have := (Bundle.trivial C k).finite_sections
  have : Module.Finite k S := Module.Finite.of_injective e fun x y h ↦
    Subtype.ext ((TensorProduct.lid k C.A).symm.injective (congrArg Subtype.val h))
  obtain ⟨r, hr⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := S)).2
    ⟨a, h₀, h₁⟩
  exact ⟨r, congrArg Subtype.val hr⟩

namespace Bundle

variable {C} {K : Type u} [Field K] [Algebra k K]

/-- A section of the structure bundle over a field is a constant. -/
theorem sections_trivial_le :
    (trivial C K).sections ≤ Submodule.span K {(1 : K ⊗[k] C.A)} := by
  classical
  suffices h : ∀ x : K ⊗[k] C.A, x ∈ (trivial C K).sections →
      x ∈ Submodule.span K {(1 : K ⊗[k] C.A)} from h
  rintro x ⟨⟨(p : K ⊗[k] C.A₀), hp⟩, (q : K ⊗[k] C.A₁), hq⟩
  replace hp : C.res₀ K p = x := hp
  replace hq : C.res₁ K q = x := hq
  let β := Module.Free.chooseBasis k K
  have key : ∀ {B : Type u} [CommRing B] [Algebra k B] (f : B →ₐ[k] C.A) (z : K ⊗[k] B) i,
      TensorProduct.equivFinsuppOfBasisLeft β
          (Algebra.TensorProduct.map (AlgHom.id K K) f z) i =
        f (TensorProduct.equivFinsuppOfBasisLeft β z i) := fun f z i ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' hz hz' => simp [hz, hz']
    | tmul c b => simp
  have hmem : ∀ i, TensorProduct.equivFinsuppOfBasisLeft β x i ∈ Set.range (algebraMap k C.A) :=
    fun i ↦ C.mem_range_algebraMap_of_mem_range ⟨_, (key C.i₀ p i).symm.trans (by rw [← hp])⟩
      ⟨_, (key C.i₁ q i).symm.trans (by rw [← hq])⟩
  rw [← (TensorProduct.equivFinsuppOfBasisLeft β).symm_apply_apply x,
    TensorProduct.equivFinsuppOfBasisLeft_symm_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨r, hr⟩ := hmem i
  refine Submodule.mem_span_singleton.2 ⟨r • β i, ?_⟩
  change (r • β i) • ((1 : K) ⊗ₜ[k] (1 : C.A)) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul,
    ← Algebra.algebraMap_eq_smul_one, hr]

/-- The structure bundle over a field has one section. -/
theorem h0_trivial : (trivial C K).h0 = 1 := by
  have := C.isDomain (K := K)
  have h : (trivial C K).sections = Submodule.span K {(1 : K ⊗[k] C.A)} :=
    le_antisymm sections_trivial_le ((Submodule.span_singleton_le_iff_mem _ _).2
      ⟨⟨(1 : K ⊗[k] C.A₀), map_one (C.res₀ K)⟩, (1 : K ⊗[k] C.A₁), map_one (C.res₁ K)⟩)
  rw [h0_eq, h]
  exact finrank_span_singleton (K := K) (one_ne_zero (α := K ⊗[k] C.A))

end Bundle

end ClassicalLanglands.Picard.TwoChartCurve
