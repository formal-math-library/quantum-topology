import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Constants
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Degree
import Canon.Lemmas.ClassicalLanglands.Picard.OneCurve.Rescale
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.ClassGroup
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.CechBaseChange
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Euler characteristics of classes of bundles

Over a field the Euler characteristic only depends on the class, is invariant under extension of
the field, and is additive in tensor products: tensoring the inclusion given by a section does
not change the cokernels.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.BundleClass.euler`, `euler_mul`, `euler_baseChange`.
* `ClassicalLanglands.Picard.TwoChartCurve.Bundle.h1_trivial`: the genus does not depend on the
  field.
-/

open scoped TensorProduct

universe u

namespace ClassicalLanglands.Picard

/-- A non-zero map from the ring to an invertible module keeps the dimension of its cokernel
after tensoring with an invertible module. -/
theorem finrank_quotient_range_lTensor {K B M N : Type u} [Field K] [CommRing B] [IsDomain B]
    [Algebra K B] [AddCommGroup M] [Module B M] [Module K M] [IsScalarTower K B M]
    [Module.Invertible B M] [AddCommGroup N] [Module B N] [Module K N] [IsScalarTower K B N]
    [Module.Invertible B N] (g : B →ₗ[B] M) (hg : g 1 ≠ 0)
    (hfin : ∀ a : B, a ≠ 0 → Module.Finite K (B ⧸ Ideal.span {a})) :
    Module.finrank K (M ⧸ (LinearMap.range g).restrictScalars K) =
      Module.finrank K ((N ⊗[B] M) ⧸ (LinearMap.range (g.lTensor N)).restrictScalars K) := by
  set I := LinearMap.range (Module.Dual.eval B M (g 1))
  have hr : LinearMap.range g = I • ⊤ := by
    rw [range_eval_smul_top]
    refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨1, rfl⟩)
    rintro _ ⟨b, rfl⟩
    exact Submodule.mem_span_singleton.2 ⟨b, by rw [← map_smul, smul_eq_mul, mul_one]⟩
  obtain ⟨φ, hφ⟩ := exists_dual_apply_ne_zero (B := B) hg
  have : Module.Finite K (B ⧸ Ideal.span {φ (g 1)}) := hfin _ hφ
  have hle : Ideal.span {φ (g 1)} ≤ I := (Ideal.span_singleton_le_iff_mem I).2 ⟨φ, rfl⟩
  have : Module.Finite K (B ⧸ I) := Module.Finite.of_surjective
    (Ideal.Quotient.factorₐ K hle).toLinearMap
    (Ideal.Quotient.factor_surjective hle)
  rw [range_lTensor_of_range_eq hr, hr, finrank_quotient_smul_top, finrank_quotient_smul_top]

namespace TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {K : Type u} [Field K] [Algebra k K]

namespace Bundle

variable {L L' : C.Bundle K}

/-- The morphism of an isomorphism of bundles is bijective. -/
theorem Iso.isIso_toHom (e : Iso L L') : e.toHom.IsIso :=
  ⟨e.equiv.bijective, e.equiv₀.bijective, e.equiv₁.bijective⟩

section BaseChange

variable (K' : Type u) [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']

/-- The dimension of the space of sections does not change under extension of the field. -/
theorem h0_baseChange (L : C.Bundle K) : (L.baseChange K').h0 = L.h0 := by
  have hmap : (LinearMap.ker (L.cech.baseChange K')).map (L.baseChangeProd K').toLinearMap =
      LinearMap.ker (L.baseChange K').cech := by
    ext y
    obtain ⟨z, rfl⟩ := (L.baseChangeProd K').surjective y
    simp [cech_baseChange]
  rw [h0, h0, ← ((L.baseChangeProd K').submoduleMap (LinearMap.ker (L.cech.baseChange K'))).trans
    (LinearEquiv.ofEq _ _ hmap) |>.finrank_eq]
  exact ((LinearMap.tensorKerEquiv K' K' L.cech).finrank_eq).symm.trans Module.finrank_baseChange

/-- The dimension of the first cohomology does not change under extension of the field. -/
theorem h1_baseChange (L : C.Bundle K) : (L.baseChange K').h1 = L.h1 := by
  have hrange : (LinearMap.range ((TensorProduct.AlgebraTensorModule.lTensor K' K')
      ((LinearMap.range L.cech).subtype.restrictScalars K))).map
        (L.baseChangeEquiv K').toLinearMap = LinearMap.range (L.baseChange K').cech := by
    have hcomp : (TensorProduct.AlgebraTensorModule.lTensor K' K')
        ((LinearMap.range L.cech).subtype.restrictScalars K) ∘ₗ
          L.cech.rangeRestrict.baseChange K' = L.cech.baseChange K' :=
      LinearMap.ext fun z ↦ by
        induction z using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => rw [map_add, hx, hy, map_add]
        | tmul s p => rfl
    have hsurj : Function.Surjective (L.cech.rangeRestrict.baseChange K') :=
      LinearMap.lTensor_surjective K' L.cech.surjective_rangeRestrict
    ext y
    obtain ⟨z, rfl⟩ := (L.baseChangeEquiv K').surjective y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe,
      (L.baseChangeEquiv K').injective.eq_iff, exists_eq_right]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩
    · obtain ⟨v, rfl⟩ := hsurj w
      exact ⟨L.baseChangeProd K' v, by
        rw [cech_baseChange, ← hcomp, LinearMap.comp_apply, hw]⟩
    · obtain ⟨v, rfl⟩ := (L.baseChangeProd K').surjective p
      rw [cech_baseChange, ← hcomp, (L.baseChangeEquiv K').injective.eq_iff] at hp
      exact ⟨_, hp⟩
  rw [h1, h1, ← (Submodule.Quotient.equiv _ _ (L.baseChangeEquiv K') hrange).finrank_eq,
    ← (TensorProduct.AlgebraTensorModule.tensorQuotientEquiv K' K K'
      (LinearMap.range L.cech)).finrank_eq, Module.finrank_baseChange]

/-- The Euler characteristic does not change under extension of the field. -/
theorem euler_baseChange (L : C.Bundle K) : (L.baseChange K').euler = L.euler := by
  rw [euler_eq, euler_eq, h0_baseChange, h1_baseChange]

end BaseChange

variable [IsAlgClosed k]

variable (C K) in
/-- The genus does not depend on the field. -/
theorem h1_trivial : (trivial C K).h1 = (trivial C k).h1 := by
  rw [(trivialBaseChange C k K).isIso_toHom.h1_eq, h1_baseChange]

variable (C K) in
/-- The Euler characteristic of the structure bundle does not depend on the field. -/
theorem euler_trivial : (trivial C K).euler = 1 - (trivial C k).h1 := by
  rw [euler_eq, h0_trivial, h1_trivial]
  rfl

/-- Tensoring by a bundle the inclusion given by a section shows additivity of the Euler
characteristic. -/
theorem euler_tensor_of_h0_ne_zero (N : C.Bundle K) {L : C.Bundle K} (h : L.h0 ≠ 0) :
    (N.tensor L).euler + (trivial C K).euler = N.euler + L.euler := by
  have := C.isDomain (K := K)
  have := C.isDomain₀ (K := K)
  have := C.isDomain₁ (K := K)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt sections_eq_bot_iff.1 h)
  obtain ⟨f, hf⟩ := exists_hom_trivial hy
  have hmap : ∀ b : K ⊗[k] C.A, f.map b = b • y := fun b ↦ by
    rw [← hf]
    exact (congrArg f.map (mul_one b).symm).trans (f.map.map_smul b (1 : K ⊗[k] C.A))
  have hinj : Function.Injective f.map := (injective_iff_map_eq_zero f.map).2 fun b hb ↦ by
    by_contra hb0
    exact hy0 (eq_zero_of_smul_eq_zero hb0 ((hmap b).symm.trans hb))
  have hinj' : Function.Injective (f.lTensor N).map :=
    Module.Flat.lTensor_preserves_injective_linearMap f.map hinj
  have := f.finite_coker_map hinj
  have := f.finite_coker_map₀ hinj
  have := f.finite_coker_map₁ hinj
  have := (f.lTensor N).finite_coker_map hinj'
  have := (f.lTensor N).finite_coker_map₀ hinj'
  have := (f.lTensor N).finite_coker_map₁ hinj'
  have e₁ := euler_eq_add (trivial C K) L f hinj
  have e₂ := euler_eq_add (N.tensor (trivial C K)) (N.tensor L) (f.lTensor N) hinj'
  have d : Module.finrank K (L.M ⧸ LinearMap.range (f.map.restrictScalars K)) =
      Module.finrank K ((N.tensor L).M ⧸ LinearMap.range ((f.lTensor N).map.restrictScalars K)) :=
    finrank_quotient_range_lTensor (N := N.M) f.map (hf ▸ hy0) fun a ha ↦ C.finite_quotient ha
  have d₀ : Module.finrank K (L.M₀ ⧸ LinearMap.range (f.map₀.restrictScalars K)) =
      Module.finrank K ((N.tensor L).M₀ ⧸
        LinearMap.range ((f.lTensor N).map₀.restrictScalars K)) :=
    finrank_quotient_range_lTensor (N := N.M₀) f.map₀ (fun h0 ↦ hy0 (by
      rw [← hf, ← map_one (C.res₀ K)]
      exact (f.map_ι₀ (1 : K ⊗[k] C.A₀)).trans ((congrArg L.ι₀ h0).trans (map_zero _))))
      fun a ha ↦ C.finite_quotient₀ ha
  have d₁ : Module.finrank K (L.M₁ ⧸ LinearMap.range (f.map₁.restrictScalars K)) =
      Module.finrank K ((N.tensor L).M₁ ⧸
        LinearMap.range ((f.lTensor N).map₁.restrictScalars K)) :=
    finrank_quotient_range_lTensor (N := N.M₁) f.map₁ (fun h0 ↦ hy0 (by
      rw [← hf, ← map_one (C.res₁ K)]
      exact (f.map_ι₁ (1 : K ⊗[k] C.A₁)).trans ((congrArg L.ι₁ h0).trans (map_zero _))))
      fun a ha ↦ C.finite_quotient₁ ha
  have := N.isIso_rid.euler_eq
  omega

/-- The Euler characteristic is additive in tensor products. -/
theorem euler_tensor (N L : C.Bundle K) :
    (N.tensor L).euler + (trivial C K).euler = N.euler + L.euler := by
  have := C.infinite_point
  have key : ∀ (E : List (C.A →ₐ[k] k)) (L : C.Bundle K),
      (N.tensor (L.addPoints E)).euler = (N.tensor L).euler + E.length := fun E ↦ by
    induction E with
    | nil => simp [addPoints]
    | cons e E ih =>
      intro L
      rw [addPoints, ih, ((L.isTwist_addHom e).lTensor N).euler_eq, List.length_cons]
      push_cast
      ring
  let E : List (C.A →ₐ[k] k) := List.replicate (L.euler.natAbs + 1) (Classical.arbitrary _)
  have hE := L.euler_addPoints E
  have := key E L
  have hlen : E.length = L.euler.natAbs + 1 := List.length_replicate
  have := euler_tensor_of_h0_ne_zero N (L := L.addPoints E) fun h ↦ by
    have := (L.addPoints E).euler_eq
    omega
  omega

end Bundle

namespace BundleClass

variable [IsAlgClosed k]

/-- The Euler characteristic of a class. -/
noncomputable def euler : C.BundleClass K → ℤ :=
  Quotient.lift Bundle.euler fun _ _ ⟨e⟩ ↦ e.isIso_toHom.euler_eq.symm

/-- The Euler characteristic of the class of a bundle. -/
theorem euler_mk (L : C.Bundle K) : (mk L).euler = L.euler :=
  rfl

/-- The Euler characteristic of the class of the structure bundle. -/
theorem euler_one : (1 : C.BundleClass K).euler = (Bundle.trivial C K).euler :=
  rfl

/-- The Euler characteristic is additive. -/
theorem euler_mul (a b : C.BundleClass K) :
    (a * b).euler = a.euler + b.euler - (1 : C.BundleClass K).euler := by
  obtain ⟨N, rfl⟩ := mk_surjective a
  obtain ⟨L, rfl⟩ := mk_surjective b
  rw [← mk_tensor, euler_mk, euler_mk, euler_mk, euler_one]
  have := Bundle.euler_tensor N L
  omega

/-- The Euler characteristic does not change under extension of the field. -/
theorem euler_baseChange (K' : Type u) [Field K'] [Algebra k K'] [Algebra K K']
    [IsScalarTower k K K'] (a : C.BundleClass K) : (baseChange K' a).euler = a.euler := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  exact L.euler_baseChange K'

end BundleClass

end TwoChartCurve

end ClassicalLanglands.Picard
