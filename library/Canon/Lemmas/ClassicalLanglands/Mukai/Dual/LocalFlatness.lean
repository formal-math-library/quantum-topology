import Canon.Lemmas.ClassicalLanglands.Coherent.Flatness.LocalCriterion
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent

/-!
# Local flatness and flat local epimorphisms

Let `C → O` be a map of Noetherian rings, `C` local, with the maximal ideal of `C` in the radical
of `O`, and `F` a finite `O`-module flat over `C`. The quotient of `F` by an `O`-submodule `K` is
flat over `C` as soon as `K ∩ m F = m K` for the maximal ideal `m`: this is the local criterion of
flatness. A flat local epimorphism of local rings is bijective. For a family of line bundles the
two together say that the parameters lift uniquely to the dual abelian variety.

## Main results

* `ClassicalLanglands.Flatness.flat_quotient_of_inter_maximalIdeal_le`.
* `ClassicalLanglands.Flatness.bijective_algebraMap_of_tmul_one_eq`.
-/

namespace ClassicalLanglands.Flatness

open IsLocalRing Submodule TensorProduct

/-- In a flat module the elements sent by `a` into `J F` lie in `(J : a) F`. -/
theorem mem_smul_top_of_smul_mem_smul_top {C F : Type*} [CommRing C] [AddCommGroup F] [Module C F]
    [Module.Flat C F] {J I : Ideal C} {a : C} (hI : ∀ c, c ∈ I ↔ c * a ∈ J) {y : F}
    (hy : a • y ∈ J • (⊤ : Submodule C F)) : y ∈ I • (⊤ : Submodule C F) := by
  let φ : (C ⧸ I) →ₗ[C] C ⧸ J := I.liftQ ((LinearMap.toSpanSingleton C _ (Ideal.Quotient.mk J a)))
    fun c hc => by
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
      exact (hI c).1 hc
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot _ _ _ fun c hc => (hI c).2 ?_
    rwa [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Algebra.smul_def,
      Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hc
  rw [← Submodule.Quotient.mk_eq_zero]
  refine (TensorProduct.quotTensorEquivQuotSMul F I).symm.injective ?_
  rw [map_zero, TensorProduct.quotTensorEquivQuotSMul_symm_mk]
  refine Module.Flat.rTensor_preserves_injective_linearMap φ hφ ?_
  rw [map_zero, LinearMap.rTensor_tmul, show φ 1 = a • (1 : C ⧸ J) by
    change φ (Ideal.Quotient.mk I 1) = _
    rw [show φ (Ideal.Quotient.mk I 1) = (1 : C) • Ideal.Quotient.mk J a from rfl, one_smul,
      Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq],
    ← TensorProduct.smul_tmul' a (1 : C ⧸ J) y, ← TensorProduct.tmul_smul]
  refine (TensorProduct.quotTensorEquivQuotSMul F J).injective ?_
  rw [map_zero, show (1 : C ⧸ J) = Ideal.Quotient.mk J 1 from rfl, TensorProduct.quotTensorEquivQuotSMul_mk_tmul,
    one_smul]
  exact (Submodule.Quotient.mk_eq_zero _).2 hy

variable {C : Type*} [CommRing C] [IsNoetherianRing C] [IsLocalRing C] {F : Type*}
  [AddCommGroup F] [Module C F] [Module.Flat C F]

/-- The criterion at the maximal ideal gives it at the ideals containing a power of it. -/
theorem mem_smul_of_pow_le {K : Submodule C F}
    (h : ∀ x ∈ K, x ∈ maximalIdeal C • (⊤ : Submodule C F) → x ∈ maximalIdeal C • K)
    (n : ℕ) (J : Ideal C) (hJ : maximalIdeal C ^ n ≤ J) {x : F} (hx : x ∈ K)
    (hxJ : x ∈ J • (⊤ : Submodule C F)) : x ∈ J • K := by
  classical
  induction J using WellFoundedGT.induction generalizing x with
  | _ J ih =>
    rcases eq_or_ne J ⊤ with rfl | hJtop
    · simpa using hx
    obtain ⟨N, hN, hmin⟩ : ∃ N, maximalIdeal C ^ N ≤ J ∧ ∀ N' < N, ¬maximalIdeal C ^ N' ≤ J :=
      ⟨Nat.find ⟨n, hJ⟩, Nat.find_spec (⟨n, hJ⟩ : ∃ N, maximalIdeal C ^ N ≤ J),
        fun N' hN' => Nat.find_min _ hN'⟩
    obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := N) fun h0 => hJtop <| by
      subst h0
      simpa using hN
    obtain ⟨a, haN, haJ⟩ := SetLike.not_le_iff_exists.1 (hmin N N.lt_succ_self)
    have hma : ∀ c, c ∈ maximalIdeal C ↔ c * a ∈ J := fun c =>
      ⟨fun hc => hN (by rw [pow_succ']; exact Ideal.mul_mem_mul hc haN), fun hc hu =>
        haJ ((Ideal.unit_mul_mem_iff_mem _ hu).1 hc)⟩
    have hlt : J < J ⊔ Ideal.span {a} :=
      lt_of_le_of_ne le_sup_left fun e => haJ (e ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
    have h1 := ih _ hlt (hJ.trans le_sup_left) hx (smul_mono_left le_sup_left hxJ)
    rw [sup_smul] at h1
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.1 h1
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ K, a • y = q := by
      refine Submodule.smul_induction_on hq (fun r hr z hz => ?_) fun u v hu hv => ?_
      · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hr
        exact ⟨c • z, K.smul_mem c hz, by rw [smul_smul, mul_comm]⟩
      · obtain ⟨y, hy, rfl⟩ := hu
        obtain ⟨y', hy', rfl⟩ := hv
        exact ⟨y + y', add_mem hy hy', smul_add _ _ _⟩
    have hay : a • y ∈ J • (⊤ : Submodule C F) := by
      simpa using sub_mem hxJ ((smul_mono_right J le_top : J • K ≤ J • ⊤) hp)
    refine add_mem hp ?_
    have hy' := h y hy (mem_smul_top_of_smul_mem_smul_top hma hay)
    have := Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton a)) hy'
    rw [← Submodule.mul_smul] at this
    have hle : (Ideal.span {a} : Ideal C) * maximalIdeal C ≤ J :=
      Ideal.mul_le.2 fun r hr c hc => by
        obtain ⟨r', rfl⟩ := Ideal.mem_span_singleton'.1 hr
        rw [mul_assoc, mul_comm a c]
        exact J.mul_mem_left r' ((hma c).1 hc)
    exact smul_mono_left hle this

variable {O : Type*} [CommRing O] [IsNoetherianRing O] [Algebra C O] [Module O F]
  [IsScalarTower C O F] [Module.Finite O F]

/-- **The local criterion of flatness** for a submodule: `K ∩ m F = m K` suffices. -/
theorem flat_quotient_of_inter_maximalIdeal_le
    (hle : (maximalIdeal C).map (algebraMap C O) ≤ (⊥ : Ideal O).jacobson) (K : Submodule O F)
    (h : ∀ x ∈ K, x ∈ maximalIdeal C • (⊤ : Submodule C F) →
      x ∈ maximalIdeal C • K.restrictScalars C) :
    Module.Flat C (F ⧸ K) := by
  have := flat_quotient_of_inter_le (K := K.restrictScalars C) fun J x hx hxJ => ?_
  · exact Module.Flat.of_linearEquiv (Submodule.Quotient.restrictScalarsEquiv C K).symm
  let K₁ : Submodule O F := J.map (algebraMap C O) • K
  have hK₁ : ∀ (I : Ideal C) (z : F), z ∈ I • K.restrictScalars C ↔
      z ∈ I.map (algebraMap C O) • K := fun I z => by
    rw [← Ideal.smul_restrictScalars, Submodule.restrictScalars_mem]
  rw [hK₁]
  have hmem : ∀ n : ℕ, x ∈ K₁ ⊔ (maximalIdeal C).map (algebraMap C O) ^ n • (⊤ : Submodule O F) :=
    fun n => by
      have h1 := mem_smul_of_pow_le (K := K.restrictScalars C)
        (fun y hy => h y ((Submodule.restrictScalars_mem C K y).1 hy)) n
        (J ⊔ maximalIdeal C ^ n) le_sup_right hx
        (smul_mono_left le_sup_left hxJ)
      rw [sup_smul] at h1
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_sup.1 h1
      rw [hK₁] at hp hq
      rw [Ideal.map_pow] at hq
      exact add_mem (mem_sup_left hp) (mem_sup_right ((smul_mono_right _ le_top :
        (maximalIdeal C).map (algebraMap C O) ^ n • K ≤ _) hq))
  have hzero : K₁.mkQ x ∈ (⊥ : Submodule O (F ⧸ K₁)) := by
    rw [← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := F ⧸ K₁) _ hle, Submodule.mem_iInf]
    intro n
    obtain ⟨p, hp, q, hq, e⟩ := mem_sup.1 (hmem n)
    rw [← e, map_add, (Submodule.Quotient.mk_eq_zero K₁).2 hp |> (show K₁.mkQ p = 0 from ·),
      zero_add]
    have := Submodule.mem_map_of_mem (f := K₁.mkQ) hq
    rw [Submodule.map_smul''] at this
    exact (smul_mono_right _ le_top : _ • Submodule.map K₁.mkQ ⊤ ≤ _) this
  exact (Submodule.Quotient.mk_eq_zero K₁).1 ((Submodule.mem_bot O).1 hzero)

omit [IsNoetherianRing C] in
/-- A flat local map of local rings along which the two maps to the tensor square agree is
bijective. -/
theorem bijective_algebraMap_of_tmul_one_eq {D : Type*} [CommRing D] [IsLocalRing D] [Algebra C D]
    [IsLocalHom (algebraMap C D)] [Module.Flat C D]
    (h : ∀ d : D, (d ⊗ₜ[C] (1 : D)) = 1 ⊗ₜ d) : Function.Bijective (algebraMap C D) := by
  have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := C) (B := D)
  refine Module.FaithfullyFlat.bijective_of_tensorProduct (S := D) ⟨fun a b e => ?_, fun z => ?_⟩
  · have e' := congrArg (Algebra.TensorProduct.lmul' C (S := D)) e
    simpa [Algebra.TensorProduct.algebraMap_apply] using e'
  · induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul a b =>
      refine ⟨a * b, ?_⟩
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
        show (a * b) ⊗ₜ[C] (1 : D) = (a ⊗ₜ[C] (1 : D)) * (b ⊗ₜ[C] (1 : D)) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one], h b,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add u v hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨a + b, map_add _ _ _⟩

end ClassicalLanglands.Flatness
