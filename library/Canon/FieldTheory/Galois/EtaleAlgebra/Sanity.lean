import Canon.FieldTheory.Galois.EtaleAlgebra
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Etale.Field

open scoped TensorProduct

universe u

namespace Algebra.Sanity

section Etale

variable (k L : Type*) [Field k] [Field L] [Algebra k L]

/-- A finite field extension `L/k` is étale over `k` if and only if it is separable; so a
finite separable extension is étale and a finite inseparable one is not.
Catalogue: nt-def-tale-algebra-2. -/
theorem etale_iff_isSeparable [FiniteDimensional k L] :
    Algebra.Etale k L ↔ Algebra.IsSeparable k L := by
  constructor
  · intro _
    exact (Algebra.FormallyEtale.iff_isSeparable k L).mp inferInstance
  · intro _
    exact ⟨Algebra.FormallyEtale.of_isSeparable k L,
      Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end Etale

section Split

variable (k : Type*) [Field k]

/-- Degenerate case: the zero algebra `k⁰`, the étale algebra of the empty `G_k`-set, is split.
Catalogue: nt-def-split-algebra. -/
theorem isFiniteSplit_zero : Algebra.IsFiniteSplit k (Fin 0 → k) :=
  ⟨0, ⟨AlgEquiv.refl⟩⟩

/-- Agreement: the field `k` itself is a split `k`-algebra (`n = 1`).
Catalogue: nt-def-split-algebra. -/
theorem isFiniteSplit_self : Algebra.IsFiniteSplit k k :=
  ⟨1, ⟨(AlgEquiv.funUnique k (Fin 1) k).symm⟩⟩

/-- Non-instance: `ℂ` is not a split `ℝ`-algebra, although it is isomorphic to `ℝ²` as an
`ℝ`-vector space (a square root of `-1` has no image in any `ℝⁿ`).
Catalogue: nt-def-split-algebra. -/
theorem not_isFiniteSplit_complex : ¬ Algebra.IsFiniteSplit ℝ ℂ := by
  rintro ⟨n, ⟨e⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : e 1 = e 0 := Subsingleton.elim _ _
    exact one_ne_zero (e.injective h)
  · have h : e Complex.I * e Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    have h0 := congrFun h ⟨0, hn⟩
    simp only [Pi.mul_apply, Pi.neg_apply, Pi.one_apply] at h0
    linarith [mul_self_nonneg (e Complex.I ⟨0, hn⟩)]

end Split

section GaloisTestB

variable (k L : Type u) [Field k] [Field L] [Algebra k L] [FiniteDimensional k L] [IsGalois k L]

/-- The map `L ⊗_k L → ∏_{σ ∈ Gal(L/k)} L`, `ω ⊗ x ↦ (ω σ(x))_σ`. -/
noncomputable def galoisSplitting : L ⊗[k] L →ₐ[L] ((L ≃ₐ[k] L) → L) :=
  Algebra.TensorProduct.lift (Algebra.ofId L ((L ≃ₐ[k] L) → L))
    (AlgHom.pi fun σ : L ≃ₐ[k] L ↦ (σ : L →ₐ[k] L)) fun _ _ ↦ Commute.all _ _

omit [FiniteDimensional k L] [IsGalois k L] in
/-- `galoisSplitting` sends `a ⊗ x` to `σ ↦ a * σ x`. -/
theorem galoisSplitting_tmul (a x : L) (σ : L ≃ₐ[k] L) :
    galoisSplitting k L (a ⊗ₜ x) σ = a * σ x := by
  simp only [galoisSplitting, TensorProduct.lift_tmul, ofId_apply, Pi.mul_apply,
    Pi.algebraMap_apply, algebraMap_self, RingHom.id_apply, AlgHom.pi_apply, AlgEquiv.coe_toAlgHom]

omit [IsGalois k L] in
/-- `galoisSplitting` is surjective, by Dedekind's independence of characters. -/
theorem galoisSplitting_surjective : Function.Surjective (galoisSplitting k L) := by
  classical
  by_contra hns
  have hlt : LinearMap.range (galoisSplitting k L).toLinearMap < ⊤ := by
    rw [lt_top_iff_ne_top, Ne, LinearMap.range_eq_top]
    exact hns
  obtain ⟨f, hf0, hle⟩ :=
    (LinearMap.range (galoisSplitting k L).toLinearMap).exists_le_ker_of_lt_top hlt
  apply hf0
  let c : (L ≃ₐ[k] L) → L := fun σ ↦ f fun τ ↦ if σ = τ then 1 else 0
  have hsum : ∑ σ, c σ • ((σ : L →ₐ[k] L).toLinearMap) = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    have hx := hle (LinearMap.mem_range_self (galoisSplitting k L).toLinearMap ((1 : L) ⊗ₜ[k] x))
    rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ] at hx
    simp only [AlgHom.toLinearMap_apply, galoisSplitting_tmul, one_mul, smul_eq_mul] at hx
    rw [LinearMap.zero_apply, ← hx, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, smul_eq_mul, mul_comm]
    rfl
  have hli : LinearIndependent L fun σ : L ≃ₐ[k] L ↦ ((σ : L →ₐ[k] L).toLinearMap) :=
    (linearIndependent_toLinearMap k L L).comp (fun σ : L ≃ₐ[k] L ↦ (σ : L →ₐ[k] L))
      AlgEquiv.coe_toAlgHom_injective
  have hc : ∀ σ, c σ = 0 := Fintype.linearIndependent_iff.mp hli c hsum
  refine LinearMap.ext fun w ↦ ?_
  rw [LinearMap.pi_apply_eq_sum_univ, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun σ _ ↦ by rw [show f _ = c σ from rfl, hc σ, smul_zero]

/-- `galoisSplitting` is bijective, by surjectivity and a dimension count. -/
theorem galoisSplitting_bijective : Function.Bijective (galoisSplitting k L) := by
  classical
  refine ⟨?_, galoisSplitting_surjective k L⟩
  have hrank : Module.finrank L (L ⊗[k] L) = Module.finrank L ((L ≃ₐ[k] L) → L) := by
    rw [Module.finrank_baseChange, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank
    (f := (galoisSplitting k L).toLinearMap)).mpr (galoisSplitting_surjective k L)

/-- A finite Galois extension `L/k`, with its Galois group `Gal(L/k)` acting, is a Galois
étale `k`-algebra with Galois group `Gal(L/k)`; here split already by `Ω = L`.
Catalogue: nt-def-galois-tale-algebra. -/
theorem isGaloisEtale_of_isGalois :
    Algebra.IsGaloisEtale k L (L ≃ₐ[k] L) (MonoidHom.id _) := by
  refine ⟨(etale_iff_isSeparable k L).mpr inferInstance, L, inferInstance, inferInstance,
    AlgEquiv.ofBijective (galoisSplitting k L) (galoisSplitting_bijective k L), fun g x ↦ ?_⟩
  funext h
  induction x using TensorProduct.induction_on with
  | zero => simp only [MonoidHom.id_apply, map_zero, Pi.zero_apply]
  | tmul a b =>
    simp only [MonoidHom.id_apply, TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
      AlgEquiv.coe_toAlgHom, AlgEquiv.coe_ofBijective, galoisSplitting_tmul, AlgEquiv.mul_apply]
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply] at hx hy ⊢
    rw [hx, hy]

end GaloisTestB

section GaloisNonInstance

variable (k : Type u) [Field k]

/-- Non-instance: the group of order 2 acting trivially on `k × k` does not make it a Galois étale
algebra (although `Ω ⊗_k (k × k) ≅ Ω²` as `Ω`-algebras): equivariance fails, since right
translation on `Ω²` is not trivial.
Catalogue: nt-def-galois-tale-algebra. -/
theorem not_isGaloisEtale_trivial_action :
    ¬ Algebra.IsGaloisEtale k (k × k) (Multiplicative (ZMod 2)) 1 := by
  rintro ⟨-, Ω, _, _, e, he⟩
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  have hid : ∀ x : Ω ⊗[k] (k × k), Algebra.TensorProduct.map (AlgHom.id Ω Ω)
      (((1 : Multiplicative (ZMod 2) →* (k × k) ≃ₐ[k] (k × k)) g : (k × k) →ₐ[k] (k × k))) x =
        x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp only [MonoidHom.one_apply, map_zero]
    | tmul a b =>
      simp only [MonoidHom.one_apply, TensorProduct.map_tmul, AlgHom.coe_id, id_eq,
        AlgEquiv.coe_toAlgHom, AlgEquiv.one_apply]
    | add x y hx hy => rw [map_add, hx, hy]
  have h := congrFun (he g (e.symm (Pi.single 1 1))) 1
  rw [hid, AlgEquiv.apply_symm_apply, one_mul] at h
  simp only [Pi.single_eq_same, ne_eq, hg, not_false_eq_true, Pi.single_eq_of_ne,
    one_ne_zero] at h

end GaloisNonInstance

end Algebra.Sanity
