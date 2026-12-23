/-
The unit object of a tensor category.
-/
import Canon.Lemmas.CategoryTheory.ShortExactAdditive
import Canon.Lemmas.TensorCat.ComponentRing
import Canon.Lemmas.TensorCat.LocallyFinite

/-!
# The unit object of a tensor category

Over an algebraically closed field a multitensor category is a tensor category, in the sense of
`TensorCat.IsTensor`, exactly when its unit object is simple, and exactly when it is indecomposable
(Etingof, Gelaki, Nikshych and Ostrik, *Tensor categories*, Definition 4.1.1 and Theorem 4.3.8).

* `Checks.TensorUnit.isTensor_tfae`: the theorem.
-/

universe w v u

namespace Checks.TensorUnit

open CategoryTheory Limits MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] (C : Type u) [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C]

/-- A multitensor category over an algebraically closed field is a tensor category exactly when its
unit object is simple, and exactly when its unit object is indecomposable. -/
theorem isTensor_tfae [IsMultitensor k C] [HasBinaryBiproducts C] :
    [IsTensor k C, Simple (𝟙_ C), Indecomposable (𝟙_ C)].TFAE := by
  obtain ⟨a, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  obtain ⟨_⟩ := IsMultitensor.rigid (k := k) (C := C)
  have := fun U : C ↦ preservesFiniteColimits_tensorLeft_of_hasLeftDual U
  have := fun U : C ↦ preservesFiniteLimits_tensorRight_of_hasLeftDual U
  have := fun U : C ↦ preservesFiniteLimits_tensorLeft_of_hasRightDual U
  have := fun U : C ↦ preservesFiniteColimits_tensorRight_of_hasRightDual U
  tfae_have 1 → 2 := by
    intro h
    have h0 : ¬ IsZero (𝟙_ C) := fun h0 ↦
      one_ne_zero (α := k) (h.unit_end.1 (h0.eq_of_src _ _))
    have : IsArtinianObject (𝟙_ C) :=
      ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject _).1
        (IsLocallyFinite.hasFiniteLength k _)).1
    refine simple_unit_of_rightDuals h0 fun f hf ↦ ?_
    obtain ⟨c, rfl⟩ := h.unit_end.2 f
    have hc : c ≠ 0 := by
      rintro rfl
      exact hf (map_zero (algebraMap k (End (𝟙_ C))))
    exact (isUnit_iff_isIso _).1 ((Ne.isUnit hc).map (algebraMap k (End (𝟙_ C))))
  tfae_have 2 → 3 := fun _ ↦ indecomposable_of_simple _
  tfae_have 3 → 1 := by
    intro h
    refine ⟨bijective_algebraMap_unitEnd k h.1 fun e he ↦ ?_⟩
    obtain ⟨Y, s, r, hsr, rfl⟩ := IsIdempotentComplete.idempotents_split _ e he
    let S : ShortComplex C := .mk s (cokernel.π s) (cokernel.condition s)
    let σ : S.Splitting := .ofExactOfRetraction S (ShortComplex.exact_cokernel s) r hsr
      inferInstance
    obtain h1 | h1 := h.2 _ _ σ.isoBinaryBiproduct
    · left
      rw [h1.eq_of_tgt r 0, zero_comp]
    · right
      have : Epi s := Abelian.epi_of_cokernel_π_eq_zero _ (h1.eq_of_tgt _ _)
      rw [← cancel_epi s, reassoc_of% hsr, Category.comp_id]
  tfae_finish

end Checks.TensorUnit
