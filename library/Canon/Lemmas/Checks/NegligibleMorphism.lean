/-
Negligible morphisms between direct sums of indecomposable objects.
-/
import Canon.Lemmas.GradedModule.PositiveFrame
import Canon.Lemmas.TensorCat.IsotypicDecomposition
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.PivotalTrace
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Negligible morphisms in terms of indecomposable objects

Lemma 2.2 of Etingof and Ostrik describes the tensor ideal `TensorIdeal.negligible k C` of a
spherical tensor category over an algebraically closed field without any trace of a composite: a
matrix of morphisms between indecomposable objects is negligible exactly when none of its entries is
an isomorphism between objects of non-zero dimension.

## Main results

* `Checks.leftTrace_eq_zero_of_isNilpotent`: a nilpotent endomorphism has trace zero.
* `Checks.mem_negligible_iff_of_indecomposable`: the case of two indecomposable objects.
* `Checks.mem_negligible_biproduct_iff`: Lemma 2.2.
-/

open CategoryTheory Limits MonoidalCategory PivotalCategoryB

universe w v u

attribute [local instance] Abelian.hasFiniteBiproducts

namespace Checks

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The idempotent endomorphisms of an indecomposable object are zero and the identity. -/
theorem eq_zero_or_eq_id_of_comp_self {X : C} (hX : Indecomposable X) (e : X ⟶ X)
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 X := by
  obtain ⟨N, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X e he
  obtain ⟨N', i', p', hip', hpi'⟩ := IsIdempotentComplete.idempotents_split X (𝟙 X - e)
    (Idempotents.idem_of_id_sub_idem e he)
  exact eq_zero_or_eq_id_of_indecomposable hX e i p hip hpi i' p' hip' hpi'

variable [MonoidalCategory C] [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C]

/-- A nilpotent endomorphism of an object of an abelian pivotal category has trace zero: the trace
does not change when the endomorphism is restricted to its image. -/
theorem leftTrace_eq_zero_of_isNilpotent {X : C} {f : X ⟶ X} (hf : IsNilpotent (End.of f)) :
    leftTrace f = 0 := by
  obtain ⟨n, hn⟩ := hf
  induction n generalizing X with
  | zero =>
    rw [← Category.comp_id f, show 𝟙 X = 0 from hn, comp_zero]
    simp [leftTrace]
  | succ n ih =>
    have hpow (r : ℕ) : factorThruImage f ≫ (End.of (image.ι f ≫ factorThruImage f) ^ r) ≫
        image.ι f = End.of f ^ (r + 1) := by
      induction r with
      | zero => rw [pow_zero, zero_add, pow_one, End.one_def, Category.id_comp, image.fac]
      | succ r ihr =>
        rw [pow_succ, pow_succ (End.of f) (r + 1), End.mul_def, End.mul_def, ← ihr]
        simp only [End.of, Category.assoc]
        rw [image.fac_assoc]
    have hg : End.of (image.ι f ≫ factorThruImage f) ^ n = 0 := by
      rw [← cancel_epi (factorThruImage f), ← cancel_mono (image.ι f), Category.assoc, hpow n, hn]
      exact ((congrArg (· ≫ image.ι f) comp_zero).trans zero_comp).symm
    rw [← image.fac f, leftTrace_comp_comm]
    exact ih hg

variable {k : Type w} [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C] [IsSpherical C]

/-- In a spherical category over an algebraically closed field, a morphism between indecomposable
objects is negligible exactly when it is not an isomorphism or its source has dimension zero. -/
theorem mem_negligible_iff_of_indecomposable {X Y : C} [Module.Finite k (X ⟶ X)]
    (hX : Indecomposable X) (hY : Indecomposable Y) (f : X ⟶ Y) :
    f ∈ (TensorIdeal.negligible k C).hom X Y ↔ ¬ IsIso f ∨ dim X = 0 := by
  have hX₀ : 𝟙 X ≠ 0 := fun h ↦ hX.1 ((IsZero.iff_id_eq_zero X).2 h)
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  constructor
  · refine fun h ↦ or_iff_not_imp_left.2 fun hf ↦ ?_
    have := not_not.1 hf
    simpa [dim] using h (inv f)
  · intro h g
    by_cases hf : IsIso f
    · obtain ⟨c, hc⟩ := exists_isNilpotent_sub_smul_id (k := k) hX₀
        (eq_zero_or_eq_id_of_comp_self hX) (f ≫ g)
      have h1 := leftTrace_eq_zero_of_isNilpotent (f := f ≫ g - c • 𝟙 X) hc
      have h2 : leftTrace (f ≫ g) = leftTrace (f ≫ g - c • 𝟙 X) + c • dim X := by
        rw [dim, ← leftTrace_smul, ← leftTrace_add, sub_add_cancel]
      rw [h2, h1, h.resolve_left (not_not.2 hf), smul_zero, add_zero]
    · exact leftTrace_eq_zero_of_isNilpotent ((isIso_or_isNilpotent_comp (k := k) hX₀
        (eq_zero_or_eq_id_of_comp_self hX) (eq_zero_or_eq_id_of_comp_self hY) f g).resolve_left hf)

/-- Lemma 2.2 of Etingof and Ostrik: in a spherical category over an algebraically closed field, a
morphism between finite direct sums of indecomposable objects is negligible exactly when each of its
components is not an isomorphism or has a source of dimension zero. -/
theorem mem_negligible_biproduct_iff {I J : Type} [Finite I] [Finite J] {X : I → C} {Y : J → C}
    [∀ i, Module.Finite k (X i ⟶ X i)] (hX : ∀ i, Indecomposable (X i))
    (hY : ∀ j, Indecomposable (Y j)) (f : ⨁ X ⟶ ⨁ Y) :
    f ∈ (TensorIdeal.negligible k C).hom _ _ ↔
      ∀ i j, ¬ IsIso (biproduct.ι X i ≫ f ≫ biproduct.π Y j) ∨ dim (X i) = 0 := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  simp only [← mem_negligible_iff_of_indecomposable (k := k) (hX _) (hY _)]
  refine ⟨fun h i j ↦ TensorIdeal.comp_mem_left _ _ (TensorIdeal.comp_mem_right _ h _), fun h ↦ ?_⟩
  have hf : f = ∑ i, ∑ j, biproduct.π X i ≫ (biproduct.ι X i ≫ f ≫ biproduct.π Y j) ≫
      biproduct.ι Y j := by
    conv_lhs => rw [← Category.id_comp f, ← Category.comp_id f, ← biproduct.total,
      ← biproduct.total]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    exact Finset.sum_comm
  rw [hf]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    TensorIdeal.comp_mem_left _ _ (TensorIdeal.comp_mem_right _ (h i j) _)

end Checks
