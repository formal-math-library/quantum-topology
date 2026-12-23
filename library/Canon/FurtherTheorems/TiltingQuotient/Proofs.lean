/-
Proof that the quotient of the tilting modules is a finite semisimple spherical category.
-/
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.Tilting.General.CategoryDimNeZero
import Canon.FurtherTheorems.TiltingQuotient.Statements
import Canon.Tilting.Category.Proofs.BarrettWestbury

/-!
# The finite splitting set of the quotient of the tilting modules: proof

The quotient of the tilting modules at a root of unity of odd order by the negligible morphisms is
a finite semisimple spherical category of non-zero dimension
(`Tilting.isSpherical_and_quotient_categoryDim_ne_zero_proved`).  A finite semisimple spherical
category is split by a finite set of simple objects, and its dimension is the sum of the squares of
their dimensions (`FurtherTheorems.TiltingQuotient.exists_finset_isSimpleSplittingFamily`).
-/

universe w v u

namespace FurtherTheorems.TiltingQuotient

open CategoryTheory MonoidalCategory QuantumGroup Tilting

/-- A finite semisimple spherical category `D` over `k` is split by a finite set of simple objects,
and the dimension of `D`, times the identity of the unit object, is the sum of the squares of the
dimensions of the members of this set (Barrett and Westbury, Lemma 2.11 and Definition 2.13). -/
theorem exists_finset_isSimpleSplittingFamily (k : Type w) [Field k] (D : Type u) [Category.{v} D]
    [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] [Preadditive D] [Linear k D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsAdditiveSpherical k D]
    (h : IsFiniteSemisimpleSpherical k D) :
    ∃ J : Finset D, IsSimpleSplittingFamily k (fun a : J => a.1) ∧
      IsAdditiveSpherical.categoryDim k D • 𝟙 (𝟙_ D) =
        ∑ a ∈ J, PivotalCategoryB.dim a ≫ PivotalCategoryB.dim a := by
  obtain ⟨J₀, hJ₀⟩ := h.1.2.2
  obtain ⟨J, rfl⟩ := Set.Finite.exists_finset_coe (h.finite hJ₀.isSimpleObject hJ₀.2.1)
  refine ⟨J, ⟨hJ₀.isSimpleObject, hJ₀⟩, ?_⟩
  rw [IsAdditiveSpherical.categoryDim_eq_finsum hJ₀.isSimpleObject hJ₀.2.1
    fun X hX => hJ₀.exists_iso hX, finsum_eq_sum_of_fintype, Finset.sum_smul,
    ← Finset.sum_coe_sort J]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [IsAdditiveSpherical.dim_eq_scalarDim_smul k D (a : D), Linear.smul_comp, Linear.comp_smul,
    Category.comp_id, smul_smul, sq]

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- **The quotient of the tilting modules by the negligible morphisms is a finite semisimple
spherical category of non-zero dimension.**  At a complex root of unity whose order is odd, at
least the Coxeter number, and not divisible by `3` if a factor of type `G₂` occurs, the quotient is
split by a finite set of simple objects, and the sum of the squares of their dimensions, which is
the dimension of the quotient, is not zero.

Route: the proof of Barrett and Westbury's Theorem 6.11.  The spherical category of tilting
modules, the finite semisimple quotient and its non-zero dimension are
`Tilting.isSpherical_and_quotient_categoryDim_ne_zero_proved`, whose own route names the lemma for
each result of Andersen and Lusztig that the source cites, and its departures.  Departure: the
source does not write out the set `J`; it is taken from Definition 2.10, and it is finite, consists
of simple objects and computes the dimension by Lemma 2.11 and Definition 2.13
(`FurtherTheorems.TiltingQuotient.exists_finset_isSimpleSplittingFamily`, from
`CategoryTheory.IsSplittingFamily.isSimpleObject` and
`CategoryTheory.IsAdditiveSpherical.categoryDim_eq_finsum`). -/
theorem isFiniteSemisimpleSpherical_quotient_negligible_proved (hC : C.IsSemisimple) (ζ : ℂˣ)
    (hζ : IsOfFinOrder ζ) (hh : C.maxCoxeterNumber ≤ orderOf ζ) (hodd : Odd (orderOf ζ))
    (hG : C.HasFactorG2 → ¬ 3 ∣ orderOf ζ) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ))
      (_ : (isTilting C ζ).IsMonoidal),
      IsSpherical (isTilting C ζ).FullSubcategory ∧
      ∃ _ : IsAdditiveSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient,
        IsFiniteSemisimpleSpherical ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
        (∃ J : Finset (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient,
          IsSimpleSplittingFamily ℂ (fun a : J => a.1) ∧
          IsAdditiveSpherical.categoryDim ℂ
              (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient • 𝟙 (𝟙_ _) =
            ∑ a ∈ J, PivotalCategoryB.dim a ≫ PivotalCategoryB.dim a) ∧
        IsAdditiveSpherical.categoryDim ℂ
          (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ≠ 0 := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨hD, hM, hS, hA, -, hF, h0⟩ :=
    isSpherical_and_quotient_categoryDim_ne_zero_proved C hC ζ hζ hh hodd hG
  exact ⟨hD, hM, hS, hA, hF, exists_finset_isSimpleSplittingFamily ℂ _ hF, h0⟩

end FurtherTheorems.TiltingQuotient
