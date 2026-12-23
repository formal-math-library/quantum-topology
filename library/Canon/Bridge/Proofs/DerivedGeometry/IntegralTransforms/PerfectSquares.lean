import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.PerfectStackInputs
import Canon.Bridge.Proofs.DerivedGeometry.IntegralTransforms.ReplacementSquares

/-!
# Base change for squares of perfect stacks

Fibre products by paths of perfect stacks over a commutative ring are perfect, pushforward along
a map of perfect stacks commutes with pullback along the path replacement of another, and so in
every strict square equivalent to a fibre product by paths pushforward along one side commutes
with pullback along the other (Ben-Zvi, Francis and Nadler, Propositions 3.10 and 3.24).

## Main results

* `DerivedGeometry.Prestack.isPerfectQC_fibreProduct`,
  `DerivedGeometry.Prestack.isPerfectQC_pathReplacement_of_perfect`
* `DerivedGeometry.Prestack.isExchangeEquivalence_qc_of_lift`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
open CartesianMonoidalCategory (fst)

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {W A B C : Prestack k}

/-- **A fibre product of perfect stacks is perfect.** -/
theorem isPerfectQC_fibreProduct (hA : IsPerfectQC A) (hC : IsPerfectQC C) (hB : IsPerfectQC B)
    (a : A ⟶ C) (b : B ⟶ C) : IsPerfectQC (fibreProduct a b) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨G, ⟨adj⟩, hG, hdet⟩ := exists_qcPushforward_detection hq hA hC a b
  exact isPerfectQC_fibreProduct_of_detection hq (preservesColimitsInEachVariable_qc hq
    isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj) a b hA hB hC.1
    adj hG hdet

/-- **The path replacement of a map of perfect stacks is perfect.** -/
theorem isPerfectQC_pathReplacement_of_perfect (hB : IsPerfectQC B) (hC : IsPerfectQC C)
    (b : B ⟶ C) : IsPerfectQC (pathReplacement b) :=
  isPerfectQC_fibreProduct hC hC hB (𝟙 C) b

variable (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))

/-- **Base change for squares equivalent to fibre products of perfect stacks.** -/
theorem isExchangeEquivalence_qc_of_lift {a : A ⟶ C} {b : B ⟶ C} (p₁ : W ⟶ A) (p₂ : W ⟶ B)
    (w : p₁ ≫ a = p₂ ≫ b)
    (he : IsEquivalenceOver W.obj.hom (fibreProduct a b).obj.hom
      (fibreProduct.lift p₁ p₂ w).hom.left)
    (hA : IsPerfectQC A) (hC : IsPerfectQC C) (hB : IsPerfectQC B)
    {Ga : underlyingQCat (qcMonoidal hq A) ⟶ underlyingQCat (qcMonoidal hq C)}
    (adja : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq a)) Ga)
    {G₂ : underlyingQCat (qcMonoidal hq W) ⟶ underlyingQCat (qcMonoidal hq B)}
    (adj₂ : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq p₂)) G₂) :
    IsExchangeEquivalence adja adj₂
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq b))
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq p₁))
      (fst _ Δ[1] ≫ (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq b) ≫
        underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq p₂)).hom) := by
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  have hW : IsPerfectQC W :=
    (IsPerfectQC.iff_of_isEquivalenceOver hmod _ he).2 (isPerfectQC_fibreProduct hA hC hB a b)
  exact isExchangeEquivalence_of_isEquivalenceOver_lift hq hmod p₁ p₂ w he hW hB hC adja adj₂
    fun adjc => isExchangeEquivalence_qc_fibreProduct hq hmod a b hA hC hB
      (isPerfectQC_fibreProduct (isPerfectQC_pathReplacement_of_perfect hB hC b) hC hA _ a)
      (fun {_} adjp {_} adjb => isExchangeEquivalence_qc_fst hq hC hA _ a adjp adjb) adja adjc

end DerivedGeometry.Prestack
