import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.DerivedGeometry.ClassifyingStack
import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.DG.ConstantForms
import Canon.DerivedGeometry.Representation.CohomologyConditions
import Canon.DerivedGeometry.Representation.VectorSpaces
import Canon.InfinityCat.Dualisable
import Canon.InfinityCat.EquivalentOver
import Canon.InfinityCat.LinearSymMonFunctor
import Canon.InfinityCat.TStructure
import Mathlib.RingTheory.FiniteType

/-!
# Sheaves on a classifying stack are representations
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry

/-- Sheaves on a classifying stack are representations.  Let `G = Spec H` be an affine algebraic
group over a field `k` of characteristic zero.  The classifying stack `pt/G` with its map from
the point exists, as do the derived infinity-categories of `G`-representations and of vector
spaces, with their tensor products.  For any such choices there are symmetric monoidal functors
`Φ` (underlying complexes), `T` (trivial representations) and an equivalence `J` of `Vect` with
the derived category of vector spaces, each the one induced on complexes, and a symmetric
monoidal equivalence `F` from quasi-coherent sheaves on `pt/G` to the derived category of
representations, linear over `k`, that carries pullback along `pt ⟶ pt/G` to the underlying
complex.  It is t-exact, and a sheaf is compact, and dualisable, exactly when the corresponding
complex of representations has finite total cohomology.

Catalogue: qt-thm-w-gl-sheaves-on-a-classifying-stack
First proved or stated (we believe): Standard.
See more: standard textbooks
Convention: homological degrees; coconnective = right orthogonal of connective; the stack, its point and the derived categories are any with their universal properties; k-linear = linear over complexes over k as a symmetric monoidal functor, these mapped by pullback from pt and as trivial representations. -/
theorem qcoh_classifyingStack_equiv_representations (k : Type u) [Field k] [CharZero k]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] :
    (∃ (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj) (π : Prestack.point k ⟶ Z),
      IsClassifyingStack k H η ∧ IsTrivialTorsorPoint k H η π) ∧
    (∃ (L : SSet.{u + 1}) (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L),
      IsSymmetricMonoidal p ∧ IsSymMonFunctor (ComoduleTuple.proj k H) p l ∧
        IsDerivedRepresentationCategory k H p l) ∧
    (∃ (L₀ : SSet.{u + 1}) (p₀ : L₀ ⟶ NFin.{u + 1}) (l₀ : nerve (ComoduleTuple k k) ⟶ L₀),
      IsSymmetricMonoidal p₀ ∧ IsSymMonFunctor (ComoduleTuple.proj k k) p₀ l₀ ∧
        IsDerivedRepresentationCategory k k p₀ l₀) ∧
    ∀ (Z : Prestack k) (η : classifyingPoints k H ⟶ Z.obj) (π : Prestack.point k ⟶ Z),
      IsClassifyingStack k H η → IsTrivialTorsorPoint k H η π →
    ∀ (L : SSet.{u + 1}) (p : L ⟶ NFin.{u + 1}) (l : nerve (ComoduleTuple k H) ⟶ L)
      (L₀ : SSet.{u + 1}) (p₀ : L₀ ⟶ NFin.{u + 1}) (l₀ : nerve (ComoduleTuple k k) ⟶ L₀),
      IsSymmetricMonoidal p → IsSymMonFunctor (ComoduleTuple.proj k H) p l →
      IsDerivedRepresentationCategory k H p l →
      IsSymmetricMonoidal p₀ → IsSymMonFunctor (ComoduleTuple.proj k k) p₀ l₀ →
      IsDerivedRepresentationCategory k k p₀ l₀ →
    let ground : (Prestack.dgPoints (Prestack.point k) : SSet.{u + 1}) _⦋0⦌ :=
      ⟨((toAnimated k).app _ (algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩),
        algebraVertex ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩), rfl⟩
    ∃ (F : (Prestack.QCohTensor Z : SSet.{u + 1}) ⟶ L) (Φ : L ⟶ L₀) (T : L₀ ⟶ L)
      (J : (Vect k : SSet.{u + 1}) ⟶ L₀),
      (IsSymMonFunctor p p₀ Φ ∧
        AreNaturallyEquivalentOver p₀ (l ≫ Φ)
          (nerveMap (ComoduleTuple.restrict (Bialgebra.counitBialgHom k H)) ≫ l₀)) ∧
      (IsSymMonFunctor p₀ p T ∧
        AreNaturallyEquivalentOver p (l₀ ≫ T)
          (nerveMap (ComoduleTuple.restrict (Bialgebra.unitBialgHom k H)) ≫ l)) ∧
      (IsSymMonFunctor (vectProj k) p₀ J ∧ IsEquivalence J ∧
        AreNaturallyEquivalentOver p₀ (constantForms ⟨groundAlgebra k, isSemifree_groundAlgebra k⟩ ≫ J)
          (nerveMap (SemifreeOperators.toComoduleTuple k) ≫ l₀)) ∧
      IsLinearSymMonFunctor (Prestack.qcohProj Z) p (Prestack.pullback (Prestack.toPoint Z))
        (Prestack.evaluation (Prestack.point k) ground ≫ J ≫ T) F ∧ IsEquivalence F ∧
      AreNaturallyEquivalentOver p₀ (F ≫ Φ)
        (Prestack.pullback π ≫
          Prestack.evaluation (Prestack.point k) ground ≫ J) ∧
      ∃ F₁ : (Prestack.QCoh Z : SSet.{u + 1}) ⟶ (underlying p : SSet.{u + 1}),
        F₁ ≫ (underlying p).ι = (Prestack.QCoh Z).ι ≫ F ∧ IsEquivalence F₁ ∧
        IsTExact F₁ (Prestack.connectiveSheaves Z)
          (InfinityCat.rightOrthogonal (Prestack.QCoh Z : SSet.{u + 1})
            (Prestack.connectiveSheaves Z))
          (connectiveRepresentations p l) (coconnectiveRepresentations p l) ∧
        ∀ x : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌,
          (SSet.IsCardinalCompact.{u} Cardinal.aleph0 x ↔
            F₁.app (op ⦋0⦌) x ∈ finiteCohomologyRepresentations p l) ∧
          (IsDualisable (Prestack.qcohProj Z) x ↔
            F₁.app (op ⦋0⦌) x ∈ finiteCohomologyRepresentations p l) :=
  sorry

end DerivedGeometry
