import Canon.AlgebraicGeometry.RanSpace.FactorizationCategory.Lax
import Canon.Lemmas.ComplementaryLemmas.FactorizationCategory.TensorPowers
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams

/-!
# Factorization algebras in the unit factorization category

The unit factorization category has the value `V` at every finite set of points.  A commutative
algebra `A` in `V` gives the factorization algebra `S ↦ A^{⊗ S}` in it, and an `A`-module `N` gives
the factorization module `S ↦ N ⊗ A^{⊗ (S ∖ z)}` over it at each finite set `z`.

## Main results

* `ComplementaryLemmas.LaxFactorizationCategory.exists_algebra`: the factorization algebra of `A`.
* `ComplementaryLemmas.LaxFactorizationCategory.exists_module`: the factorization module of `N`.
-/

universe w u

open CategoryTheory InfinityCat Simplicial SSet MonoidalCategory

noncomputable section

namespace ComplementaryLemmas.LaxFactorizationCategory

variable (P : Type u) (V : PresentableBase.{w, u})

/-- The families of objects of the unit factorization category are those of `V`. -/
def vectToBase : (vect P V).total ⟶ catElements (PrLTensor.algebraDiagram V) :=
  elementsPull CatObj.forget (PointFamily.toNFin P) (PrLTensor.algebraDiagram V)

theorem isPullback_vectToBase : CategoryTheory.IsPullback (vectToBase P V) (vect P V).proj
    (catElements.proj (PrLTensor.algebraDiagram V)) (PointFamily.toNFin P) :=
  isPullback_elementsPull CatObj.forget (PointFamily.toNFin P) (PrLTensor.algebraDiagram V)

variable {V} (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u})
  (catElements.proj (PrLTensor.algebraDiagram V)) : SSet.{u}) _⦋0⦌)

/-- **The factorization algebra of a commutative algebra**: the section of the unit factorization
category with the value `A^{⊗ S}` at `S`. -/
theorem exists_algebra : ∃ s : nerve (PointFamily P) ⟶ (vect P V).total,
    s ≫ (vect P V).proj = 𝟙 _ ∧
      (∀ e, PointFamily.IsUnionEdge e → IsCoCartesianEdge (vect P V).proj (s.app _ e)) ∧
      IsPushforward (catElements.proj (PrLTensor.algebraDiagram V)) (PointFamily.points P).toIndex
        (nerveMap (PointFamily.points P).toFinPtd ≫ algebraSection _ A) (s ≫ vectToBase P V) := by
  obtain ⟨s, hs, h⟩ := PointFamily.exists_powers P A
    (isCoCartesianFibration_catElementsProj (PrLTensor.algebraDiagram V))
  have sq := isPullback_vectToBase P V
  have w : s ≫ catElements.proj (PrLTensor.algebraDiagram V) = 𝟙 _ ≫ PointFamily.toNFin P :=
    hs.comp_eq
  have e : sq.lift s (𝟙 _) w ≫ vectToBase P V = s := sq.lift_fst _ _ _
  refine ⟨sq.lift s (𝟙 _) w, sq.lift_snd _ _ _, fun x hx => IsCoCartesianEdge.of_isPullback sq ?_,
    e.symm ▸ hs⟩
  exact (congrArg (fun φ => IsCoCartesianEdge _ (φ.app _ x)) e).mpr (h x hx)

variable {P A} {z : Finset P}
  (N : (underlying (commutativeModulesOver.proj (catElements.proj (PrLTensor.algebraDiagram V)) A) :
    SSet.{u}) _⦋0⦌)

/-- **The factorization module of a module**: the section over the families in which a member that
contains `z` is marked, or none, with the value `N ⊗ A^{⊗ (S ∖ z)}` at `S`.  Where no member is
marked, it is the given factorization algebra of `A`. -/
theorem exists_module {s : nerve (PointFamily P) ⟶ (vect P V).total}
    (hs : s ≫ (vect P V).proj = 𝟙 _)
    (h : IsPushforward (catElements.proj (PrLTensor.algebraDiagram V))
      (PointFamily.points P).toIndex (nerveMap (PointFamily.points P).toFinPtd ≫ algebraSection _ A)
      (s ≫ vectToBase P V)) :
    ∃ M : nerve (Under (PointFamily.single z)) ⟶ (vect P V).total,
      M ≫ (vect P V).proj = nerveMap (Under.forget _) ∧
      nerveMap (MarkedFamily.unmarked z) ≫ M = s ∧
      (∀ e, PointFamily.IsUnionEdge ((nerveMap (Under.forget (PointFamily.single z))).app _ e) →
        IsCoCartesianEdge (vect P V).proj (M.app _ e)) ∧
      IsPushforward (catElements.proj (PrLTensor.algebraDiagram V)) (PointFamily.places z).toIndex
        (nerveMap (PointFamily.marked z) ≫ MarkedPointed.values N) (M ≫ vectToBase P V) := by
  obtain ⟨M, hM, hMs, hMu⟩ := PointFamily.exists_module (z := z) N
    (isCoCartesianFibration_catElementsProj (PrLTensor.algebraDiagram V)) h
  have sq := isPullback_vectToBase P V
  have w : M ≫ catElements.proj (PrLTensor.algebraDiagram V) =
      nerveMap (Under.forget (PointFamily.single z)) ≫ PointFamily.toNFin P := hM.comp_eq
  have e : sq.lift M _ w ≫ vectToBase P V = M := sq.lift_fst _ _ _
  refine ⟨sq.lift M _ w, sq.lift_snd _ _ _, sq.hom_ext ?_ ?_,
    fun x hx => IsCoCartesianEdge.of_isPullback sq ?_, e.symm ▸ hM⟩
  · rw [Category.assoc, e, hMs]
  · rw [Category.assoc, sq.lift_snd, hs]
    rfl
  · exact (congrArg (fun φ => IsCoCartesianEdge _ (φ.app _ x)) e).mpr (hMu x hx)

end ComplementaryLemmas.LaxFactorizationCategory

end
