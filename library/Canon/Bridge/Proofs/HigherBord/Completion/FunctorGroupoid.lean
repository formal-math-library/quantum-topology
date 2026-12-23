import Canon.HigherCat.NMCategory
import Canon.Bridge.Proofs.HigherBord.Completion.FunctorCategoryComplete
import Canon.Bridge.Proofs.HigherCat.EssentiallyConstantGroupoid
import Canon.Lemmas.VectorBundle.CWMetric

/-!
# Proof that the functor category out of the bordisms is an ∞-groupoid

The diagrams of field theories are essentially constant by the cobordism hypothesis, and an
essentially constant diagram of Kan complexes is an `(∞, 0)`-category.

## Main results

* `HigherBord.isNMCategory_zero_symmMonoidalFun_bordism`
-/

open CategoryTheory Bundle

namespace HigherBord

open HigherCat

/-- **The functor category out of the bordisms is an ∞-groupoid.** The symmetric monoidal
functors out of the framed bordisms, and out of the bordisms with an `(X, ζ)`-structure into a
category with duals, form an `(∞, 0)`-category.

This is read off the cobordism hypothesis: the diagrams of field theories are essentially
constant, and such a diagram of Kan complexes is an `(∞, 0)`-category. -/
theorem isNMCategory_zero_symmMonoidalFun_bordism (n : ℕ) (hn : 1 ≤ n)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) (hC : IsSymmetricMonoidalComplete C) :
    IsNMCategory ⊤ 0 (symmMonoidalFun (PBordFrGamma n n) C) ∧
      (HasDuals C →
        ∀ {X : Type} [TopologicalSpace X] [T2Space X] [Topology.CWComplex (Set.univ : Set X)]
          (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
          [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
          [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
          [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E],
          IsNMCategory ⊤ 0
            (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n) C)) := by
  have hK : ∀ (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) k,
      SSet.KanComplex ((symmMonoidalFun A C).obj k) :=
    fun A k => HigherCat.Bridge.kanComplex_coherentNat _ fun d => (hC.2 d.1).2.1 d.2.unop
  refine ⟨(isCompleteNFoldSegal_symmMonoidalFun_pBordFrGamma hn hC).2.isNMCategory_zero
    (hK _), fun hd X _ _ _ E _ _ _ _ _ _ => ?_⟩
  have := fun x => isTopologicalAddGroup_fibre (F := EuclideanSpace ℝ (Fin n)) (E := E) x
  have := fun x => continuousSMul_fibre (F := EuclideanSpace ℝ (Fin n)) (E := E) x
  obtain ⟨g⟩ := nonempty_continuousRiemannianMetric_of_cwComplex
    (F := EuclideanSpace ℝ (Fin n)) (E := E)
  let : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  exact (isCompleteNFoldSegal_symmMonoidalFun_pBordStrGamma hC hd E).2.isNMCategory_zero (hK _)

end HigherBord
