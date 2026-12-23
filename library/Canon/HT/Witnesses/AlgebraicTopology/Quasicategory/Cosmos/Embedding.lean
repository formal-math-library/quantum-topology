import Canon.AlgebraicTopology.Quasicategory.Cosmos.Embedding
import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms


universe v u

open CategoryTheory Limits Simplicial SimplicialCategory HomotopicalAlgebra

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Embedding


theorem nonempty_rigidification_of_not_hasLiftingProperty {C : Type u} [Category.{v} C]
    [SimplicialCategory C] [CategoryWithFibrations C] [InfinityCosmos C] (X : C) {A B : C}
    (p : A ⟶ B) (hp : Fibration p) {U V : SSet.{v}} (i : U ⟶ V) [Mono i]
    (h : ¬ HasLiftingProperty i (eHomWhiskerLeft SSet.{v} X p)) :
    Nonempty (SSet.Rigidification U) ∧ Nonempty (SSet.Rigidification V) := by
  by_contra hne
  exact h (InfinityCosmos.fun_fibration X p hp i
    ⟨MorphismProperty.monomorphisms.infer_property i,
      (hne ⟨SSet.nonempty_rigidification U, SSet.nonempty_rigidification V⟩).elim⟩)

end HT.Witnesses.AlgebraicTopology.Quasicategory.Cosmos.Embedding
