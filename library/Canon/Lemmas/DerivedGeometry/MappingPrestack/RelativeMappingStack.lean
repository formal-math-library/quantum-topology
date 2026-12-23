import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.RelativeStack
import Canon.Lemmas.DerivedGeometry.MappingPrestack.UniversalPullback

/-!
# Relative mapping stacks

The relative mapping object over a derived stack of a left fibration over it into a derived stack
is a derived stack, given a class of covering sieves on animated algebras with descent, stable
under base change, that in every left fibration over animated algebras detect product diagrams and
Čech conerves of étale faithfully flat maps.

## Main result

* `DerivedGeometry.isDerivedStack_relativeMaps`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.LeftLocalization
open InfinityCat.mappingFibration

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- **Relative mapping stacks.** For derived stacks `S` and `V` and a left fibration `Q` over
`S`, the relative mapping object is a derived stack, given covering sieves with descent and base
change that detect the lifts to `S` of product diagrams and of Čech conerves of étale faithfully
flat maps. -/
theorem isDerivedStack_relativeMaps [Algebra ℚ k]
    (hE : InfinityCat.IsEquivalence (toAnimated k)) {S V : Over (animatedAlgebras k)}
    (hS : IsDerivedStack S) (hV : IsDerivedStack V) {Q : Over S.left}
    (hQ : leftFibrations Q.hom)
    (cover : ∀ b : (animatedAlgebras k) _⦋0⦌, (slice b).Subcomplex → Prop)
    (hbase : ∀ b R, cover b R → ∀ v : (slice b) _⦋0⦌,
      ∃ R', cover ((sliceEnd b).app _ v) R' ∧
        R'.preimage (sliceMap (sliceEnd b) v) = R.preimage (sliceEnd v))
    (hdesc : ∀ b R, cover b R → leftFibrations R.ι ∧ Restricts (subι (sliceEnd b) R) V)
    (hprod : ∀ (n : ℕ) (F : nerve (ProductShape.{u} n)ᵒᵖ ⟶ animatedAlgebras k),
      IsProductDiagram F → ∀ (l : Over.mk F ⟶ S) (M : Over S.left), leftFibrations M.hom →
        (∀ (s : S.left _⦋0⦌) (R : (slice (S.hom.app _ s)).Subcomplex), cover _ R →
          Restricts (subι (sliceEnd s) (R.preimage (sliceMap S.hom s))) M) →
            Restricts (Over.homMk (nerveMap WithTerminal.incl.op) rfl :
              Over.mk (nerveMap (WithTerminal.incl
                (C := Discrete (ULift.{u + 1} (Fin n)))).op ≫ l.left) ⟶ Over.mk l.left) M)
    (hetale : ∀ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
      animatedAlgebras.IsEtale f.edge → animatedAlgebras.IsFaithfullyFlat f.edge →
      ∀ X : nerve (AsSmall.{u + 1} AugmentedSimplexCategory) ⟶ animatedAlgebras k,
        IsAugmentedCechConerve f X → ∀ (l : Over.mk X ⟶ S) (M : Over S.left),
          leftFibrations M.hom →
          (∀ (s : S.left _⦋0⦌) (R : (slice (S.hom.app _ s)).Subcomplex), cover _ R →
            Restricts (subι (sliceEnd s) (R.preimage (sliceMap S.hom s))) M) →
              Restricts (Over.homMk cosimplicialInclusion rfl :
                Over.mk (cosimplicialInclusion ≫ l.left) ⟶ Over.mk l.left) M) :
    IsDerivedStack (relativeMaps Q V) := by
  obtain ⟨-, hB, -⟩ := id hE
  have hM : leftFibrations (relativeMaps Q V).hom := leftFibrations_relativeMaps hS.1 Q hV.1
  refine ⟨hM, fun n F hF ↦ (isLocalAlong_iff_restricts _ hM).2 ?_,
    fun A B f hf hf' X hX ↦ (isLocalAlong_iff_restricts _ hM).2 ?_⟩
  · exact restricts_map_mappingFibration hS.1 hV.1 hQ _
      ((isLocalAlong_iff_restricts _ hS.1).1 (hS.2.1 n F hF)) cover hbase hdesc (hprod n F hF)
  · exact restricts_map_mappingFibration hS.1 hV.1 hQ _
      ((isLocalAlong_iff_restricts _ hS.1).1 (hS.2.2 A B f hf hf' X hX)) cover hbase hdesc
      (hetale A B f hf hf' X hX)

end DerivedGeometry
