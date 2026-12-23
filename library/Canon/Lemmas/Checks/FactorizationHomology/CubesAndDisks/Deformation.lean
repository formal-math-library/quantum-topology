/-
Equivalences of operadic nerves from deformations of spaces of operations.
-/
import Canon.Lemmas.ChainFactorization.OperadicNerveFunctor
import Canon.Lemmas.InfinityCat.OperadicNerveKan
import Canon.Lemmas.FurtherNotions.OverLink.NerveEquivalence
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Equivalences of operadic nerves from deformations

A functor of topological categories that is surjective on objects, an embedding on spaces of
morphisms, and onto a deformation retract on spaces of morphisms of families gives an equivalence of
operadic nerves.

## Main results

* `Checks.CubesAndDisks.isEmbedding_familyFunctor_map`: embeddings on spaces of morphisms of
  families.
* `Checks.CubesAndDisks.isEquivalence_operadicNerveMap`: the equivalence.
-/

universe u

open CategoryTheory Simplicial Topology MonoidalCategory InfinityCat InfinityCat.OperadicNerve
open ChainFactorization

noncomputable section

namespace Checks.CubesAndDisks

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {C' : Type (u + 1)} [Category.{u} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {U' : C' ⥤ Type u} {hC' : ∀ X Y Z : C', Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {G : C ⥤ C'} (hG : KeepsDisjoint U U' G)

/-- A functor that is an embedding on spaces of morphisms is one on spaces of morphisms of
families. -/
theorem isEmbedding_familyFunctor_map (h : ∀ X Y : C, IsEmbedding fun f : X ⟶ Y => G.map f)
    (X Y : Fam U hC) : IsEmbedding fun F : X ⟶ Y => (familyFunctor (hC' := hC') hG).map F := by
  have hc : ∀ i, IsEmbedding (componentMap (U' := U') (hC' := hC') (X := X) (Y := Y) (i := i) G) :=
    fun i => SumMapEmbedding.isEmbedding_sumMap IsEmbedding.id
      ((isEmbedding_sigmaMap Function.injective_id).2 fun j => h _ _)
  refine IsEmbedding.of_comp
    (continuous_familyFunctor_map hG (fun X Y => (h X Y).continuous) X Y) continuous_subtype_val ?_
  exact (IsEmbedding.piMap hc).comp IsEmbedding.subtypeVal

/-- A functor that is an embedding on spaces of morphisms gives an equivalence of operadic nerves
when the spaces of morphisms of families deform onto the image and every family is equivalent to a
value. -/
theorem isEquivalence_operadicNerveMap_of_edges
    (h : ∀ X Y : C, IsEmbedding fun f : X ⟶ Y => G.map f)
    (hobj : ∀ y : OperadicNerve U' hC' _⦋0⦌,
      ∃ x ∈ FurtherNotions.values (familyEnrichedFunctor (hC := hC) hG fun X Y => (h X Y).continuous),
        ∃ e : SSet.Edge x y, IsInvertibleEdge e)
    (hK : ∀ X Y : Fam U hC, ∃ K : C(unitInterval × ((familyFunctor (hC' := hC') hG).obj X ⟶
        (familyFunctor hG).obj Y), (familyFunctor (hC' := hC') hG).obj X ⟶
          (familyFunctor hG).obj Y),
      (∀ F, K (0, F) = F) ∧ (∀ F, ∃ E, (familyFunctor hG).map E = K (1, F)) ∧
        ∀ E : X ⟶ Y, K (1, (familyFunctor hG).map E) = (familyFunctor hG).map E) :
    IsEquivalence (operadicNerveMap (hC := hC) (hC' := hC') hG fun X Y => (h X Y).continuous) := by
  refine FurtherNotions.isEquivalence_mapOfEnriched_of_edges _ (fun X Y => ?_) hobj
  obtain ⟨K, h₀, h₁, h₂⟩ := hK X Y
  have hi := isEmbedding_familyFunctor_map (hC := hC) (hC' := hC') hG h X Y
  choose ψ hψ using h₁
  let r : C((familyFunctor (hC' := hC') hG).obj X ⟶ (familyFunctor hG).obj Y, X ⟶ Y) :=
    ⟨ψ, hi.continuous_iff.2 ((K.continuous.comp (Continuous.prodMk_right 1)).congr fun F =>
      (hψ F).symm)⟩
  let H : TopCat.Homotopy (𝟙 (TopCat.of ((familyFunctor (hC' := hC') hG).obj X ⟶
      (familyFunctor hG).obj Y)))
      (TopCat.ofHom r ≫ TopCat.ofHom ⟨fun F => (familyFunctor hG).map F, hi.continuous⟩) :=
    ⟨K, h₀, fun F => (hψ F).symm⟩
  refine ⟨TopCat.toSSet.map (TopCat.ofHom r), H.toSSet.h, ?_, ?_, ?_⟩
  · refine (TopCat.toSSet.map_comp _ _).symm.trans ((congrArg TopCat.toSSet.map ?_).trans
      (TopCat.toSSet.map_id (TopCat.of (X ⟶ Y))))
    exact TopCat.hom_ext (ContinuousMap.ext fun E => hi.injective ((hψ _).trans (h₂ E)))
  · exact H.toSSet.h₀.trans (TopCat.toSSet.map_id _)
  · exact H.toSSet.h₁.trans (TopCat.toSSet.map_comp _ _)

/-- A functor that is an embedding on spaces of morphisms gives an equivalence of operadic nerves
when the spaces of morphisms of families deform onto the image. -/
theorem isEquivalence_operadicNerveMap (h : ∀ X Y : C, IsEmbedding fun f : X ⟶ Y => G.map f)
    (hobj : Function.Surjective G.obj)
    (hK : ∀ X Y : Fam U hC, ∃ K : C(unitInterval × ((familyFunctor (hC' := hC') hG).obj X ⟶
        (familyFunctor hG).obj Y), (familyFunctor (hC' := hC') hG).obj X ⟶
          (familyFunctor hG).obj Y),
      (∀ F, K (0, F) = F) ∧ (∀ F, ∃ E, (familyFunctor hG).map E = K (1, F)) ∧
        ∀ E : X ⟶ Y, K (1, (familyFunctor hG).map E) = (familyFunctor hG).map E) :
    IsEquivalence (operadicNerveMap (hC := hC) (hC' := hC') hG fun X Y => (h X Y).continuous) := by
  refine isEquivalence_operadicNerveMap_of_edges hG h (fun y => ?_) hK
  choose o ho using hobj
  refine ⟨y, ⟨⟨(family y).1, fun i => o ((family y).2 i)⟩, ?_⟩, .id y, isInvertibleEdge_id y⟩
  refine Eq.trans (congrArg vertex ?_) (vertex_family y)
  exact congrArg (Sigma.mk (family y).1) (funext fun i => ho _)

end Checks.CubesAndDisks
