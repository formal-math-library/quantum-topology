/-
Equivalences of families of manifolds with structures from embeddings onto the members.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.ChainFactorization.RestrictStructure
import Canon.Lemmas.Checks.CollarAlgebra.Cylinder
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.StratifiedFactorization.MfldSymmetricMonoidal
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Assembly.EmbeddingSpace

/-!
# Equivalences of families of manifolds with structures

A map on families of subsets and the interval to the families of `B`-manifolds joins its two ends.
If the embeddings of the members along the interval are onto, the two ends are naturally
equivalent over pointed finite sets, exhaustive morphisms being coCartesian.

## Main results

* `Checks.CollarAlgebra.areNaturallyEquivalentOver_of_surjective`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology Set
open InfinityCat (FinPtd AreNaturallyEquivalentOver)
open BManifold (alongMembers Members mfldTensor IsExhaustiveHom IsManifoldProperty)
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

variable {J : Set ℝ} {P : ∀ (X : Type) [TopologicalSpace X], Prop} {B : CategoryOfBasics}

/-- A map to families of `B`-manifolds over a diagram of members lies over its index maps. -/
theorem comp_proj_eq {D : Type 1} [Category.{0} D] {I : D ⥤ FinPtd.{1}} {a : MemberDiagram I}
    {x : nerve D ⟶ mfldTensor B P} (hx : x ≫ alongMembers.toBase _ _ _ = a.base) :
    x ≫ mfldTensor.proj B P = nerveMap I := by
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ snglrTensorNerve.proj) hx).trans ?_)
  ext n c
  exact CoherentNerve.toNerveApp_ofOrderFunctor SnglrFam.isConstantOnEdges_indexFunctor _ _

/-- The morphism of families of an edge. -/
abbrev edgeMor (e : (mfldTensor B P) _⦋1⦌) : e.base.obj ⟨⟨0⟩⟩ ⟶ e.base.obj ⟨⟨1⟩⟩ :=
  (CoherentNerve.underlying e.base).map
    (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))

/-- The value at a morphism is exhaustive if the morphism of families of members is. -/
theorem isExhaustiveHom_edgeMor {D : Type 1} [Category.{0} D] {I : D ⥤ FinPtd.{1}}
    {a : MemberDiagram I} {x : nerve D ⟶ mfldTensor B P}
    (hx : x ≫ alongMembers.toBase _ _ _ = a.base) {X Y : D} (g : X ⟶ Y)
    (hg : IsExhaustiveHom (a.toFam.map g)) :
    IsExhaustiveHom (edgeMor (x.app (op ⦋1⦌) (ComposableArrows.mk₁ g))) := by
  have e : (x.app (op ⦋1⦌) (ComposableArrows.mk₁ g)).base =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌) (ComposableArrows.mk₁ (a.toFam.map g)) :=
    (ConcreteCategory.congr_hom (congr_app hx (op ⦋1⦌)) _).trans
      (congrArg ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)) (nerveMap_app_mk₁ _ _))
  have key : ∀ σ : snglrTensorNerve _⦋1⦌, σ = (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (a.toFam.map g)) → IsExhaustiveHom ((CoherentNerve.underlying σ).map
        (CoherentNerve.edgePath (ULift.up (0 : Fin 2)) (ULift.up 1) (Fin.zero_le _))) := by
    rintro _ rfl
    exact Eq.mpr (congrArg IsExhaustiveHom
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)) hg
  exact key _ e

variable {b : MemberDiagram (cylinderIndex J)} {Y : nerve (Fin 2 × Fam.{0} J) ⟶ mfldTensor B P}

/-- Families of embeddings onto the members are exhaustive. -/
theorem isExhaustiveHom_along (X : Fam.{0} J)
    (hb : ∀ i : Fin X.card, Function.Surjective fun x =>
      (b.functor.map (Element.hom (I := cylinderIndex J) (i := i) (j := i) (along X) rfl)).1
        (0, x)) :
    IsExhaustiveHom (b.toFam.map (along X)) := fun ⟨i, y⟩ => by
  obtain ⟨x, hx⟩ := hb i y
  exact ⟨⟨i, x⟩, rfl, hx⟩

/-- The edge along the interval at a family is coCartesian when the embeddings are onto. -/
theorem isCoCartesianEdge_along [IsManifoldProperty P]
    (hY : Y ≫ alongMembers.toBase _ _ _ = b.base) (X : Fam.{0} J)
    (hb : ∀ i : Fin X.card, Function.Surjective fun x =>
      (b.functor.map (Element.hom (I := cylinderIndex J) (i := i) (j := i) (along X) rfl)).1
        (0, x)) :
    InfinityCat.IsCoCartesianEdge (mfldTensor.proj B P)
      (Y.app (op ⦋1⦌) (ComposableArrows.mk₁ (along X))) :=
  BManifold.isCoCartesianEdge_of_isExhaustive _
    (isExhaustiveHom_edgeMor hY _ (isExhaustiveHom_along X hb))

/-- If the embeddings of the members along the interval are onto, the two ends are equivalent. -/
theorem areNaturallyEquivalentOver_of_surjective [IsManifoldProperty P]
    (hY : Y ≫ alongMembers.toBase _ _ _ = b.base)
    (hb : ∀ (X : Fam.{0} J) (i : Fin X.card), Function.Surjective fun x =>
      (b.functor.map (Element.hom (I := cylinderIndex J) (i := i) (j := i) (along X) rfl)).1
        (0, x)) :
    AreNaturallyEquivalentOver (mfldTensor.proj B P)
      (nerveMap (CategoryTheory.Prod.sectR 0 (Fam.{0} J)) ≫ Y)
      (nerveMap (CategoryTheory.Prod.sectR 1 (Fam.{0} J)) ≫ Y) := by
  have hp : Y ≫ mfldTensor.proj B P = nerveMap (cylinderIndex J) := comp_proj_eq hY
  let h : nerve (Fam.{0} J) ⊗ Δ[1] ⟶ mfldTensor B P := ChainFactorization.nerveCylinder _ ≫ Y
  have hq : h ≫ mfldTensor.proj B P = fst _ _ ≫
      (nerveMap (CategoryTheory.Prod.sectR 0 (Fam.{0} J)) ≫ Y) ≫ mfldTensor.proj B P := by
    rw [Category.assoc, Category.assoc, hp]
    rfl
  have he : ∀ k, InfinityCat.IsCoCartesianEdge (mfldTensor.proj B P)
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h)) := fun k => by
    obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
    rw [InfinityCat.component_eq_app_σ h (nerveEquiv.symm X)]
    have e : (ChainFactorization.nerveCylinder (Fam.{0} J)).app (op ⦋1⦌)
        (((nerve (Fam.{0} J)).σ 0 (nerveEquiv.symm X), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{1}))) :
          (nerve (Fam.{0} J) ⊗ Δ[1] : SSet.{1}) _⦋1⦌) = ComposableArrows.mk₁ (along X) :=
      ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (congrArg (fun t => InfinityCat.IsCoCartesianEdge (mfldTensor.proj B P)
      (Y.app (op ⦋1⦌) t)) e).mpr (isCoCartesianEdge_along hY X (hb X))
  have hP := BManifold.isCoCartesianFibration_mfldTensor B P
  exact ⟨hP.1, h, rfl, rfl, hq, fun k =>
    ⟨⟨_, InfinityCat.mem_fibre_of_app_eq (SimplexCategory.σ 0)
      (InfinityCat.app_component_eq hq k)⟩, rfl,
      InfinityCat.Straightening.isInvertibleEdge_fibre hP _ (he k)⟩⟩

end Checks.CollarAlgebra
