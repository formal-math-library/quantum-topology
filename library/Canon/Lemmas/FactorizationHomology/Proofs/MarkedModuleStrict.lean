/-
Maps of marked discs with the values of a braided module category up to equivalence.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Existence.DiskAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.Existence.MarkedUnmarked
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedSymMon
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.UnmarkedKanExtension
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalenceStrict
import Canon.Bridge.Proofs.InfinityCat.Rectification.EquivalentEdges
import Canon.FactorizationHomology.MarkedPointModule
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.CoCartesianSameSource

/-!
# The values at a marked disc may be taken strictly

A map from marked discs that gives the marked plane a braided module category has the action
functor and the tensor product themselves as its values on the standard embeddings.  This is no
restriction: a symmetric monoidal functor on marked discs whose values on the standard simplices
are equivalent to these, naturally and over the finite pointed sets, is equivalent over the finite
pointed sets to one that has them.

## Main results

* `FactorizationHomology.Mkd2Op.isSymMonFunctor_unmarkedDiscs`: the inclusion of discs in marked
  discs is symmetric monoidal.
* `FactorizationHomology.exists_isMarkedPointModuleOf`
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve
open PrTensor (PrOp)

noncomputable section

namespace FactorizationHomology

open MarkedPointSurface Bridge

namespace Mkd2Op

/-- The inclusion of surfaces in marked surfaces keeps coCartesian edges. -/
theorem isCoCartesianEdge_unmarked {e : (Mfld2Op.{w + 1} false).1 _⦋1⦌}
    (he : IsCoCartesianEdge (Mfld2Op.{w + 1} false).2 e) :
    IsCoCartesianEdge (Mkd2Op.{w + 1}).2 (unmarked.app _ e) := by
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  choose S inc _ hS using fun j : Fin Y.1 =>
    exists_isDisjointUnion (U := Surface.forget.{w + 1} false)
      (Surface.continuous_comp.{w + 1} false) (fun _ => True)
      ⟨(Surface.plane.{w + 1} false).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z⟩
      (fun A B _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
        ⟨S, inl, inr, trivial, h⟩)
      {i : Fin X.1 // Fam.Hom.index F i = some j} (fun i => X.2 i) fun _ => trivial
  let u := Fam.pushHom X (Fam.Hom.index F) S inc hS
  have hu : IsMarkedCover (unmarkFam.map u) := fun j y => by
    obtain ⟨i, x, rfl⟩ := Set.iUnion_eq_univ_iff.1 (hS j).2.2.1 y
    have hi : (unmarkFam.map u).1 i.1 = Sum.inr ⟨j, unmarkedFunctor.map (inc j i)⟩ :=
      congrArg (mapComponent (hC := Surface.continuous_comp.{w + 1} false)
        (U' := MarkedPointSurface.forget) (hC' := MarkedPointSurface.continuous_comp.{w + 1})
          unmarkedFunctor) (Fam.pushHom_apply_of_eq_some X (Fam.Hom.index F) S inc hS i.2)
    refine ⟨i.1, Fam.Hom.index_of_eq_inr _ hi, x, ?_⟩
    rw [slot_eq _ _ hi]
    rfl
  have : SSet.Quasicategory NFin.{w + 2} :=
    inferInstanceAs (nerve FinPtd.{w + 2}).Quasicategory
  refine IsCoCartesianEdge.app_of_same_source isSymmetricMonoidal_surfaces.isCoCartesianFibration.1
    innerFibration_mkd2Op unmarked he (isCoCartesianEdge_edge_pushHom X _ S inc hS)
    ((δ_one_edge F).trans (δ_one_edge u).symm) ?_ ?_
  · exact (proj_app_edge u).trans ((congrArg (fun β : Fin X.1 → Option (Fin Y.1) =>
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} X.1) (X₁ := FinPtd.of.{w + 2} Y.1) β)
        (Fam.index_pushHom X _ S inc hS)).trans (proj_app_edge F).symm)
  · exact (congrArg (IsCoCartesianEdge _) (Subtype.ext (unmarkedNerveMap_edge u))).mpr
      hu.isCoCartesianEdge

/-- **The inclusion of discs in marked discs is symmetric monoidal.** -/
theorem isSymMonFunctor_unmarkedDiscs :
    IsSymMonFunctor ((Disk2Op.{w + 1} false false).ι ≫ (Mfld2Op.{w + 1} false).2)
      ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) unmarkedDiscs := by
  refine ⟨?_, fun e he => (isCoCartesianEdge_fullSubcomplex_ι _ _).comp_of_app
    (isCoCartesianEdge_unmarked (isCoCartesianEdge_of_disk e he))⟩
  rw [← Category.assoc, unmarkedDiscs_ι, Category.assoc, unmarked_comp_proj]

end Mkd2Op

variable {k : Type w} [CommRing k] {A M : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] [MonoidalRightAction A.carrier M.carrier]
  {E : TensorCat.BraidedModuleCategory A.carrier M.carrier} {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {H : (Disk2MkdOp.{w + 1}).toSSet ⟶ PrOp.{w} k}

/-- **The values at a marked disc may be taken strictly.**  Let the values of a symmetric monoidal
functor on marked discs be equivalent, on a part with the standard simplices, to the functors and
isomorphisms of a braided module category.  Then it is equivalent to one that gives the marked plane
this braided module category. -/
theorem exists_isMarkedPointModuleOf
    (h : IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H)
    {W : (Disk2MkdOp.{w + 1}).toSSet.Subcomplex} {v : W.toSSet ⟶ PrOp.{w} k}
    (e : AreNaturallyEquivalentOver (PrOp.proj k) (W.ι ≫ H) v)
    (hu : Mkd2Op.unmarkedDiscs.app _ (Disk2Op.embeddingEdge Disk2Op.unitMap) ∈ W.obj _)
    (hc : ∀ i, Mkd2Op.unmarkedDiscs.app _ (Disk2Op.relationCells i) ∈ W.obj _)
    (hA : IsBalancedBraidedImage v A θ ⟨_, hu⟩ fun i => ⟨_, hc i⟩)
    {tensor left assoc unit₂ unit loop x y : W.toSSet _⦋2⦌}
    (hcells : AreMarkedPlaneCells tensor.1.1 left.1.1 assoc.1.1 unit₂.1.1 unit.1.1 loop.1.1)
    (hact : PrOp.CarriesRightAction A M (v.app _ tensor) (v.app _ left) (v.app _ assoc)
      (v.app _ unit₂) (v.app _ unit)) (hE : PrOp.IsMonodromyCell A M E (v.app _ loop))
    (hxy : Mkd2Op.IsMulBesideLifts x.1.1 y.1.1)
    (hb : PrOp.IsTensorBeside A M (v.app _ x) (v.app _ y)) :
    ∃ H', AreNaturallyEquivalentOver (PrOp.proj k) H H' ∧ IsMarkedPointModuleOf H' A M E := by
  have hin := e.innerFibration
  have : SSet.Quasicategory (PrOp.{w} k) :=
    @SSet.quasicategory_of_innerFibration _ _ (PrOp.proj k) hin
      (inferInstanceAs (nerve FinPtd.{w + 2}).Quasicategory)
  obtain ⟨H', hH', rfl⟩ := e.exists_extension
  have hs : IsSymMonFunctor ((Disk2MkdOp.{w + 1}).ι ≫ (Mkd2Op.{w + 1}).2) (PrOp.proj k) H' := by
    refine ⟨?_, fun x hx => hH'.isCoCartesianEdge hin (h.2 x hx)⟩
    obtain ⟨-, G, -, h₁, hG, -⟩ := hH'
    exact (congrArg (· ≫ PrOp.proj k) h₁).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (SSet.ι₁ ≫ ·) hG).trans ((SSet.ι₁_fst_assoc _ _).trans h.1)))
  exact ⟨H', hH', ⟨_, _, _, _, _, _, hcells, hact, hE⟩, ⟨_, _, hxy, hb⟩,
    ⟨θ, ⟨isSymmetricMonoidal_proj k, (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs.1).trans
      Mkd2Op.isSymMonFunctor_unmarkedDiscs.1),
      fun x hx => hs.2 _ (Mkd2Op.isSymMonFunctor_unmarkedDiscs.2 x hx)⟩, hA⟩, hs⟩

end FactorizationHomology

end
