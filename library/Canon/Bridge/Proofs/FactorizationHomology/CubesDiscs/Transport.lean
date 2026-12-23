import Canon.Bridge.Proofs.FactorizationHomology.CubesDiscs.FoldSlice
import Canon.Bridge.Proofs.InfinityCat.Rectification.ArrowValues

/-!
# Transport along the folds

For a lift to the simplices with slice sections of a map out of the families of pieces, the values
of the slice sections on the index maps of the folds form a coCartesian transformation on the
foldable simplices of the collage, over the base of the cylinder of the folds.

## Main definitions and results

* `FactorizationHomology.CubeCollage.foldIndex`, `transport`.
* `FactorizationHomology.CubeCollage.ι₀_transport`, `transport_proj`,
  `isCoCartesianEdge_transport`.
-/

universe w

open CategoryTheory MonoidalCategory Simplicial Opposite InfinityCat InfinityCat.Rectification
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace FactorizationHomology.CubeCollage

open Canon.coherentNerve (objAt)

variable {n : ℕ}

/-- The foldable simplices as simplices of the families of pieces. -/
def singles (n : ℕ) : SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⟶ FrOp.{w} n :=
  SSet.uliftFunctor.{w, 0}.map (foldable n).ι ≫ upToFrOp n

/-- The index maps of the folds at the vertices of a simplex of the cylinder commute with those
of its edges. -/
theorem index_foldCylinder_comm {m : SimplexCategoryᵒᵖ}
    (S : (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).obj m)
    (τ : (Δ[1] : SSet.{w}).obj m) {l l' : Fin (m.unop.len + 1)} (g : l ⟶ l') :
    ((FrOp.proj n).app m ((singles n).app m S)).map g ≫
        (FrFam.indexFunctor.{w} n).map
          (sideFold (SSet.stdSimplex.asOrderHom τ l') (objAt S.down.1 ⟨⟨l'⟩⟩)) =
      (FrFam.indexFunctor.{w} n).map
          (sideFold (SSet.stdSimplex.asOrderHom τ l) (objAt S.down.1 ⟨⟨l⟩⟩)) ≫
        ((FrOp.proj n).app m ((foldCylinder n).app m (S, τ))).map g := by
  have hle : (⟨l⟩ : ULift.{0} (Fin (m.unop.len + 1))) ≤ ⟨l'⟩ := leOfHom g
  let e := CoherentNerve.Chains.edge (⟨l⟩ : ULift.{0} (Fin (m.unop.len + 1))) ⟨l'⟩ hle (op ⦋0⦌)
  have h := (isSideLift_sideSimplex.{w} ((SSet.stdSimplex.asOrderHom τ).monotone (leOfHom g))
    (S.down.2.1 ⟨⟨l'⟩⟩) ((S.down.1.map ⟨⟨l⟩⟩ ⟨⟨l'⟩⟩).app (op ⦋0⦌) e)
    (S.down.2.2 ⟨⟨l⟩⟩ ⟨⟨l'⟩⟩ (op ⦋0⦌) e) (stdSimplex.vertex 0)).1
  have h₁ := FrFam.index_simplexMap ((singles n).app m S) (i := ⟨⟨l⟩⟩) (j := ⟨⟨l'⟩⟩) hle e
    (stdSimplex.vertex 0)
  have h₂ := FrFam.index_simplexMap ((foldCylinder n).app m (S, τ)) (i := ⟨⟨l⟩⟩)
    (j := ⟨⟨l'⟩⟩) hle e (stdSimplex.vertex 0)
  refine (congrArg (· ≫ _) h₁.symm).trans ?_
  refine Eq.trans ?_ (congrArg (_ ≫ ·) h₂)
  exact ((FrFam.indexFunctor.{w} n).map_comp _ _).symm.trans
    ((congrArg (FrFam.indexFunctor.{w} n).map h.symm).trans
      ((FrFam.indexFunctor.{w} n).map_comp _ _))

/-- The index maps of the folds as a map from the chain of a simplex to that of its cylinder. -/
def foldTrans {m : SimplexCategoryᵒᵖ}
    (z : (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⊗ Δ[1]).obj m) :
    @Quiver.Hom (ComposableArrows FinPtd.{w} m.unop.len) _
      ((fst _ _ ≫ singles n ≫ FrOp.proj n).app m z)
      ((foldCylinder n ≫ FrOp.proj n).app m z) where
  app l := (FrFam.indexFunctor.{w} n).map
    (sideFold (SSet.stdSimplex.asOrderHom z.2 l) (objAt z.1.down.1 ⟨⟨l⟩⟩))
  naturality _ _ g := index_foldCylinder_comm z.1 z.2 g

/-- The index maps of the folds, as chains of arrows. -/
def foldIndex (n : ℕ) :
    SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⊗ Δ[1] ⟶
      CategoryTheory.nerve (Arrow FinPtd.{w}) :=
  arrowChainMap (fst _ _ ≫ singles n ≫ FrOp.proj n) (foldCylinder n ≫ FrOp.proj n)
    (fun z => foldTrans z) fun _ _ _ => HEq.rfl

variable {V : SSet.{w}} {q : V ⟶ NFin.{w}} (Fl : FrOp.{w} n ⟶ elements q)
  (hl : Fl ≫ elementsBase q = FrOp.proj n)

include hl in
theorem singles_base : (fst _ Δ[1] ≫ singles n ≫ Fl) ≫ elementsBase q =
    foldIndex n ≫ srcNerve FinPtd.{w} :=
  (Category.assoc _ _ _).trans ((congrArg (fst _ Δ[1] ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (singles n ≫ ·) hl))).trans (arrowChainMap_src _ _ _ _).symm)

/-- The values of the slice sections at the index maps of the folds. -/
def transport : SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0}) ⊗ Δ[1] ⟶ V :=
  arrowValues (fst _ _ ≫ singles n ≫ Fl) (foldIndex n) (singles_base Fl hl)

/-- The transport lies over the cylinder of the folds. -/
theorem transport_proj : transport Fl hl ≫ q = foldCylinder n ≫ FrOp.proj n :=
  (arrowValues_comp _ _ _).trans (arrowChainMap_tgt _ _ _ _)

/-- The transport starts at the map. -/
theorem ι₀_transport : SSet.ι₀ ≫ transport Fl hl = singles n ≫ Fl ≫ elementsToTotal q := by
  have hfst : SSet.ι₀ ≫ fst (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})) Δ[1] ≫
      singles n = singles n := rfl
  refine (comp_arrowValues _ _ _ SSet.ι₀).trans
    ((arrowValues_eq_of_idArrow _ _ _ ?_).trans ?_)
  · refine (comp_arrowChainMap_eq_idArrow _ _ _ _ _ ?_ fun y l => ?_).trans ?_
    · refine Eq.trans (congrArg (· ≫ FrOp.proj n) hfst) ?_
      exact (congrArg (· ≫ FrOp.proj n) (ι₀_foldCylinder (n := n))).symm
    · exact heq_of_eq ((FrFam.indexFunctor.{w} n).map_id _)
    · exact congrArg (fun k => SSet.ι₀ ≫ fst _ _ ≫ singles n ≫ k ≫
        nerveMap (idArrow FinPtd.{w})) hl.symm
  · rfl

/-- The transport is coCartesian at every vertex. -/
theorem isCoCartesianEdge_transport
    (v : (SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})) _⦋0⦌) (e : (Δ[1] : SSet.{w}) _⦋1⦌) :
    IsCoCartesianEdge q ((transport Fl hl).app (op ⦋1⦌)
      ((SSet.uliftFunctor.{w, 0}.obj (foldable n : SSet.{0})).map
        (SimplexCategory.σ (0 : Fin 1)).op v, e)) :=
  isCoCartesianEdge_arrowValues _ _ _ _ (s := (singles n ≫ Fl).app _ v)
    (NatTrans.naturality_apply (singles n ≫ Fl) (SimplexCategory.σ (0 : Fin 1)).op v)

end FactorizationHomology.CubeCollage
