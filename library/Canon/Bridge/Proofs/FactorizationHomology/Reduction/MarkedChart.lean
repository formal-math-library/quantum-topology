/-
The pushforward along a chart of a map on marked surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTriangleReadings
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedReading
import Canon.Lemmas.PrOperad.Morphisms

/-!
# The pushforward along a chart

A map on marked surfaces over pointed finite sets whose value at the marked plane is a category
sends every chart to a functor from it, and a replacement at an edge has the edge of the morphism
that it is made from.

* `exists_isPointPushforward`: the functor of a chart.
* `CellMap.edge_replacementOfArr`: the edge of a replacement.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam MarkedPointSurface

variable {k : Type w} [CommRing k]

theorem edge_readHom {X Y X' Y' : PrOp.Fam.{w} k} (hX : X = X') (hY : Y = Y') (f : X ⟶ Y) :
    PrOp.edge ((CellMap.readHom hX hY).obj f) = PrOp.edge f := by
  subst hX hY
  rfl

theorem index_readHom_one {X Y X' Y' : PrOp.Fam.{w} k} (hX : X = X') (hY : Y = Y')
    (hX₁ : X.1 = 1) (hY₁ : Y.1 = 1) (hX' : X'.1 = 1) (hY' : Y'.1 = 1) (f : X ⟶ Y)
    (h : (Hom.index f (Fin.cast hX₁.symm 0)).map (Fin.cast hY₁) = some 0) :
    (Hom.index ((CellMap.readHom hX hY).obj f) (Fin.cast hX'.symm 0)).map (Fin.cast hY') =
      some 0 := by
  subst hX hY
  exact h

/-- **A chart goes to a functor from the category of the marked plane.** -/
theorem exists_isPointPushforward {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k}
    (hp : 𝔾 ≫ PrOp.proj k = (Mkd2Op.{w + 1}).2) {S : Surface.{w + 1} false}
    (e : Surface.plane.{w + 1} false ⟶ S) (M : Pr.{w, w, w+1} k)
    (hM : readObj (markedData 𝔾) ⟨⟨Fam.singleObj _ _ markedPlane⟩, trivial⟩ = single M) :
    ∃ (D : Pr.{w, w, w+1} k) (i : M.carrier ⥤ D.carrier), IsPointPushforward 𝔾 e M D i := by
  let X : {_X : coveringClass.{w + 1}.Wide // True} :=
    ⟨⟨Fam.singleObj _ _ markedPlane⟩, trivial⟩
  let Y : {_X : coveringClass.{w + 1}.Wide // True} :=
    ⟨⟨Fam.singleObj _ _ (ofChart e)⟩, trivial⟩
  obtain ⟨D, hD⟩ : ∃ D : Pr.{w, w, w+1} k, readObj (markedData 𝔾) Y = PrOp.Fam.single D := by
    have hY : (readObj (markedData 𝔾) Y).1 = 1 := card_markedData hp Y
    revert hY
    generalize readObj (markedData 𝔾) Y = Z
    obtain ⟨n, v⟩ := Z
    rintro rfl
    exact ⟨v 0, Sigma.ext rfl (heq_of_eq (funext fun i => congrArg v (Subsingleton.elim i 0)))⟩
  let R : single M ⟶ single D :=
    (CellMap.readHom hM hD).obj (readHom (markedData 𝔾) (X := X) (Y := Y) (chartMorphism e))
  have hR : Hom.index R 0 = some 0 := by
    have h := index_readHom_one hM hD (card_markedData hp X) (card_markedData hp Y) rfl rfl
      (readHom (markedData 𝔾) (X := X) (Y := Y) (chartMorphism e))
      ((index_markedData hp (X := X) (Y := Y) (chartMorphism e) (0 : Fin 1)).trans rfl)
    simpa [R] using h
  refine ⟨D, Hom.toFunctor R, Hom.additive_linear_preservesColimits_toFunctor R hR, ?_⟩
  refine (congrArg (fun F : (Mkd2Op.{w + 1}).1 ⟶ PrOp.{w} k => F.app _ (Mkd2Op.chartEdge e))
    (CellMap.toHom_ofHom 𝔾).symm).trans ?_
  refine ((CellMap.ofHom 𝔾).toHom_app_edge
    (partEdge (P := coveringPart.{w}) (X := X) (Y := Y) (chartMorphism e))).trans ?_
  exact (edge_readHom hM hD _).symm.trans (congrArg PrOp.edge (Hom.ofFunctor_toFunctor R hR).symm)

namespace CellMap

/-- A replacement has the edge of the morphism that it is made from. -/
theorem edge_replacementOfArr {K : SSet.{w + 2}} {D : CellMap k K} {a b : K _⦋0⦌}
    {e : SSet.Edge a b} {X Y X' Y' : PrOp.Fam.{w} k} {u : X ⟶ Y}
    (h : (⟨D.obj a, D.obj b, D.map e⟩ : Arr k) = ⟨X, Y, u⟩) (hX : X = X') (hY : Y = Y')
    (R : X' ⟶ Y') (θ : R ⟶ (CellMap.readHom hX hY).obj u) :
    PrOp.edge (replacementOfArr h hX hY R θ).1 = PrOp.edge R := by
  cases h
  subst hX hY
  rfl

end CellMap

end FactorizationHomology.Bridge

end
