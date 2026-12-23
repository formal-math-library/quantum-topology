/-
The index maps of data read on a part of an operadic nerve.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.PrOperad.Cells
import Canon.Lemmas.PrOperad.Reading.Cells

/-!
# Index maps of readings

Data over pointed finite sets give a family of categories as many members as the family of its
object, and the reading of a morphism has the index map of its morphism of families.

* `card_readObj`, `index_readHom`: the members and the index maps.
* `ne_none_iff_of_readHom`, `index_readHom_ne_none`: the members that are kept.
-/

open CategoryTheory Simplicial Opposite InfinityCat

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

universe w

variable {C : Type (w + 2)} [Category.{w + 1} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type (w + 1)} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {C' : Type (w + 2)} [Category.{w + 1} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {P : NervePart U hC C'} {k : Type w} [CommRing k] {D : CellMap k (P.sub : SSet.{w + 2})}
  (hD : D.toHom ≫ PrOp.proj k = P.sub.ι ≫ OperadicNerve.proj U hC) {X Y : {X : C' // P.mem X}}

include hD

/-- A family of categories has as many members as the family of its object. -/
theorem card_readObj (X : {X : C' // P.mem X}) :
    (readObj D X).1 = (P.toFam.obj X.1).1 := by
  have h := congrArg (fun F : ComposableArrows FinPtd.{w + 2} 0 => FinPtd.card (F.obj 0))
    (ConcreteCategory.congr_hom (congr_app hD (op ⦋0⦌)) (partVertex X))
  refine (congrArg Sigma.fst (D.obj_eq_family (partVertex X))).trans ?_
  exact h

/-- The index map of the reading of a morphism is that of its morphism of families. -/
theorem index_readHom (f : X.1 ⟶ Y.1) (i : Fin (P.toFam.obj X.1).1) :
    (Hom.index (readHom D f) (Fin.cast (card_readObj hD X).symm i)).map
        (Fin.cast (card_readObj hD Y)) = OperadicNerve.Fam.Hom.index (P.toFam.map f) i := by
  have h : ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} (readObj D X).1)
      (X₁ := FinPtd.of (readObj D Y).1) (Hom.index (readHom D f)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of.{w + 2} (P.toFam.obj X.1).1)
        (X₁ := FinPtd.of (P.toFam.obj Y.1).1) (OperadicNerve.Fam.Hom.index (P.toFam.map f)) :=
    (PrOp.proj_app_edge (readHom D f)).symm.trans
      ((congrArg (fun E => (PrOp.proj k).app (op ⦋1⦌) E) (D.toHom_app_edge (partEdge f)).symm).trans
        ((ConcreteCategory.congr_hom (congr_app hD (op ⦋1⦌)) (partEdge f).edge).trans
          (OperadicNerve.proj_app_edge _)))
  generalize Hom.index (readHom D f) = α at h ⊢
  generalize card_readObj hD X = e₁
  generalize card_readObj hD Y = e₂
  revert α e₁ e₂
  generalize (readObj D X).1 = n
  generalize (readObj D Y).1 = m
  intro α h e₁ e₂
  subst e₁ e₂
  obtain ⟨h₀, h₁, h₂⟩ := (InfinityCat.mk₁_eq_mk₁_iff _ _).1 h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h₂
  simp [h₂]

/-- The reading of a morphism keeps the members that the morphism keeps. -/
theorem ne_none_iff_of_readHom (f : X.1 ⟶ Y.1) (i : Fin (readObj D X).1) :
    Hom.index (readHom D f) i ≠ none ↔
      OperadicNerve.Fam.Hom.index (P.toFam.map f) (Fin.cast (card_readObj hD X) i) ≠ none := by
  rw [← index_readHom hD f]
  exact not_congr Option.map_eq_none_iff.symm

/-- The reading of a morphism that keeps every member keeps every member. -/
theorem index_readHom_ne_none (f : X.1 ⟶ Y.1)
    (hf : ∀ i, OperadicNerve.Fam.Hom.index (P.toFam.map f) i ≠ none) (i : Fin (readObj D X).1) :
    Hom.index (readHom D f) i ≠ none :=
  (ne_none_iff_of_readHom hD f i).2 (hf _)

end FactorizationHomology.Bridge

end
