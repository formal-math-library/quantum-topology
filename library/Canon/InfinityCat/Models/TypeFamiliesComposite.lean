/-
Constant composite algebras in the types with compatible tensor products.
-/
import Canon.InfinityCat.CompositeAlgebra
import Canon.Lemmas.InfinityCat.TypeFamiliesAlgebra
import Canon.Lemmas.InfinityCat.ActCellConnected

/-!
# Constant composite algebras in the types with compatible tensor products

In a pullback of the symmetric monoidal infinity-category of finite families of types, the
types with the disjoint union as tensor product, along the nerve of the cut functor from the
opposite of `Δⁿ`, the constant map at a type `W` on the objects of `Δⁿ` over `I` is an algebra
all of whose values are copies of `W`.  Its value `W` at a morphism `ξ` from the corolla is the
colimit of its values at the factorisations of `ξ` into an active and a cellular morphism, as
soon as the cells of the middle objects of these factorisations are connected: the tensor
product of copies of `W` over `W` is `W`, where the plain tensor product is the disjoint union
of the copies.

## Main results

* `InfinityCat.TypeFam.exists_composite_constMap`: the colimit over the factorisations of a
  morphism from the corolla.
* `InfinityCat.TypeFam.constAlg`: the constant algebra at a type over `Δ_{/[2]}`, in the types
  with one tensor product.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace TypeFam

section Composite

variable {n : ℕ} {C : SSet.{1}} {t : C ⟶ nerve TypeFam} {p : C ⟶ NDelta.{1} n}
  (sq : IsPullback t p proj (NDelta.cut.{1} n)) (W : Type) {I : Fin n → SimplexCategory}
  (ξ : DeltaN.corolla.{1} n ⟶ DeltaN.of I)

/-- If the cells of the middle objects of the factorisations of `ξ` are connected by the
relation between cells, they are connected by the maps that the cut functor gives on the
morphisms of factorisations. -/
theorem eqvGen_cut_of_eqvGen_cellRel
    (hconn : ∀ p q : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape,
      Relation.EqvGen DeltaN.ActCell.CellRel p q)
    (y z : Σ j : (DeltaN.ActCell ξ)ᵒᵖ, Fin (DeltaN.numCells
      (((DeltaN.ActCell.toOver ξ).op ⋙ (Over.forget (DeltaN.of.{1} I)).op).obj j).unop.shape)) :
    Relation.EqvGen (fun y z : Σ j : (DeltaN.ActCell ξ)ᵒᵖ, Fin (DeltaN.numCells
        (((DeltaN.ActCell.toOver ξ).op ⋙ (Over.forget (DeltaN.of.{1} I)).op).obj j).unop.shape) =>
      ∃ f : y.1 ⟶ z.1, (DeltaN.cut n).map (((DeltaN.ActCell.toOver ξ).op ⋙
        (Over.forget (DeltaN.of.{1} I)).op).map f) y.2 = some z.2) y z := by
  have key : ∀ p q : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape,
      Relation.EqvGen DeltaN.ActCell.CellRel p q →
      Relation.EqvGen (fun y z : Σ j : (DeltaN.ActCell ξ)ᵒᵖ, Fin (DeltaN.numCells
          (((DeltaN.ActCell.toOver ξ).op ⋙
            (Over.forget (DeltaN.of.{1} I)).op).obj j).unop.shape) =>
        ∃ f : y.1 ⟶ z.1, (DeltaN.cut n).map (((DeltaN.ActCell.toOver ξ).op ⋙
          (Over.forget (DeltaN.of.{1} I)).op).map f) y.2 = some z.2)
        ⟨op p.1, DeltaN.cellEquiv p.1.mid.shape p.2⟩
        ⟨op q.1, DeltaN.cellEquiv q.1.mid.shape q.2⟩ := by
    intro p q h
    induction h with
    | rel p q h =>
      obtain ⟨g, hg⟩ := h
      exact Relation.EqvGen.rel _ _ ⟨g.op, (DeltaN.cut_map_eq_some_iff g.1 p.2 q.2).2 hg⟩
    | refl p => exact Relation.EqvGen.refl _
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂
  obtain ⟨⟨a⟩, i⟩ := y
  obtain ⟨⟨b⟩, i'⟩ := z
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv a.mid.shape).surjective i
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv b.mid.shape).surjective i'
  exact key ⟨a, c⟩ ⟨b, c'⟩ (hconn _ _)

include sq in
/-- **The constant algebra at a type is composite at `ξ`.**  In a pullback of the finite
families of types along the nerve of the cut functor, let `ξ` be a morphism from the corolla to
`I` such that the cells of the middle objects of its factorisations into an active and a
cellular morphism are not empty and connected.  Then the values of the constant map at `W` on
the factorisations of `ξ`, pushed forward to the underlying infinity-category, have a colimit
cocone with vertex `W`, the value of the constant map at `ξ`. -/
theorem exists_composite_constMap
    (hne : Nonempty ((a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape))
    (hconn : ∀ p q : (a : DeltaN.ActCell ξ) × DeltaN.Cell a.mid.shape,
      Relation.EqvGen DeltaN.ActCell.CellRel p q) :
    ∃ (G : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[2] ⟶ C)
      (h : nerve (DeltaN.ActCell ξ)ᵒᵖ ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{1}))
      (x : (deltaUnderlying n p : SSet.{1}) _⦋0⦌),
      (_ ◁ stdSimplex.δ 1) ≫ G = nerveCocone (DeltaN.ActCell.cocone ξ) ≫
          constMap (Φ := DeltaN.cut n) sq W (Over.forget (DeltaN.of.{1} I)).op ∧
        IsActivePushforward p ((_ ◁ stdSimplex.δ 2) ≫ G) ∧
        (_ ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n p).ι ∧ IsColimitCocone h x ∧
        t.app (op ⦋0⦌) x.1 = nerveEquiv.symm (single.obj W) := by
  obtain ⟨⟨a₀, c₀⟩⟩ := hne
  obtain ⟨G, h, x, hG₁t, hG₁p, hG₂, hG₀, hcol, -, hx⟩ :=
    exists_prism_constMap sq W
      (F := (DeltaN.ActCell.toOver ξ).op ⋙ (Over.forget (DeltaN.of.{1} I)).op)
      ((Over.forget (DeltaN.of.{1} I)).op.mapCocone (DeltaN.ActCell.cocone ξ)).ι
      (fun j => j.unop.2.1) (op a₀) (DeltaN.cellEquiv a₀.mid.shape c₀)
      (fun y => eqvGen_cut_of_eqvGen_cellRel ξ hconn y _)
  have e0 : nerveCocone (⟨_, ((Over.forget (DeltaN.of.{1} I)).op.mapCocone
      (DeltaN.ActCell.cocone ξ)).ι⟩ : Cocone ((DeltaN.ActCell.toOver ξ).op ⋙
        (Over.forget (DeltaN.of.{1} I)).op)) =
      nerveCocone (DeltaN.ActCell.cocone ξ) ≫ nerveMap (Over.forget (DeltaN.of.{1} I)).op :=
    (nerveCocone_comp_nerveMap (DeltaN.ActCell.cocone ξ) (Over.forget (DeltaN.of.{1} I)).op).symm
  have e1 : nerveMap (Over.forget (DeltaN.of.{1} I)).op ≫ nerveMap (constFam (DeltaN.cut n) W) =
      constMap (Φ := DeltaN.cut n) sq W (Over.forget (DeltaN.of.{1} I)).op ≫ t :=
    (constMap_fst (Φ := DeltaN.cut n) sq W (Over.forget (DeltaN.of.{1} I)).op).symm
  refine ⟨G, h, x, sq.hom_ext ?_ ?_, hG₂, hG₀, hcol, hx⟩
  · exact (Category.assoc _ _ _).trans (hG₁t.trans
      ((nerveCocone_comp_nerveMap _ (constFam (DeltaN.cut n) W)).symm.trans
        ((congrArg (· ≫ nerveMap (constFam (DeltaN.cut n) W)) e0).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ ·) e1).trans
              (Category.assoc _ _ _).symm)))))
  · exact (Category.assoc _ _ _).trans (hG₁p.trans (e0.trans
      ((congrArg (nerveCocone (DeltaN.ActCell.cocone ξ) ≫ ·)
        (constMap_snd (Φ := DeltaN.cut n) sq W (Over.forget (DeltaN.of.{1} I)).op)).symm.trans
          (Category.assoc _ _ _).symm)))

end Composite

section Two

/-- The constant algebra at a type `W` over `Δ_{/[2]}`, in the types with one tensor product:
its value at an object over `[2]` is the family with one copy of `W` for each cell of the
object. -/
noncomputable def constAlg (W : Type) :
    NDelta.over.{1} DeltaN.two ⟶ pullback proj (NDelta.cut.{1} 1) :=
  constMap (Φ := DeltaN.cut 1) (isPullback_deltaProj 1) W
    (Over.forget (DeltaN.of.{1} DeltaN.two)).op

/-- The constant algebra at a type over `Δ_{/[2]}` is an algebra. -/
theorem isDeltaAlg_constAlg (W : Type) :
    IsDeltaAlg (NDelta.overProj DeltaN.two) (deltaProj 1) (constAlg W) :=
  isDeltaAlg_constMap (isPullback_deltaProj 1) W _

/-- The value of the constant algebra at `W` at an object over `[2]` is the family with one
copy of `W` for each cell of the object. -/
theorem deltaVal_constAlg (W : Type) (X : Over (DeltaN.of.{1} DeltaN.two)) :
    deltaVal ((constAlg W).app (op ⦋0⦌) (nerveEquiv.symm (op X))) =
      ⟨DeltaN.numCells X.left.shape, fun _ => W⟩ :=
  (Equiv.eq_symm_apply nerveEquiv).1
    (constMap_app_symm (Φ := DeltaN.cut 1) (isPullback_deltaProj 1) W _ (op X))

/-- The restriction of the constant algebra at `W` over `Δ_{/[2]}` to the cellular objects is
the constant algebra at `W` over the cellular objects over `[2]`. -/
theorem nerveMap_comp_constAlg (W : Type) :
    nerveMap (DeltaN.cellular.{1} DeltaN.two).ι.op ≫ constAlg W = barAlg W :=
  nerveMap_comp_constMap (Φ := DeltaN.cut 1) (isPullback_deltaProj 1) W _ _

end Two

end TypeFam

end InfinityCat
