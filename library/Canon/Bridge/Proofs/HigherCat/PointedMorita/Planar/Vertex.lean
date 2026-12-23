import Canon.Bridge.Proofs.HigherCat.PointedMorita.Binding.SectionVertex
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.Ride
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.CompositePullback
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.BinaryComposite
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.Cells
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.LeftExtended

/-!
# The cells of curves

A curve in a direction carries a cell of the space of composite algebras at `(⟨p⟩, v)` to a family
at `(⟨p'⟩, v')`: the cell restricted along the lines and pushed along the fold. It is again a
family of algebras, and a cell as soon as it is composite, as it always is at binary indices.

## Main definitions and results

* `Canon.Planar.curveFamily`, `Canon.Planar.curveVertex`
* `Canon.Planar.curveCell`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

noncomputable section

namespace Canon.Planar

variable {m : ℕ} {p p' : SegalGamma} {A : SimplexCategory}

/-- A composite family of algebras is one of composite algebras, along all maps of indices and of
finite pointed sets, when relative tensor products are good. -/
theorem isMoritaFamily_of_composite {S : SymmetricMonoidalQuasicategory.{u}} (hm : 1 ≤ m)
    (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m)) {v : MultiSimplex (m + 1)}
    (B : BimoduleFamily ((S.gridDiagram m).obj p) v) (hB : B.IsRelativeTensorComposite) :
    IsMoritaFamily (S.gridDiagram m) B.toSection := by
  refine S.hasStableFamilies_gridDiagram_of_good hm hgood p _ (B.isMoritaFamily
    ((Functor.const (Discrete PUnit.{1})).obj ((S.gridDiagram m).obj p)) (j := ⟨⟨⟩⟩) ?_)
  intro j' f v' g i r
  obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) _ _
  have h := S.isCompositeAlgebra_pullback_of_good hm hgood
    (B.isAlgebra ((g (Fin.last m)).toOrderHom i)) (hB ((g (Fin.last m)).toOrderHom i))
    ((MultiSimplex.firstIndices m).map g)
  exact h

/-- An algebra carries the lines over an inert map to an edge which the fold turns into an
equivalence. -/
theorem isEquivalenceEdge_rideFold {S : SymmetricMonoidalQuasicategory.{u}} {m : ℕ}
    {k k₀ : MultiSimplex m} {p p' : SegalGamma} {A : SimplexCategory} (C : Curve p p' A)
    (hC : C.IsValid) (r : k ⟶ k₀) (y : Fin m) (a : k y ⟶ A)
    (t : NerveSection (nerveMap (Over.forget k₀).op) ((S.gridDiagram m).obj p))
    (ht : t.PreservesCocartesian (MultiSimplex.inert m)) (e : ComposableArrows (Over k)ᵒᵖ 1)
    (he : MultiSimplex.IsInert e.hom.unop.left) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' ((S.diagram.map ((rideFold C r y a hC).app e.right)).app _
      (t.app (m := op ⦋1⦌) ((nerveMap (rideOver C r y a)).app (op ⦋1⦌) e)))) := by
  have h := isEquivalenceEdge_map_arrowValue t ht ((rideOver C r y a).map e.hom)
    (rideFoldMap C r y a e.right.unop) fun c j hj i ↦ ride_inert C r y a hC e.hom.unop he j hj i
  have hx : ((nerveMap (rideOver C r y a)).app (op ⦋1⦌) e : ComposableArrows (Over k₀)ᵒᵖ 1) =
      ComposableArrows.mk₁ ((rideOver C r y a).map e.hom) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ h
  exact congrArg ((S.diagram.map (rideFoldMap C r y a e.right.unop)).app (op ⦋1⦌)) (eq_of_heq (NerveSection.app_heq t hx.symm))

variable {S : SymmetricMonoidalQuasicategory.{u}} {v v' : MultiSimplex (m + 1)}
  (C : Curve p p' A) (hC : C.IsValid) (r : v' ⟶ v) (y : Fin m) (a : v' y.castSucc ⟶ A)

/-- The section of a curve in the direction `y` applied to a section. -/
def curveSection (s : NerveSection (moritaProjection v ⦋0⦌) ((S.gridDiagram m).obj p)) :
    NerveSection (moritaProjection v' ⦋0⦌) ((S.gridDiagram m).obj p') :=
  pushFamily (K := levelIndex p m) (F := S.diagram)
    (G₀ := (Over.forget ((MultiSimplex.firstIndices m).obj v)).op) s
    (rideOver C ((MultiSimplex.firstIndices m).map r) y a)
    (SSet.stdSimplex.map (r (Fin.last m)) ⊗ₘ 𝟙 _)
    (rideFold C ((MultiSimplex.firstIndices m).map r) y a hC)

theorem curveSection_atVertex_app
    (s : NerveSection (moritaProjection v ⦋0⦌) ((S.gridDiagram m).obj p))
    (i : Fin ((v' (Fin.last m)).len + 1)) {d : SimplexCategoryᵒᵖ}
    (e : (nerve (Over ((MultiSimplex.firstIndices m).obj v'))ᵒᵖ).obj d) :
    ((curveSection C hC r y a s).atVertex i 0).app e =
      (S.diagram.map ((rideFold C ((MultiSimplex.firstIndices m).map r) y a hC).app
        (NerveSection.chain (fst _ _) ((moritaVertex v' ⦋0⦌ i 0).app d e)).right)).app d
        ((s.atVertex ((r (Fin.last m)).toOrderHom i) 0).app
          ((nerveMap (rideOver C ((MultiSimplex.firstIndices m).map r) y a)).app d e)) :=
  rfl

theorem isAlgebra_curveSection
    (s : NerveSection (moritaProjection v ⦋0⦌) ((S.gridDiagram m).obj p))
    (hs : ∀ i, (s.atVertex i 0).PreservesCocartesian (MultiSimplex.inert m))
    (i : Fin ((v' (Fin.last m)).len + 1)) :
    ((curveSection C hC r y a s).atVertex i 0).PreservesCocartesian (MultiSimplex.inert m) := by
  intro e _ he
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ (isEquivalenceEdge_rideFold C hC
    ((MultiSimplex.firstIndices m).map r) y a _ (hs ((r (Fin.last m)).toOrderHom i)) e he)
  exact (curveSection_atVertex_app C hC r y a s i (d := op ⦋1⦌) e).symm

/-- A curve applied to a cell is a family of algebras. -/
def curveFamily (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    BimoduleFamily ((S.gridDiagram m).obj p') v' where
  toSection := curveSection C hC r y a x.1
  isAlgebra := isAlgebra_curveSection C hC r y a x.1 fun i ↦ x.2.1 i 0

/-- The cell of a curve whose family is composite. -/
def curveCell (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
    (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌)
    (h : (curveFamily C hC r y a x).IsRelativeTensorComposite) :
    ((S.moritaGamma m).obj (p', op v')) _⦋0⦌ :=
  ⟨curveSection C hC r y a x.1,
    isMoritaFamily_of_composite (Nat.one_le_of_lt y.isLt) hgood (curveFamily C hC r y a x) h⟩

/-- At binary indices the family of a curve is composite. -/
theorem isRelativeTensorComposite_curveFamily (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌)
    (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1) :
    (curveFamily C hC r y a x).IsRelativeTensorComposite := fun _ ↦
  have : SSet.Quasicategory (((S.gridDiagram m).obj p').obj (op (MultiSimplex.one m))) :=
    S.isQuasicategory _
  isCompositeAlgebra_of_le_one hv _

/-- The cell of a curve at binary indices. -/
def curveVertex (hgood : HasGoodEnRelativeTensorProducts (S.underlyingEn m))
    (hv : ∀ i : Fin m, (v' i.castSucc).len ≤ 1) (x : ((S.moritaGamma m).obj (p, op v)) _⦋0⦌) :
    ((S.moritaGamma m).obj (p', op v')) _⦋0⦌ :=
  curveCell C hC r y a hgood x (isRelativeTensorComposite_curveFamily C hC r y a x hv)

end Canon.Planar
