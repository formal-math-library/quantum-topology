import Canon.FusionFieldTheory.Framed.Proofs.Dualizable.ArrowEdges
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.Lemmas.CobordismLow.DimensionOne.BarPairing
import Canon.Lemmas.CobordismLow.DimensionOne.HoDiagram
import Canon.Lemmas.HigherCat.AdjunctionNamed

/-!
# Adjunctions of the bar construction with named unit and counit

An exact pairing in the homotopy category of a symmetric monoidal complete Segal space gives an
adjunction cell of its bar construction whose unit and counit have the components of the
coevaluation and the evaluation.

## Main results

* `CobordismLurie.DualizablePart.exists_unitCounitCellOf_of_exactPairing`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DualLink CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Dualizable (arrowClass)

noncomputable section

namespace CobordismLurie.DualizablePart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1} (hC : IsSymmetricMonoidalComplete C)

/-- The component among the cells of the bar construction of a morphism of the value at `⟨1⟩`. -/
def barClass {p q : gammaLevel (hoDiagram C) 1} (f : p ⟶ q) :
    SSet.π₀ ((((deloopingSpace C).cells 1) _⦋1⦌) _⦋1⦌) :=
  SSet.mapπ₀ (((barSpaceIso C).inv.app (op ⦋1⦌)).app (op ⦋1⦌)) (levelArrow hC.1 f).edgeClass

include hC in
/-- The value at `⟨1⟩` is a complete Segal space. -/
theorem isCompleteSegalSpace_levelOne :
    IsCompleteSegalSpace (C.obj (1 : ℕ)).zeroSlice :=
  isCompleteSegalSpace_zeroSlice (hC.2 (1 : ℕ))

/-- The arrow of a morphism has the component of edges of that morphism. -/
theorem edgeClass_levelArrow {p q : gammaLevel (hoDiagram C) 1} (f : p ⟶ q) :
    (levelArrow hC.1 f).edgeClass = arrowClass (hC.2 (1 : ℕ)) (x := p.as) (y := q.as) f := by
  obtain ⟨a, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hC.1 (1 : ℕ)) f
  refine (congrArg HoArrow.edgeClass (hoArrow_homMk _ a)).trans ?_
  exact (SSet.mapπ₀_mk _ _).trans (FusionFieldTheory.Dualizable.arrowClass_homMk _ a).symm

/-- Composing with isomorphisms keeps the component. -/
theorem barClass_conj {p p' q q' : gammaLevel (hoDiagram C) 1} (a : p' ≅ p) (f : p ⟶ q)
    (b : q ≅ q') : barClass hC (a.hom ≫ f ≫ b.hom) = barClass hC f := by
  refine congrArg (SSet.mapπ₀ _) ((edgeClass_levelArrow hC _).trans
    (Eq.trans ?_ (edgeClass_levelArrow hC f).symm))
  exact (@FusionFieldTheory.Dualizable.arrowClass_comp_left _ _ (hC.2 (1 : ℕ)) p'.as p.as q'.as
    a.hom a.isIso_hom (f ≫ b.hom)).trans
    (@FusionFieldTheory.Dualizable.arrowClass_comp_right _ _ (hC.2 (1 : ℕ)) p.as q.as q'.as
      f b.hom b.isIso_hom)

include hC in
/-- An edge of a point over `⟨4⟩` lies in the component of any isomorphic object. -/
theorem π₀_edgeOf_eq {W : gammaLevel (hoDiagram C) 4} (a b : Fin 5) (h : a ≤ b)
    {x : (C.obj (1 : ℕ)).Obj} (i : (gammaPr (hoDiagram C) (edge a b h)).obj W ≅ hoCat.mk x) :
    SSet.π₀.mk (edgeOf ((deloopingSpace C).cells 1)
        ((((barSpaceIso C).inv.app (op ⦋4⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          ((C.obj (4 : ℕ)).objZero W.as)) a b) =
      SSet.π₀.mk (deloopingArrow C x) := by
  refine (π₀_mk_edgeOf_map (barSpaceIso C).inv _ a b).trans ?_
  refine Eq.trans ?_ (congrArg SSet.π₀.mk (barSpaceIso_inv_hom C (deloopingArrow C x)))
  refine Eq.trans ?_ (SSet.mapπ₀_mk _ _)
  refine congrArg (SSet.mapπ₀ _) ?_
  rw [edgeOf_objZero C W a b h, barSpaceIso_deloopingArrow]
  exact π₀_eq_of_isIso_arrow (isCompleteSegalSpace_levelOne hC) (levelArrow hC.1 i.hom)
    ((isIso_hoArrow_iff _ _).2 i.isIso_hom)

/-- An adjunction cell in the homotopy categories gives one of the bar construction, whose unit
and counit are its two outer faces. -/
theorem unitCounitCellOf_of_adjunctionData {W : gammaLevel (hoDiagram C) 4}
    (c : AdjunctionData (hoDiagram C) W) :
    UnitCounitCellOf (barSpace C) ((C.obj (4 : ℕ)).objZero W.as)
      (levelArrow hC.1 (face 0 c.C : (gammaPr (hoDiagram C) (edge 1 1)).obj W ⟶
        (gammaPr (hoDiagram C) (edge 1 3)).obj W))
      (levelArrow hC.1 (face 2 c.D : (gammaPr (hoDiagram C) (edge 0 2)).obj W ⟶
        (gammaPr (hoDiagram C) (edge 2 2)).obj W)) := by
  have idEdge : ∀ (a b : Fin 5) (h : a ≤ b),
      HoArrow.id (edgeOf (barSpace C) ((C.obj (4 : ℕ)).objZero W.as) a b) =
        levelArrow hC.1 (𝟙 ((gammaPr (hoDiagram C) (edge a b h)).obj W)) := fun a b h =>
    (congrArg HoArrow.id (edgeOf_objZero C W a b h)).trans (hoArrow_id _ _).symm
  refine ⟨levelArrow hC.1 c.T.hom, levelArrow hC.1 c.T.inv,
    levelArrow hC.1 (face 2 c.A : (gammaPr (hoDiagram C) (edge 3 3)).obj W ⟶
      (gammaPr (hoDiagram C) (edge 1 3)).obj W),
    levelArrow hC.1 (face 0 c.B : (gammaPr (hoDiagram C) (edge 2 4)).obj W ⟶
      (gammaPr (hoDiagram C) (edge 2 2)).obj W), _, _, _, _,
    (triangleOf_objZero C W 0 1 2).symm, (triangleOf_objZero C W 2 3 4).symm,
    hoArrow_id _ _ ▸ (isComposite_hoArrow_iff _ _ _ _).2 c.T.hom_inv_id,
    hoArrow_id _ _ ▸ (isComposite_hoArrow_iff _ _ _ _).2 c.T.inv_hom_id,
    (edgeOf_objZero C W 1 1).symm, (edgeOf_objZero C W 1 3).symm,
    (edgeOf_objZero C W 0 2).symm, (edgeOf_objZero C W 2 2).symm, ?_, ?_,
    ⟨levelArrow hC.1 c.C, (triangleOf_objZero C W 0 1 1).symm, (triangleOf_objZero C W 0 1 3).symm,
      (levelArrow_image hC.1 _ _ _ c.C).trans
        ((congrArg (levelArrow hC.1) c.face_C).trans (idEdge 0 1 (by decide)).symm),
      levelArrow_image hC.1 _ _ _ c.C, rfl⟩,
    ⟨levelArrow hC.1 c.D, (triangleOf_objZero C W 0 2 3).symm, (triangleOf_objZero C W 2 2 3).symm,
      levelArrow_image hC.1 _ _ _ c.D, (levelArrow_image hC.1 _ _ _ c.D).trans
        ((congrArg (levelArrow hC.1) c.face_D).trans (idEdge 2 3 (by decide)).symm), rfl⟩,
    ⟨levelArrow hC.1 c.A, (triangleOf_objZero C W 3 3 4).symm, (triangleOf_objZero C W 1 3 4).symm,
      levelArrow_image hC.1 _ _ _ c.A, (levelArrow_image hC.1 _ _ _ c.A).trans
        ((congrArg (levelArrow hC.1) c.face_A).trans (idEdge 3 4 (by decide)).symm), rfl⟩,
    ⟨levelArrow hC.1 c.B, (triangleOf_objZero C W 1 2 4).symm, (triangleOf_objZero C W 1 2 2).symm,
      (levelArrow_image hC.1 _ _ _ c.B).trans
        ((congrArg (levelArrow hC.1) c.face_B).trans (idEdge 1 2 (by decide)).symm),
      levelArrow_image hC.1 _ _ _ c.B, rfl⟩, ?_, ?_⟩
  · exact (isComposite_congr ((congrArg (HoArrow.map ((barSpace C).σ 0))
      ((congrArg (HoArrow.map ((barSpace C).δ 1)) (levelArrow_image hC.1 _ _ _ c.T.inv)).trans
        (levelArrow_image hC.1 _ _ _ _))).trans (levelArrow_image hC.1 _ _ _ _))
      rfl rfl).2 ((isComposite_hoArrow_iff _ _ _ _).2 c.unit_eq.symm)
  · exact (isComposite_congr (levelArrow_image hC.1 _ _ _ c.T.inv) rfl rfl).2
      ((isComposite_hoArrow_iff _ _ _ _).2 c.counit_eq.symm)
  · exact ⟨_, (isComposite_congr (levelArrow_image hC.1 _ _ _ c.A)
      (levelArrow_image hC.1 _ _ _ c.B) rfl).2 (isComposite_hoArrow _ _ _),
      (isComposite_congr (levelArrow_image hC.1 _ _ _ c.T.hom) rfl (idEdge 1 2 (by decide))).2
        ((isComposite_hoArrow_iff _ _ _ _).2 c.left_triangle)⟩
  · exact ⟨_, (isComposite_congr (levelArrow_image hC.1 _ _ _ c.C)
      (levelArrow_image hC.1 _ _ _ c.D) rfl).2 (isComposite_hoArrow _ _ _),
      (isComposite_congr rfl (levelArrow_image hC.1 _ _ _ c.T.inv) (idEdge 0 1 (by decide))).2
        ((isComposite_hoArrow_iff _ _ _ _).2 ((Category.assoc _ _ _).trans c.right_triangle))⟩

/-- **An exact pairing gives an adjunction cell of the bar construction** with the components of
its coevaluation and evaluation. -/
theorem exists_unitCounitCellOf_of_exactPairing {x y : gammaLevel (hoDiagram C) 1}
    (p : letI : MonoidalCategory (gammaLevel (hoDiagram C) 1) :=
        (segalDiagram_hoDiagram hC.1).monoidalCategory
      ExactPairing x y) :
    letI : MonoidalCategory (gammaLevel (hoDiagram C) 1) :=
      (segalDiagram_hoDiagram hC.1).monoidalCategory
    ∃ (ω : levelPoint ((deloopingSpace C).cells 1) 4)
      (η ε : HoArrow (((deloopingSpace C).cells 1) _⦋1⦌)),
      UnitCounitCellOf ((deloopingSpace C).cells 1) ω η ε ∧
        SSet.π₀.mk (edgeOf ((deloopingSpace C).cells 1) ω 1 2) =
          SSet.π₀.mk (deloopingArrow C x.as) ∧
        SSet.π₀.mk (edgeOf ((deloopingSpace C).cells 1) ω 2 3) =
          SSet.π₀.mk (deloopingArrow C y.as) ∧
        η.edgeClass = barClass hC p.coevaluation' ∧ ε.edgeClass = barClass hC p.evaluation' := by
  let := (segalDiagram_hoDiagram hC.1).monoidalCategory
  obtain ⟨W, c, ⟨i⟩, ⟨j⟩, ⟨a, b, hη⟩, ⟨a', b', hε⟩⟩ :=
    exists_adjunctionData_faces (segalDiagram_hoDiagram hC.1) x y p
  refine ⟨_, _, _, (unitCounitCellOf_of_adjunctionData hC c).map (barSpaceIso C).inv,
    π₀_edgeOf_eq hC 1 2 _ i, π₀_edgeOf_eq hC 2 3 _ j, ?_, ?_⟩
  · exact (FusionFieldTheory.edgeClass_map _ _).trans
      ((congrArg (barClass hC) hη).trans (barClass_conj hC a _ b))
  · exact (FusionFieldTheory.edgeClass_map _ _).trans
      ((congrArg (barClass hC) hε).trans (barClass_conj hC a' _ b'))

end CobordismLurie.DualizablePart
