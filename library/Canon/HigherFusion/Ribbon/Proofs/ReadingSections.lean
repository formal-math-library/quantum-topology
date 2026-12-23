import Canon.HigherFusion.Ribbon.Proofs.SectionTurn
import Canon.HigherFusion.Ribbon.Proofs.SquareReading
import Canon.Lemmas.HigherCat.AlgUpleNerve

/-!
# Sections of the values of a ribbon category read along a functor

A value `a` of a ribbon category at a cell gives one on every box of every picture into that cell,
by restriction and comparison with the delooping.  Read along a functor of the truncation to a
braided category, these values and the edges of the comparison form a section on the pictures,
whose isomorphisms at the ends of the full turn are the morphisms of the paths there.

## Main definitions

* `HigherFusion.RotatedPictureExtension.readingSection A a`: the section of a value.

## Main results

* `HigherFusion.RotatedPictureExtension.readingSection_obj`, `readingSection_iso`: its values.
* `HigherFusion.RotatedPictureExtension.squareValue_readingSection_step`: the ends of the full turn.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat SSet
open CobordismGeneral.NerveFamily

noncomputable section

namespace HigherFusion.RotatedPictureExtension

variable {C : RotatedPictureExtension} {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  {F : BraidedTruncation C.Y ⥤ E} (A : AlongComparisons F) {X : PictureCell}
  (a : (C.G.obj (op X)) _⦋0⦌)

/-- The restrictions of a value along the pictures into its cell, on boxes. -/
def picturePullback : pictureSet X ⋙ discrete ⟶ BoxCell.toPicture.op ⋙ C.G where
  app J := discreteVertexMap fun g => (C.G.map g.down).app (op ⦋0⦌) a
  naturality J J' f := discrete_source_hom_ext fun g => by
    refine (discreteVertexMap_app_zero
      (fun g => (C.G.map g.down).app (op ⦋0⦌) a) ((pictureSet X).map f g)).trans ?_
    refine Eq.trans ?_ (congrArg (((BoxCell.toPicture.op ⋙ C.G).map f).app (op ⦋0⦌))
      (discreteVertexMap_app_zero (fun g => (C.G.map g.down).app (op ⦋0⦌) a) g)).symm
    exact congrArg (fun u : C.G.obj (op X) ⟶ C.G.obj (BoxCell.toPicture.op.obj J') =>
        u.app (op ⦋0⦌) a)
      (C.G.map_comp g.down (BoxCell.toPicture.op.map f))

/-- The delooping read along the functor, on boxes. -/
abbrev boxReading : BoxCell.toIndex.op ⋙ C.Y ⟶ cellGroupoids E ⋙ nerveFunctor :=
  Functor.whiskerLeft BoxCell.toIndex.op (readingMap A C.isPresentation.1 C.isPresentation.2.1)

/-- The family of the readings of a value. -/
abbrev readingFamily :
    CoherentFamily (pictureSet X ⋙ discrete) (cellGroupoids E ⋙ nerveFunctor) (Δ[0] : SSet.{0}) :=
  (C.comparisonFamily.precomp (picturePullback a)).postcomp (boxReading A)

/-- The readings are coherent. -/
theorem isCoherent_readingFamily : (readingFamily A a).IsCoherent :=
  (C.comparison.2.precomp (picturePullback a)).postcomp (boxReading A)

/-- The section of a value. -/
def readingSection : PseudoSection (pictureSet X) (cellGroupoids E) :=
  PseudoSection.sectionAt (isCoherent_readingFamily A a) (chainVertex 0 0)

/-- **Its value at a picture is the reading of the comparison of the restriction.** -/
theorem readingSection_obj {J : BoxCellᵒᵖ} (g : (pictureSet X).obj J) :
    (readingSection A a).obj g =
      ComposableArrows.left (C := (cellGroupoids E).obj J) (((boxReading A).app J).app (op ⦋0⦌)
        (C.comparisonFamily.pointAt J ((C.G.map g.down).app (op ⦋0⦌) a))) := by
  have : Subsingleton ((Δ[0] : SSet.{0}) _⦋0⦌) :=
    ⟨fun s t => SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)⟩
  refine congrArg (fun t => ComposableArrows.left (C := (cellGroupoids E).obj J)
    (((boxReading A).app J).app (op ⦋0⦌) ((C.comparisonFamily 0 (ComposableArrows.mk₀ J)).app
      (op ⦋0⦌) t))) (Prod.ext ?_ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)))
  exact (discreteVertexMap_app_zero (fun g => (C.G.map g.down).app (op ⦋0⦌) a) g).trans
    (const_app_vertex (K := Δ[0]) _ _).symm

/-- **Its isomorphism along an operator is the reading of the edge there.** -/
theorem readingSection_iso {J J' : BoxCellᵒᵖ} (f : J ⟶ J') (g : (pictureSet X).obj J) :
    (SSet.yonedaEquiv (C.comparisonFamily.edgeAt f ((C.G.map g.down).app (op ⦋0⦌) a) ≫
        (boxReading A).app J') : ComposableArrows ((cellGroupoids E).obj J') 1) =
      ComposableArrows.mk₁ ((readingSection A a).iso f g).hom := by
  let φ := readingFamily A a
  let hφ := isCoherent_readingFamily A a
  let t : ((pictureSet X ⋙ discrete).obj J) _⦋0⦌ := g
  let e := chainEdge (n := 1) t (chainVertex 0 0 : (Δ[0] : SSet.{0}) _⦋0⦌) (Fin.zero_le (1 : Fin 2))
  have h : (C.comparisonFamily.edgeAt f ((C.G.map g.down).app (op ⦋0⦌) a) ≫
      (boxReading A).app J') = φ.edgeAt f t := by
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ (boxReading A).app J') (Eq.symm ?_)
    exact (CoherentFamily.edgeAt_precomp (picturePullback a) C.comparisonFamily f t).trans
      (congrArg (C.comparisonFamily.edgeAt f) (discreteVertexMap_app_zero _ g))
  have he : SSet.yonedaEquiv (φ.edgeAt f t) =
      (φ 1 (ComposableArrows.mk₁ f)).app (op ⦋1⦌) e.edge := by
    refine congrArg ((φ 1 (ComposableArrows.mk₁ f)).app (op ⦋1⦌))
      (Prod.ext rfl (Prod.ext ?_ ?_))
    · exact stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun l => by fin_cases l <;> rfl)))
    · exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [h, he]
  exact PseudoSection.arrows_ext ((valueObj_src _ e).trans (transport_src hφ f t _))
    ((valueObj_tgt _ e).trans (transport_tgt hφ f t _))
    ((valueHom_heq _ e).symm.trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

variable (g : PictureCell.mk (squareCell 0) ⟶ X)

/-- The value at a picture of the cell of one point. -/
theorem squareValue_readingSection_obj :
    (squareValue E).obj ((readingSection A a).obj
        (ULift.up g.op : (pictureSet X).obj (op (squareBox 0)))) =
      F.obj (C.objectClass ((C.G.map g.op).app (op ⦋0⦌) a)) :=
  (congrArg (squareValue E).obj (readingSection_obj A a _)).trans
    (C.squareValue_readingMap_obj A _ _ _)

/-- The value over the interval before a picture of the cell of one point. -/
theorem squareValue_readingSection_source (v : Fin 2) :
    (squareValue E).obj (((cellGroupoids E).map (turnEnd v)).toFunctor.obj ((readingSection A a).obj
        (ULift.up (fullTurnPicture ≫ g).op : (pictureSet X).obj (op (squareBox 1))))) =
      F.obj (hoCat.mk (C.turnedPoint ((C.G.map g.op).app (op ⦋0⦌) a))) := by
  have hm : ∀ z : (cellGroupoids E).obj (op (squareBox 0)),
      ((cellGroupoids E).map (turnEnd v)).toFunctor.obj z = z := fun z =>
    congrArg (fun u : (cellGroupoids E).obj (op (squareBox 0)) ⟶ _ => u.toFunctor.obj z)
      ((gridDiagram E).map_id (op (BoxCell.toIndex.obj (squareBox 0))))
  have e := readingSection_obj A a
    (ULift.up (fullTurnPicture ≫ g).op : (pictureSet X).obj (op (squareBox 1)))
  refine (congrArg (squareValue E).obj (hm _)).trans ((congrArg (squareValue E).obj e).trans ?_)
  refine (C.squareValue_readingMap_obj A C.isPresentation.1 C.isPresentation.2.1
    (C.comparisonFamily.pointAt (op (squareBox 1))
      ((C.G.map (fullTurnPicture ≫ g).op).app (op ⦋0⦌) a))).trans ?_
  exact congrArg (fun u => F.obj (hoCat.mk ((C.squareObjects).app (op ⦋0⦌)
      (C.comparisonFamily.pointAt (op (squareBox 1)) u))))
    (congrArg (fun u => u.app (op ⦋0⦌) a) (C.G.map_comp g.op fullTurnPicture.op))

/-- **At an end of the full turn the isomorphism is read as the morphism of the path there.** -/
theorem squareValue_readingSection_step (v : Fin 2) :
    HEq ((squareValue E).map ((readingSection A a).step (turnEnd v) (map_turnEnd g v)))
      (F.map (C.endHom ((C.G.map g.op).app (op ⦋0⦌) a) v)) := by
  let b := (C.G.map g.op).app (op ⦋0⦌) a
  let x : (pictureSet X).obj (op (squareBox 1)) := ULift.up (fullTurnPicture ≫ g).op
  let b' := (C.G.map fullTurnPicture.op).app (op ⦋0⦌) b
  have hx : (C.G.map x.down).app (op ⦋0⦌) a = b' :=
    congrArg (fun u => u.app (op ⦋0⦌) a) (C.G.map_comp g.op fullTurnPicture.op)
  let q : Δ[1] ⟶ C.Y.obj (op (BoxCell.toIndex.obj (squareBox 0))) :=
    C.comparisonFamily.edgeAt (turnEnd v) b'
  have h₀ : intervalVertex 0 ≫ q =
      SSet.const (C.comparisonFamily.pointAt (op (squareBox 1)) b') :=
    (C.comparison.2.intervalVertex_zero_edgeAt (turnEnd v) b').trans
      (congrArg SSet.const (ConcreteCategory.congr_hom (NatTrans.congr_app
        (C.Y.map_id (op (BoxCell.toIndex.obj (squareBox 0)))) _) _))
  have h₁ : intervalVertex 1 ≫ q =
      SSet.const (C.comparisonFamily.pointAt (op (squareBox 0)) b) := by
    refine (C.comparison.2.intervalVertex_one_edgeAt (turnEnd v) b').trans
      (congrArg SSet.const (congrArg (C.comparisonFamily.pointAt (op (squareBox 0))) ?_))
    exact congrArg (fun u => u.app (op ⦋0⦌) b)
      ((C.G.map_comp fullTurnPicture.op
          (BoxCell.toPicture.map (squareVertexOperator v)).op).symm.trans
        ((congrArg (fun u => C.G.map u.op) (squareVertex_comp_fullTurnPicture v)).trans
          (C.G.map_id _)))
  refine HEq.trans ?_ (C.squareValue_readingMap_hom A C.isPresentation.1 C.isPresentation.2.1 q
    h₀ h₁ (C.endPath b v) rfl (C.intervalVertex_zero_endPath b v)
    (C.intervalVertex_one_endPath b v))
  have hi := readingSection_iso A a (turnEnd v) x
  rw [hx] at hi
  exact map_heq_map (squareValue E) (congrArg ComposableArrows.left hi).symm
    ((congrArg (readingSection A a).obj (map_turnEnd g v)).symm.trans
      (congrArg ComposableArrows.right hi).symm)
    ((comp_eqToHom_heq _ _).trans
      (congr_arg_heq (fun u : ComposableArrows ((cellGroupoids E).obj (op (squareBox 0))) 1 =>
        u.hom) hi).symm)

end HigherFusion.RotatedPictureExtension

end
