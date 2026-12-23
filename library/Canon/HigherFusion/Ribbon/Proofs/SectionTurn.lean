import Canon.HigherFusion.Ribbon.Proofs.SectionCompleteness
import Canon.Lemmas.HigherFusion.Ribbon.CoherentEdge

/-!
# The full turn in the ribbon category of twisted sections

The edge of the comparison of twisted sections at an operator is the isomorphism of the section
along it.  So the paths of the full turn at a twisted section are its two isomorphisms at the
ends of the full turn.

## Main results

* `HigherFusion.edgeAt_sectionComparison`: the edge at an operator is the isomorphism along it.
* `HigherFusion.yonedaEquiv_endPath_sectionRibbon`: the paths of the full turn.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat SSet

noncomputable section

namespace HigherCat

variable {D : Type} [SmallCategory D] {F F' G : D ⥤ SSet.{0}}

/-- The edge of a restricted family is that at the image. -/
theorem CoherentFamily.edgeAt_precomp (β : F' ⟶ F) (φ : CoherentFamily F G (Δ[0] : SSet.{0}))
    {a b : D} (f : a ⟶ b) (x : F'.obj a _⦋0⦌) :
    (φ.precomp β).edgeAt f x = φ.edgeAt f ((β.app a).app (op ⦋0⦌) x) := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ φ 1 _) ?_)
  exact (lift_whiskerRight _ _ _).trans (congrArg (lift · _) (SSet.const_comp _ _))

end HigherCat

namespace HigherFusion

namespace RightExtension

variable {D E : Type} [SmallCategory D] [SmallCategory E] (Φ : E ⥤ D) (H : E ⥤ SSet.{0})

/-- The edge of the comparison at an arrow is the value of a transformation on it. -/
theorem edgeAt_comparison {e e' : E} (f : e ⟶ e') (ψ : ((coherentRan Φ H).obj (Φ.obj e)) _⦋0⦌) :
    SSet.yonedaEquiv ((comparison Φ H).1.edgeAt f ψ) =
      ((((coherentRan Φ H).obj (Φ.obj e)).map (⦋1⦌.const ⦋0⦌ 0).op ψ).1 1
        (ComposableArrows.mk₁ f)).app (op ⦋1⦌)
          ⟨ULift.up (Φ.map (𝟙 e)), stdSimplex.objEquiv.symm (𝟙 _),
            stdSimplex.objEquiv.symm (𝟙 _)⟩ := rfl

end RightExtension

namespace PseudoSection

variable {D : Type} [SmallCategory D] {P : D ⥤ Type} {A : D ⥤ Cat.{0, 0}}
  [∀ d, IsGroupoid (A.obj d)]

/-- The transformations of a chain of sections are its family. -/
theorem inv_toSections_apply {m : ℕ} (S : ComposableArrows (PseudoSection P A) m) :
    (@inv _ _ _ _ (toSections P A) isIso_toSections).app (op ⦋m⦌) S =
      ⟨ofSimplex S, isCoherent_ofSimplex S⟩ := by
  have := isIso_toSections (P := P) (A := A)
  have h : toSections P A ≫ inv (toSections P A) = 𝟙 _ := IsIso.hom_inv_id _
  refine Eq.trans ?_ (congrArg (fun t => t.app (op ⦋m⦌)
    (⟨ofSimplex S, isCoherent_ofSimplex S⟩ : {φ : CoherentFamily (P ⋙ discrete)
      (A ⋙ nerveFunctor) Δ[m] // φ.IsCoherent})) h)
  exact congrArg ((inv (toSections P A)).app (op ⦋m⦌)) (readSimplex_ofSimplex S).symm

omit [∀ d, IsGroupoid (A.obj d)] in
/-- The values on the diagonal of the square of a constant chain of sections. -/
theorem squareFunctor_map_diagonal (φ : PseudoSection P A) {d d' : D} (g : d ⟶ d') (x : P.obj d)
    {y : P.obj d} (hy : x = y) :
    HEq ((squareFunctor (ComposableArrows.mk₁ (𝟙 φ)) (ComposableArrows.mk₁ g) x).map
      ((homOfLE (Fin.zero_le 1), homOfLE (Fin.zero_le 1)) :
        ((0 : Fin 2), (0 : Fin 2)) ⟶ (1, 1)))
      (φ.iso g y).hom := by
  subst hy
  let v : ((0 : Fin 2), (0 : Fin 2)) ⟶ (1, 0) := (homOfLE (Fin.zero_le 1), 𝟙 0)
  let w : ((1 : Fin 2), (0 : Fin 2)) ⟶ (1, 1) := (𝟙 1, homOfLE (Fin.zero_le 1))
  have e : ((homOfLE (Fin.zero_le 1), homOfLE (Fin.zero_le 1)) :
      ((0 : Fin 2), (0 : Fin 2)) ⟶ (1, 1)) = v ≫ w :=
    Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [e, Functor.map_comp]
  refine HEq.trans (heq_of_eq ?_) (squareFunctor_map_left (ComposableArrows.mk₁ (𝟙 φ)) g x 0)
  refine (congrArg (_ ≫ ·) (?_ : _ = 𝟙 _)).trans (Category.comp_id _)
  change ((chainFunctor (ComposableArrows.mk₁ g) x).obj φ).map (𝟙 1) ≫
    ((chainFunctor (ComposableArrows.mk₁ g) x).map (𝟙 φ)).app 1 = _
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact Category.comp_id _

end PseudoSection

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] (θ : 𝟭 E ≅ 𝟭 E)

/-- **The edge of the comparison at an operator is the isomorphism of the section along it.** -/
theorem edgeAt_sectionComparison {J J' : BoxCellᵒᵖ} (f : J ⟶ J')
    (a : ((BoxCell.toPicture.op ⋙ sectionDiagram θ).obj J) _⦋0⦌) :
    SSet.yonedaEquiv ((sectionComparison θ).1.edgeAt f a) =
      ComposableArrows.mk₁ ((a.obj 0).obj.iso f (ULift.up (𝟙 _))).hom := by
  refine (congrArg SSet.yonedaEquiv (CoherentFamily.edgeAt_precomp _ _ f a)).trans ?_
  refine (RightExtension.edgeAt_comparison _ _ f _).trans ?_
  let φ := (a.obj 0).obj
  have e : ∀ (X : PictureCell) (b : (nerve (TwistedSection θ X)) _⦋0⦌),
      ((coherentRan BoxCell.toPicture.op (cellGroupoids E ⋙ nerveFunctor)).obj (op X)).map
          (⦋1⦌.const ⦋0⦌ 0).op (((sectionInclusion θ).app (op X)).app (op ⦋0⦌) b) =
        ⟨PseudoSection.ofSimplex (ComposableArrows.mk₁ (𝟙 (b.obj 0).obj)),
          PseudoSection.isCoherent_ofSimplex _⟩ := fun X b => by
    refine (NatTrans.naturality_apply ((sectionInclusion θ).app (op X))
      (⦋1⦌.const ⦋0⦌ 0).op b).symm.trans ?_
    change (sectionsToTransformations E (pictureSet X)).app (op ⦋1⦌) _ = _
    refine Eq.trans ?_ (PseudoSection.inv_toSections_apply
      (ComposableArrows.mk₁ (𝟙 (b.obj 0).obj)))
    refine congrArg ((sectionsToTransformations E (pictureSet X)).app (op ⦋1⦌))
      (PseudoSection.arrows_ext rfl rfl (heq_of_eq ?_))
    exact congrArg ((TwistedSection.forget θ X).map) (b.map_id 0)
  refine (congrArg (fun ξ : {φ : CoherentFamily _ _ (Δ[1] : SSet.{0}) // φ.IsCoherent} =>
    (ξ.1 1 (ComposableArrows.mk₁ f)).app (op ⦋1⦌) _) (e _ a)).trans ?_
  refine PseudoSection.arrows_ext ?_ ?_
    (PseudoSection.squareFunctor_map_diagonal φ f _ (ULift.ext _ _ ?_))
  · change ((cellGroupoids E).map f).toFunctor.obj (φ.obj _) = _
    refine congrArg ((cellGroupoids E).map f).toFunctor.obj (congrArg φ.obj ?_)
    change (pictureSet _).map (𝟙 J) (ULift.up (BoxCell.toPicture.op.map (𝟙 J))) = _
    simp
    rfl
  · change ((cellGroupoids E).map (𝟙 J')).toFunctor.obj (φ.obj _) = φ.obj _
    simp only [CategoryTheory.Functor.map_id, Cat.Hom.id_obj]
    refine congrArg φ.obj ?_
    change (pictureSet _).map f (ULift.up (BoxCell.toPicture.op.map (𝟙 J))) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  · exact BoxCell.toPicture.op.map_id J

/-- The path of the full turn at an end, for a twisted section, is its isomorphism there. -/
theorem yonedaEquiv_endPath_sectionRibbon [RigidCategory E] (hv : ∀ J : BoxCell,
      (TwistedSection.value θ (J := J) (𝟙 (BoxCell.toPicture.obj J))).IsEquivalence)
    (a : (((sectionRibbon θ hv).G).obj (op (PictureCell.mk (squareCell 0)))) _⦋0⦌) (v : Fin 2) :
    SSet.yonedaEquiv ((sectionRibbon θ hv).endPath a v) =
      ((sectionRibbon θ hv).squareObjects ≫ (sectionRibbon θ hv).truncationSpace.map
          (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((a.obj 0).obj.step (turnEnd v)
          (map_turnEnd (𝟙 (PictureCell.mk (squareCell 0))) v))) := by
  refine (SSet.yonedaEquiv_comp _ _).trans ?_
  apply congrArg
  refine (edgeAt_sectionComparison θ (squareVertexOperator v).op _).trans ?_
  let f := turnEnd v
  let α := pictureMap fullTurnPicture
  let φ := (a.obj 0).obj
  have hx : α.app (op (squareBox 1)) (ULift.up (𝟙 _)) =
      ULift.up (fullTurnPicture ≫ 𝟙 _).op := by
    refine ULift.ext _ _ ?_
    show fullTurnPicture.op ≫ 𝟙 _ = (fullTurnPicture ≫ 𝟙 _).op
    simp
  refine PseudoSection.arrows_ext
    (congrArg ((cellGroupoids E).map f).toFunctor.obj (congrArg φ.obj hx)) ?_
    (((PseudoSection.precomp_iso_heq α φ f _).trans (PseudoSection.iso_heq φ f hx)).trans
      (comp_eqToHom_heq _ (congrArg φ.obj (map_turnEnd (𝟙 _) v))).symm)
  refine congrArg φ.obj ?_
  exact (NatTrans.naturality_apply α f _).trans ((congrArg _ hx).trans (map_turnEnd (𝟙 _) v))

end HigherFusion

end
