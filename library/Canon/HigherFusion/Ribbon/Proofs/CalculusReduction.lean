import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.Bridge.Proofs.HigherCat.RestrictionTower.Strict
import Canon.HigherCat.MonoidalFun
import Canon.HigherFusion.Ribbon.FixedPoint
import Canon.HigherFusion.Ribbon.Proofs.CalculusExtension
import Canon.Lemmas.HigherCat.CobarEvaluation
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple

/-!
# The graphical calculus from its values on single cells

For a functor `Φ : E ⥤ D` and a diagram `H` of Kan complexes on `E` the coherent right Kan
extension of `H` along `Φ` restricts to `H`, coherently and up to weak equivalence, as soon as
at every object `e` the coherent transformations out of the diagram corepresented by `Φ e` give
the value of `H` at `e`; and then it is the homotopy right Kan extension of its restriction.  So
the graphical calculus of a triple Segal space exists as soon as the framed pictures into every
cell, read on the operators, have the value of the space at the cell as their transformations.

## Main results

* `HigherFusion.RightExtension.isWeakEquivalence_component`
* `HigherFusion.RightExtension.isWeakEquivalence_reindex`
* `HigherFusion.exists_framedExtension_of_cells`
* `HigherFusion.RotatedPictureExtension.isFixedPoint_of_cells`
* `HigherFusion.isWeakEquivalence_reindex_of_cells`: then every diagram on framed pictures with
  the values of the space on cells satisfies the calculus.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat

universe u

noncomputable section

namespace HigherFusion.RightExtension

open HigherCat.Bridge

variable {D E : Type} [SmallCategory D] [SmallCategory E] (Φ : E ⥤ D) (H : E ⥤ SSet.{u})

/-- The arrows out of `e`, sent to those out of `Φ e`. -/
def cellMap (e : E) :
    corepresented.{u} e ⋙ discrete ⟶ Φ ⋙ corepresented.{u} (Φ.obj e) ⋙ discrete :=
  Functor.whiskerRight
    ({ app := fun _ => ↾fun q => ULift.up (Φ.map q.down)
       naturality := fun _ _ g => by
         ext q
         exact ULift.ext _ _ (Φ.map_comp q.down g) } :
      corepresented.{u} e ⟶ Φ ⋙ corepresented.{u} (Φ.obj e)) discrete

/-- The restriction of the coherent right Kan extension, to the coherent Yoneda diagram. -/
def toCobar : Φ ⋙ coherentRan Φ H ⟶ cobar H where
  app e := coherentNat.precomp (cellMap Φ e) H
  naturality e e' g := by
    change coherentNat.precomp _ H ≫ coherentNat.precomp _ H =
      coherentNat.precomp _ H ≫ coherentNat.precomp _ H
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp]
    congr 1
    ext d L q
    exact ULift.ext _ _ (Φ.map_comp g q.down).symm

/-- The coherent comparison of the restriction of the right Kan extension with `H`. -/
def comparison : (coherentNat (Φ ⋙ coherentRan Φ H) H) _⦋0⦌ :=
  (coherentNat.precomp (toCobar Φ H) H).app (op ⦋0⦌) (cobar.evaluation H)

/-- The component of the comparison restricts to the identity arrow and evaluates there. -/
theorem component_comparison (e : E) :
    coherentNat.component (comparison Φ H) e =
      (toCobar Φ H).app e ≫
        coherentNat.evalAt (F := corepresented.{u} e ⋙ discrete) (G := H) e
          (ULift.up (𝟙 e)) := by
  ext L φ
  rfl

variable {H}

/-- The component of the comparison at `e` is a weak equivalence when the transformations out of
the diagram of `Φ e` give those out of the diagram of `e`. -/
theorem isWeakEquivalence_component (e : E)
    (h : IsWeakEquivalence (coherentNat.precomp (cellMap Φ e) H)) :
    IsWeakEquivalence (coherentNat.component (comparison Φ H) e) := by
  rw [component_comparison]
  exact h.comp ((corepresented.universalElement e).isWeakEquivalence_evalAt H)

/-- Strict maps, seen as coherent transformations. -/
def strictInclusion {J : Type} [SmallCategory J] (P G : J ⥤ SSet.{u}) :
    Canon.mapSpace P G ⟶ coherentNat P G :=
  Canon.mapSpace.precomp (coherentBar.counit P) G ≫ (barMapIso P G).inv

/-- The identification of strict maps into the extension is natural in the source. -/
theorem precomp_ranMapIso {P P' : D ⥤ SSet.{u}} (f : P' ⟶ P) :
    Canon.mapSpace.precomp f (coherentRan Φ H) ≫ (ranMapIso Φ P' H).hom =
      (ranMapIso Φ P H).hom ≫ coherentNat.precomp (Functor.whiskerLeft Φ f) H :=
  rfl

/-- Into the extension of Kan complexes every coherent transformation is a strict one, up to
weak equivalence. -/
theorem isWeakEquivalence_strictInclusion (hH : ∀ e, SSet.KanComplex (H.obj e))
    (P : D ⥤ SSet.{u}) : IsWeakEquivalence (strictInclusion P (coherentRan Φ H)) := by
  have h := (isWeakEquivalence_of_isIso (ranMapIso Φ P H).hom).comp
    (isWeakEquivalence_precomp (α := Functor.whiskerLeft Φ (coherentBar.counit P))
      (fun e => coherentBar.isWeakEquivalence_counit_app P (Φ.obj e)) hH)
  rw [← precomp_ranMapIso] at h
  exact ((isWeakEquivalence_of_isIso (ranMapIso Φ (coherentBar P) H).hom).of_comp_right h).comp
    (isWeakEquivalence_of_isIso (barMapIso P (coherentRan Φ H)).inv)

/-- Restriction of strict maps into the extension. -/
def strictReindex (P : D ⥤ SSet.{u}) :
    Canon.mapSpace P (coherentRan Φ H) ⟶ Canon.mapSpace (Φ ⋙ P) (cobar H) where
  app _ := ↾fun ψ => Functor.whiskerLeft Φ ψ ≫ toCobar Φ H
  naturality _ _ _ := by
    ext ψ
    rfl

/-- Restriction of strict maps into the extension loses nothing. -/
theorem strictReindex_ranMapIso (P : D ⥤ SSet.{u}) :
    strictReindex Φ P ≫ (ranMapIso (𝟭 E) (Φ ⋙ P) H).hom = (ranMapIso Φ P H).hom := by
  ext L ψ
  refine Subtype.ext (funext fun n => funext fun τ => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  change (((ψ.app (Φ.obj τ.left)).app Δ ⟨p.1, p.2.2⟩).1 n τ).app Δ
      ⟨ULift.up (Φ.map (𝟙 τ.left)), p.2.1, genericSimplex Δ⟩ = _
  rw [Φ.map_id]
  rfl

/-- Strict and coherent restriction agree. -/
theorem strictInclusion_reindex (P : D ⥤ SSet.{u}) :
    strictInclusion P (coherentRan Φ H) ≫ coherentNat.reindex Φ P (coherentRan Φ H) ≫
        coherentNat.postcomp (Φ ⋙ P) (toCobar Φ H) =
      strictReindex Φ P ≫ strictInclusion (Φ ⋙ P) (cobar H) := by
  ext L ψ
  refine Subtype.ext (funext fun n => funext fun τ => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  let a := coherentBar.Simplex.ofChain (F := Φ ⋙ P) τ p.1 p.2.1
  exact congrArg (fun g => ((toCobar Φ H).app τ.right).app Δ
    ((ψ.app (Φ.obj τ.right)).app Δ ⟨(P.map g).app Δ a.val, p.2.2⟩))
      (Φ.map_comp a.chain.hom a.arrow).symm

/-- **The extension is the homotopy right Kan extension of its restriction**: restriction of
coherent transformations out of any diagram loses nothing. -/
theorem isWeakEquivalence_reindex (hH : ∀ e, SSet.KanComplex (H.obj e))
    (h : ∀ e, IsWeakEquivalence (coherentNat.precomp (cellMap Φ e) H)) (P : D ⥤ SSet.{u}) :
    IsWeakEquivalence (coherentNat.reindex Φ P (coherentRan Φ H)) := by
  have hα : IsWeakEquivalence (coherentNat.postcomp (Φ ⋙ P) (toCobar Φ H)) :=
    isWeakEquivalence_postcomp (G := Φ ⋙ coherentRan Φ H) (G' := cobar H) _ (fun e => h e)
      (fun _ => kanComplex_coherentNat (G := H) _ hH)
      fun _ => kanComplex_coherentNat (G := H) _ hH
  refine hα.of_comp_right ?_
  refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_strictInclusion Φ hH P) ?_
  rw [strictInclusion_reindex]
  refine IsWeakEquivalence.comp ?_ (isWeakEquivalence_strictInclusion (𝟭 E) hH (Φ ⋙ P))
  refine (isWeakEquivalence_of_isIso (ranMapIso (𝟭 E) (Φ ⋙ P) H).hom).of_comp_right ?_
  exact (strictReindex_ranMapIso Φ (H := H) P).symm ▸
    isWeakEquivalence_of_isIso (ranMapIso Φ P H).hom

/-- Strict maps give coherent transformations naturally in the source. -/
theorem precomp_strictInclusion {P P' : D ⥤ SSet.{u}} (f : P' ⟶ P) (G : D ⥤ SSet.{u}) :
    Canon.mapSpace.precomp f G ≫ strictInclusion P' G =
      strictInclusion P G ≫ coherentNat.precomp f G := by
  ext L ψ
  refine Subtype.ext (funext fun n => funext fun τ => SSet.hom_ext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  let a := coherentBar.Simplex.ofChain (F := P') τ p.1 p.2.1
  refine congrArg (fun y => (ψ.app τ.right).app Δ ⟨y, p.2.2⟩) ?_
  exact (congrArg (fun t => t.app Δ a.val) (f.naturality (a.chain.hom ≫ a.arrow))).trans
    (congrArg ((P.map (a.chain.hom ≫ a.arrow)).app Δ) (congrArg (fun t => t.app Δ p.1)
      (f.naturality (τ.map
        (homOfLE (Fin.zero_le ((SSet.stdSimplex.objEquiv p.2.1).toOrderHom 0)))))))

variable {G : D ⥤ SSet.{u}}

/-- A diagram that is coherently weakly equivalent to `H` on `E` has the cell comparisons of
`H`. -/
theorem isWeakEquivalence_precomp_cellMap (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hH : ∀ e, SSet.KanComplex (H.obj e)) (c : (coherentNat (Φ ⋙ G) H) _⦋0⦌)
    (hc : ∀ e, IsWeakEquivalence (coherentNat.component c e)) (e : E)
    (h : IsWeakEquivalence (coherentNat.precomp (cellMap Φ e) H)) :
    IsWeakEquivalence (coherentNat.precomp (cellMap Φ e) (Φ ⋙ G)) := by
  have hα : ∀ a, IsWeakEquivalence ((cobar.transpose c).app a) := fun a => by
    refine (cobar.isWeakEquivalence_eval H a).of_comp_right ?_
    convert hc a using 1
    ext L x
    refine congrArg ((c.1 0 (ComposableArrows.mk₀ a)).app L) (Prod.ext ?_
      (Prod.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
        (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))))
    change (G.map (Φ.map (𝟙 a))).app L
        ((SSet.yonedaEquiv.symm x).app L (SSet.stdSimplex.objEquiv.symm (𝟙 L.unop))) = x
    rw [Φ.map_id, G.map_id]
    exact SSet.yonedaEquiv.apply_symm_apply x
  have hk : ∀ a, SSet.KanComplex ((cobar H).obj a) :=
    fun _ => kanComplex_coherentNat (G := H) _ hH
  have hw : ∀ P : E ⥤ SSet.{u},
      IsWeakEquivalence (coherentNat.postcomp P (cobar.transpose c)) :=
    fun P => isWeakEquivalence_postcomp P hα (fun _ => hG _) hk
  refine (hw _).of_comp_right ?_
  rw [← coherentNat.precomp_postcomp]
  refine (hw _).comp ?_
  refine (isWeakEquivalence_strictInclusion (𝟭 E) hH _).of_comp_left ?_
  refine (precomp_strictInclusion (cellMap Φ e) (cobar H)) ▸
    IsWeakEquivalence.comp ?_ (isWeakEquivalence_strictInclusion (𝟭 E) hH _)
  refine (isWeakEquivalence_of_isIso
    (ranMapIso (𝟭 E) (corepresented.{u} e ⋙ discrete) H).hom).of_comp_right ?_
  exact (precomp_ranMapIso (𝟭 E) (cellMap Φ e)).symm ▸
    (isWeakEquivalence_of_isIso (ranMapIso (𝟭 E) _ H).hom).comp h

/-- A diagram coherently weakly equivalent to `H` on `E` loses nothing under restriction from
the diagram of the image of an object of `E`. -/
theorem isWeakEquivalence_reindex_obj (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hH : ∀ e, SSet.KanComplex (H.obj e)) (c : (coherentNat (Φ ⋙ G) H) _⦋0⦌)
    (hc : ∀ e, IsWeakEquivalence (coherentNat.component c e)) (e : E)
    (h : IsWeakEquivalence (coherentNat.precomp (cellMap Φ e) H)) :
    IsWeakEquivalence
      (coherentNat.reindex Φ (corepresented.{u} (Φ.obj e) ⋙ discrete) G) := by
  refine (isWeakEquivalence_precomp_cellMap Φ hG hH c hc e h).of_comp_right ?_
  refine
    ((corepresented.universalElement.{u} e).isWeakEquivalence_evalAt (Φ ⋙ G)).of_comp_right ?_
  refine (congrArg IsWeakEquivalence (?_ : _ = _)).mpr
    ((corepresented.universalElement.{u} (Φ.obj e)).isWeakEquivalence_evalAt G)
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun φ => ?_
  have key : ∀ (τ : ComposableArrows D 0) (hτ : ComposableArrows.mk₀ (Φ.obj e) = τ),
      ((φ.1 0 τ).app L ⟨ULift.up (eqToHom (congrArg (fun τ => τ.obj 0) hτ)),
          (SSet.stdSimplex.objEquiv.symm ((unop L).const ⦋0⦌ 0),
            SSet.stdSimplex.objEquiv.symm (𝟙 (unop L)))⟩) =
        (G.map (eqToHom (congrArg (fun τ => τ.obj (Fin.last 0)) hτ))).app L
          ((φ.1 0 (ComposableArrows.mk₀ (Φ.obj e))).app L ⟨ULift.up (𝟙 (Φ.obj e)),
            (SSet.stdSimplex.objEquiv.symm ((unop L).const ⦋0⦌ 0),
              SSet.stdSimplex.objEquiv.symm (𝟙 (unop L)))⟩) := by
    rintro _ rfl
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id (Φ.obj e)) L) _).symm
  refine (Eq.trans ?_ (key (ComposableArrows.mk₀ e ⋙ Φ) (ComposableArrows.ext₀ rfl))).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (G.map_id (Φ.obj e)) L) _)
  refine congrArg ((φ.1 0 _).app L) (Prod.ext ?_ rfl)
  exact congrArg ULift.up (Φ.map_id e)

end HigherFusion.RightExtension

namespace HigherFusion

open HigherCat.Bridge

/-- If, for every cell, the transformations from the framed pictures into it, on boxes, to a
triple simplicial space of Kan complexes are those from the operators into it, then that space
has a graphical calculus: values on framed pictures whose restriction to the operators is
coherently weakly equivalent to its values and which are the homotopy right Kan extension of
this restriction. -/
theorem exists_framedExtension_of_cells {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k))
    (h : ∀ J : BoxCellᵒᵖ, IsWeakEquivalence
      (coherentNat.precomp (RightExtension.cellMap BoxCell.toFramed.op J)
        (BoxCell.toIndex.op ⋙ Y))) :
    ∃ (G : FramedPictureCellᵒᵖ ⥤ SSet.{0}) (_ : ∀ K, SSet.KanComplex (G.obj K))
      (c : (coherentNat (BoxCell.toFramed.op ⋙ G) (BoxCell.toIndex.op ⋙ Y)) _⦋0⦌),
      (∀ J, IsWeakEquivalence (coherentNat.component c J)) ∧
        ∀ P : FramedPictureCellᵒᵖ ⥤ SSet.{0},
          IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op P G) := by
  have hH : ∀ J, SSet.KanComplex ((BoxCell.toIndex.op ⋙ Y).obj J) := fun J => hY _
  exact ⟨coherentRan BoxCell.toFramed.op (BoxCell.toIndex.op ⋙ Y),
    fun _ => kanComplex_coherentNat (G := BoxCell.toIndex.op ⋙ Y) _ hH,
    RightExtension.comparison _ _,
    fun J => RightExtension.isWeakEquivalence_component _ J (h J),
    RightExtension.isWeakEquivalence_reindex _ hH h⟩

/-- A diagram on framed pictures whose restriction to operators is coherently weakly equivalent
to the values of a triple simplicial space with that property loses nothing under restriction to
operators: it satisfies the graphical calculus. -/
theorem isWeakEquivalence_reindex_of_cells {Y : NUpleSimplicialSpace.{0} 3}
    (hY : ∀ k, SSet.KanComplex (Y.obj k)) {G : FramedPictureCellᵒᵖ ⥤ SSet.{0}}
    (hG : ∀ K, SSet.KanComplex (G.obj K))
    (c : (coherentNat (BoxCell.toFramed.op ⋙ G) (BoxCell.toIndex.op ⋙ Y)) _⦋0⦌)
    (hc : ∀ J, IsWeakEquivalence (coherentNat.component c J))
    (h : ∀ J : BoxCellᵒᵖ, IsWeakEquivalence
      (coherentNat.precomp (RightExtension.cellMap BoxCell.toFramed.op J)
        (BoxCell.toIndex.op ⋙ Y)))
    (P : FramedPictureCellᵒᵖ ⥤ SSet.{0}) :
    IsWeakEquivalence (coherentNat.reindex BoxCell.toFramed.op P G) := by
  refine isWeakEquivalence_reindex_of_corep _ hG (fun K => ?_) P
  have h1 := RightExtension.isWeakEquivalence_reindex_obj BoxCell.toFramed.op hG
    (H := BoxCell.toIndex.op ⋙ Y) (fun J => hY _) c hc (op (K.unop : BoxCell)) (h _)
  refine (isWeakEquivalence_precomp (fun d => isWeakEquivalence_of_isIso
    ((Canon.mapSpace.corepIso K).hom.app d)) hG).of_comp_left ?_
  rw [coherentNat.precomp_reindex]
  exact h1.comp (isWeakEquivalence_precomp (G := BoxCell.toFramed.op ⋙ G)
    (α := Functor.whiskerLeft _ (Canon.mapSpace.corepIso K).hom)
    (fun d => isWeakEquivalence_of_isIso _) fun _ => hG _)

/-- A ribbon category whose triple Segal space is 2-monoidal with adjoints and has that property
on cells is complete. -/
theorem RotatedPictureExtension.isFixedPoint_of_cells (C : RotatedPictureExtension) (hY : IsKMonoidal 2 0 C.Y)
    (ha : HasAdjoints C.Y)
    (h : ∀ J : BoxCellᵒᵖ, IsWeakEquivalence
      (coherentNat.precomp (RightExtension.cellMap BoxCell.toFramed.op J)
        (BoxCell.toIndex.op ⋙ C.Y))) :
    C.IsFixedPoint :=
  .of_reindex hY ha fun _ => isWeakEquivalence_reindex_of_cells
    (G := FramedPictureCell.incl.op ⋙ C.G) (fun _ => C.isPresentation.1.1.kanComplex_obj 0 _)
    (fun _ => C.kanComplex _)
    C.comparison C.isWeakEquivalence_comparison h _

end HigherFusion

end
