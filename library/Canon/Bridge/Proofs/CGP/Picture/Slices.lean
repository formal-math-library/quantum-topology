import Canon.Bridge.Proofs.CGP.SlicedPictures
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureCouponNest
import Canon.Bridge.Proofs.Skein.Ribbon.SliceFigureMoves
import Canon.Lemmas.RibbonDiagram.RowComparison

/-!
# Slices of bracketed words are moved to pictures of them

A straight slice of a word whose coupons remember their rows is moved to show a picture of the
expression of the slice: a crossing, a cup or a cap becomes the placed elementary picture, in which
the arcs of both directions are plain, and a coupon becomes the coupon between its own rows.

## Main results

* `RibbonSkein.OtherBridge.labelArrow_forgetBox`: the colour of a coupon with its rows.
* `RibbonSkein.OtherBridge.draws_paddedFigure`: pictures between strands.
* `RibbonSkein.OtherBridge.exists_showsFigure_bracketedSlice`.
-/

universe u v w

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace RibbonDiagramB.OtherBridge

open Canon Canon.SlicedTangle Canon.SlicedTangle.DiagramCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- An expression with the value of an elementary tangle gives, between strands, an expression
with the value of the slice. -/
theorem rowsValue_padded (x : Slice C (BracketedColour C)) {gs gt : List (TangleEnd C)}
    (hs : gs = x.gen.src) (ht : gt = x.gen.tgt) (E : RibbonDiagramB C (nest gs) (nest gt))
    (hE : (lineReading fun {_ _} box => box).value E =
      eqToHom (lineRow_eq (((ends_nest gs).trans hs).trans
          (src_mapBoxGenerator (fun {_ _} box => box) x.gen).symm)) ≫
        generatorHom (mapBoxGenerator (fun {_ _} box => box) x.gen) ≫
          eqToHom (lineRow_eq (((ends_nest gt).trans ht).trans
            (tgt_mapBoxGenerator (fun {_ _} box => box) x.gen).symm)).symm)
    (σ : nest x.src ⟶ (nest x.left).tensor ((nest gs).tensor (nest x.right)))
    (τ : (nest x.left).tensor ((nest gt).tensor (nest x.right)) ⟶ nest x.tgt) :
    rowsReading.value ((RibbonDiagramB.struct σ).comp
        (((RibbonDiagramB.id (nest x.left)).tensor
          (E.tensor (RibbonDiagramB.id (nest x.right)))).comp (RibbonDiagramB.struct τ))) =
      rowsReading.value (rowsSliceExpression x) := by
  have hA := lineRow_eq (K := BracketedColour C) (((ends_nest gs).trans hs).trans
    (src_mapBoxGenerator (fun {_ _} box => box) x.gen).symm)
  have hB := lineRow_eq (K := BracketedColour C) (((ends_nest gt).trans ht).trans
    (tgt_mapBoxGenerator (fun {_ _} box => box) x.gen).symm)
  have hL := lineRow_eq (K := BracketedColour C) (ends_nest x.left)
  have hR := lineRow_eq (K := BracketedColour C) (ends_nest x.right)
  exact (value_conj (fun {_ _} box => box) σ τ
    ((RibbonDiagramB.id (nest x.left)).tensor (E.tensor (RibbonDiagramB.id (nest x.right))))
    (boxSliceHom (fun {_ _} box => box) x)
    (lineRow_eq ((ends_nest x.src).trans (src_mapBoxSlice (fun {_ _} box => box) x).symm))
    (lineRow_eq ((ends_nest x.tgt).trans (tgt_mapBoxSlice (fun {_ _} box => box) x).symm))
    (congrArg₂ (· ⊗ ·) hL (congrArg₂ (· ⊗ ·) hA hR))
    (congrArg₂ (· ⊗ ·) hL (congrArg₂ (· ⊗ ·) hB hR))
    (pad_eq hA hB hL hR hE)).trans
      (value_rowsSliceExpression (fun {_ _} box => box) x).symm

/-- The value of an elementary tangle between rebracketings to nested rows. -/
theorem value_nestedGenExpression (g : Generator C (BracketedColour C))
    {gs gt : List (TangleEnd C)} (hs : gs = g.src) (ht : gt = g.tgt)
    (π : nest gs ⟶ genSource g) (π' : genTarget g ⟶ nest gt) :
    (lineReading fun {_ _} box => box).value ((RibbonDiagramB.struct π).comp
        ((genExpression g).comp (RibbonDiagramB.struct π'))) =
      eqToHom (lineRow_eq (((ends_nest gs).trans hs).trans
          (src_mapBoxGenerator (fun {_ _} box => box) g).symm)) ≫
        generatorHom (mapBoxGenerator (fun {_ _} box => box) g) ≫
          eqToHom (lineRow_eq (((ends_nest gt).trans ht).trans
            (tgt_mapBoxGenerator (fun {_ _} box => box) g).symm)).symm :=
  value_conj (fun {_ _} box => box) π π' (genExpression g) _
    (lineRow_eq (((ends_nest gs).trans hs).trans
      (src_mapBoxGenerator (fun {_ _} box => box) g).symm))
    (lineRow_eq (((ends_nest gt).trans ht).trans
      (tgt_mapBoxGenerator (fun {_ _} box => box) g).symm))
    (lineRow_eq ((ends_genSource g).trans (src_mapBoxGenerator (fun {_ _} box => box) g).symm))
    (lineRow_eq ((ends_genTarget g).trans (tgt_mapBoxGenerator (fun {_ _} box => box) g).symm))
    (value_genExpression (fun {_ _} box => box) g)

end RibbonDiagramB.OtherBridge

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph CouponColour CouponLabel ManifoldOrientation
  SlicedTangle endsObject)
open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonDiagramB (ends rowIso signedObj)
open RibbonDiagramB.OtherBridge (nest nestIso BracketedColour forgetBox forgetSlice lineIso
  evalFunctor line line_nest ends_line rowsSliceExpression sliceExpression generatorExpression
  Draws stackFigure genFigure nestPair nestAppend)
open RibbonGraphB (Figure tensorList)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  [BraidedCategory V] [Canon.RibbonCategory V]

omit [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [Canon.RibbonCategory V] in
/-- Two comparisons that agree after an isomorphism agree. -/
private theorem eq_of_comp_iso {P Q Q' R R' T U U' : V} {L : Q ⟶ R} {L' : Q' ⟶ R'}
    {J : P ⟶ T} {W : U ⟶ R} {W' : U' ⟶ R'} (m : R ⟶ R') [Mono m] {h : Q = Q'} {c : P = Q'}
    {d : T = U'} {f : U = U'} (hL : L ≫ m = eqToHom h ≫ L')
    (hn : eqToHom c ≫ L' = J ≫ eqToHom d ≫ W') (hW : W ≫ m = eqToHom f ≫ W') (e : P = Q)
    (e' : T = U) : eqToHom e ≫ L = J ≫ eqToHom e' ≫ W := by
  rw [← cancel_mono m, Category.assoc, hL, eqToHom_trans_assoc, hn, Category.assoc,
    Category.assoc, hW, eqToHom_trans_assoc]

/-- The line of a row read in the products of its ends. -/
theorem eqToHom_comp_lineIso (X : FreeMonoidalCategory (V × Bool))
    (e : (⟨ends X⟩ : Canon.SlicedTangle.DiagramCategory V (CouponColour V)) = line X)
    (e' : lineObj (ends X) = tensorList (RibbonDiagramB.endObjs X)) :
    eqToHom (congrArg (evalFunctor (C := V)).obj e) ≫ (lineIso X).hom =
      (lineObjIso (ends X)).inv ≫ eqToHom e' ≫ (rowIso X).hom := by
  obtain ⟨h, hρ⟩ := RibbonDiagramB.OtherBridge.exists_project_map_eq_eqToHom (C := V)
    (nestIso X).hom
  have : IsIso (RibbonDiagramB.rowMap (nestIso X).hom) :=
    inferInstanceAs (IsIso ((FreeMonoidalCategory.project signedObj).map (nestIso X).hom))
  exact eq_of_comp_iso (RibbonDiagramB.rowMap (nestIso X).hom)
    (h := congrArg (evalFunctor (C := V)).obj h)
    ((RibbonDiagramB.OtherBridge.map_project_comp_projectIso evalFunctor _ _ _
      (nestIso X).hom).symm.trans (congrArg (· ≫ (lineIso (nest (ends X))).hom)
        ((congrArg (evalFunctor (C := V)).map hρ).trans (eqToHom_map _ _))))
    (eqToHom_comp_lineIso_nest (ends X)) (RibbonDiagramB.rowIso_hom_comp_rowMap _) _ e'

omit [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [Canon.RibbonCategory V] in
/-- An arrow between equalities is the arrow. -/
private theorem arrow_eqToHom {P P' Q Q' : V} (a : P' = P) (b : Q = Q') (f : P ⟶ Q) :
    Arrow.mk (eqToHom a ≫ f ≫ eqToHom b) = Arrow.mk f := by
  subst a b
  simp

omit [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V] [Canon.RibbonCategory V] in
/-- A colour between two comparisons. -/
private theorem colour_conj {P Q R T U P' Q' R' T' U' : V} {L : Q ≅ R} {J : T ≅ P}
    {W : U ≅ R} {L' : Q' ≅ R'} {J' : T' ≅ P'} {W' : U' ≅ R'} {e : P = Q} {g : T = U}
    {e' : P' = Q'} {g' : T' = U'} (h : eqToHom e ≫ L.hom = J.inv ≫ eqToHom g ≫ W.hom)
    (h' : eqToHom e' ≫ L'.hom = J'.inv ≫ eqToHom g' ≫ W'.hom) (f : R ⟶ R') :
    J.hom ≫ (eqToHom e ≫ (L.hom ≫ f ≫ L'.inv) ≫ eqToHom e'.symm) ≫ J'.inv =
      eqToHom g ≫ (W.hom ≫ f ≫ W'.inv) ≫ eqToHom g'.symm := by
  subst e g e' g'
  simp only [eqToHom_refl, Category.id_comp] at h h' ⊢
  obtain rfl : L = J.symm ≪≫ W := Iso.ext (h.trans rfl)
  obtain rfl : L' = J'.symm ≪≫ W' := Iso.ext (h'.trans rfl)
  simp

/-- **The colour of a coupon with its rows.** -/
theorem labelArrow_forgetBox {s t : List (TangleEnd V)} (box : BracketedColour V s t) :
    labelArrow (⟨s, t, forgetBox box⟩ : CouponLabel V (CouponColour V)) =
      Arrow.mk ((rowIso box.source).hom ≫ box.colour ≫ (rowIso box.target).inv) := by
  obtain ⟨X, Y, rfl, rfl, f⟩ := box
  have hX : lineObj (ends X) = tensorList (RibbonDiagramB.endObjs X) := by
    rw [RibbonDiagramB.endObjs_eq_map]
    rfl
  have hY : lineObj (ends Y) = tensorList (RibbonDiagramB.endObjs Y) := by
    rw [RibbonDiagramB.endObjs_eq_map]
    rfl
  have e : ∀ Z : FreeMonoidalCategory (V × Bool),
      (⟨ends Z⟩ : Canon.SlicedTangle.DiagramCategory V (CouponColour V)) = line Z := fun Z =>
    Canon.SlicedTangle.DiagramCategory.ext (ends_line Z).symm
  refine Eq.trans ?_ (arrow_eqToHom hX hY.symm _)
  exact congrArg Arrow.mk (colour_conj (eqToHom_comp_lineIso X (e X) hX)
    (eqToHom_comp_lineIso Y (e Y) hY) f)

omit [BraidedCategory V] [Canon.RibbonCategory V] in
/-- A picture of an elementary tangle between nested rows gives, between strands, a picture of
the slice. -/
theorem draws_paddedFigure (x : SlicedTangle.Slice V (BracketedColour V))
    {gs gt : List (TangleEnd V)} (hs : gs = x.gen.src) (ht : gt = x.gen.tgt)
    {E : RibbonDiagramB V (nest gs) (nest gt)} {G : Figure V} (hG : Draws G E)
    (hE : ∀ (σ : nest x.src ⟶ (nest x.left).tensor ((nest gs).tensor (nest x.right)))
      (τ : (nest x.left).tensor ((nest gt).tensor (nest x.right)) ⟶ nest x.tgt),
      RibbonDiagramB.OtherBridge.rowsReading.value ((RibbonDiagramB.struct σ).comp
          (((RibbonDiagramB.id (nest x.left)).tensor
            (E.tensor (RibbonDiagramB.id (nest x.right)))).comp (RibbonDiagramB.struct τ))) =
        RibbonDiagramB.OtherBridge.rowsReading.value (rowsSliceExpression x)) :
    Draws (paddedFigure x.left gs gt x.right G) (rowsSliceExpression x) := by
  subst hs ht
  let σ : nest x.src ⟶ (nest x.left).tensor ((nest x.gen.src).tensor (nest x.right)) :=
    (nestAppend x.left (x.gen.src ++ x.right)).hom ≫
      (nest x.left ◁ (nestAppend x.gen.src x.right).hom)
  let τ : (nest x.left).tensor ((nest x.gen.tgt).tensor (nest x.right)) ⟶ nest x.tgt :=
    (nest x.left ◁ (nestAppend x.gen.tgt x.right).inv) ≫
      (nestAppend x.left (x.gen.tgt ++ x.right)).inv
  have h := ((Draws.refl (RibbonDiagramB.struct σ)).stack
    (((Draws.refl (RibbonDiagramB.id (nest x.left))).beside
      (hG.beside (Draws.refl (RibbonDiagramB.id (nest x.right))))).stack
        (Draws.refl (RibbonDiagramB.struct τ)))).congr (hE σ τ)
  rw [← stack_padded_eq x.left x.gen.src x.gen.tgt x.right G]
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

/-- **A straight slice of a bracketed word is moved to a picture of its expression.** -/
theorem exists_showsFigure_bracketedSlice (hφ : IsPositiveEmbedding o φ)
    (x : SlicedTangle.Slice V (BracketedColour V)) :
    ∃ F : Figure V, Draws F (rowsSliceExpression x) ∧
      ∀ {a b : ℝ} (T : ClosedEmbeddedRibbonGraph V (CouponColour V) I M), a < b →
        IsStraightSlice φ T (forgetSlice x) a b → CouponsShown φ T (columnBox a b) →
        ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ ShowsFigure φ a b T' F := by
  obtain ⟨l, g, r⟩ := x
  rcases g with ⟨p, q, _ | _⟩ | ⟨k, _ | _⟩ | ⟨k, _ | _⟩ | box
  · exact ⟨(sliceExpression (forgetSlice ⟨l, .crossing p q false, r⟩)).figure,
      (Draws.refl _).congr (RibbonDiagramB.OtherBridge.rowsValue_padded
        ⟨l, .crossing p q false, r⟩ rfl rfl _
        (RibbonDiagramB.OtherBridge.value_nestedGenExpression (.crossing p q false) rfl rfl _ _)
        _ _),
      fun T hab hT hc => exists_showsFigure_crossing hab rfl hφ hT hc⟩
  · exact ⟨(sliceExpression (forgetSlice ⟨l, .crossing p q true, r⟩)).figure,
      (Draws.refl _).congr (RibbonDiagramB.OtherBridge.rowsValue_padded
        ⟨l, .crossing p q true, r⟩ rfl rfl _
        (RibbonDiagramB.OtherBridge.value_nestedGenExpression (.crossing p q true) rfl rfl _ _)
        _ _),
      fun T hab hT hc => exists_showsFigure_crossing hab rfl hφ hT hc⟩
  · refine ⟨_, draws_paddedFigure ⟨l, .cup (k, false), r⟩ rfl rfl
      ((Draws.refl (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit))).stack
        ((RibbonDiagramB.OtherBridge.draws_cup_down k).stack
          (Draws.refl (RibbonDiagramB.struct (nestPair (k, false) (k, true)).inv))))
      (RibbonDiagramB.OtherBridge.rowsValue_padded ⟨l, .cup (k, false), r⟩ rfl rfl _
        (RibbonDiagramB.OtherBridge.value_nestedGenExpression (.cup (k, false)) rfl rfl _ _)),
      fun T hab hT hc => ?_⟩
    exact exists_showsFigure_plainCup (x := forgetSlice ⟨l, .cup (k, false), r⟩) (d := false) hab
      rfl hφ hT hc
  · exact ⟨(sliceExpression (forgetSlice ⟨l, .cup (k, true), r⟩)).figure,
      (Draws.refl _).congr (RibbonDiagramB.OtherBridge.rowsValue_padded
        ⟨l, .cup (k, true), r⟩ rfl rfl _
        (RibbonDiagramB.OtherBridge.value_nestedGenExpression (.cup (k, true)) rfl rfl _ _) _ _),
      fun T hab hT hc => exists_showsFigure_cup hab rfl hφ hT hc⟩
  · exact ⟨(sliceExpression (forgetSlice ⟨l, .cap (k, false), r⟩)).figure,
      (Draws.refl _).congr (RibbonDiagramB.OtherBridge.rowsValue_padded
        ⟨l, .cap (k, false), r⟩ rfl rfl _
        (RibbonDiagramB.OtherBridge.value_nestedGenExpression (.cap (k, false)) rfl rfl _ _) _ _),
      fun T hab hT hc => exists_showsFigure_cap hab rfl hφ hT hc⟩
  · refine ⟨_, draws_paddedFigure ⟨l, .cap (k, true), r⟩ rfl rfl
      ((Draws.refl (RibbonDiagramB.struct (nestPair (k, true) (k, false)).hom)).stack
        ((RibbonDiagramB.OtherBridge.draws_cap_up k).stack
          (Draws.refl (RibbonDiagramB.struct (𝟙 FreeMonoidalCategory.unit)))))
      (RibbonDiagramB.OtherBridge.rowsValue_padded ⟨l, .cap (k, true), r⟩ rfl rfl _
        (RibbonDiagramB.OtherBridge.value_nestedGenExpression (.cap (k, true)) rfl rfl _ _)),
      fun T hab hT hc => ?_⟩
    exact exists_showsFigure_plainCap (x := forgetSlice ⟨l, .cap (k, true), r⟩) (d := true) hab
      rfl hφ hT hc
  · exact ⟨_, Draws.refl _, fun T hab hT hc => exists_showsFigure_rows hab l r box.colour
      box.ends_source box.ends_target _ (labelArrow_forgetBox box) _ _ hφ hT hc⟩

end RibbonSkein.OtherBridge

end
