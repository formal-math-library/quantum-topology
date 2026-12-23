import Canon.Bridge.Proofs.InfinityCat.CatLimits.SectionsComparison
import Canon.Bridge.Proofs.InfinityCat.Rigid.DiagramMonoidal
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.ForwardFold
import Canon.Lemmas.InfinityCat.CatElements.TransportEdges
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# A model of the cone of a fold from a model of the strict cone

The elements of the cone of the fold of two stacks are those of the strict cone of sheaves on the
tuples `(A, S, …, S, B)`.  So a universal balanced functor that a map out of the strict cone
induces is a model of the cone of the fold, with the members over `[0]` the sheaves on the first
and on the last stack.

## Main results

* `FieldTheoryResults.SurfaceTFT.isBarModel_of_classifying`: models from a comparison with a strict cone.
* `FieldTheoryResults.SurfaceTFT.isBarModel_forward`: models of forward correspondences of tuples.
* `FieldTheoryResults.SurfaceTFT.isBarModel_of_strictModel`: models of the cone of a fold.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SemiInertOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- The first object `[0]` of the shape of the bar construction. -/
abbrev barOrigin : (DeltaN.{u} 1)ᵒᵖ :=
  op (DeltaN.of fun _ => ⦋0⦌)

section Fibres

variable {K Y B : SSet.{u}} {q : Y ⟶ B} {s : B _⦋0⦌}

/-- Maps into a fibre that are naturally equivalent over the base are naturally equivalent. -/
theorem areNaturallyEquivalent_of_fibre {F G : K ⟶ (fibre q s : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (F ≫ (fibre q s).ι) (G ≫ (fibre q s).ι)) :
    AreNaturallyEquivalent F G := by
  let c : K ⟶ B := SSet.const s
  have hF : (F ≫ (fibre q s).ι) ≫ q = c := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  have hG : (G ≫ (fibre q s).ι) ≫ q = c := by
    rw [Category.assoc, fibre_ι_comp, comp_const]
  let j : K ⟶ (fibre c s : SSet.{u}) :=
    Subcomplex.lift (𝟙 K) (range_le_fibre c s _ (Category.id_comp _))
  have key : ∀ (M : K ⟶ (fibre q s : SSet.{u})) (hM : (M ≫ (fibre q s).ι) ≫ q = c),
      j ≫ fibreMap (M ≫ (fibre q s).ι) hM s = M := fun M hM => by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, Straightening.fibreMap_ι, ← Category.assoc,
      Subcomplex.lift_ι, Category.id_comp]
  have := (h.fibreMap (hF := hF) (hG := hG) s).comp_left j
  rwa [key F hF, key G hG] at this

end Fibres

section Members

variable {C : Type (u + 1)} [Category.{u} C] {F : PointedTuple C ⥤ SSet.{u}}
  {hF : ∀ X, Quasicategory (F.obj X)}
  {Φ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ PrLTensor.{w, u}}

/-- The family at a tuple has a member at each position. -/
theorem card_vertexFamily_forward
    (hΦ : Φ ≫ PrLTensor.proj = spanDiagramsOver.proj F PointedTuple.toFinPtd)
    (y : (nerve (PointedTuple C)) _⦋0⦌) :
    (PrLTensor.vertexFamily
        ((spanDiagramsOver.forwardCorrespondences hF ≫ Φ).app _ y)).1 =
      (nerveEquiv y).index.card :=
  congrArg (fun φ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ NFin.{u + 1} =>
    (nerveEquiv (φ.app (op ⦋0⦌)
      ((spanDiagramsOver.forwardCorrespondences hF).app _ y))).card) hΦ

/-- **The family at a tuple with two entries is the pair of the values at the entries**, by the
comparison of the forward diagrams. -/
theorem exists_endsPair
    (hΦ : Φ ≫ PrLTensor.proj = spanDiagramsOver.proj F PointedTuple.toFinPtd)
    (hpure : ∀ e : (spanDiagramsOver F PointedTuple.toFinPtd) _⦋1⦌,
      NFin.IsInertEdge ((spanDiagramsOver.proj F PointedTuple.toFinPtd).app _ e) →
      (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
        IsIso (e.1.1.1.map (homOfLE h))) →
      (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
        (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
        IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
      IsCoCartesianEdge PrLTensor.proj.{w, u} (Φ.app _ e))
    {v : ∀ x : (nerve (PointedTuple C)) _⦋0⦌,
      (CatInfty.obj ((spanDiagramsOver.forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
        CatInftyTimes.product).app _ x)).obj ⟶
          (CatInfty.obj ((spanDiagramsOver.forwardDiagram hF).app _ x)).obj}
    (hv : ∀ x, InfinityCat.IsEquivalence (v x))
    (hnat : ∀ {x y : (nerve (PointedTuple C)) _⦋0⦌} (a : Edge x y),
      AreNaturallyEquivalent
        ((CatInfty.functor (a.map (spanDiagramsOver.forwardCorrespondences hF ≫ Φ ≫
          PrLTensor.inclusion ≫ CatInftyTimes.product))).hom ≫ v y)
        (v x ≫ (CatInfty.functor (a.map (spanDiagramsOver.forwardDiagram hF))).hom))
    (y : (nerve (PointedTuple C)) _⦋0⦌) {i₀ j₀ : Fin (nerveEquiv y).index.card}
    (hne : i₀ ≠ j₀) (hcover : ∀ x, x = i₀ ∨ x = j₀) {Zr Zl : SSet.{u}}
    (a₀ : F.obj ((PointedTuple.constant 1).obj (op ((nerveEquiv y).obj i₀))) ⟶ Zr)
    (b₀ : F.obj ((PointedTuple.constant 1).obj (op ((nerveEquiv y).obj j₀))) ⟶ Zl)
    (ha₀ : InfinityCat.IsEquivalence a₀) (hb₀ : InfinityCat.IsEquivalence b₀) :
    ∃ (i j : Fin (PrLTensor.vertexFamily
        ((spanDiagramsOver.forwardCorrespondences hF ≫ Φ).app _ y)).1)
      (a : ((PrLTensor.vertexFamily
        ((spanDiagramsOver.forwardCorrespondences hF ≫ Φ).app _ y)).2 i).carrier ⟶ Zr)
      (b : ((PrLTensor.vertexFamily
        ((spanDiagramsOver.forwardCorrespondences hF ≫ Φ).app _ y)).2 j).carrier ⟶ Zl),
      i ≠ j ∧ (∀ x, x = i ∨ x = j) ∧ InfinityCat.IsEquivalence a ∧ InfinityCat.IsEquivalence b ∧
        AreNaturallyEquivalent
          (v y ≫ lift (F.map ((nerveEquiv y).inert i₀) ≫ a₀)
            (F.map ((nerveEquiv y).inert j₀) ≫ b₀))
          (lift
            (piSSetProj (X := (PresentableFamily.toCatFamily (PrLTensor.vertexFamily
              ((spanDiagramsOver.forwardCorrespondences hF ≫ Φ).app _ y))).member) i ≫ a)
            (piSSetProj (X := (PresentableFamily.toCatFamily (PrLTensor.vertexFamily
              ((spanDiagramsOver.forwardCorrespondences hF ≫ Φ).app _ y))).member) j ≫ b)) := by
  obtain ⟨x, rfl⟩ : ∃ x, nerveEquiv.symm x = y :=
    ⟨nerveEquiv y, nerveEquiv.symm_apply_apply y⟩
  have hn := card_vertexFamily_forward (hF := hF) hΦ (nerveEquiv.symm x)
  obtain ⟨E, hE, hEi⟩ := exists_isEquivalence_member hΦ hpure hv hnat x i₀
    (Fin.cast hn.symm i₀) rfl
  obtain ⟨E', hE', hEj⟩ := exists_isEquivalence_member hΦ hpure hv hnat x j₀
    (Fin.cast hn.symm j₀) rfl
  obtain ⟨qE, qE', g, hgl, hgr⟩ := id hE
  obtain ⟨pE, pE', g', hgl', hgr'⟩ := id hE'
  have := ha₀.2.1
  have := hb₀.2.1
  refine ⟨_, _, g ≫ a₀, g' ≫ b₀, fun h => hne (Fin.cast_injective _ h),
    fun p => (hcover (Fin.cast hn p)).imp (congrArg (Fin.cast hn.symm))
      (congrArg (Fin.cast hn.symm)),
    ?_, ?_, ?_⟩
  · exact InfinityCat.IsEquivalence.comp ⟨qE', qE, E, hgr.symm, hgl.symm⟩ ha₀
  · exact InfinityCat.IsEquivalence.comp ⟨pE', pE, E', hgr'.symm, hgl'.symm⟩ hb₀
  · have key : ∀ {X Y Z W : SSet.{u}} [Quasicategory W] (π : X ⟶ Z) (m : X ⟶ Y) (e : Y ⟶ Z)
        (h : Z ⟶ Y) (_ : AreNaturallyEquivalent π (m ≫ e))
        (_ : AreNaturallyEquivalent (e ≫ h) (𝟙 Y)) (c : Y ⟶ W),
        AreNaturallyEquivalent (m ≫ c) (π ≫ h ≫ c) := fun π m e h h₁ h₂ c => by
      have t₁ := (h₂.comp_right c).comp_left m
      have t₂ := h₁.comp_right (h ≫ c)
      simp only [Category.assoc, Category.id_comp] at t₁ t₂
      exact (t₂.trans t₁).symm
    refine Eq.subst (motive := fun z => AreNaturallyEquivalent z _) ?_
      (AreNaturallyEquivalent.prod_lift (key _ (_ ≫ _) E g hEi (hgl.symm) a₀)
        (key _ (_ ≫ _) E' g' hEj (hgl'.symm) b₀))
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst]
      exact (lift_fst _ _).trans (Category.assoc _ _ _)
    · rw [Category.assoc, lift_snd]
      exact (lift_snd _ _).trans (Category.assoc _ _ _)

end Members

section Generic

variable {C : nerve (Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1)) ⟶ PrLTensor.{w, u}}
  {G : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ CatObj.{u}}

/-- The map of the elements of the bar part of a strict cone to those of the cone. -/
abbrev strictBarPull (G : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ CatObj.{u}) :
    catElements (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ G)) ⟶
      catElements (strictDiagram G) :=
  elementsPull CatObj.forget barInclusion.{u} (strictDiagram G)

/-- The first object of the bar construction in the cone. -/
abbrev originVertex : (nerve (Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) : SSet.{u}) _⦋0⦌ :=
  barInclusion.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)

/-- **A model from a comparison with a strict cone.** -/
theorem isBarModel_of_classifying {Ψ : catElements (coneDiagram C) ⟶ catElements (strictDiagram G)}
    (hΨ : IsClassifyingEquivalence (coneDiagram C) (catElements.proj (strictDiagram G)) Ψ)
    {v₁ : (CatInfty.obj ((coneDiagram C).app _ ⟨apexVertex.{u}⟩)).obj ⟶
      (CatInfty.obj ((strictDiagram G).app _ ⟨apexVertex.{u}⟩)).obj}
    (hv₁ : InfinityCat.IsEquivalence v₁)
    (hΨ₁ : AreNaturallyEquivalentOver (catElements.proj (strictDiagram G))
      (catElements.inclusion (coneDiagram C) apexVertex.{u} ≫ Ψ)
      (v₁ ≫ catElements.inclusion (strictDiagram G) apexVertex.{u}))
    {v₀ : (CatInfty.obj ((coneDiagram C).app _ ⟨originVertex.{u}⟩)).obj ⟶
      (CatInfty.obj ((strictDiagram G).app _ ⟨originVertex.{u}⟩)).obj}
    (hΨ₀ : AreNaturallyEquivalentOver (catElements.proj (strictDiagram G))
      (catElements.inclusion (coneDiagram C) originVertex.{u} ≫ Ψ)
      (v₀ ≫ catElements.inclusion (strictDiagram G) originVertex.{u}))
    {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
    {Q : pullback r l ⟶ T} (hQ : IsStableRelativeTensor.{w} p r l Q)
    {f : catElements (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ G)) ⟶ pullback r l}
    (hf : IsClassifyingEquivalence (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ G))
      (barToBase p r l) f)
    {R : catElements (strictDiagram G) ⟶ T} (hR : InvertsTransport (strictDiagram G) R)
    (hapex : InfinityCat.IsEquivalence
      (catElements.inclusion (strictDiagram G) apexVertex.{u} ≫ R))
    (hcompat : AreNaturallyEquivalent (strictBarPull G ≫ R) (f ≫ Q))
    (hends : ∃ (i j : Fin (endsFamily C).1)
        (a : ((endsFamily C).2 i).carrier ⟶ (tensoredUnderlying p r : SSet.{u}))
        (b : ((endsFamily C).2 j).carrier ⟶ (tensoredUnderlying p l : SSet.{u})),
        i ≠ j ∧ (∀ x, x = i ∨ x = j) ∧ InfinityCat.IsEquivalence a ∧
          InfinityCat.IsEquivalence b ∧
          AreNaturallyEquivalent
            (v₀ ≫ elements.fibreInclusion CatObj.forget
                (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ G))
                (NDelta.pt fun _ => ⦋0⦌) ≫ fibreMap f hf.2.1 _ ≫ barEnds p r l)
            (lift
              (piSSetProj (X := (PresentableFamily.toCatFamily (endsFamily C)).member) i ≫ a)
              (piSSetProj (X := (PresentableFamily.toCatFamily (endsFamily C)).member) j ≫ b))) :
    IsBarModel.{w} C p r l Q := by
  obtain ⟨Ψ', hΨ', hpull⟩ : ∃ Ψ' : catElements (barDiagram C) ⟶
      catElements (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ G)),
      IsClassifyingEquivalence (barDiagram C)
        (catElements.proj (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ G))) Ψ' ∧
      Ψ' ≫ strictBarPull G = barPull C ≫ Ψ :=
    exists_classification_pullback barInclusion.{u} hΨ
  refine ⟨hQ, Ψ' ≫ f, ⟨hf.1, CatTransfer.isEquivalenceOver_comp
    (isCoCartesianFibration_catElementsProj _) hf.1 hΨ'.2 hf.2⟩, ⟨Ψ ≫ R, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    exact hR _ ((isCoCartesianEdge_iff_isTransportEdge _).1
      ((CatTransfer.exists_inverse_preserving (isCoCartesianFibration_catElementsProj _) hΨ.1
        hΨ.2).2.1 c ((isCoCartesianEdge_iff_isTransportEdge _).2 hc)))
  · have := hapex.2.1
    exact (hv₁.comp hapex).of_areNaturallyEquivalent
      (hΨ₁.areNaturallyEquivalent.comp_right R).symm
  · have e : barPull C ≫ Ψ ≫ R = Ψ' ≫ strictBarPull G ≫ R :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ R) hpull.symm).trans (Category.assoc _ _ _))
    exact e ▸ (Category.assoc Ψ' f Q).symm ▸ hcompat.comp_left Ψ'
  obtain ⟨i, j, a, b, hij, hcov, ha, hb, hh⟩ := hends
  refine ⟨i, j, a, b, hij, hcov, ha, hb, ?_⟩
  have := ha.2.1
  have := hb.2.1
  refine AreNaturallyEquivalent.trans ?_ hh
  let k₀ : NDelta.{u} 1 _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  let D := strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ G)
  have hover : AreNaturallyEquivalentOver (catElements.proj D)
      (catElements.inclusion (barDiagram C) k₀ ≫ Ψ') (v₀ ≫ catElements.inclusion D k₀) := by
    have : InnerFibration (catElements.proj D) := hΨ'.1.1
    have hI : catElements.inclusion D k₀ ≫ strictBarPull G =
        catElements.inclusion (strictDiagram G) originVertex.{u} :=
      CatLimits.inclusion_elementsPull (strictDiagram G) barInclusion.{u} k₀
    have hI' : catElements.inclusion (barDiagram C) k₀ ≫ barPull C =
        catElements.inclusion (coneDiagram C) originVertex.{u} :=
      CatLimits.inclusion_elementsPull (coneDiagram C) barInclusion.{u} k₀
    have hD : IsPullback (strictBarPull G) (catElements.proj D)
        (catElements.proj (strictDiagram G)) barInclusion.{u} :=
      isPullback_elementsPull CatObj.forget barInclusion.{u} (strictDiagram G)
    refine areNaturallyEquivalentOver_of_isPullback hD hΨ₀ (𝟙 _) ?_ ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg _ hpull).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Ψ) hI')))).trans
          (Category.id_comp _).symm
    · exact ((Category.assoc _ _ _).trans (congrArg (v₀ ≫ ·) hI)).trans (Category.id_comp _).symm
    · have hc : ∀ {E : SSet.uliftFunctor.{u + 1, u}.obj (NDelta.{u} 1) ⟶ CatInfty.{u}},
          catElements.inclusion E k₀ ≫ catElements.proj E = SSet.const k₀ := fun {E} =>
        (Category.assoc _ _ _).trans ((congrArg _ (fibre_ι_comp _ _)).trans (comp_const _ _))
      exact ((Category.assoc _ _ _).trans ((congrArg _ hΨ'.2.1).trans hc)).trans
        ((Category.assoc _ _ _).trans ((congrArg _ hc).trans (comp_const _ _))).symm
  let ι₀ := elements.fibreInclusion CatObj.forget D k₀
  let ι₁ := elements.fibreInclusion CatObj.forget (barDiagram C) k₀
  have h₀ : AreNaturallyEquivalent (ι₁ ≫ fibreMap Ψ' hΨ'.2.1 k₀) (v₀ ≫ ι₀) := by
    refine areNaturallyEquivalent_of_fibre (q := catElements.proj D) (s := k₀) ?_
    have e₁ : (ι₁ ≫ fibreMap Ψ' hΨ'.2.1 k₀) ≫ (fibre (catElements.proj D) k₀).ι =
        catElements.inclusion (barDiagram C) k₀ ≫ Ψ' :=
      (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) (Straightening.fibreMap_ι _ _ _)).trans
        (Category.assoc _ _ _).symm)
    exact e₁ ▸ (Category.assoc v₀ ι₀ (fibre (catElements.proj D) k₀).ι).symm ▸ hover
  have := h₀.comp_right (fibreMap f hf.2.1 k₀ ≫ barEnds p r l)
  refine Eq.subst (motive := fun z => AreNaturallyEquivalent z _) ?_
    (Eq.subst (motive := fun z => AreNaturallyEquivalent _ z) ?_ this)
  · exact (Category.assoc _ _ _).trans (congrArg (ι₁ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ barEnds p r l) (fibreMap_comp Ψ' f hΨ'.2.1 hf.2.1 _).symm)))
  · exact Category.assoc _ _ _

end Generic

section Tuples

variable {C : Type (u + 1)} [Category.{u} C] {F : PointedTuple C ⥤ SSet.{u}}
  (hF : ∀ X, Quasicategory (F.obj X))
  {Φ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ PrLTensor.{w, u}}
  {Φ₀ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ CatInfty.{u}}

/-- The values of the tuples of a cone, over the shape of the smaller universe. -/
abbrev tupleValues (K : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple C) :
    Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ CatObj.{u} :=
  Join.mapPair (DeltaN.changeUniverse 1) (𝟭 (Fin 1)) ⋙ K ⋙ catObjFunctor F hF

/-- **A model of a cone of forward correspondences of tuples** from a model of the strict cone of
their values, with two entries at the first object of the bar construction. -/
theorem isBarModel_forward
    (hdesc : NatEquiv (firstVertex (spanDiagramsOver F PointedTuple.toFinPtd) ≫ Φ₀)
      (diagram (spanDiagramsOver.sectionsFunctor F PointedTuple.toFinPtd)
        fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _))
    (hΦ₀ : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)
    (hΦ : Φ ≫ PrLTensor.proj = spanDiagramsOver.proj F PointedTuple.toFinPtd)
    (hpure : ∀ e : (spanDiagramsOver F PointedTuple.toFinPtd) _⦋1⦌,
      NFin.IsInertEdge ((spanDiagramsOver.proj F PointedTuple.toFinPtd).app _ e) →
      (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
        IsIso (e.1.1.1.map (homOfLE h))) →
      (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
        (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
        IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
      IsCoCartesianEdge PrLTensor.proj.{w, u} (Φ.app _ e))
    (K : Join (DeltaN.{u + 1} 1)ᵒᵖ (Fin 1) ⥤ PointedTuple C)
    {A M N T : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
    {Q : pullback r l ⟶ T} (hQ : IsStableRelativeTensor.{w} p r l Q)
    {f : catElements (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ tupleValues hF K)) ⟶
      pullback r l}
    (hf : IsClassifyingEquivalence
      (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ tupleValues hF K))
      (barToBase p r l) f)
    {R : catElements (strictDiagram (tupleValues hF K)) ⟶ T}
    (hR : InvertsTransport (strictDiagram (tupleValues hF K)) R)
    (hapex : InfinityCat.IsEquivalence
      (catElements.inclusion (strictDiagram (tupleValues hF K)) apexVertex.{u} ≫ R))
    (hcompat : AreNaturallyEquivalent (strictBarPull (tupleValues hF K) ≫ R) (f ≫ Q))
    {i₀ j₀ : Fin (K.obj (Join.left barOrigin)).index.card}
    (hne : i₀ ≠ j₀) (hcover : ∀ x, x = i₀ ∨ x = j₀)
    (a : F.obj ((PointedTuple.constant 1).obj (op ((K.obj (Join.left barOrigin)).obj i₀))) ⟶
      (tensoredUnderlying p r : SSet.{u}))
    (b : F.obj ((PointedTuple.constant 1).obj (op ((K.obj (Join.left barOrigin)).obj j₀))) ⟶
      (tensoredUnderlying p l : SSet.{u}))
    (ha : InfinityCat.IsEquivalence a) (hb : InfinityCat.IsEquivalence b)
    (hends : AreNaturallyEquivalent
      (elements.fibreInclusion CatObj.forget
          (strictDiagram (Join.inclLeft (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⋙ tupleValues hF K))
          (NDelta.pt fun _ => ⦋0⦌) ≫ fibreMap f hf.2.1 _ ≫ barEnds p r l)
      (lift (F.map ((K.obj (Join.left barOrigin)).inert i₀) ≫ a)
        (F.map ((K.obj (Join.left barOrigin)).inert j₀) ≫ b))) :
    IsBarModel.{w} (largeTupleChains K ≫ spanDiagramsOver.forwardCorrespondences hF ≫ Φ)
      p r l Q := by
  obtain ⟨v, hv, hnat, hcl⟩ := exists_classification_forward hF hdesc hΦ₀
  let K' := Join.mapPair (DeltaN.changeUniverse.{u + 1, u} 1) (𝟭 (Fin 1)) ⋙ K
  obtain ⟨Ψ, hΨ, hΨv⟩ := hcl K'
  let y := (tupleChains K').app _ ⟨originVertex.{u}⟩
  let C' := largeTupleChains K ≫ spanDiagramsOver.forwardCorrespondences hF ≫ Φ
  let G' := tupleValues hF K
  let Ψc : catElements (coneDiagram C') ⟶ catElements (strictDiagram G') := Ψ
  let v₀ : (CatInfty.obj ((coneDiagram C').app _ ⟨originVertex.{u}⟩)).obj ⟶
      (CatInfty.obj ((strictDiagram G').app _ ⟨originVertex.{u}⟩)).obj := v y
  let v₁ : (CatInfty.obj ((coneDiagram C').app _ ⟨apexVertex.{u}⟩)).obj ⟶
      (CatInfty.obj ((strictDiagram G').app _ ⟨apexVertex.{u}⟩)).obj :=
    v ((tupleChains K').app _ ⟨apexVertex.{u}⟩)
  have hv₁ : InfinityCat.IsEquivalence v₁ := hv ((tupleChains K').app _ ⟨apexVertex.{u}⟩)
  have hΨc : IsClassifyingEquivalence (coneDiagram C') (catElements.proj (strictDiagram G')) Ψc :=
    hΨ
  have e₁ : AreNaturallyEquivalentOver (catElements.proj (strictDiagram G'))
      (catElements.inclusion (coneDiagram C') apexVertex.{u} ≫ Ψc)
      (v₁ ≫ catElements.inclusion (strictDiagram G') apexVertex.{u}) := hΨv apexVertex.{u}
  have e₀ : AreNaturallyEquivalentOver (catElements.proj (strictDiagram G'))
      (catElements.inclusion (coneDiagram C') originVertex.{u} ≫ Ψc)
      (v₀ ≫ catElements.inclusion (strictDiagram G') originVertex.{u}) := hΨv originVertex.{u}
  refine isBarModel_of_classifying (C := C') (G := G') (Ψ := Ψc) hΨc (v₁ := v₁) hv₁ e₁ (v₀ := v₀) e₀
    hQ hf hR hapex hcompat ?_
  obtain ⟨i, j, a', b', hij, hcov, ha', hb', hh⟩ :=
    exists_endsPair hΦ hpure hv hnat y hne hcover a b ha hb
  refine ⟨i, j, a', b', hij, hcov, ha', hb', ?_⟩
  have := ha.2.1
  have := hb.2.1
  refine AreNaturallyEquivalent.trans ?_ hh
  exact hends.comp_left (v y)

end Tuples

variable {k : Type u} [CommRing k] {S : Prestack k} (hS : IsPerfectQC S)
  (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)
  {A B P : PerfectOver S} (φA : P ⟶ A) (φB : P ⟶ B)

include hΦ₀ hΦF in
/-- **A model of the strict cone of sheaves is a model of the cone of the fold.** -/
theorem isBarModel_of_strictModel
    (he : CommutativeModuleSimplex.chain (foldModule hS Φ hΦ hpure φA φB) =
      SSet.yonedaEquiv.symm foldChain.{u + 2})
    {A' M N T : SSet.{u + 1}} {p : A' ⟶ NDelta.{u + 1} 1} {r : M ⟶ A'} {l : N ⟶ A'}
    {Q : pullback r l ⟶ T} (hQ : IsStableRelativeTensor.{u} p r l Q)
    {f : catElements (strictDiagram (barValues hS φA φB)) ⟶ pullback r l}
    (hf : IsClassifyingEquivalence (strictDiagram (barValues hS φA φB)) (barToBase p r l) f)
    {R : catElements (strictDiagram (coneValues hS φA φB)) ⟶ T}
    (hR : InvertsTransport (strictDiagram (coneValues hS φA φB)) R)
    (hapex : InfinityCat.IsEquivalence
      (catElements.inclusion (strictDiagram (coneValues hS φA φB)) apexVertex.{u + 1} ≫ R))
    (hcompat : AreNaturallyEquivalent
      (strictBarPull (coneValues hS φA φB) ≫ R) (f ≫ Q))
    {a : (sheaves S).obj (singleTuple (((barTuples hS φA φB).obj barOrigin).obj
      (firstPosition hS φA φB barOrigin))) ⟶ (tensoredUnderlying p r : SSet.{u + 1})}
    {b : (sheaves S).obj (singleTuple (((barTuples hS φA φB).obj barOrigin).obj
      (lastPosition hS φA φB barOrigin))) ⟶ (tensoredUnderlying p l : SSet.{u + 1})}
    (ha : InfinityCat.IsEquivalence a) (hb : InfinityCat.IsEquivalence b)
    (hends : AreNaturallyEquivalent
      (elements.fibreInclusion CatObj.forget (strictDiagram (barValues hS φA φB))
          (NDelta.pt fun _ => ⦋0⦌) ≫ fibreMap f hf.2.1 _ ≫ barEnds p r l)
      (lift ((sheaves S).map (((barTuples hS φA φB).obj barOrigin).inert
          (firstPosition hS φA φB barOrigin)) ≫ a)
        ((sheaves S).map (((barTuples hS φA φB).obj barOrigin).inert
          (lastPosition hS φA φB barOrigin)) ≫ b))) :
    IsBarModel.{u} (nerveMap foldBarCone ≫
      CommutativeModuleSimplex.toNerve (foldModule hS Φ hΦ hpure φA φB) he) p r l Q := by
  rw [foldBarCone_toNerve_moduleMap]
  refine isBarModel_forward (quasicategory_sheaves (S := S)) hΦ₀ hΦF hΦ hpure
    (coneTuples hS φA φB) hQ hf hR hapex hcompat ?_ ?_ a b ha hb ?_
  · exact fun h => Fin.zero_ne_one ((DeltaN.barNum barOrigin.{u + 2}.unop).injective h)
  · intro x
    obtain ⟨z, rfl⟩ := (DeltaN.barNum barOrigin.{u + 2}.unop).surjective x
    match z with
    | ⟨0, _⟩ => exact .inl rfl
    | ⟨1, _⟩ => exact .inr rfl
  · exact hends

end FieldTheoryResults.SurfaceTFT

end
