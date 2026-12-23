import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.ForwardAlgebras
import Canon.Bridge.Proofs.InfinityCat.SpectrumModules.AlgebraSegal
import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.InverseOverBase
import Canon.Lemmas.InfinityCat.SpanDiagram.InertEdges
import Canon.Lemmas.InfinityCat.SpanDiagram.TupleOperations

/-!
# Cones of forward correspondences of tuples

A functor from a small category to tuples gives a diagram of presentable infinity-categories by
forward correspondences.  Its elements are those of the strict diagram of its values, compatibly
with restriction along maps of the shapes, and the members of a family over a tuple are the
values at the entries, by the inert maps.

See more: Lurie, *Higher algebra*, Section 4.4.2 and Proposition 4.8.1.15.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_classification_forward`: the comparison with the strict diagrams.
* `FieldTheoryResults.SurfaceTFT.exists_classification_pullback`: restriction along a map of shapes.
* `FieldTheoryResults.SurfaceTFT.exists_isEquivalence_member`: the members of a family over a tuple.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat InfinityCat.spanDiagramsOver
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation InfinityCat.SpanDescent

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-! ### Restriction along maps of shapes -/

section Pullback

variable {S T A A' Y Y' : SSet.{u}} {q : Y ⟶ S} {r : T ⟶ S} {iY : Y' ⟶ Y} {q' : Y' ⟶ T}

/-- Natural equivalence over the base is kept by base change. -/
theorem areNaturallyEquivalentOver_of_isPullback [InnerFibration q']
    (hY : IsPullback iY q' q r) {F G : A ⟶ Y} (h : AreNaturallyEquivalentOver q F G)
    (i : A' ⟶ A) {F' G' : A' ⟶ Y'} (hF : F' ≫ iY = i ≫ F) (hG : G' ≫ iY = i ≫ G)
    (hq : F' ≫ q' = G' ≫ q') : AreNaturallyEquivalentOver q' F' G' := by
  obtain ⟨-, h, h₀, h₁, hh, hi⟩ := h
  have w : (i ▷ Δ[1] ≫ h) ≫ q = (fst A' Δ[1] ≫ F' ≫ q') ≫ r := by
    rw [Category.assoc, hh, whiskerRight_fst_assoc, Category.assoc, Category.assoc, ← hY.w,
      reassoc_of% hF]
  let k : A' ⊗ Δ[1] ⟶ Y' := hY.lift (i ▷ Δ[1] ≫ h) (fst _ _ ≫ F' ≫ q') w
  refine areNaturallyEquivalentOver_of_transformation k (hY.hom_ext ?_ ?_) (hY.hom_ext ?_ ?_)
    (hY.lift_snd _ _ _) fun z => ?_
  · rw [Category.assoc, hY.lift_fst, ι₀_comp_assoc, h₀, hF]
  · rw [Category.assoc, hY.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, hY.lift_fst, ι₁_comp_assoc, h₁, hG]
  · rw [Category.assoc, hY.lift_snd, ι₁_fst_assoc, hq]
  obtain ⟨e, he, hei⟩ := hi (i.app _ z)
  -- the fibre over the image is the fibre
  have hs : r.app _ ((F' ≫ q').app _ z) = (F ≫ q).app _ (i.app _ z) := by
    have e₁ : (F' ≫ q') ≫ r = i ≫ F ≫ q := by
      rw [Category.assoc, ← hY.w, reassoc_of% hF]
    exact ConcreteCategory.congr_hom (congr_app e₁ _) z
  let φ : (fibre q ((F ≫ q).app _ (i.app _ z)) : SSet.{u}) ⟶ Y' :=
    hY.lift (fibre q _).ι (SSet.const ((F' ≫ q').app _ z))
      (by rw [fibre_ι_comp, const_comp, hs])
  have key : SSet.yonedaEquiv.symm e ≫ φ = lift (SSet.const z) (𝟙 Δ[1]) ≫ k := by
    refine hY.hom_ext ?_ ?_
    · rw [Category.assoc, hY.lift_fst, SSet.yonedaEquiv_symm_comp, Category.assoc, hY.lift_fst,
        lift_whiskerRight_assoc, const_comp]
      exact (congrArg SSet.yonedaEquiv.symm he).trans (Equiv.symm_apply_apply _ _)
    · rw [Category.assoc, hY.lift_snd, Category.assoc, hY.lift_snd, comp_const, lift_fst_assoc,
        const_comp]
  refine isInvertibleEdge_of_edge_eq (f := (Edge.mk' e).map φ) ?_ (hei.map φ)
  exact (congrArg (φ.app _) (Equiv.apply_symm_apply SSet.yonedaEquiv e).symm).trans
    ((SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv key))

/-- An equivalence over the base restricts to one over every map to the base. -/
theorem exists_isEquivalenceOver_of_isPullback {X X' : SSet.{u}} {p : X ⟶ S} {iX : X' ⟶ X}
    {p' : X' ⟶ T} [InnerFibration p'] [InnerFibration q'] (hX : IsPullback iX p' p r)
    (hY : IsPullback iY q' q r) {e : X ⟶ Y} (he : IsEquivalenceOver p q e) :
    ∃ e' : X' ⟶ Y', IsEquivalenceOver p' q' e' ∧ e' ≫ iY = iX ≫ e := by
  obtain ⟨hep, g, hgq, hXX, hYY⟩ := he
  let e' : X' ⟶ Y' := hY.lift (iX ≫ e) p' (by rw [Category.assoc, hep, hX.w])
  let g' : Y' ⟶ X' := hX.lift (iY ≫ g) q' (by rw [Category.assoc, hgq, hY.w])
  refine ⟨e', ⟨hY.lift_snd _ _ _, g', hX.lift_snd _ _ _, ?_, ?_⟩, hY.lift_fst _ _ _⟩
  · refine areNaturallyEquivalentOver_of_isPullback hX hXX iX ?_ ?_ ?_
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.assoc, hX.lift_fst, ← Category.assoc, hY.lift_fst, Category.assoc]
    · rw [Category.id_comp, Category.assoc, hX.lift_snd, hY.lift_snd]
  · refine areNaturallyEquivalentOver_of_isPullback hY hYY iY ?_ ?_ ?_
    · rw [Category.assoc, hY.lift_fst, ← Category.assoc, hX.lift_fst, Category.assoc]
    · rw [Category.id_comp, Category.comp_id]
    · rw [Category.assoc, hY.lift_snd, hX.lift_snd, Category.id_comp]

variable {L : SSet.{u}} {D E : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ CatInfty.{u}}

/-- **A comparison of the elements of two diagrams restricts along a map of shapes.** -/
theorem exists_classification_pullback (ρ : L ⟶ S) {Ψ : catElements D ⟶ catElements E}
    (hΨ : IsClassifyingEquivalence D (catElements.proj E) Ψ) :
    ∃ Ψ' : catElements (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ D) ⟶
        catElements (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ E),
      IsClassifyingEquivalence (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ D)
          (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ E)) Ψ' ∧
        Ψ' ≫ elementsPull CatObj.forget ρ E = elementsPull CatObj.forget ρ D ≫ Ψ := by
  have h : ∀ G : SSet.uliftFunctor.{u + 1, u}.obj L ⟶ CatInfty.{u},
      IsCoCartesianFibration (catElements.proj G) := isCoCartesianFibration_catElementsProj
  have : InnerFibration (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ D)) := (h _).1
  have : InnerFibration (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ E)) := (h _).1
  let iD : catElements (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ D) ⟶ catElements D :=
    elementsPull CatObj.forget ρ D
  let iE : catElements (SSet.uliftFunctor.{u + 1, u}.map ρ ≫ E) ⟶ catElements E :=
    elementsPull CatObj.forget ρ E
  have hD : IsPullback iD (catElements.proj _) (catElements.proj D) ρ :=
    isPullback_elementsPull CatObj.forget ρ D
  have hE : IsPullback iE (catElements.proj _) (catElements.proj E) ρ :=
    isPullback_elementsPull CatObj.forget ρ E
  obtain ⟨e', he', hpull⟩ := exists_isEquivalenceOver_of_isPullback hD hE hΨ.2
  exact ⟨e', ⟨h _, he'⟩, hpull⟩

end Pullback

/-! ### Forward correspondences -/

section Forward

variable {C : Type (u + 1)} [Category.{u} C] {F : PointedTuple C ⥤ SSet.{u}}
  (hF : ∀ X, Quasicategory (F.obj X))
  {Φ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ PrLTensor.{w, u}}
  {Φ₀ : spanDiagramsOver F PointedTuple.toFinPtd ⟶ CatInfty.{u}}
  (hdesc : NatEquiv (firstVertex (spanDiagramsOver F PointedTuple.toFinPtd) ≫ Φ₀)
    (diagram (sectionsFunctor F PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor hF _))
  (hΦ₀ : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)

/-- The chains of tuples of the chains of a small category under a functor to tuples. -/
def tupleChains {I : Type u} [Category.{0} I] (K : I ⥤ PointedTuple C) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve I) ⟶ nerve (PointedTuple C) where
  app _ := ↾fun x => (x.down ⋙ K : ComposableArrows (PointedTuple C) _)
  naturality _ _ _ := rfl

variable (Φ) in
/-- The diagram of infinity-categories of the forward correspondences of a functor to tuples. -/
abbrev forwardShapeDiagram {I : Type u} [Category.{0} I] (K : I ⥤ PointedTuple C) :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve I) ⟶ CatInfty.{u} :=
  tupleChains K ≫ forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product

include hdesc hΦ₀ in
/-- **One comparison of all forward diagrams with their strict diagrams.**  The elements of the
diagram of infinity-categories of the forward correspondences of a functor to tuples are those of
the strict diagram of its values, at each vertex by one natural family of equivalences. -/
theorem exists_classification_forward :
    ∃ v : ∀ x : (nerve (PointedTuple C)) _⦋0⦌,
        (CatInfty.obj ((forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
          CatInftyTimes.product).app _ x)).obj ⟶ (CatInfty.obj ((forwardDiagram hF).app _ x)).obj,
      (∀ x, InfinityCat.IsEquivalence (v x)) ∧
      (∀ {x y : (nerve (PointedTuple C)) _⦋0⦌} (a : Edge x y),
        AreNaturallyEquivalent
          ((CatInfty.functor (a.map (forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
            CatInftyTimes.product))).hom ≫ v y)
          (v x ≫ (CatInfty.functor (a.map (forwardDiagram hF))).hom)) ∧
      ∀ {I : Type u} [Category.{0} I] (K : I ⥤ PointedTuple C),
        ∃ Ψ : catElements (forwardShapeDiagram hF Φ K) ⟶
            catElements (strictDiagram (K ⋙ catObjFunctor F hF)),
          IsClassifyingEquivalence (forwardShapeDiagram hF Φ K)
            (catElements.proj (strictDiagram (K ⋙ catObjFunctor F hF))) Ψ ∧
          ∀ i : (nerve I : SSet.{u}) _⦋0⦌, AreNaturallyEquivalentOver
            (catElements.proj (strictDiagram (K ⋙ catObjFunctor F hF)))
            (catElements.inclusion (forwardShapeDiagram hF Φ K) i ≫ Ψ)
            (v ((tupleChains K).app _ ⟨i⟩) ≫
              catElements.inclusion (strictDiagram (K ⋙ catObjFunctor F hF)) i) := by
  have : Quasicategory CatInfty.{u} := Straightening.quasicategory_catInfty
  let f : nerve (PointedTuple C) ⟶ spanDiagramsOver F PointedTuple.toFinPtd :=
    forwardCorrespondences hF
  let Ψ₀ := f ≫ Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product
  obtain ⟨H, h₀, h₁, hH⟩ := areNaturallyEquivalent_iff_natEquiv.2 (natEquiv_trans
    (areNaturallyEquivalent_iff_natEquiv.1 (hΦ₀.comp_left f))
    (natEquiv_forwardCorrespondences hF hdesc))
  refine ⟨fun x => (CatInfty.functor (MapEdge.component H h₀ h₁ x)).hom, fun x => ?_,
    fun {x y} a => ?_, fun {I _} K => ?_⟩
  · exact CatTransfer.isEquivalence_functor
      (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hH x))
  · obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_of_homotopy H h₀ h₁ a
    have := (CatInfty.obj (Ψ₀.app _ x)).property
    have := (CatInfty.obj ((forwardDiagram hF).app _ y)).property
    exact (CatTransfer.areNaturallyEquivalent_functor_compStruct s).symm.trans
      (CatTransfer.areNaturallyEquivalent_functor_compStruct t)
  · let γ := tupleChains K
    let St := strictDiagram (K ⋙ catObjFunctor F hF)
    have e₀ : ι₀ ≫ γ ▷ Δ[1] ≫ H = forwardShapeDiagram hF Φ K := by
      rw [ι₀_comp_assoc, h₀]
    have e₁ : ι₁ ≫ γ ▷ Δ[1] ≫ H = St := by
      rw [ι₁_comp_assoc, h₁]
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    have hq := isCoCartesianFibration_catElementsProj St
    have := hq.1
    have hid : IsClassifyingEquivalence St (catElements.proj St) (𝟙 _) :=
      ⟨hq, CatTransfer.isEquivalenceOver_refl _⟩
    obtain ⟨Ψ, hΨ, hv⟩ := hid.exists_of_transformation (γ ▷ Δ[1] ≫ H) e₀ e₁
      (IsInvertibleTransformation.restrict hH γ)
    refine ⟨Ψ, hΨ, fun i => ?_⟩
    have hi := hv i (MapEdge.component H h₀ h₁ (γ.app _ ⟨i⟩)) (by
      change SSet.yonedaEquiv (lift (SSet.const (γ.app _ ⟨i⟩)) (𝟙 Δ[1]) ≫ H) = _
      rw [lift_whiskerRight_assoc]
      exact congrArg SSet.yonedaEquiv
        (congrArg (lift · (𝟙 Δ[1]) ≫ H) (const_comp _ γ).symm))
    rwa [Category.comp_id] at hi

variable {hF}
  (hΦ : Φ ≫ PrLTensor.proj = spanDiagramsOver.proj F PointedTuple.toFinPtd)
  (hpure : ∀ e : (spanDiagramsOver F PointedTuple.toFinPtd) _⦋1⦌,
    NFin.IsInertEdge ((spanDiagramsOver.proj F PointedTuple.toFinPtd).app _ e) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{w, u} (Φ.app _ e))

include hΦ hpure in
/-- **The members of the family over a tuple are the values at its entries**: the projection to
the member at a position is the comparison followed by the inert map and an equivalence. -/
theorem exists_isEquivalence_member
    {v : ∀ x : (nerve (PointedTuple C)) _⦋0⦌,
      (CatInfty.obj ((forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
        CatInftyTimes.product).app _ x)).obj ⟶ (CatInfty.obj ((forwardDiagram hF).app _ x)).obj}
    (hv : ∀ x, InfinityCat.IsEquivalence (v x))
    (hnat : ∀ {x y : (nerve (PointedTuple C)) _⦋0⦌} (a : Edge x y),
      AreNaturallyEquivalent
        ((CatInfty.functor (a.map (forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
          CatInftyTimes.product))).hom ≫ v y)
        (v x ≫ (CatInfty.functor (a.map (forwardDiagram hF))).hom))
    (x : PointedTuple C) (i : Fin x.index.card)
    (j : Fin (PrLTensor.vertexFamily
      ((forwardCorrespondences hF ≫ Φ).app _ (nerveEquiv.symm x))).1)
    (hj : (j : ℕ) = (i : ℕ)) :
    ∃ E : F.obj ((PointedTuple.constant 1).obj (op (x.obj i))) ⟶
        (PresentableFamily.toCatFamily (PrLTensor.vertexFamily
          ((forwardCorrespondences hF ≫ Φ).app _ (nerveEquiv.symm x)))).member j,
      InfinityCat.IsEquivalence E ∧ AreNaturallyEquivalent
        (piSSetProj (X := (PresentableFamily.toCatFamily (PrLTensor.vertexFamily
          ((forwardCorrespondences hF ≫ Φ).app _ (nerveEquiv.symm x)))).member) j)
        (v (nerveEquiv.symm x) ≫ F.map (x.inert i) ≫ E) := by
  let y := (PointedTuple.constant (C := C) 1).obj (op (x.obj i))
  let g : x ⟶ y := x.inert i
  let a : Edge (X := nerve (PointedTuple C)) (nerveEquiv.symm x) (nerveEquiv.symm y) :=
    nerve.edgeMk g
  have key : ∀ l : Fin x.index.card, g.index l = some (0 : Fin 1) → l = i := fun l hl => by
    by_contra hne
    have hl' : (if l = i then some (0 : Fin 1) else none) = some (0 : Fin 1) := hl
    rw [if_neg hne] at hl'
    exact Option.some_ne_none _ hl'.symm
  have hg : FinPtd.IsInert (PointedTuple.toFinPtd.map g) := fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨i, if_pos rfl, key⟩
  have hp : PrLTensor.proj.{w, u}.app _ (a.map (forwardCorrespondences hF ≫ Φ)).edge =
      (NFin.rho.{u + 1} x.index.card i).edge :=
    (ConcreteCategory.congr_hom (congr_app hΦ _) _).trans (ComposableArrows.ext₁ rfl rfl (by
      change _ = 𝟙 _ ≫ _ ≫ 𝟙 _
      exact ((Category.id_comp _).trans (Category.comp_id _)).symm))
  have hm : ∀ {b c : Fin 2} (φ : b ⟶ c) k l
      (h : ((ComposableArrows.mk₁ g).map φ).index k = some l),
      IsIso (((ComposableArrows.mk₁ g).map φ).map k l h) := by
    intro b c φ
    fin_cases b <;> fin_cases c
    · exact PointedTuple.isIso_map_eqToHom rfl
    · intro k l h
      obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      change IsIso ((x.inert i).map k (0 : Fin 1) h)
      have : ∀ {a b : C} (e : a = b), IsIso (eqToHom e) := fun e => inferInstance
      unfold PointedTuple.inert
      dsimp only
      exact this _
    · exact absurd (leOfHom φ) (by decide)
    · exact PointedTuple.isIso_map_eqToHom rfl
  have hc : IsCoCartesianEdge PrLTensor.proj.{w, u}
      (a.map (forwardCorrespondences hF ≫ Φ)).edge := by
    refine hpure ((forwardCorrespondences hF).app _ a.edge) hg (fun {b c} hbc hl => ?_)
      fun {b c} h => hm ((SpanShape.lastFunctor 1).map (homOfLE h))
    have := SpanShape.isIso_lastFunctor_map hbc hl
    exact Functor.map_isIso (ComposableArrows.mk₁ g) ((SpanShape.lastFunctor 1).map (homOfLE hbc))
  have : ∀ z : CatInfty.{u} _⦋0⦌, Quasicategory (CatInfty.obj z).obj :=
    fun z => (CatInfty.obj z).property
  obtain ⟨E, hE, hEa⟩ := PrLTensor.exists_isEquivalence_of_rho
    (a.map (forwardCorrespondences hF ≫ Φ)) hc i hp j hj
  have hEv := hE.comp (hv (nerveEquiv.symm y))
  obtain ⟨hq₀, hq₁, Q, hQ₀, hQ₁⟩ := id hEv
  refine ⟨Q, ⟨hq₁, hq₀, E ≫ v _, hQ₁.symm, hQ₀.symm⟩, ?_⟩
  have := (CatInfty.obj ((forwardCorrespondences hF ≫ Φ ≫ PrLTensor.inclusion ≫
    CatInftyTimes.product).app _ (nerveEquiv.symm x))).property
  have := (CatInfty.obj ((forwardDiagram hF).app _ (nerveEquiv.symm y))).property
  have := hq₀
  have h₁ := hQ₀.comp_left (piSSetProj (X := (PresentableFamily.toCatFamily
    (PrLTensor.vertexFamily
      ((forwardCorrespondences hF ≫ Φ).app _ (nerveEquiv.symm x)))).member) j)
  have h₂ := ((hEa.symm.comp_right (v (nerveEquiv.symm y))).trans (hnat a)).comp_right Q
  simp only [Category.comp_id] at h₁ h₂
  refine h₁.trans ?_
  rwa [functor_forwardDiagram_edgeMk hF g] at h₂

end Forward

end FieldTheoryResults.SurfaceTFT
