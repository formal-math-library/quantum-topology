/-
The homotopy bicategory of the image of a map of spaces.
-/
import Canon.FusionFieldTheory.Proofs.Extension.MatesArrows
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.ImageCells
import Canon.HigherFusion.GappedBoundary.Proofs.TipInvertible.Partners
import Canon.Lemmas.HigherFusion.GappedBoundary.WhiskerCriterion

/-!
# Units, mates, partners and bijective whiskering under a map

The pseudofunctor of a map of complete fold Segal spaces, read between the marks of objects and
of their images, carries the 1-morphism of an arrow to that of its image. It carries units,
mates and 2-morphisms with partners to the like, and bijectivity of whiskering between two
adjoint pairs to bijectivity in the target, also at the endomorphisms outside the image.

* `HigherFusion.arrowImage`, `HigherFusion.nonempty_arrowImage_iso`: the functor on 1-morphisms.
* `HigherFusion.bijective_whisker_homImage`: bijective whiskering.
* `HigherFusion.HasPartner.image`: partners.
-/

universe v w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
  BraidedDualizability BraidedDualizability.Reading CobordismLow.DimensionTwo.DualPart
  FusionFieldTheory.Extension
open Opposite Simplicial
open scoped Bicategory

noncomputable section

namespace HigherFusion

section Named

variable {L : Type u₁} [Bicategory.{w₁, v₁} L] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  (F : Pseudofunctor L D) {a b c : L} {a₀ b₀ c₀ : D} (ha : F.obj a = a₀) (hb : F.obj b = b₀)
  (hc : F.obj c = c₀)

/-- The unit of the image of an adjunction. -/
theorem homImageAdjunction_unit {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    (homImageAdjunction F ha hb adj).unit = (homImageId F ha).inv ≫
      (homImage F ha ha).map adj.unit ≫ (homImageComp F ha hb ha f g).hom := by
  subst ha hb
  exact Pseudofunctor.mapAdjunction_unit F adj

/-- The counit of the image of an adjunction. -/
theorem homImageAdjunction_counit {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g) :
    (homImageAdjunction F ha hb adj).counit = (homImageComp F hb ha hb g f).inv ≫
      (homImage F hb hb).map adj.counit ≫ (homImageId F hb).hom := by
  subst ha hb
  exact Pseudofunctor.mapAdjunction_counit F adj

/-- The image of a mate is the mate of the image. -/
theorem conjugateEquiv_homImage {f : a ⟶ b} {g : b ⟶ a} (adj : Bicategory.Adjunction f g)
    (φ : f ⟶ f) :
    Bicategory.conjugateEquiv (homImageAdjunction F ha hb adj) (homImageAdjunction F ha hb adj)
        ((homImage F ha hb).map φ) =
      (homImage F hb ha).map (Bicategory.conjugateEquiv adj adj φ) := by
  subst ha hb
  refine Bicategory.Adjunction.conjugateEquiv_eq_of_unit _ _ ?_
  change (F.mapAdjunction adj).unit ≫ F.map₂ φ ▷ F.map g =
    (F.mapAdjunction adj).unit ≫ F.map f ◁ F.map₂ (Bicategory.conjugateEquiv adj adj φ)
  have h := congrArg (fun t => (F.mapId a).inv ≫ F.map₂ t ≫ (F.mapComp f g).hom)
    (Bicategory.Adjunction.unit_conjugateEquiv adj adj φ)
  simpa [Pseudofunctor.mapAdjunction_unit, F.map₂_whisker_left, F.map₂_whisker_right] using h.symm

variable {f : a ⟶ b} {g : b ⟶ a} {k : b ⟶ c} {r : a ⟶ c} {s : c ⟶ a}

/-- The image of a whiskered 2-morphism is the image whiskered. -/
theorem whiskerBetween_homImage (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r) {A : a ⟶ a} (t : A ≫ f ⟶ f) :
    Bicategory.whiskerBetween ((homImage F ha hc).map i ≫ (homImageComp F ha hb hc f k).hom)
        ((homImageComp F ha hb hc f k).inv ≫ (homImage F ha hc).map p)
        ((homImageComp F ha ha hb A f).inv ≫ (homImage F ha hb).map t) =
      (homImageComp F ha ha hc A r).inv ≫
        (homImage F ha hc).map (Bicategory.whiskerBetween i p t) := by
  subst ha hb hc
  change Bicategory.whiskerBetween (F.map₂ i ≫ (F.mapComp f k).hom)
      ((F.mapComp f k).inv ≫ F.map₂ p) ((F.mapComp A f).inv ≫ F.map₂ t) =
    (F.mapComp A r).inv ≫ F.map₂ (Bicategory.whiskerBetween i p t)
  simp [Bicategory.whiskerBetween, F.map₂_whisker_left, F.map₂_whisker_right,
    F.map₂_associator, F.map₂_iso_inv]

/-- **Bijective whiskering passes to images, also at endomorphisms outside the image.** -/
theorem bijective_whisker_homImage (adjf : Bicategory.Adjunction f g)
    (adjr : Bicategory.Adjunction r s) (i : r ⟶ f ≫ k) (p : f ≫ k ⟶ r)
    (hK : ∀ A : a ⟶ a, Function.Bijective fun t : A ≫ f ⟶ f => Bicategory.whiskerBetween i p t)
    (A : a₀ ⟶ a₀) :
    Function.Bijective fun t : A ≫ (homImage F ha hb).obj f ⟶ (homImage F ha hb).obj f =>
      Bicategory.whiskerBetween ((homImage F ha hc).map i ≫ (homImageComp F ha hb hc f k).hom)
        ((homImageComp F ha hb hc f k).inv ≫ (homImage F ha hc).map p) t := by
  let t₀ := adjf.homEquiv₂.symm (𝟙 (f ≫ g))
  have h₀ : IsIso (adjf.homEquiv₂ t₀) := by
    rw [Equiv.apply_symm_apply]; infer_instance
  have h₁ := (adjf.bijective_whisker_iff adjr i p t₀ h₀).1 hK
  refine ((homImageAdjunction F ha hb adjf).bijective_whisker_iff (homImageAdjunction F ha hc adjr)
    _ _ ((homImageComp F ha ha hb (f ≫ g) f).inv ≫ (homImage F ha hb).map t₀) ?_).2 ?_ A
  · have h := homImage_map_homEquiv₂ F ha ha hb adjf t₀
    rw [transposeImage_apply, Iso.eq_comp_inv] at h
    rw [← h]
    infer_instance
  · have h := homImage_map_homEquiv₂ F ha ha hc adjr (Bicategory.whiskerBetween i p t₀)
    rw [transposeImage_apply, Iso.eq_comp_inv] at h
    rw [whiskerBetween_homImage, ← h]
    infer_instance

end Named

instance {W : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (a b : MarkedBicat h) :
    (pointFunctor a b).Full :=
  ⟨fun φ => ⟨φ, rfl⟩⟩

variable {n : ℕ} {P C : NUpleSimplicialSpace.{v} (n + 2)} (hP : IsCompleteNFoldSegal P)
  (hC : IsCompleteNFoldSegal C) (γ : P ⟶ C)

/-- The mark of an object goes to the mark of its image. -/
theorem obj_markedObj (t : P.Obj) :
    (cellsPseudofunctor hP.1.1 hC.1.1 γ).obj (markedObj hP t) = markedObj hC (objMap γ t) :=
  congrArg (fun m => (⟨m⟩ : levelHomotopyBicat hC.1.1)) (mapPoint_levelObject γ t)

/-- The pseudofunctor of a map on 1-morphisms, between the marks of objects and of their
images. -/
abbrev arrowImage (t t' : P.Obj) :
    (markedObj hP t ⟶ markedObj hP t') ⥤
      (markedObj hC (objMap γ t) ⟶ markedObj hC (objMap γ t')) :=
  homImage (cellsPseudofunctor hP.1.1 hC.1.1 γ) (obj_markedObj hP hC γ t)
    (obj_markedObj hP hC γ t')

/-- Reading the points forgets the names of the ends. -/
theorem homImage_comp_pointFunctor {L : Type u₁} [Bicategory.{w₁, v₁} L]
    {W : SimplicialObject (SimplicialObject SSet.{v})} {S : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} (F : Pseudofunctor L (MarkedBicat h))
    {a b : L} {a₀ b₀ : MarkedBicat h} (ha : F.obj a = a₀) (hb : F.obj b = b₀) :
    homImage F ha hb ⋙ pointFunctor a₀ b₀ =
      F.mapFunctor a b ⋙ pointFunctor (F.obj a) (F.obj b) := by
  subst ha hb
  rfl

/-- **The 1-morphism of an arrow goes to that of its image**, naturally. -/
theorem nonempty_arrowImage_iso (t t' : P.Obj) :
    Nonempty (markedHom hP t t' ⋙ arrowImage hP hC γ t t' ≅
      hoCat.map (homSpaceMap γ t t') ⋙ markedHom hC (objMap γ t) (objMap γ t')) := by
  let Φ := (Bridge.pinnedMap (cellsMap 1 γ)).app (op ⦋1⦌)
  have e : pinnedPoints hP t t' ⋙
      HoPoint.map (hZ' := (isMarked_levelCells hC.1.1).isPinned.segal 1) Φ =
        hoCat.map (homSpaceMap γ t t') ⋙ pinnedPoints hC _ _ := by
    change (toPoints _ ⋙ HoPoint.map (pinHom P t t')) ⋙ HoPoint.map _ =
      hoCat.map _ ⋙ toPoints _ ⋙ HoPoint.map (pinHom C _ _)
    rw [← Functor.assoc (hoCat.map _),
      toPoints_naturality (isCompleteNFoldSegal_homSpace hP t t'), Functor.assoc, Functor.assoc,
      ← HoPoint.map_comp, ← HoPoint.map_comp, pinHom_comp_pinnedMap]
  refine ⟨Functor.fullyFaithfulCancelRight (pointFunctor _ _) ?_⟩
  exact eqToIso ((Functor.assoc _ _ _).trans ((congrArg (markedHom hP t t' ⋙ ·)
    (homImage_comp_pointFunctor (cellsPseudofunctor hP.1.1 hC.1.1 γ)
      (obj_markedObj hP hC γ t) (obj_markedObj hP hC γ t'))).trans e))

/-- Adjoint pairs of classes go to adjoint pairs. -/
theorem isAdjointPair_map {a b : P.Obj} {φ : hoCat.mk a ⟶ hoCat.mk b}
    {ψ : hoCat.mk b ⟶ hoCat.mk a} (h : IsAdjointPair hP φ ψ) :
    IsAdjointPair hC (x := objMap γ a) (y := objMap γ b) ((hoCat.map γ).map φ)
      ((hoCat.map γ).map ψ) := by
  obtain ⟨p, q, rfl, rfl, ⟨A⟩⟩ := h
  obtain ⟨i⟩ := nonempty_arrowImage_iso hP hC γ a b
  obtain ⟨j⟩ := nonempty_arrowImage_iso hP hC γ b a
  exact ⟨_, _, (hoCat.map_map_homMk γ p).symm, (hoCat.map_map_homMk γ q).symm,
    ⟨((homImageAdjunction (cellsPseudofunctor hP.1.1 hC.1.1 γ) (obj_markedObj hP hC γ a)
      (obj_markedObj hP hC γ b) A).ofIsoLeft (i.app (hoCat.mk p))).ofIsoRight
        (j.app (hoCat.mk q))⟩⟩

section Partner

omit hP hC in
/-- A conjugate image under a square of functors. -/
theorem map_conj_of_square {𝒞 𝒟 𝒞' 𝒟' : Type*} [Category 𝒞] [Category 𝒟] [Category 𝒞']
    [Category 𝒟'] {A : 𝒞 ⥤ 𝒟} {I : 𝒟 ⥤ 𝒟'} {M : 𝒞 ⥤ 𝒞'} {A' : 𝒞' ⥤ 𝒟'} (e : A ⋙ I ≅ M ⋙ A')
    {F G : 𝒟} {p q : 𝒞} (i : F ≅ A.obj p) (j : G ≅ A.obj q) (φ : p ⟶ q) :
    I.map (i.hom ≫ A.map φ ≫ j.inv) =
      (I.mapIso i ≪≫ e.app p).hom ≫ A'.map (M.map φ) ≫ (I.mapIso j ≪≫ e.app q).inv := by
  have h : I.map (A.map φ) = e.hom.app p ≫ A'.map (M.map φ) ≫ e.inv.app q := by
    rw [← Category.assoc]
    exact (NatIso.naturality_2 e φ).symm.trans (by simp)
  simp [h]

variable {X Y : NUpleSimplicialSpace.{v} (n + 3)} {hX : IsCompleteNFoldSegal X}
  (hY : IsCompleteNFoldSegal Y) (δ : X ⟶ Y) {x y : X.Obj}

/-- Images of readings of adjoint pairs have partners. -/
theorem hasPartner_of_square {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {x' y' : Y.Obj}
    {A : 𝒞 ⥤ 𝒟} {I : 𝒟 ⥤ (markedObj (n := n + 1) hY x' ⟶ markedObj (n := n + 1) hY y')}
    {M : 𝒞 ⥤ hoCat (Y.homSpace x' y')} (e : A ⋙ I ≅ M ⋙ arrowHom hY x' y') {F G : 𝒟} {p q : 𝒞}
    (i : F ≅ A.obj p) (j : G ≅ A.obj q) {φ : p ⟶ q} {ψ : q ⟶ p}
    (h : IsAdjointPair (isCompleteNFoldSegal_homSpace hY x' y') (x := (M.obj p).as)
      (y := (M.obj q).as) (M.map φ) (M.map ψ)) :
    HasPartner hY (I.map (i.hom ≫ A.map φ ≫ j.inv)) :=
  ⟨(M.obj p).as, (M.obj q).as, I.mapIso i ≪≫ e.app p, I.mapIso j ≪≫ e.app q, M.map φ, M.map ψ,
    map_conj_of_square e i j φ, h⟩

include hY in
/-- The image of the 1-morphism of an arrow, in the indices of arrow spans. -/
theorem nonempty_image_arrowHom_iso (x z : X.Obj) :
    Nonempty (arrowHom hX x z ⋙ arrowImage (n := n + 1) hX hY δ x z ≅
      hoCat.map (homSpaceMap δ x z) ⋙ arrowHom hY (objMap δ x) (objMap δ z)) :=
  nonempty_arrowImage_iso (n := n + 1) hX hY δ x z

/-- The image of a 2-morphism with a partner has one. -/
theorem HasPartner.image {F G : markedObj (n := n + 1) hX x ⟶ markedObj (n := n + 1) hX y}
    {θ : F ⟶ G} (h : HasPartner hX θ) :
    HasPartner hY ((arrowImage (n := n + 1) hX hY δ x y).map θ) := by
  obtain ⟨p, q, i, j, φ, ψ, rfl, hφ⟩ := h
  obtain ⟨e⟩ := nonempty_image_arrowHom_iso (hX := hX) hY δ x y
  have hp := isAdjointPair_map (isCompleteNFoldSegal_homSpace hX x y)
    (isCompleteNFoldSegal_homSpace hY (objMap δ x) (objMap δ y)) (homSpaceMap δ x y) hφ
  exact hasPartner_of_square hY e i j (φ := φ) (ψ := ψ) hp

end Partner

end HigherFusion

end
