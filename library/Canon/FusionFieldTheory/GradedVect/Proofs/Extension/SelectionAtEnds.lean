/-
The selection by loops at moved ends of a part.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionValues
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.PartLabels
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionLoops
import Canon.FusionFieldTheory.Proofs.Boundary.PartTransfer

/-!
# The selection by loops at moved ends

Let cells over parameters go from the constant family of a label over a bimodule category to the
family of a second one and back, between invertible constant ends, with values at a parameter the
conjugates of two bimodule functors. What every action of loops on the family gives on their
composite is then given by automorphisms of the composite of the two functors for which two
different arrows from a constant cell over a functor, restricted along a loop, are a non-zero
transformation from it fixed by them.

## Main results

* `FusionFieldTheory.Extension.exists_selectionAtEnds`: **selection at moved ends.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open TensorCat hiding IsInvertible
open CobordismLow.DimensionOne (constPower evalPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Local (model)
open FusionFieldTheory.CircleValue (powerAt constPower_powerAt)
open FusionFieldTheory.Dualizable (arr pt zeroArrow HomTransfer EdgeClasses HasEdgesIn
  separableEdges labelReading)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {F₀ : Set (EdgeClasses A)} (hF₀ : F₀ ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F₀ m K z)
  (hD : IsSymmetricMonoidalComplete D) {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {S : SSet.{0}}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  {C E : FinTensorCat.{0, 0, 1} k} {a b : LabelBicat hM oneLabel}
  {E₀ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a ⟶
    (toModelReading hN (labelReading P hA₂)).pt C}
  {E₁ : (toModelReading hN (labelReading P hA₂)).pt E ⟶
    (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b}
  (h₀ : IsInvertible E₀) (h₁ : IsInvertible E₁)
  -- the labels of the part
  {x y : (D.obj oneLabel).Obj} {hx : objMap (ι.app oneLabel) x = P.obj C}
  {hy : objMap (ι.app oneLabel) y = P.obj E}
  {Q₀ : a ⟶ partPoint hC hM x} {Q₁ : partPoint hC hM y ⟶ b}
  (hQ₀ : IsInvertible Q₀) (hQ₁ : IsInvertible Q₁)
  {Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (partPoint hC hM x ⟶ partPoint hC hM y)}
  [(Ψ ⋙ Bicategory.precomp _ Q₀ ⋙ Bicategory.postcomp _ Q₁).Full]
  [(Ψ ⋙ Bicategory.precomp _ Q₀ ⋙ Bicategory.postcomp _ Q₁).EssSurj]
  (hΨ : ∀ {u v} (p : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
    cellArrowOf hM (Ψ.map (hoCat.homMk p)) =
      (labelArrow D (appendObj ⦋0⦌ _ p)).map (modelLabels D))
  (χ : (Ψ ⋙ Bicategory.precomp _ Q₀ ⋙ Bicategory.postcomp _ Q₁) ⋙
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1)))
        oneLabel).mapFunctor a b ≅
    hoCat.map (homSpaceMapOfEq (ι.app oneLabel) hx hy) ⋙
      modelArrows P hA₂ hN (P.obj C) (P.obj E) ⋙ Bicategory.precomp _ E₀ ⋙
        Bicategory.postcomp _ E₁)
  [SSet.KanComplex ((homSpace (n := 0 + 2) (D.obj oneLabel) x y).zeroSlice _⦋0⦌)]
  -- the loops and the monodromies of the family
  (s : S _⦋0⦌) {G : Type} [Group G] (r : G → (circle ⟶ S))
  (hr : ∀ g, (r g).app (op ⦋0⦌) circleBase = s)
  (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ r g = SSet.const s)
  (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ r g))
    (pathArrow (circleProj ≫ r h)) (pathArrow (circleProj ≫ r (g * h))))
  {W₁ : ((powerSpace S (D.obj oneLabel)).homSpace (constObj S x) (constObj S y)).Obj}
  {am : G → (homSpace (n := 0 + 1) (homSpace (n := 0 + 2) (D.obj oneLabel) x y)
    (objMap (familyArrowValue s) W₁) (objMap (familyArrowValue s) W₁)).Obj}
  (ha : ∀ γ, zeroArrow (am γ) =
    (pathSpaceArrow (L := (homSpace (n := 0 + 2) (D.obj oneLabel) x y).zeroSlice _⦋0⦌)
      ((pathUple (homSpace (n := 0 + 2) (D.obj oneLabel) x y)).objZero
        (objMap (restrictArrows (n := 0) x y) (objMap (restrictFamily (r γ)) W₁)))).map
      (constMap (homSpace (n := 0 + 2) (D.obj oneLabel) x y).zeroSlice))
  (hcomp : ∀ γ δ, Nonempty
    (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am γ) ≫
      arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am δ) ≅
    arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am (γ * δ))))
  (hid : Nonempty
    (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am 1) ≅
      𝟙 (pt (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y)
        (objMap (familyArrowValue s) W₁))))
  (hinj : ∀ γ δ, Nonempty
    (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am γ) ≅
      arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) x y) (am δ)) →
    γ = δ)

-- The cells at both ends, their values and the selection of loops are one long elaboration.
set_option maxHeartbeats 2000000 in
include P hF₀ hι hD h₀ h₁ hQ₀ hQ₁ hΨ χ hr hl hmul ha hcomp hid hinj in
/-- **Selection at moved ends.** -/
theorem exists_selectionAtEnds {c cm : FinBimodCat k C E} {f₁ : a ⟶ b}
    (j₁ : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
      (E₀ ≫ (toModelReading hN (labelReading P hA₂)).one c) ≫ E₁)
    (u₁ : c ⟶ cm) (u₂ : cm ⟶ c) :
    let Φ := targetMap hM hMS (constantModel S (D ⋙ truncation 2 1)) oneLabel
    let V := targetHom (hC := hMS) (hC' := hM)
      (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
      (targetMap_section_obj (constPower_powerAt s) a)
      (targetMap_section_obj (constPower_powerAt s) b)
    ∀ {X : Φ.obj (partPoint hC hM x) ⟶ Φ.obj (partPoint hC hM y)},
      X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
        (labelEdge ((powerTarget S).obj D) W₁) →
    ∀ {R₀ : Φ.obj a ⟶ Φ.obj b}, (R₀ ≅ Φ.map Q₀ ≫ X ≫ Φ.map Q₁) →
    ∀ (u' : Φ.map f₁ ⟶ R₀) (u'' : R₀ ⟶ Φ.map f₁)
      (m : (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map
          (V.obj R₀) ≅ (E₀ ≫ (toModelReading hN (labelReading P hA₂)).one cm) ≫ E₁),
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂
          (eqToHom (targetHom_section_obj (constPower_powerAt s) f₁).symm ≫ V.map u') ≫ m.hom =
        j₁.hom ≫ (E₀ ◁ (toModelReading hN (labelReading P hA₂)).two u₁) ▷ E₁ →
      (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂
          (V.map u'' ≫ eqToHom (targetHom_section_obj (constPower_powerAt s) f₁)) ≫ j₁.hom =
        m.hom ≫ (E₀ ◁ (toModelReading hN (labelReading P hA₂)).two u₂) ▷ E₁ →
    ∀ (Sel : (G → (u₁ ≫ u₂ ⟶ u₁ ≫ u₂)) → Prop),
      (∀ {B₂ : Type} [Bicategory.{0, 0} B₂] {p : Fin 2 → B₂} (T : HomTransfer ![c, cm] p)
        {d : p 0 ⟶ p 1} {d' : p 1 ⟶ p 0} {t : G → (p 1 ⟶ p 1)}
        (iw : (T.equiv 0 1).functor.obj u₁ ≅ d) (iw' : (T.equiv 1 0).functor.obj u₂ ≅ d')
        (_ : ∀ g g', Nonempty (t g ≫ t g' ≅ t (g * g'))) (_ : Nonempty (t 1 ≅ 𝟙 (p 1)))
        (_ : ∀ g g', Nonempty (t g ≅ t g') → g = g')
        (φ : ∀ g, d ≫ t g ⟶ d) (ψ : ∀ g, d' ⟶ t g ≫ d'),
        (∀ g, IsIso (φ g)) → (∀ g, IsIso (ψ g)) →
        (∀ g g', (d ◁ ψ g ≫ (α_ _ _ _).inv ≫ φ g ▷ d') ≫
            (d ◁ ψ g' ≫ (α_ _ _ _).inv ≫ φ g' ▷ d') =
          d ◁ ψ (g * g') ≫ (α_ _ _ _).inv ≫ φ (g * g') ▷ d') →
        ∃ A' : G → (u₁ ≫ u₂ ⟶ u₁ ≫ u₂),
          (∀ g, (T.equiv 0 0).functor.map (A' g) =
            ((T.compIso (i := 0) (j := 1) (l := 0) u₁ u₂).inv ≫
              iw.hom ▷ (T.equiv 1 0).functor.obj u₂ ≫ d ◁ iw'.hom) ≫
              (d ◁ ψ g ≫ (α_ _ _ _).inv ≫ φ g ▷ d') ≫
                d ◁ iw'.inv ≫ iw.inv ▷ (T.equiv 1 0).functor.obj u₂ ≫
                  (T.compIso (i := 0) (j := 1) (l := 0) u₁ u₂).hom) ∧ Sel A') →
      ∃ A₀, Sel A₀ ∧ ∀ (γ : G) (κ : f₁ ⟶ f₁) (l : c ⟶ c),
        (targetMap hM hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ κ ≫
            j₁.hom = j₁.hom ≫ (E₀ ◁ (toModelReading hN (labelReading P hA₂)).two l) ▷ E₁ →
          let T := targetMap hMS hMK (Functor.curry.map
            (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel
          (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
              (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
              (T.map₂ (Φ.map₂ κ)) (T.map₂ (u' ≫ u'')) ↔
            ∃ σ : l ⟶ u₁ ≫ u₂, σ ≠ 0 ∧ σ ≫ A₀ γ = σ) := by
  intro Φ V X hX R₀ iR u' u'' m hm' hm'' Sel hsel
  let L := Ψ ⋙ Bicategory.precomp (partPoint hC hM y) Q₀ ⋙ Bicategory.postcomp a Q₁
  -- the label of the endomorphism edge
  obtain ⟨p₀, ⟨j⟩⟩ := Functor.EssSurj.mem_essImage (F := L) f₁
  obtain ⟨v, rfl⟩ := hoCat.mk_bijective.2 p₀
  have hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1) :=
    (fixLast_zero _) ▸
      isSymmetricMonoidalComplete_fixLast (isSymmetricMonoidalComplete_powerTarget S hD) ⦋0⦌
  have hΨe : ∀ z, (Ψ.obj (hoCat.mk z)).edge =
      mapPoint (targetCellsMap (toModel (D ⋙ truncation 2 1))) (labelEdge D z) := fun z ↦
    congrArg HoArrow.src (hΨ (((D.obj oneLabel).homSpace x y).idHom z))
  obtain ⟨ca, hca, hca'⟩ := exists_constantPoint (S := S) (hC := hC) (hS := hS) (hMS := hMS)
    (hM := hM) (a₁ := ⟨labelMark x⟩) (a₀ := partPoint hC hM x) rfl rfl
  obtain ⟨cb, hcb, hcb'⟩ := exists_constantPoint (S := S) (hC := hC) (hS := hS) (hMS := hMS)
    (hM := hM) (a₁ := ⟨labelMark y⟩) (a₀ := partPoint hC hM y) rfl rfl
  have hF := edge_map_constantModel (hMS := hMS) (hΨe v)
  -- the cells between the ends
  have hQ₀' := Dualizable.isInvertible_map Φ hQ₀
  have hQ₁' := Dualizable.isInvertible_map Φ hQ₁
  obtain ⟨i, hi⟩ := exists_iso_map₂_moved Φ (l := Q₀) (r := Q₁) (f := Ψ.obj (hoCat.mk v)) j
  obtain ⟨p, hp₁⟩ := exists_eq_moved hQ₀' hQ₁' i iR.symm u'
  obtain ⟨p', hp₂⟩ := exists_eq_moved hQ₀' hQ₁' iR.symm i u''
  obtain ⟨⟨U, hU⟩, -⟩ := exists_selectionCell hD hca hcb hca' hcb' hF hX p
  obtain ⟨⟨U', hU'⟩, -⟩ := exists_selectionCell hD hca hcb hca' hcb' hX hF p'
  have hm : u' ≫ u'' = i.inv ≫ Φ.map Q₀ ◁ ((p ≫ p') ▷ Φ.map Q₁) ≫ i.hom := by
    rw [hp₁, hp₂]
    simp
  -- the values at the parameter
  have hv₀ := objMap_evalPower_homSpaceMap_constPower s (D.obj oneLabel) _ _ v
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, objMap (homSpaceMapOfEq (evalPower (D.obj oneLabel) s)
      (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y)) W₁ = W₀ := ⟨_, rfl⟩
  let h := constPower_powerAt s (Y := model (D ⋙ truncation 2 1))
  let V₀ := targetHom (hC := hMS) (hC' := hM)
    (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
    (targetMap_section_obj h (partPoint hC hM x)) (targetMap_section_obj h (partPoint hC hM y))
  have ef : V₀.obj (Φ.map (Ψ.obj (hoCat.mk v))) = Ψ.obj (hoCat.mk v) :=
    targetHom_section_obj h _
  have eX : V₀.obj X = Ψ.obj (hoCat.mk W₀) :=
    MarkedArr.ext' ((edge_targetHom_powerAt s _ _ hX hW₀).trans (hΨe W₀).symm)
  obtain ⟨U₀, hU₀, hp₀⟩ := map_powerAt_eq s _ _ hΨ hv₀ hW₀ ef eX hU
  obtain ⟨U₀', hU₀', hp₀'⟩ := map_powerAt_eq s _ _ hΨ hW₀ hv₀ eX ef hU'
  obtain ⟨n⟩ := nonempty_targetHom_whisker_iso (hC := hMS) (hC' := hM)
    (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
    (targetMap_section_obj h (partPoint hC hM x)) (targetMap_section_obj h (partPoint hC hM y))
    (targetMap_section_obj h a) (targetMap_section_obj h b)
    (targetHom_section_obj h Q₀) (targetHom_section_obj h Q₁)
  let J : L.obj (hoCat.mk v) ≅ f₁ := carriedIso n i ef (targetHom_section_obj h f₁)
  let K : L.obj (hoCat.mk W₀) ≅ V.obj R₀ := carriedIso n iR.symm eX rfl
  have e₁ : L.map (hoCat.homMk U₀) ≫ K.hom =
      J.hom ≫ eqToHom (targetHom_section_obj h f₁).symm ≫ V.map u' :=
    map_comp_carriedIso_right n i iR.symm ef eX (targetHom_section_obj h f₁) (p := p) (u := u')
      hp₁ (p₀ := Ψ.map (hoCat.homMk U₀)) hp₀
  have e₂ : L.map (hoCat.homMk U₀') ≫ J.hom =
      K.hom ≫ V.map u'' ≫ eqToHom (targetHom_section_obj h f₁) :=
    map_comp_carriedIso_left n iR.symm i eX ef (targetHom_section_obj h f₁) (p := p') (u := u'')
      hp₂ (p₀ := Ψ.map (hoCat.homMk U₀')) hp₀'
  -- the labels
  let ψ := homSpaceMapOfEq (ι.app oneLabel) hx hy
  let Wf := modelArrows P hA₂ hN (P.obj C) (P.obj E) ⋙ Bicategory.precomp _ E₀ ⋙
    Bicategory.postcomp _ E₁
  have : Wf.IsEquivalence := @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ inferInstance
    (isEquivalence_precomp_postcomp h₀ h₁)
  obtain ⟨ε₀, hε₀⟩ := exists_iso_map_over χ J (y := hoCat.mk (P.one c)) j₁
  obtain ⟨ε₁, hε₁⟩ := exists_iso_map_over χ K (y := hoCat.mk (P.one cm)) m
  have h1 : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) U₀) ≫ ε₁.hom =
      ε₀.hom ≫ hoCat.homMk (P.two u₁) :=
    (homMk_comp_eq_iff_over ψ χ hε₀ hε₁ U₀ e₁ _).2 hm'
  have h2 : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) U₀') ≫ ε₀.hom =
      ε₁.hom ≫ hoCat.homMk (P.two u₂) :=
    (homMk_comp_eq_iff_over ψ χ hε₁ hε₀ U₀' e₂ _).2 hm''
  -- the spaces of the part
  have hX₁ := isCompleteNFoldSegal_homSpace (hD.2 oneLabel) x y
  have hVV := isCompleteNFoldSegal_homSpace hX₁ v v
  have : SSet.KanComplex ((((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice _⦋0⦌) :=
    hVV.2.1 _
  have : ∀ f g, (hoCat.map (homSpaceMapOfEq ψ (x := f) (y := g) rfl rfl)).IsEquivalence :=
    fun f g ↦
      have := isIso_twoHom_part hι hx hy (u := f) (v := g) rfl rfl
      (isEquivalence_and_discrete_iff (isCompleteNFoldSegal_homSpace hX₁ _ _)
        (isCompleteNFoldSegal_homSpace (isCompleteNFoldSegal_oneHom P C E) _ _) _
          fun K ↦ isWeakEquivalence_of_isIso _).1
  obtain ⟨-, -, -, -, -, -, -, -, -, hdisc₁⟩ := exists_twoHom_label P hD hF₀ hι v v
  have hdisc : HasDiscreteHoms (((D.obj oneLabel).homSpace x y).homSpace v v) := hdisc₁
  have hfix : ∀ p q : hoCat (((D.obj oneLabel).homSpace x y).homSpace v v),
      ∃ z : p ⟶ q, ∀ (i : p ≅ p) (j : q ≅ q), i.hom ≫ z ≫ j.hom = z := fun p q ↦ by
    let Fr := Dualizable.arrFunctor hX₁ v v
    obtain ⟨z, hz, -⟩ := Boundary.existsUnique_fixed_part P hD hF₀ hι hX₁ (Fr.obj p) (Fr.obj q)
    obtain ⟨z, rfl⟩ := Fr.map_surjective z
    exact ⟨z, fun i j ↦ Fr.map_injective (by simpa using hz (Fr.mapIso i) (Fr.mapIso j))⟩
  subst hU₀ hU₀'
  let Φ₀ := Dualizable.twoTransfer P ![c, cm]
  refine Exists.elim (exists_selection_loops (hMK := hMK) (hMA := hMA) hD hca hcb hca' hcb' hdisc
    hfix s r hr hl hmul (W := W₁) (am := am) (v := v) (F := Φ.map (Ψ.obj (hoCat.mk v))) (M := X)
    (p := p) (p' := p') (U := U) (U' := U') ha hcomp hid hinj hF hX hU hU' hW₀ hv₀
    (isCompleteNFoldSegal_oneHom P C E) ψ (T := FinBimodCat k C E) (q := ![c, cm]) (w := u₁)
    (w' := u₂) (z := fun i ↦ P.one (![c, cm] i)) Φ₀ ε₀ ε₁ (a₁ := P.two u₁) (Iso.refl _)
    (a₂ := P.two u₂) (Iso.refl _) h1 h2 Sel hsel)
    fun A₀ hA ↦ ⟨A₀, hA.1, fun γ κ l hκ ↦ ?_⟩
  obtain ⟨t, ht⟩ := L.map_surjective (j.hom ≫ κ ≫ j.inv)
  obtain ⟨κ₀, rfl⟩ := exists_homMk_eq hX₁ t
  have hk : κ = j.inv ≫ (Q₀ ◁ Ψ.map (hoCat.homMk κ₀)) ▷ Q₁ ≫ j.hom := by
    have key : ∀ {A B : a ⟶ b} (j : A ≅ B) {t : A ⟶ A} {κ : B ⟶ B},
        t = j.hom ≫ κ ≫ j.inv → κ = j.inv ≫ t ≫ j.hom := by
      rintro A B j t κ rfl
      simp
    exact key j ht
  have hik := (congrArg Φ.map₂ hk).trans (hi (Ψ.map (hoCat.homMk κ₀)))
  have e₀ : L.map (hoCat.homMk κ₀) ≫ J.hom = J.hom ≫ κ :=
    map_comp_carriedIso_endo n i ef (targetHom_section_obj h f₁) hik
      (targetHom_section_map h _) (targetHom_section_map h κ)
  have h0 : hoCat.homMk (objMap (homSpaceMapOfEq ψ rfl rfl) κ₀) ≫ ε₀.hom =
      ε₀.hom ≫ hoCat.homMk (P.two l) :=
    (homMk_comp_eq_iff_over ψ χ hε₀ hε₀ κ₀ e₀ _).2 hκ
  exact (hasTwoCells_map₂_moved_targetHom _ _ _ hQ₀' hQ₁' hik hm rfl rfl).trans
    (hA.2 γ l κ₀ (P.two l) (Iso.refl _) h0 (cellArrowOf_map₂_constantModel κ₀ (hΨ κ₀)) rfl rfl)

end FusionFieldTheory.Extension
