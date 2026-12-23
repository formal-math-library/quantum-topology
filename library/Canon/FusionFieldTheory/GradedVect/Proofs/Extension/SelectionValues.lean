/-
Values at a parameter and restrictions of cells at moved ends.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.ArcMemberAt
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionMoved
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SidePins
import Canon.FusionFieldTheory.Proofs.Extension.RowSection
import Canon.FusionFieldTheory.Proofs.Powers.CircleEndomorphisms
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyRestrictions
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.EvaluationVertex

/-!
# Cells at the value at a parameter

Evaluation at a parameter takes the power of the model of a target to the model compatibly with
the values of families of the target, so cells over classes of 2-morphisms of families go to cells
over the classes of their values. Cells moved by invertible 1-morphisms go to moved cells.

## Main results

* `FusionFieldTheory.Extension.nonempty_targetHom_whisker_iso`: moved ends under maps of targets.
* `FusionFieldTheory.Extension.carriedIso`, `map_comp_carriedIso`: moved cells carried.
* `FusionFieldTheory.Extension.exists_iso_map_over`: isomorphisms of objects over others.
* `FusionFieldTheory.Extension.truncationPowerUnit_powerAt`: evaluation of families.
* `FusionFieldTheory.Extension.map_powerAt_eq`: **values of classes.**
-/

open CategoryTheory MonoidalClosed Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower constPower)
open CobordismLow.Local (model)
open FusionFieldTheory.CircleValue (powerAt constPower_powerAt)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Carried

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {H : Type u₁} [Category.{v₁} H] {H' : Type u₂} [Category.{v₂} H'] {K : Type u₃}
  [Category.{v₃} K] {K' : Type u₄} [Category.{v₄} K'] {M : H ⥤ H'} {S₀ : H ⥤ K} {S₁ : H' ⥤ K'}
  {W : K ⥤ K'} (n : M ⋙ S₁ ≅ S₀ ⋙ W) {f g : H} {F G : H'} (i : M.obj f ≅ F) (j : M.obj g ≅ G)
  {f₀ g₀ : K} (hf : S₀.obj f = f₀) (hg : S₀.obj g = g₀) {F₀ G₀ : K'} (hF : S₁.obj F = F₀)
  (hG : S₁.obj G = G₀)

/-- An isomorphism with a moved object, carried along a commuting square. -/
def carriedIso : W.obj f₀ ≅ F₀ :=
  W.mapIso (eqToIso hf.symm) ≪≫ (n.app f).symm ≪≫ S₁.mapIso i ≪≫ eqToIso hF

/-- **Moved morphisms carried.** -/
theorem map_comp_carriedIso {p : f ⟶ g} {u : F ⟶ G} (hu : u = i.inv ≫ M.map p ≫ j.hom)
    {p₀ : f₀ ⟶ g₀} (hp : S₀.map p = eqToHom hf ≫ p₀ ≫ eqToHom hg.symm) :
    W.map p₀ ≫ (carriedIso n j hg hG).hom =
      (carriedIso n i hf hF).hom ≫ eqToHom hF.symm ≫ S₁.map u ≫ eqToHom hG := by
  subst hf hg hF hG hu
  have h : S₁.map (M.map p) ≫ n.hom.app g = n.hom.app f ≫ W.map (S₀.map p) := n.hom.naturality p
  obtain rfl : S₀.map p = p₀ := by simpa using hp
  simp [carriedIso, ← reassoc_of% (show n.inv.app f ≫ S₁.map (M.map p) =
    W.map (S₀.map p) ≫ n.inv.app g from n.inv.naturality p |>.symm)]

/-- Moved morphisms out of a carried object. -/
theorem map_comp_carriedIso_right {p : f ⟶ g} {u : F ⟶ G} (hu : u = i.inv ≫ M.map p ≫ j.hom)
    {p₀ : f₀ ⟶ g₀} (hp : S₀.map p = eqToHom hf ≫ p₀ ≫ eqToHom hg.symm) :
    W.map p₀ ≫ (carriedIso n j hg rfl).hom =
      (carriedIso n i hf hF).hom ≫ eqToHom hF.symm ≫ S₁.map u := by
  simpa using map_comp_carriedIso n i j hf hg hF rfl hu hp

/-- Moved morphisms into a carried object. -/
theorem map_comp_carriedIso_left {p : f ⟶ g} {u : F ⟶ G} (hu : u = i.inv ≫ M.map p ≫ j.hom)
    {p₀ : f₀ ⟶ g₀} (hp : S₀.map p = eqToHom hf ≫ p₀ ≫ eqToHom hg.symm) :
    W.map p₀ ≫ (carriedIso n j hg hG).hom =
      (carriedIso n i hf rfl).hom ≫ S₁.map u ≫ eqToHom hG := by
  simpa using map_comp_carriedIso n i j hf hg rfl hG hu hp

/-- Moved endomorphisms of a carried object. -/
theorem map_comp_carriedIso_endo {p : f ⟶ f} {u : F ⟶ F} (hu : u = i.inv ≫ M.map p ≫ i.hom)
    {p₀ : f₀ ⟶ f₀} (hp : S₀.map p = eqToHom hf ≫ p₀ ≫ eqToHom hf.symm) {u₀ : F₀ ⟶ F₀}
    (hu₀ : S₁.map u = eqToHom hF ≫ u₀ ≫ eqToHom hF.symm) :
    W.map p₀ ≫ (carriedIso n i hf hF).hom = (carriedIso n i hf hF).hom ≫ u₀ := by
  simpa [hu₀] using map_comp_carriedIso n i i hf hf hF hF hu hp

end Carried

section Over

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {X : Type u₁} [Category.{v₁} X] {H : Type u₂} [Category.{v₂} H] {Y : Type u₃}
  [Category.{v₃} Y] {H' : Type u₄} [Category.{v₄} H'] {L : X ⥤ H} {G : H ⥤ H'} {M : X ⥤ Y}
  {W : Y ⥤ H'} (χ : L ⋙ G ≅ M ⋙ W)

include χ in
/-- An object whose image is isomorphic to one over another is isomorphic to it. -/
theorem exists_iso_map_over [W.Full] [W.Faithful] {p : X} {f : H} (j : L.obj p ≅ f) {y : Y}
    (j₁ : G.obj f ≅ W.obj y) :
    ∃ e : M.obj p ≅ y, W.map e.hom = χ.inv.app p ≫ G.map j.hom ≫ j₁.hom :=
  ⟨W.preimageIso ((χ.app p).symm ≪≫ G.mapIso j ≪≫ j₁), by simp⟩

/-- Morphisms over morphisms, through such isomorphisms. -/
theorem map_comp_eq_iff_over [W.Faithful] {p q : X} {f f' : H} {j : L.obj p ≅ f}
    {j' : L.obj q ≅ f'} {y y' : Y} {j₁ : G.obj f ≅ W.obj y} {j₁' : G.obj f' ≅ W.obj y'}
    {e : M.obj p ≅ y} {e' : M.obj q ≅ y'}
    (he : W.map e.hom = χ.inv.app p ≫ G.map j.hom ≫ j₁.hom)
    (he' : W.map e'.hom = χ.inv.app q ≫ G.map j'.hom ≫ j₁'.hom) {t : p ⟶ q} {φ : f ⟶ f'}
    (ht : L.map t ≫ j'.hom = j.hom ≫ φ) (l : y ⟶ y') :
    M.map t ≫ e'.hom = e.hom ≫ l ↔ G.map φ ≫ j₁'.hom = j₁.hom ≫ W.map l := by
  have hnat : W.map (M.map t) ≫ χ.inv.app q = χ.inv.app p ≫ G.map (L.map t) :=
    χ.inv.naturality t
  rw [← W.map_injective.eq_iff, W.map_comp, W.map_comp, he, he', reassoc_of% hnat,
    ← G.map_comp_assoc, ht, G.map_comp_assoc, Category.assoc, Category.assoc, cancel_epi,
    cancel_epi]

end Over

section Classes

universe v₁ v₂ u₁ u₂

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (F : X ⟶ Y) {H : Type u₁}
  [Category.{v₁} H] {H' : Type u₂} [Category.{v₂} H'] {L : hoCat X ⥤ H} {G : H ⥤ H'}
  {W : hoCat Y ⥤ H'} (χ : L ⋙ G ≅ hoCat.map F ⋙ W)

include χ in
/-- Classes over classes, through such isomorphisms. -/
theorem homMk_comp_eq_iff_over [W.Faithful] {p q : X.Obj} {f f' : H} {j : L.obj (hoCat.mk p) ≅ f}
    {j' : L.obj (hoCat.mk q) ≅ f'} {y y' : hoCat Y} {j₁ : G.obj f ≅ W.obj y}
    {j₁' : G.obj f' ≅ W.obj y'} {e : hoCat.mk (objMap F p) ≅ y} {e' : hoCat.mk (objMap F q) ≅ y'}
    (he : W.map e.hom = χ.inv.app (hoCat.mk p) ≫ G.map j.hom ≫ j₁.hom)
    (he' : W.map e'.hom = χ.inv.app (hoCat.mk q) ≫ G.map j'.hom ≫ j₁'.hom)
    (u : (X.homSpace p q).Obj) {φ : f ⟶ f'} (h : L.map (hoCat.homMk u) ≫ j'.hom = j.hom ≫ φ)
    (l : y ⟶ y') :
    hoCat.homMk (objMap (homSpaceMapOfEq F rfl rfl) u) ≫ e'.hom = e.hom ≫ l ↔
      G.map φ ≫ j₁'.hom = j₁.hom ≫ W.map l := by
  refine Iff.trans ?_ (map_comp_eq_iff_over χ he he' h l)
  rw [homSpaceMapOfEq_rfl, ← hoCat.map_map_homMk]
  rfl

end Classes

section Whisker

universe w

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'}

/-- **Moved 1-morphisms under a map of targets**, at named images of ends and of the moving
1-morphisms. -/
theorem nonempty_targetHom_whisker_iso (T : C ⟶ C') {a b c d : LabelBicat hC oneLabel}
    {a' b' c' d' : LabelBicat hC' oneLabel} (ha : (targetMap hC hC' T oneLabel).obj a = a')
    (hb : (targetMap hC hC' T oneLabel).obj b = b') (hc : (targetMap hC hC' T oneLabel).obj c = c')
    (hd : (targetMap hC hC' T oneLabel).obj d = d') {l : c ⟶ a} {r : b ⟶ d} {l' : c' ⟶ a'}
    {r' : b' ⟶ d'} (hl : (targetHom T hc ha).obj l = l') (hr : (targetHom T hb hd).obj r = r') :
    Nonempty ((Bicategory.postcomp a r ⋙ Bicategory.precomp d l) ⋙ targetHom T hc hd ≅
      targetHom T ha hb ⋙ Bicategory.precomp b' l' ⋙ Bicategory.postcomp c' r') := by
  subst ha hb hc hd hl hr
  let F := targetMap hC hC' T oneLabel
  have hF : ∀ p q : LabelBicat hC oneLabel,
      targetHom (hC := hC) (hC' := hC') T (x := p) (y := q) rfl rfl = F.mapFunctor p q :=
    fun p q ↦ targetHom_eq_homImage T rfl rfl
  rw [hF, hF, hF, hF]
  let α : Bicategory.postcomp a r ⋙ Bicategory.precomp d l ≅
      Bicategory.precomp b l ⋙ Bicategory.postcomp c r :=
    NatIso.ofComponents (fun t ↦ (α_ l t r).symm) fun θ ↦
      Bicategory.associator_inv_naturality_middle l θ r
  obtain ⟨n⟩ := nonempty_mapFunctor_whisker_iso F l r
  exact ⟨Functor.isoWhiskerRight α _ ≪≫ n⟩

end Whisker

section Section

variable {M M' : CobordismLow.Local.Diagram 2} {c : M ⟶ M'} {ψ : M' ⟶ M} (h : c ≫ ψ = 𝟙 M)
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}

include h in
/-- **2-morphisms come back from their images.** -/
theorem targetHom_section_map {x y : LabelBicat hM oneLabel} {f g : x ⟶ y} (p : f ⟶ g) :
    (targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ)
      (targetMap_section_obj h x) (targetMap_section_obj h y)).map
        ((targetMap hM hM' (Functor.curry.map c) oneLabel).map₂ p) =
      eqToHom (targetHom_section_obj h f) ≫ p ≫ eqToHom (targetHom_section_obj h g).symm := by
  refine eq_of_heq ((heq_of_cellArrowOf_eq hM _ p (targetHom_section_obj h f)
    (targetHom_section_obj h g) ?_).trans (by simp))
  refine (cellArrowOf_targetHom _ _ _ _).trans ((congrArg (fun t ↦ HoArrow.map _ t)
    (cellArrowOf_map₂ _ p)).trans ((HoArrow.map_map _ _ _).trans ?_))
  refine (congrArg (fun χ ↦ HoArrow.map χ (cellArrowOf hM p)) ?_).trans (HoPoint.map_id_arrow_eq _)
  have e : targetCellsMap (Functor.curry.map c) ≫ targetCellsMap (Functor.curry.map ψ) =
      targetCellsMap (𝟙 (Functor.curry.obj M)) := by
    unfold targetCellsMap
    rw [Bridge.pinnedMap_comp, ← CategoryTheory.Functor.map_id, ← h, Functor.map_comp]
    rfl
  have e' : targetCellsMap (𝟙 (Functor.curry.obj M)) = 𝟙 _ := by
    unfold targetCellsMap
    exact Bridge.pinnedMap_id _
  exact NatTrans.congr_app (e.trans e') (op ⦋1⦌)

end Section

section Value

variable {S : SSet.{0}} (s : S _⦋0⦌) {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- **Evaluation of families** commutes with the maps to the models. -/
theorem truncationPowerUnit_powerAt :
    truncationPowerUnit S D ≫ Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))) =
      Functor.whiskerRight (pointValue D s) (truncation 2 1) ≫ toModel (D ⋙ truncation 2 1) :=
  NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦ Canon.ihom_map_evalVertex _ s))

variable {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1)))}
  {hMS : IsSymmetricMonoidalComplete (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {x y : (D.obj oneLabel).Obj} {a b : LabelBicat hMS oneLabel} {a' b' : LabelBicat hM oneLabel}
  (ha : (targetMap hMS hM (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
    oneLabel).obj a = a')
  (hb : (targetMap hMS hM (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1))))
    oneLabel).obj b = b')
  {u : ((((powerTarget S).obj D).obj oneLabel).homSpace
    (constObj S (m := 3) x) (constObj S (m := 3) y)).Obj}
  {u₀ : ((D.obj oneLabel).homSpace x y).Obj} {f : a ⟶ b}
  (hf : f.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
    (labelEdge ((powerTarget S).obj D) u))
  (hu : objMap (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
    (objMap_evalPower_constObj s y)) u = u₀)

include hf hu in
/-- The edge of a value is that of the value of the family. -/
theorem edge_targetHom_powerAt :
    ((targetHom (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1)))) ha hb).obj f).edge =
      mapPoint (targetCellsMap (toModel (D ⋙ truncation 2 1))) (labelEdge D u₀) := by
  refine (edge_targetHom _ ha hb f).trans ((congrArg (mapPoint _) hf).trans ?_)
  refine (Bridge.mapPoint_comp _ _ _).symm.trans ?_
  refine (congrArg (fun χ ↦ mapPoint χ _)
    (targetCellsMap_square (truncationPowerUnit_powerAt s (D := D)))).trans ?_
  exact (Bridge.mapPoint_comp _ _ _).trans (congrArg (mapPoint _)
    (mapPoint_labelEdge_map (pointValue D s) _ _ hu))

variable {u' : ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
    (constObj S (m := 3) y)).Obj}
  {u₀' : ((D.obj oneLabel).homSpace x y).Obj} {g : a ⟶ b}
  (hu' : objMap (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
    (objMap_evalPower_constObj s y)) u' = u₀')

include hu hu' in
/-- The values of a class of families, read through the map of families. -/
theorem objMap_pointValue_homSpaceMapOfEq
    (P : (((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
      (constObj S (m := 3) y)).homSpace u u').Obj) :
    objMap (X := ((((powerTarget S).obj D).obj oneLabel).homSpace
        (constObj S (m := 3) x) (constObj S (m := 3) y)).homSpace u u')
        (homSpaceMapOfEq (homSpaceMapOfEq ((pointValue D s).app oneLabel)
          (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y)) hu hu') P =
      objMap (X := ((((powerTarget S).obj D).obj oneLabel).homSpace
        (constObj S (m := 3) x) (constObj S (m := 3) y)).homSpace u u')
        (homSpaceMapOfEq (homSpaceMapOfEq (evalPower (D.obj oneLabel) s)
          (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y)) hu hu') P :=
  congrArg (fun χ : ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
        (constObj S (m := 3) y)).homSpace u u' ⟶ ((D.obj oneLabel).homSpace x y).homSpace u₀ u₀' ↦
      objMap (X := ((((powerTarget S).obj D).obj oneLabel).homSpace
        (constObj S (m := 3) x) (constObj S (m := 3) y)).homSpace u u') χ P)
    (rfl : homSpaceMapOfEq (homSpaceMapOfEq ((pointValue D s).app oneLabel)
        (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y)) hu hu' =
      homSpaceMapOfEq (homSpaceMapOfEq (evalPower (D.obj oneLabel) s)
        (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y)) hu hu')

/-- **Cells at values as classes.** Under evaluation a cell over a class of families is the image
of its value under a functor with the cells of labels. -/
theorem map_powerAt_eq {Ψ : hoCat ((D.obj oneLabel).homSpace x y) ⥤ (a' ⟶ b')}
    (hΨ : ∀ {u v} (p : (((D.obj oneLabel).homSpace x y).homSpace u v).Obj),
      cellArrowOf hM (Ψ.map (hoCat.homMk p)) =
        (labelArrow D (appendObj ⦋0⦌ _ p)).map (modelLabels D))
    {u u' : ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
    (constObj S (m := 3) y)).Obj}
    {u₀ u₀' : ((D.obj oneLabel).homSpace x y).Obj}
    (hu : objMap (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
      (objMap_evalPower_constObj s y)) u = u₀)
    (hu' : objMap (homSpaceMapOfEq (evalPower (D.obj oneLabel) s) (objMap_evalPower_constObj s x)
      (objMap_evalPower_constObj s y)) u' = u₀')
    {f g : a ⟶ b}
    (ef : (targetHom (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1)))) ha hb).obj f =
      Ψ.obj (hoCat.mk u₀))
    (eg : (targetHom (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1)))) ha hb).obj g =
      Ψ.obj (hoCat.mk u₀'))
    {P : (((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
      (constObj S (m := 3) y)).homSpace u u').Obj} {p : f ⟶ g}
    (hp : cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ P)).map
      ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌))) :
    ∃ P₀ : (((D.obj oneLabel).homSpace x y).homSpace u₀ u₀').Obj,
      P₀ = objMap (X := ((((powerTarget S).obj D).obj oneLabel).homSpace
        (constObj S (m := 3) x) (constObj S (m := 3) y)).homSpace u u')
        (homSpaceMapOfEq (homSpaceMapOfEq (evalPower (D.obj oneLabel) s)
        (objMap_evalPower_constObj s x) (objMap_evalPower_constObj s y)) hu hu') P ∧
      (targetHom (Functor.curry.map (powerAt s (model (D ⋙ truncation 2 1)))) ha hb).map p =
        eqToHom ef ≫ Ψ.map (hoCat.homMk P₀) ≫ eqToHom eg.symm :=
  (exists_map_eq_of_square (E' := (powerTarget S).obj D) (pointValue D s)
    (truncationPowerUnit_powerAt s) (hx := objMap_evalPower_constObj s x)
    (hy := objMap_evalPower_constObj s y) ha hb hu hu' hΨ ef eg hp).imp fun _ h ↦
      ⟨h.1.trans (objMap_pointValue_homSpaceMapOfEq s hu hu' P), h.2⟩

end Value

end FusionFieldTheory.Extension
