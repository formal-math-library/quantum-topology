/-
Two different arrows between restricted cells of families, read by monodromies.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionRestriction
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedDescent
import Canon.FusionFieldTheory.Proofs.Extension.LabelComposites
import Canon.Lemmas.FusionFieldTheory.Powers.EqualizerHoCat

/-!
# Selections of restricted families

Cells of a power of the fibrant model between edges of families have the arrows of 2-morphisms of
families, composed as the classes are. Restricted along a loop of parameters, two different arrows
between such cells are two different arrows in the power over the circle, so from a constant
endomorphism two different morphisms fixed by the monodromy of the restricted family.

## Main results

* `FusionFieldTheory.Extension.exists_selectionCell`: 2-morphisms of a power behind cells.
* `FusionFieldTheory.Extension.exists_hasTwoCells_of_square`: cells along squares of targets.
* `FusionFieldTheory.Extension.hasTwoCells_pre_iff_fixed`: restricted selections by monodromies.
-/

open CategoryTheory MonoidalClosed Simplicial Opposite HigherCat HigherCat.Bridge
  HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (arr pt arrFunctor zeroFunctor zeroArrow HomTransfer)
open TensorCat
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

section Classes

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)} (F : X ⟶ Y) {a b c : X.Obj}
  {a' b' c' : Y.Obj} (ha : objMap F a = a') (hb : objMap F b = b') (hc : objMap F c = c')

/-- Named images of composite classes of arrows are composite. -/
theorem homMk_objMap_comp {u : (X.homSpace a b).Obj} {v : (X.homSpace b c).Obj}
    {w : (X.homSpace a c).Obj} (h : hoCat.homMk w = hoCat.homMk u ≫ hoCat.homMk v) :
    hoCat.homMk (objMap (homSpaceMapOfEq F ha hc) w) =
      hoCat.homMk (objMap (homSpaceMapOfEq F ha hb) u) ≫
        hoCat.homMk (objMap (homSpaceMapOfEq F hb hc) v) := by
  rw [← FusionFieldTheory.homCongr_map_homMk F ha hc, ←
    FusionFieldTheory.homCongr_map_homMk F ha hb,
    ← FusionFieldTheory.homCongr_map_homMk F hb hc, h]
  exact (congrArg _ ((hoCat.map F).map_comp _ _)).trans (Iso.homCongr_comp _ _ _ _ _)

end Classes

section Restriction

variable {E E' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (φ : E' ⟶ E)
  (hE : IsSymmetricMonoidalComplete E)
  {M M' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {F : E' ⋙ truncation 2 1 ⟶ M'} {G : M' ⟶ M}
  {H : E ⋙ truncation 2 1 ⟶ M} (e : F ≫ G = Functor.whiskerRight φ (truncation 2 1) ≫ H)
  {hS : IsSymmetricMonoidalComplete (E' ⋙ truncation 2 1)}
  {hK : IsSymmetricMonoidalComplete (E ⋙ truncation 2 1)}
  {hM : IsSymmetricMonoidalComplete M} {hM' : IsSymmetricMonoidalComplete M'}
  {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete A}
  {hB : IsSymmetricMonoidalComplete B}
  {i : M ⟶ A} {σ τ : A ⟶ M} {hσ : i ≫ σ = 𝟙 M} {hτ : i ≫ τ = 𝟙 M}
  {i₀ : E ⋙ truncation 2 1 ⟶ B} {σ₀ τ₀ : B ⟶ E ⋙ truncation 2 1}
  {hσ₀ : i₀ ≫ σ₀ = 𝟙 _} {hτ₀ : i₀ ≫ τ₀ = 𝟙 _}
  (hiff : ∀ {c d : LabelBicat hK oneLabel} {c' d' : LabelBicat hM oneLabel}
    (hc : (targetMap hK hM H oneLabel).obj c = c') (hd : (targetMap hK hM H oneLabel).obj d = d')
    {f g : c ⟶ d} (s t : f ⟶ g),
    HasTwoCells hA hσ hτ ((targetHom H hc hd).map s) ((targetHom H hc hd).map t) ↔
      HasTwoCells hB hσ₀ hτ₀ s t)
  {a b : LabelBicat hS oneLabel} {a' b' : LabelBicat hM' oneLabel}
  {c' d' : LabelBicat hM oneLabel}
  {x y : (E'.obj oneLabel).Obj} {x' y' : (E.obj oneLabel).Obj}
  {u : ((E'.obj oneLabel).homSpace x y).Obj} {u' : ((E.obj oneLabel).homSpace x' y').Obj}

include hE e hiff in
/-- **Images of cells along a square.** Along a square of maps of targets two different arrows
between images of cells over labels are two different arrows between cells over the images of the
labels. -/
theorem exists_hasTwoCells_of_square (ha : a.mark = labelMark (D := E') x)
    (hb : b.mark = labelMark (D := E') y) (ha' : (targetMap hS hM' F oneLabel).obj a = a')
    (hb' : (targetMap hS hM' F oneLabel).obj b = b') (hx : objMap (φ.app oneLabel) x = x')
    (hy : objMap (φ.app oneLabel) y = y')
    (hu : objMap (homSpaceMapOfEq (φ.app oneLabel) hx hy) u = u')
    {h : a' ⟶ b'} (hh : h.edge = mapPoint (targetCellsMap F) (labelEdge E' u))
    (P Q : (((E'.obj oneLabel).homSpace x y).homSpace u u).Obj) {p q : h ⟶ h}
    (hp : cellArrowOf hM' p =
      (labelArrow E' (appendObj ⦋0⦌ _ P)).map ((targetCellsMap F).app (op ⦋1⦌)))
    (hq : cellArrowOf hM' q =
      (labelArrow E' (appendObj ⦋0⦌ _ Q)).map ((targetCellsMap F).app (op ⦋1⦌)))
    (hc : (targetMap hM' hM G oneLabel).obj a' = c')
    (hd : (targetMap hM' hM G oneLabel).obj b' = d') :
    ∃ (c d : LabelBicat hK oneLabel) (f : c ⟶ d) (s t : f ⟶ f),
      f.edge = labelEdge E u' ∧
      (∀ R, hoCat.homMk (objMap (homSpaceMapOfEq
          (homSpaceMapOfEq (φ.app oneLabel) hx hy) hu hu) P) = hoCat.homMk R →
        cellArrowOf hK s = labelArrow E (appendObj ⦋0⦌ _ R)) ∧
      (∀ R, hoCat.homMk (objMap (homSpaceMapOfEq
          (homSpaceMapOfEq (φ.app oneLabel) hx hy) hu hu) Q) = hoCat.homMk R →
        cellArrowOf hK t = labelArrow E (appendObj ⦋0⦌ _ R)) ∧
      (HasTwoCells hA hσ hτ ((targetHom G hc hd).map p) ((targetHom G hc hd).map q) ↔
        HasTwoCells hB hσ₀ hτ₀ s t) := by
  let c : LabelBicat hK oneLabel := ⟨labelMark (D := E) x'⟩
  let d : LabelBicat hK oneLabel := ⟨labelMark (D := E) y'⟩
  have hc' : (targetMap hK hM H oneLabel).obj c = c' :=
    (targetMap_obj_square φ e hx ha rfl ha' rfl).symm.trans hc
  have hd' : (targetMap hK hM H oneLabel).obj d = d' :=
    (targetMap_obj_square φ e hy hb rfl hb' rfl).symm.trans hd
  obtain ⟨Ψ, -, he, hΨ⟩ := exists_labelFunctor hE (hC := hK) (a := c) (b := d) (x := x') (y := y')
    rfl rfl
  have ef := targetHom_obj_square φ e hc hd hu hh (f' := (targetHom H hc' hd').obj
    (Ψ.obj (hoCat.mk u'))) ((edge_targetHom H hc' hd' _).trans (congrArg _ (he u')))
  have hcell : ∀ {w w'} (R : (((E.obj oneLabel).homSpace x' y').homSpace w w').Obj),
      cellArrowOf hM ((Ψ ⋙ targetHom H hc' hd').map (hoCat.homMk R)) =
        (labelArrow E (appendObj ⦋0⦌ _ R)).map ((targetCellsMap H).app (op ⦋1⦌)) := fun R ↦
    (cellArrowOf_targetHom _ hc' hd' _).trans (congrArg (fun t ↦ HoArrow.map _ t) (hΨ R))
  obtain ⟨P₀, rfl, ep⟩ := exists_map_eq_of_square φ e hc hd hu hu hcell ef ef hp
  obtain ⟨Q₀, rfl, eq⟩ := exists_map_eq_of_square φ e hc hd hu hu hcell ef ef hq
  refine ⟨c, d, Ψ.obj (hoCat.mk u'), Ψ.map (hoCat.homMk _), Ψ.map (hoCat.homMk _), he u',
    fun R h ↦ (congrArg (fun t ↦ cellArrowOf hK (Ψ.map t)) h).trans (hΨ R),
    fun R h ↦ (congrArg (fun t ↦ cellArrowOf hK (Ψ.map t)) h).trans (hΨ R), ?_⟩
  rw [ep, eq]
  refine Iff.trans ?_ (hiff hc' hd' _ _)
  have := hasTwoCells_conj_iff (hA := hA) hσ hτ (eqToIso ef.symm) (eqToIso ef.symm)
    ((targetHom H hc' hd').map (Ψ.map (hoCat.homMk (objMap (homSpaceMapOfEq
      (homSpaceMapOfEq (φ.app oneLabel) hx hy) hu hu) P))))
    ((targetHom H hc' hd').map (Ψ.map (hoCat.homMk (objMap (homSpaceMapOfEq
      (homSpaceMapOfEq (φ.app oneLabel) hx hy) hu hu) Q))))
  simp only [eqToIso.inv, eqToIso.hom] at this
  exact this

end Restriction

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hD : IsSymmetricMonoidalComplete D)
  {S : SSet.{0}} {x y : (D.obj oneLabel).Obj} {v : ((D.obj oneLabel).homSpace x y).Obj}
  {hS : IsSymmetricMonoidalComplete ((powerTarget S).obj D ⋙ truncation 2 1)}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {a b : LabelBicat hS oneLabel} {a' b' : LabelBicat hMS oneLabel}
  (ha : a.mark = labelMark (D := (powerTarget S).obj D) (constObj S (m := 3) x))
  (hb : b.mark = labelMark (D := (powerTarget S).obj D) (constObj S (m := 3) y))
  (ha' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj a = a')
  (hb' : (targetMap hS hMS (truncationPowerUnit S D) oneLabel).obj b = b')

include hD ha hb ha' hb' in
/-- **Cells of a power of the model come from the power.** Between edges of families every cell
has the arrow of a 2-morphism of families, and composites have those of composite classes. -/
theorem exists_selectionCell {U U' : ((((powerTarget S).obj D).obj oneLabel).homSpace
      (constObj S (m := 3) x) (constObj S (m := 3) y)).Obj} {F F' : a' ⟶ b'}
    (hF : F.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D) U))
    (hF' : F'.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D) U')) (p : F ⟶ F') :
    (∃ P : (((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
      (constObj S (m := 3) y)).homSpace U U').Obj,
      cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ P)).map
        ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌))) ∧
    ∀ {U'' : ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
        (constObj S (m := 3) y)).Obj}
      {F'' : a' ⟶ b'} (_ : F''.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
        (labelEdge ((powerTarget S).obj D) U'')) (q : F' ⟶ F'')
      {P : (((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
        (constObj S (m := 3) y)).homSpace U U').Obj}
      {Q : (((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
        (constObj S (m := 3) y)).homSpace U' U'').Obj}
      {R : (((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S (m := 3) x)
        (constObj S (m := 3) y)).homSpace U U'').Obj},
      cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ P)).map
          ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)) →
      cellArrowOf hMS q = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ Q)).map
          ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)) →
      hoCat.homMk R = hoCat.homMk P ≫ hoCat.homMk Q →
      cellArrowOf hMS (p ≫ q) = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ R)).map
          ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)) := by
  have hDS := isSymmetricMonoidalComplete_powerTarget S hD
  obtain ⟨Ψ₀, hΨ, he, hm⟩ := exists_labelFunctor hDS ha hb
  have := (full_faithful_targetHom (F := truncationPowerUnit S D)
    (isWeakEquivalence_powerTargetUnit S
      ((fixLast_zero D) ▸ isSymmetricMonoidalComplete_fixLast hD ⦋0⦌)) ha' hb').1
  let Ψ := Ψ₀ ⋙ targetHom (truncationPowerUnit S D) ha' hb'
  have hobj : ∀ {W} {H : a' ⟶ b'}, H.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D) W) → H = Ψ.obj (hoCat.mk W) := fun {W _} h ↦
    MarkedArr.ext' (h.trans ((edge_targetHom _ ha' hb' _).trans (congrArg _ (he W))).symm)
  have hmap : ∀ {W W'} (P : (((((powerTarget S).obj D).obj oneLabel).homSpace
      (constObj S (m := 3) x) (constObj S (m := 3) y)).homSpace W W').Obj),
      cellArrowOf hMS (Ψ.map (hoCat.homMk P)) =
        (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ P)).map
          ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)) := fun P ↦
    (cellArrowOf_targetHom _ ha' hb' _).trans (congrArg (fun t ↦ HoArrow.map _ t) (hm P))
  obtain rfl := hobj hF
  obtain rfl := hobj hF'
  constructor
  · obtain ⟨f, hf⟩ := Ψ.map_surjective p
    obtain ⟨P, hP⟩ := exists_homMk_eq
      (isCompleteNFoldSegal_homSpace (hDS.2 oneLabel) (constObj S (m := 3) x)
        (constObj S (m := 3) y)) f
    exact ⟨P, by rw [← hf, ← hP]; exact hmap P⟩
  · intro U'' F'' hF'' q P Q R hp hq hR
    obtain rfl := hobj hF''
    rw [eq_of_heq (heq_of_cellArrowOf_eq hMS p _ rfl rfl (hp.trans (hmap P).symm)),
      eq_of_heq (heq_of_cellArrowOf_eq hMS q _ rfl rfl (hq.trans (hmap Q).symm)),
      ← Ψ.map_comp, ← hR]
    exact hmap R

variable
  {hMK : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}
  [SSet.KanComplex ((((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice _⦋0⦌)]

include hD ha hb ha' hb' in
/-- **Restricted selections.** Restricted along a loop, two different arrows from the family of a
constant endomorphism to a family with monodromy `ν` are two different morphisms fixed by `ν`. -/
theorem hasTwoCells_pre_iff_fixed
    {hW : IsCompleteNFoldSegal (((D.obj oneLabel).homSpace x y).homSpace v v)}
    (hdisc : ∀ c d,
      IsHomotopyDiscrete ((((D.obj oneLabel).homSpace x y).homSpace v v).homSpace c d).core)
    (hfix : ∀ P Q : hoCat (((D.obj oneLabel).homSpace x y).homSpace v v),
      ∃ z : P ⟶ Q, ∀ (i : P ≅ P) (j : Q ≅ Q), i.hom ≫ z ≫ j.hom = z)
    (f : circle ⟶ S) {F : a' ⟶ b'}
    (hF : F.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
      (labelEdge ((powerTarget S).obj D)
        (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v)))
    {p q : F ⟶ F} (κ : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj)
    {P Q : (((((powerTarget S).obj D).obj oneLabel).homSpace
      (constObj S (m := 3) x) (constObj S (m := 3) y)).homSpace
      (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v)
      (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v)).Obj}
    (hp : cellArrowOf hMS p = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ P)).map
        ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    (hq : cellArrowOf hMS q = (labelArrow ((powerTarget S).obj D) (appendObj ⦋0⦌ _ Q)).map
        ((targetCellsMap (truncationPowerUnit S D)).app (op ⦋1⦌)))
    {hx : objMap ((powerTargetPre f D).app oneLabel) (constObj S (m := 3) x) = constObj circle x}
    {hy : objMap ((powerTargetPre f D).app oneLabel) (constObj S (m := 3) y) = constObj circle y}
    {hv : objMap (homSpaceMapOfEq ((powerTargetPre f D).app oneLabel) hx hy)
      (objMap (homSpaceMap (constPower (D.obj oneLabel) S) x y) v) = Powers.constOneHom v}
    (hκ : hoCat.homMk (objMap (homSpaceMapOfEq
        (homSpaceMapOfEq ((powerTargetPre f D).app oneLabel) hx hy) hv hv) P) =
      hoCat.homMk (Powers.familyTwoHom (constObj circle κ)))
    {m : (powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace v v)).Obj}
    (hm : hoCat.homMk (objMap (homSpaceMapOfEq
        (homSpaceMapOfEq ((powerTargetPre f D).app oneLabel) hx hy) hv hv) Q) =
      hoCat.homMk (Powers.familyTwoHom m))
    {z : (((D.obj oneLabel).homSpace x y).homSpace v v).Obj}
    (hz : objMap (evalPower _ circleBase) m = z) {ν : hoCat.mk z ⟶ hoCat.mk z}
    (hν : HoPoint.arrow ((zeroFunctor hW).map ν) = (pathSpaceArrow
      (circleLoop (W := (((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice)
        ((powerSpace circle (((D.obj oneLabel).homSpace x y).homSpace v v)).objZero m))).map
          (constMap (((D.obj oneLabel).homSpace x y).homSpace v v).zeroSlice))
    {c' d' : LabelBicat hMK oneLabel}
    (hc : (targetMap hMS hMK (Functor.curry.map
      (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).obj a' = c')
    (hd : (targetMap hMS hMK (Functor.curry.map
      (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel).obj b' = d') :
    HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
        (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
        ((targetHom (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre f))) hc hd).map p)
        ((targetHom (Functor.curry.map (Functor.whiskerLeft (model (D ⋙ truncation 2 1))
          (pre f))) hc hd).map q) ↔
      ∃ θ θ' : hoCat.mk κ ⟶ hoCat.mk z, θ ≠ θ' ∧ θ ≫ ν = θ ∧ θ' ≫ ν = θ' := by
  have hDK := isSymmetricMonoidalComplete_powerTarget circle hD
  have hK := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation (m := 2) hDK
  have hPA := isSymmetricMonoidalComplete_fixLast hDK ⦋1⦌
  obtain ⟨c, d, e, s, t, he, hs, ht, h⟩ := exists_hasTwoCells_of_square (powerTargetPre f D) hDK
    (truncationPowerUnit_pre f D) (hK := hK) (hA := hMA) (hB := hPA)
    (hasTwoCells_modelPower_iff circle D hD) ha hb ha' hb' hx hy (u' := Powers.constOneHom v) hv
    hF P Q hp hq hc hd
  exact h.trans (Boundary.hasTwoCells_iff_fixed_at he hD hdisc hfix s t κ m (hs _ hκ) (ht _ hm)
    hz hν)

end FusionFieldTheory.Extension
