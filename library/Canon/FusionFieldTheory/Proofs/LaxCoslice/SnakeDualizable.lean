/-
Folded snakes under the units make the realised objects dualizable.
-/
import Canon.CobordismLow.DimensionOne
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.SnakeTriangle
import Canon.FusionFieldTheory.Proofs.LaxCoslice.Final
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FoldedSnake
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Dualizable objects from folded snakes

Let functors from the categories under the units to the homotopy categories of a symmetric
monoidal Segal space commute with the maps of labels. A pairing with a folded snake on its first
component gives a pairing of the images with a snake there, and the pairing with exchanged
components gives, through the symmetry, the snake on the other side. So the image of the first
component is dualizable.

## Main results

* `FusionFieldTheory.UnderUnits.exists_isIso_snake`: the snake of the images.
* `FusionFieldTheory.UnderUnits.readPairing_swap`: exchanged components give the braiding.
* `FusionFieldTheory.UnderUnits.isDualizable_of_hasFoldedSnake`: dualizability.
-/

open CategoryTheory MonoidalCategory HigherCat
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {D : Type*} [Category D] [MonoidalCategory D] [SymmetricCategory D]

/-- Two exchanges past one object are the exchanges of a block. -/
theorem braiding_block (a b c : D) :
    (β_ (a ⊗ b) c).hom ≫ (α_ c a b).inv ≫ (β_ (c ⊗ a) b).hom =
      (β_ a b).hom ▷ c ≫ (α_ b a c).hom ≫ b ◁ (β_ a c).hom := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← BraidedCategory.yang_baxter_assoc]
  simp [← comp_whiskerRight_assoc]

/-- An invertible snake of a pairing gives one of the exchanged pairing on the other side. -/
theorem exists_isIso_snake_braiding {x y : D} (e : y ⊗ x ⟶ 𝟙_ D) {c : 𝟙_ D ⟶ x ⊗ y}
    (h : IsIso (y ◁ c ≫ (α_ y x y).inv ≫ e ▷ y)) :
    ∃ c' : 𝟙_ D ⟶ y ⊗ x,
      IsIso (c' ▷ y ≫ (α_ y x y).hom ≫ y ◁ ((β_ x y).hom ≫ e)) := by
  refine ⟨c ≫ (β_ x y).hom, ?_⟩
  have key : (c ≫ (β_ x y).hom) ▷ y ≫ (α_ y x y).hom ≫ y ◁ ((β_ x y).hom ≫ e) =
      (β_ (𝟙_ D) y).hom ≫ (y ◁ c ≫ (α_ y x y).inv ≫ e ▷ y) ≫ (β_ (𝟙_ D) y).hom := by
    rw [Category.assoc, ← BraidedCategory.braiding_naturality_left_assoc, Category.assoc,
      BraidedCategory.braiding_naturality_left, reassoc_of% (braiding_block x y y)]
    simp
  rw [key]
  infer_instance

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')
  {L : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1)}
  {R : ∀ m : SegalGamma, BicatCoslice (U m) ⥤ hoCat (L.obj m)}
  (hR : ∀ {m m' : SegalGamma} (g : m ⟶ m'), push hU g ⋙ R m' = R m ⋙ hoCat.map (L.map g))

include hR in
/-- The functors commute with the maps of labels on objects. -/
theorem read_obj {m m' : SegalGamma} (g : m ⟶ m') (X : BicatCoslice (U m)) :
    (R m').obj ((push hU g).obj X) = (hoCat.map (L.map g)).obj ((R m).obj X) :=
  Functor.congr_obj (hR g) X

include hR in
/-- The functors commute with the maps of labels on arrows. -/
theorem read_map {m m' : SegalGamma} (g : m ⟶ m') {X Y : BicatCoslice (U m)} (f : X ⟶ Y) :
    (hoCat.map (L.map g)).map ((R m).map f) = eqToHom (read_obj hU hR g X).symm ≫
      (R m').map ((push hU g).map f) ≫ eqToHom (read_obj hU hR g Y) :=
  Functor.congr_hom (hR g).symm f

/-- The images along a composite of maps of labels. -/
theorem hoLabels_obj_comp {m m₁ m' : SegalGamma} {f : m ⟶ m₁} {g : m₁ ⟶ m'} {c : m ⟶ m'}
    (e : f ≫ g = c) (X : hoCat (L.obj m)) :
    (hoCat.map (L.map g)).obj ((hoCat.map (L.map f)).obj X) = (hoCat.map (L.map c)).obj X := by
  subst e
  rw [L.map_comp, hoCat.map_comp]
  rfl

variable [MonoidalCategory (hoCat (L.obj (1 : ℕ)))] [SymmetricCategory (hoCat (L.obj (1 : ℕ)))]
  (h : InducedComparisons L)

/-- The image of a component of a pairing. -/
abbrev readComponent (g : twoLabel ⟶ oneLabel) (P : BicatCoslice (U twoLabel)) :
    hoCat (L.obj (1 : ℕ)) :=
  (hoCat.map (L.map g)).obj ((R twoLabel).obj P)

/-- The pairing of the images. -/
def readPairing (υ : 𝟙_ (hoCat (L.obj (1 : ℕ))) ≅ (R oneLabel).obj (base oneLabel))
    {P : BicatCoslice (U twoLabel)} (ε : (push hU gammaFold).obj P ⟶ base oneLabel) :
    readComponent (L := L) (R := R) fstLabel P ⊗ readComponent (L := L) (R := R) sndLabel P ⟶
      𝟙_ (hoCat (L.obj (1 : ℕ))) :=
  h.tensorIso.hom.app ((R twoLabel).obj P) ≫ eqToHom (read_obj hU hR gammaFold P).symm ≫
    (R oneLabel).map ε ≫ υ.inv

open CobordismLow.DimensionOne in
/-- **A folded snake gives a snake of the images.** -/
theorem exists_isIso_snake (υ : 𝟙_ (hoCat (L.obj (1 : ℕ))) ≅ (R oneLabel).obj (base oneLabel))
    {P : BicatCoslice (U twoLabel)} {ε : (push hU gammaFold).obj P ⟶ base oneLabel}
    (hP : HasFoldedSnake hU P ε) :
    ∃ c : 𝟙_ _ ⟶ readComponent (L := L) (R := R) sndLabel P ⊗
        readComponent (L := L) (R := R) fstLabel P,
      IsIso (readComponent (L := L) (R := R) fstLabel P ◁ c ≫ (α_ _ _ _).inv ≫
        readPairing hU hR h υ ε ▷ readComponent (L := L) (R := R) fstLabel P) := by
  obtain ⟨T, S, S', f, g, r, i, ⟨k⟩, ⟨u⟩, hf, hg, hfg, hε⟩ := hP
  let T' := (R threeLabel).obj T
  let f' : _ ⟶ (hoLabels L Labels.last).obj T' :=
    (R twoLabel).map f ≫ eqToHom (read_obj hU hR foldLast T)
  let g' : (hoLabels L Labels.first).obj T' ⟶ _ :=
    eqToHom (read_obj hU hR foldHead T).symm ≫ (R twoLabel).map g
  have hf' : IsIso ((hoLabels L Labels.pr₀).map f') := by
    simp only [f', Functor.map_comp, eqToHom_map, read_map hU hR]
    infer_instance
  have hg' : IsIso ((hoLabels L Labels.pr₁).map g') := by
    simp only [g', Functor.map_comp, eqToHom_map, read_map hU hR]
    infer_instance
  have hfg' : IsIso ((hoLabels L gammaFold).map f' ≫
      (hoGammaCompIso L Labels.last gammaFold Labels.last_fold T').inv ≫
      (hoGammaCompIso L Labels.first gammaFold Labels.first_fold T').hom ≫
        (hoLabels L gammaFold).map g') := by
    have := Functor.map_isIso (R oneLabel) ((push hU gammaFold).map f ≫
      eqToHom (push_foldLast_gammaFold hU T) ≫ (push hU gammaFold).map g)
    simp only [Functor.map_comp, eqToHom_map] at this
    simp only [f', g', Functor.map_comp, eqToHom_map, read_map hU hR, hoGammaCompIso,
      eqToIso.hom, eqToIso.inv, Category.assoc, eqToHom_trans, eqToHom_trans_assoc,
      isIso_comp_left_iff]
    rw [← Category.assoc, ← Category.assoc, isIso_comp_right_iff, Category.assoc]
    exact this
  have key := isIso_snake_left_of_fold h T' f' g' hfg'
  have e₀ : (hoLabels L fstLabel).obj ((R twoLabel).obj ((push hU headPair).obj T)) =
      (hoLabels L (SegalGamma.segalMorphism 3 0)).obj T' :=
    (congrArg (hoLabels L fstLabel).obj (read_obj hU hR headPair T)).trans
      (hoLabels_obj_comp (SegalGamma.hom_ext (by decide)) T')
  have e₁ : (hoLabels L sndLabel).obj ((R twoLabel).obj ((push hU headPair).obj T)) =
      (hoLabels L (SegalGamma.segalMorphism 3 1)).obj T' :=
    (congrArg (hoLabels L sndLabel).obj (read_obj hU hR headPair T)).trans
      (hoLabels_obj_comp (SegalGamma.hom_ext (by decide)) T')
  have e₂ : (R oneLabel).obj ((push hU lastLabel).obj T) =
      (hoLabels L (SegalGamma.segalMorphism 3 2)).obj T' :=
    (read_obj hU hR lastLabel T).trans (congrArg (fun φ ↦ (hoLabels L φ).obj T')
      (SegalGamma.hom_ext (by decide)))
  refine exists_isIso_snake_left
    ((hoLabels L fstLabel).mapIso ((R twoLabel).mapIso r.symm) ≪≫ eqToIso e₀)
    ((hoLabels L sndLabel).mapIso ((R twoLabel).mapIso r.symm) ≪≫ eqToIso e₁)
    (eqToIso (read_obj hU hR fstLabel P).symm ≪≫ (R oneLabel).mapIso k.symm ≪≫ eqToIso e₂)
    (υ ≪≫ (R oneLabel).mapIso i ≪≫ eqToIso (read_obj hU hR fstLabel S'))
    (υ ≪≫ (R oneLabel).mapIso u.symm ≪≫ eqToIso (read_obj hU hR sndLabel S))
    (readPairing hU hR h υ ε) ?_ key
  simp only [g', Functor.map_comp, eqToHom_map, read_map hU hR, hoGammaCompIso, eqToIso.hom,
    eqToHom_trans_assoc, firstTensor, hε, Category.assoc, Iso.trans_hom, Functor.mapIso_hom]
  rw [← Category.assoc, tensorIsoAt_hom_comp_eqToHom h _ _ _ _
    (read_obj hU hR headPair T).symm]
  have nat : (eqToHom e₀.symm ⊗ₘ eqToHom e₁.symm) ≫
      ((hoLabels L fstLabel).map ((R twoLabel).map r.hom) ⊗ₘ
        (hoLabels L sndLabel).map ((R twoLabel).map r.hom)) ≫
          h.tensorIso.hom.app ((R twoLabel).obj P) =
      (eqToHom e₀.symm ⊗ₘ eqToHom e₁.symm) ≫
        h.tensorIso.hom.app ((R twoLabel).obj ((push hU headPair).obj T)) ≫
          (hoLabels L gammaFold).map ((R twoLabel).map r.hom) :=
    congrArg (_ ≫ ·) (h.tensorIso.hom.naturality ((R twoLabel).map r.hom))
  simp only [read_map hU hR gammaFold] at nat
  simp [readPairing, ← tensorHom_comp_tensorHom, reassoc_of% nat]

/-- Exchanged components give the pairing after the braiding. -/
theorem readPairing_swap (υ : 𝟙_ (hoCat (L.obj (1 : ℕ))) ≅ (R oneLabel).obj (base oneLabel))
    {P : BicatCoslice (U twoLabel)} (ε : (push hU gammaFold).obj P ⟶ base oneLabel) :
    ∃ (p : readComponent (L := L) (R := R) fstLabel ((push hU TensorObj.swapLabel).obj P) =
        readComponent (L := L) (R := R) sndLabel P)
      (q : readComponent (L := L) (R := R) sndLabel ((push hU TensorObj.swapLabel).obj P) =
        readComponent (L := L) (R := R) fstLabel P),
      readPairing hU hR h υ ε = (β_ _ _).hom ≫ (eqToHom p.symm ⊗ₘ eqToHom q.symm) ≫
        readPairing hU hR h υ (eqToHom (push_swap_gammaFold hU P) ≫ ε) := by
  refine ⟨(congrArg (hoCat.map (L.map fstLabel)).obj (read_obj hU hR TensorObj.swapLabel P)).trans
      (hoLabels_obj_comp (SegalGamma.hom_ext (by decide)) _),
    (congrArg (hoCat.map (L.map sndLabel)).obj (read_obj hU hR TensorObj.swapLabel P)).trans
      (hoLabels_obj_comp (SegalGamma.hom_ext (by decide)) _), ?_⟩
  rw [readPairing, ← h.braiding_eq, Category.assoc]
  refine congrArg ((β_ _ _).hom ≫ ·) ?_
  rw [← Category.assoc, CobordismLow.DimensionOne.tensorIsoAt_hom_comp_eqToHom h _ _ _ _
    (read_obj hU hR TensorObj.swapLabel P).symm]
  simp [readPairing, eqToHom_map]

include hR h in
/-- The unit is the image of the unit object. -/
theorem nonempty_readUnit_iso :
    Nonempty (𝟙_ (hoCat (L.obj (1 : ℕ))) ≅ (R oneLabel).obj (base oneLabel)) := by
  let g := SegalGamma.unitHom (1 : ℕ)
  obtain ⟨s, hs⟩ := BicatCoslice.exists_strong_of_isInvertible
    (isInvertible_hom_push hU (g₁ := 𝟙 noLabel) (g₂ := g) (Category.id_comp g) (base noLabel))
    (Y := base (U := U) oneLabel) (isInvertible_id _)
  have := hs.isIso_arrow
  exact ⟨h.unitIso.app ((R noLabel).obj (base noLabel)) ≪≫
    eqToIso (read_obj hU hR g (base noLabel)).symm ≪≫ (R oneLabel).mapIso (asIso s)⟩

include hR h in
/-- The first component of a pairing with folded snakes has an exact pairing. -/
theorem exists_exactPairing_readComponent {P : BicatCoslice (U twoLabel)}
    {ε : (push hU gammaFold).obj P ⟶ base oneLabel} (hP : HasFoldedSnake hU P ε)
    (hP' : HasFoldedSnake hU ((push hU TensorObj.swapLabel).obj P)
      (eqToHom (push_swap_gammaFold hU P) ≫ ε)) :
    Nonempty (ExactPairing (readComponent (L := L) (R := R) fstLabel P)
      (readComponent (L := L) (R := R) sndLabel P)) := by
  obtain ⟨υ⟩ := nonempty_readUnit_iso hU hR h
  obtain ⟨c, hc⟩ := exists_isIso_snake hU hR h υ hP
  obtain ⟨c', hc'⟩ := exists_isIso_snake hU hR h υ hP'
  obtain ⟨p, q, hpq⟩ := readPairing_swap hU hR h υ ε
  obtain ⟨c₀, hc₀⟩ := CobordismLow.DimensionOne.exists_isIso_snake_left (eqToIso p).symm
    (eqToIso q).symm (eqToIso p).symm (Iso.refl _) (Iso.refl _)
    ((eqToHom p.symm ⊗ₘ eqToHom q.symm) ≫
      readPairing hU hR h υ (eqToHom (push_swap_gammaFold hU P) ≫ ε))
    (e' := readPairing hU hR h υ (eqToHom (push_swap_gammaFold hU P) ≫ ε)) (by simp) hc'
  obtain ⟨c₁, hc₁⟩ := exists_isIso_snake_braiding _ hc₀
  rw [← hpq] at hc₁
  obtain ⟨E, -⟩ := CobordismLow.DimensionOne.exists_exactPairing_of_isIso_snakes _ c c₁ hc hc₁
  exact ⟨BraidedCategory.exactPairing_swap _ _⟩

omit [MonoidalCategory (hoCat (L.obj (1 : ℕ)))] [SymmetricCategory (hoCat (L.obj (1 : ℕ)))] in
include hR in
/-- **Folded snakes give dualizable objects**: an object isomorphic to the image of the first
component of a pairing with folded snakes on both sides is dualizable. -/
theorem isDualizable_of_hasFoldedSnake (hL : IsSymmetricMonoidal L)
    {P : BicatCoslice (U twoLabel)} {ε : (push hU gammaFold).obj P ⟶ base oneLabel}
    (hP : HasFoldedSnake hU P ε)
    (hP' : HasFoldedSnake hU ((push hU TensorObj.swapLabel).obj P)
      (eqToHom (push_swap_gammaFold hU P) ≫ ε))
    {x : (L.obj (1 : ℕ)).Obj} (i : hoCat.mk x ≅ (R oneLabel).obj ((push hU fstLabel).obj P)) :
    CobordismLow.IsDualizable hL x := by
  let M : MonoidalCategory (hoCat (L.obj (1 : ℕ))) := (hoSymmMonoidal hL).1
  let S : SymmetricCategory (hoCat (L.obj (1 : ℕ))) := (hoSymmMonoidal hL).2
  obtain ⟨h'⟩ := hoSymmMonoidal_nonempty_comparisons hL
  obtain ⟨E⟩ := exists_exactPairing_readComponent hU hR h' hP hP'
  exact ⟨{ rightDual := readComponent (L := L) (R := R) sndLabel P
           exact := exactPairingCongrLeft (i ≪≫ eqToIso (read_obj hU hR fstLabel P)) }⟩

end FusionFieldTheory.UnderUnits
