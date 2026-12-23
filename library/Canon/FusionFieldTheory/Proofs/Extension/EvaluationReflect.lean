/-
Evaluations are reflected by levelwise weak equivalences of targets.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ListValues
import Canon.FusionFieldTheory.Proofs.Adjoints.TargetTransfer
import Canon.FusionFieldTheory.Proofs.Extension.EvaluationMap

/-!
# Evaluations along equivalences of targets

A levelwise weak equivalence of targets meets every component of the objects over each set of
labels and is an equivalence on the categories of 1-morphisms.  So a duality between images comes
from a duality, and a pairing whose image is an evaluation is one.

## Main results

* `FusionFieldTheory.Extension.exists_targetMap_invertible`
* `FusionFieldTheory.Extension.isEquivalence_targetHom`
* `FusionFieldTheory.Extension.exists_bendData_of_images`: dualities between images come from
  dualities.
* `FusionFieldTheory.Extension.isEvaluation_of_targetHom`: evaluations are reflected.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'}

/-- Zigzags of dualities with isomorphic coevaluations and evaluations are isomorphic. -/
theorem nonempty_zigzag_congr {W : LabelBicat hC sixLabel} {d d' : BendData W}
    (i : d.coev ≅ d'.coev) (j : d.ev ≅ d'.ev) (k : d.coev' ≅ d'.coev') :
    Nonempty (d.leftZigzag ≅ d'.leftZigzag) ∧ Nonempty (d.rightZigzag ≅ d'.rightZigzag) :=
  ⟨⟨eqToIso (leftZigzag_spelt d) ≪≫
      Bicategory.whiskerRightIso (TensorObj.tensorConstCongr i (Iso.refl _)) _ ≪≫
      Bicategory.whiskerLeftIso _ (TensorObj.tensorConstCongr (Iso.refl _) j) ≪≫
      eqToIso (leftZigzag_spelt d').symm⟩,
    ⟨eqToIso (rightZigzag_spelt d) ≪≫
      Bicategory.whiskerRightIso (TensorObj.tensorConstCongr (Iso.refl _) k) _ ≪≫
      Bicategory.whiskerLeftIso _ (TensorObj.tensorConstCongr j (Iso.refl _)) ≪≫
      eqToIso (rightZigzag_spelt d').symm⟩⟩

/-- A natural isomorphism into a pairing of functors, read at a pair of objects. -/
def prodCompApp {A A' B B' D : Type*} [Category* A] [Category* A'] [Category* B] [Category* B']
    [Category* D] {G : A ⥤ B} {G' : A' ⥤ B'} {H : B × B' ⥤ D} {K : A × A' ⥤ D}
    (T : K ≅ G.prod G' ⋙ H) (a : A) (a' : A') : K.obj (a, a') ≅ H.obj (G.obj a, G'.obj a') :=
  T.app (a, a')

variable {F : C ⟶ C'} (hF : ∀ m K, IsWeakEquivalence ((F.app m).app K))

include hF

/-- Every object over a set of labels is joined to an image by an invertible 1-morphism. -/
theorem exists_targetMap_invertible {k : SegalGamma} (b : LabelBicat hC' k) :
    ∃ (a : LabelBicat hC k) (f : (targetMap hC hC' F k).obj a ⟶ b), IsInvertible f := by
  obtain ⟨c, hc⟩ := (hF k (op ((cellIndexFunctor 1 2).obj (⦋0⦌, ⦋0⦌)))).bijective_mapπ₀.2
    (SSet.π₀.mk b.mark)
  obtain ⟨m, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  exact ⟨⟨m⟩, exists_invertible_of_π₀_eq hc⟩

/-- The functors on 1-morphisms are equivalences. -/
theorem isEquivalence_targetHom {k : SegalGamma} {x y : LabelBicat hC k}
    {a b : LabelBicat hC' k} (hx : (targetMap hC hC' F k).obj x = a)
    (hy : (targetMap hC hC' F k).obj y = b) : (targetHom F hx hy).IsEquivalence := by
  subst hx hy
  exact isEquivalence_homFunctor_of_isWeakEquivalence _ _ _ _ (fun _ _ => hF _ _) x y

/-- Invertible 1-morphisms are reflected. -/
theorem isInvertible_of_targetHom {k : SegalGamma} {x y : LabelBicat hC k}
    {a b : LabelBicat hC' k} (hx : (targetMap hC hC' F k).obj x = a)
    (hy : (targetMap hC hC' F k).obj y = b) {f : x ⟶ y}
    (hf : IsInvertible ((targetHom F hx hy).obj f)) : IsInvertible f := by
  obtain ⟨g, ⟨i⟩, ⟨j⟩⟩ := hf
  have := isEquivalence_targetHom (hC := hC) (hC' := hC') hF hx hx
  have := isEquivalence_targetHom (hC := hC) (hC' := hC') hF hy hx
  have := isEquivalence_targetHom (hC := hC) (hC' := hC') hF hy hy
  let g₀ := (targetHom F hy hx).objPreimage g
  let e : (targetHom F hy hx).obj g₀ ≅ g := (targetHom F hy hx).objObjPreimageIso g
  exact ⟨g₀,
    ⟨(targetHom F hx hx).preimageIso (targetHomId F hx ≪≫ i ≪≫
      Bicategory.whiskerLeftIso _ e.symm ≪≫ ((targetHomCompNat F hx hy hx).app (f, g₀)).symm)⟩,
    ⟨(targetHom F hy hy).preimageIso ((targetHomCompNat F hy hx hy).app (g₀, f) ≪≫
      Bicategory.whiskerRightIso e _ ≪≫ j ≪≫ (targetHomId F hy).symm)⟩⟩

variable {W : LabelBicat hC sixLabel} {V : LabelBicat hC' sixLabel}
  (hV : (targetMap hC hC' F sixLabel).obj W = V)

include hV

/-- A duality with invertible zigzags between images comes from one with invertible zigzags. -/
theorem exists_bendData_of_images (d' : BendData V)
    (hl : IsInvertible d'.leftZigzag) (hr : IsInvertible d'.rightZigzag) :
    ∃ d : BendData W, IsInvertible d.leftZigzag ∧ IsInvertible d.rightZigzag ∧
      Nonempty ((targetHom F (y := imgU W) (b := imgU V) (targetMap_obj_img F hV _)
        (targetMap_obj_img F hV _)).obj d.ev ≅ d'.ev) := by
  have hE : ∀ {v v' : Fin 6 → Fin 2} (g : img V v ⟶ img V v'),
      ∃ g₀, Nonempty ((targetHom F (targetMap_obj_img F hV v) (targetMap_obj_img F hV v')).obj g₀ ≅
        g) := fun {v v'} g => by
    have := isEquivalence_targetHom (hC := hC) (hC' := hC') hF (targetMap_obj_img F hV v)
      (targetMap_obj_img F hV v')
    exact ⟨_, ⟨Functor.objObjPreimageIso _ g⟩⟩
  obtain ⟨c₁, ⟨a₁⟩⟩ := hE d'.coev
  obtain ⟨e₀, ⟨a₀⟩⟩ := hE d'.ev
  obtain ⟨c₂, ⟨a₂⟩⟩ := hE d'.coev'
  obtain ⟨⟨zl⟩, ⟨zr⟩⟩ :=
    nonempty_zigzag_congr (d := targetBendData F hV ⟨c₁, e₀, c₂⟩) (d' := d') a₁ a₀ a₂
  exact ⟨⟨c₁, e₀, c₂⟩,
    isInvertible_of_targetHom hF (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (hl.of_iso ((nonempty_leftZigzagTargetIso F hV _).some ≪≫ zl).symm),
    isInvertible_of_targetHom hF (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (hr.of_iso ((nonempty_rightZigzagTargetIso F hV _).some ≪≫ zr).symm), ⟨a₀⟩⟩

omit hV

variable {y x m u : LabelBicat hC oneLabel} {y' x' m' u' : LabelBicat hC' oneLabel}

omit hF in
/-- The evaluation of a moved duality reads through the moved pairing. -/
theorem nonempty_moved_ev_iso {V W' : LabelBicat hC' sixLabel}
    (E : (labelMap hC' dropLabel).obj V ⟶ (labelMap hC' dropLabel).obj W')
    (E' : (labelMap hC' dropLabel).obj W' ⟶ (labelMap hC' dropLabel).obj V)
    (w' : TensorObj hC' y' x' m') (d : BendData W') {fy : imgY W' ⟶ y'} {fx : imgX' W' ⟶ x'}
    {ev' : m' ⟶ u'} {ju : u' ⟶ imgU W'}
    (k : d.ev ≅ (TensorObj.tensor (pairYX' W') w').obj (fy, fx) ≫ ev' ≫ ju) :
    Nonempty ((BendData.moved E E' d).ev ≅
      (TensorObj.tensor (pairYX' V) w').obj (move E ![0, 1, 0, 0] ≫ fy, move E ![0, 0, 1, 0] ≫ fx) ≫
        ev' ≫ ju ≫ move E' ![0, 0, 0, 0]) :=
  ⟨Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso k _ ≪≫
      Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _)) ≪≫
    (Bicategory.associator _ _ _).symm ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso
        (moveTensor E (v := ![0, 0, 0, 1, 2, 0]) ![0, 1, 2, 0] (ha := ![0, 1, 0, 0])
          (hb := ![0, 0, 1, 0]) (hc := ![0, 1, 1, 0])).symm _ ≪≫
      TensorObj.interchangeApp (pairYX' V) (pairYX' W') w' _ _ _ _) _⟩

/-- An isomorphism of the images of a moved pairing and of a moved evaluation comes from one. -/
theorem nonempty_iso_of_images {p q n r : LabelBicat hC oneLabel}
    {p' q' n' r' : LabelBicat hC' oneLabel} (P : TensorObj hC p q n) (P' : TensorObj hC' p' q' n')
    (w : TensorObj hC y x m) (w' : TensorObj hC' y' x' m')
    (hP : (targetMap hC hC' F twoLabel).obj P.pair = P'.pair)
    (hw : (targetMap hC hC' F twoLabel).obj w.pair = w'.pair)
    (hp : (targetMap hC hC' F oneLabel).obj p = p') (hq : (targetMap hC hC' F oneLabel).obj q = q')
    (hn : (targetMap hC hC' F oneLabel).obj n = n') (hr : (targetMap hC hC' F oneLabel).obj r = r')
    (hy : (targetMap hC hC' F oneLabel).obj y = y') (hx : (targetMap hC hC' F oneLabel).obj x = x')
    (hm : (targetMap hC hC' F oneLabel).obj m = m') (hu : (targetMap hC hC' F oneLabel).obj u = u')
    {d : n ⟶ r} {f : p ⟶ y} {g : q ⟶ x} {ev : m ⟶ u} {j : u ⟶ r} {d' : n' ⟶ r'} {f' : p' ⟶ y'}
    {g' : q' ⟶ x'} {ev' : m' ⟶ u'} {j' : u' ⟶ r'} (hd : (targetHom F hn hr).obj d ≅ d')
    (hd' : d' ≅ (TensorObj.tensor P' w').obj (f', g') ≫ ev' ≫ j')
    (hf : (targetHom F hp hy).obj f ≅ f') (hg : (targetHom F hq hx).obj g ≅ g')
    (hev : (targetHom F hm hu).obj ev ≅ ev') (hj : (targetHom F hu hr).obj j ≅ j') :
    Nonempty (d ≅ (TensorObj.tensor P w).obj (f, g) ≫ ev ≫ j) := by
  have := isEquivalence_targetHom (hC := hC) (hC' := hC') hF hn hr
  let T := tensorTargetIso F P w P' w' hP hw hp hq hn hy hx hm
  exact ⟨(targetHom F hn hr).preimageIso
    (hd ≪≫ hd' ≪≫
      Bicategory.whiskerRightIso
        (TensorObj.tensorConstCongr hf.symm hg.symm ≪≫ (prodCompApp T f g).symm) _ ≪≫
      Bicategory.whiskerLeftIso _
        (Bicategory.whiskerRightIso hev.symm _ ≪≫ Bicategory.whiskerLeftIso _ hj.symm ≪≫
          ((targetHomCompNat F hm hu hr).app (ev, j)).symm) ≪≫
      ((targetHomCompNat F hn hm hr).app ((TensorObj.tensor P w).obj (f, g), ev ≫ j)).symm)⟩

/-- **A pairing whose image is an evaluation is an evaluation.** -/
theorem isEvaluation_of_targetHom (w : TensorObj hC y x m) (w' : TensorObj hC' y' x' m')
    (hw : (targetMap hC hC' F twoLabel).obj w.pair = w'.pair)
    (hy : (targetMap hC hC' F oneLabel).obj y = y') (hx : (targetMap hC hC' F oneLabel).obj x = x')
    (hm : (targetMap hC hC' F oneLabel).obj m = m') (hu : (targetMap hC hC' F oneLabel).obj u = u')
    {ev : m ⟶ u} {ev' : m' ⟶ u'} (i₀ : (targetHom F hm hu).obj ev ≅ ev')
    (h : IsEvaluation w' ev') : IsEvaluation w ev := by
  obtain ⟨W', d, fy, fx, ju, hl, hr, hfy, hfx, hju, ⟨k⟩⟩ := h
  obtain ⟨W, E₆, hE₆⟩ := exists_targetMap_invertible (hC := hC) hF W'
  generalize hV : (targetMap hC hC' F sixLabel).obj W = V at E₆ hE₆
  let E : (labelMap hC' dropLabel).obj V ⟶ (labelMap hC' dropLabel).obj W' :=
    (labelHom hC' dropLabel rfl rfl).obj E₆
  obtain ⟨E', ⟨i⟩, ⟨j⟩⟩ :=
    (isInvertible_labelHom _ rfl rfl hE₆ : IsInvertible E)
  obtain ⟨hl', hr'⟩ := isInvertible_moved d i j hl hr
  let d' := BendData.moved E E' d
  let fy' : imgY V ⟶ y' := move E ![0, 1, 0, 0] ≫ fy
  let fx' : imgX' V ⟶ x' := move E ![0, 0, 1, 0] ≫ fx
  let ju' : u' ⟶ imgU V := ju ≫ move E' ![0, 0, 0, 0]
  obtain ⟨hev⟩ := nonempty_moved_ev_iso (y' := y') (x' := x') (u' := u') E E' w' d k
  have hI := targetMap_obj_img F hV
  have hE : ∀ {k : SegalGamma} {p q : LabelBicat hC k} {a b : LabelBicat hC' k}
      (hp : (targetMap hC hC' F k).obj p = a) (hq : (targetMap hC hC' F k).obj q = b) (g : a ⟶ b),
      ∃ g₀, Nonempty ((targetHom F hp hq).obj g₀ ≅ g) := fun hp hq g => by
    have := isEquivalence_targetHom (hC := hC) (hC' := hC') hF hp hq
    exact ⟨_, ⟨(targetHom F hp hq).objObjPreimageIso g⟩⟩
  obtain ⟨d₀, hl₀, hr₀, ⟨a₀⟩⟩ := exists_bendData_of_images hF hV d' hl' hr'
  obtain ⟨fy₀, ⟨by₀⟩⟩ := hE (p := imgY W) (a := imgY V) (hI _) hy fy'
  obtain ⟨fx₀, ⟨bx₀⟩⟩ := hE (p := imgX' W) (a := imgX' V) (hI _) hx fx'
  obtain ⟨ju₀, ⟨bu₀⟩⟩ := hE (q := imgU W) (b := imgU V) hu (hI _) ju'
  refine ⟨W, d₀, fy₀, fx₀, ju₀, hl₀, hr₀,
    isInvertible_of_targetHom (x := imgY W) (a := imgY V) hF (hI _) hy
      (((isInvertible_move i j _).comp hfy).of_iso by₀.symm),
    isInvertible_of_targetHom (x := imgX' W) (a := imgX' V) hF (hI _) hx
      (((isInvertible_move i j _).comp hfx).of_iso bx₀.symm),
    isInvertible_of_targetHom (y := imgU W) (b := imgU V) hF hu (hI _)
      ((hju.comp (isInvertible_move j.symm i.symm _)).of_iso bu₀.symm), ⟨?_⟩⟩
  exact (nonempty_iso_of_images (p := imgY W) (p' := imgY V) (q := imgX' W) (q' := imgX' V)
    (r := imgU W) (r' := imgU V) hF (pairYX' W) (pairYX' V) w w' (targetMap_obj_ofFun F hV _) hw
    (hI _) (hI _) (hI _) (hI _) hy hx hm hu a₀ hev by₀ bx₀ i₀ bu₀).some

end FusionFieldTheory.Extension
