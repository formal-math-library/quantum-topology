/-
The values on pinned squares of members and on their images under maps of labels.
-/
import Canon.FusionFieldTheory.Proofs.Extension.LabelTriangles
import Canon.FusionFieldTheory.Proofs.Extension.PinnedValues
import Canon.FusionFieldTheory.Proofs.Extension.RowValue
import Canon.FusionFieldTheory.Proofs.Extension.SquareValues

/-!
# Values on the images of pinned squares

Let values be given on the rows of a pinned square of members, with transports along its columns.
Under a map of labels they give values and transports of the image square. So two different
arrows pass across the image exactly when they pass between the images of the values read at the
upper boundaries, and these agree along the image when its member is degenerate up to components.
For squares of pairs the images are the components of the values.

## Main results

* `FusionFieldTheory.Extension.RowMembers.LabelMap.hasSquareTwoCells_iff`: **two different
  arrows across the image**.
* `FusionFieldTheory.Extension.RowMembers.LabelMap.value_square`: values on degenerate images.
* `FusionFieldTheory.Extension.RowMembers.LabelMap.hasSquareTwoCells_iff_fstValue`,
  `sndValue_square`: at the components of a pair.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension.RowMembers.LabelMap

variable {Z : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {hF : Canon.IsInjectivelyFibrant Z} {F : Local.Diagram 1} {φ : forgetLast ⋙ F ⟶ Z}
  {D₂ : RowMembers φ 2} {D₁ : RowMembers φ 1}
  {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z}
  {h₂ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 2 (cellIndex 0 0))}
  {h₁ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ Z.obj (Local.Index.mk 1 (cellIndex 0 0))}
  {u : levelPoint (pinned (labelCells Z 2)) 0}
  {hW : IsStrictBoundary φ W 2 h₂} {hu : imageAt (pinnedι _) u = headValue h₂ 0}

section Image

variable {g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)} (L : LabelMap g D₂ D₁)
  {e x y : LabelBicat hZ twoLabel} {e' x' y' : LabelBicat hZ oneLabel}
  (he : (labelMap hZ g).obj e = e') (hx : (labelMap hZ g).obj x = x')
  (hy : (labelMap hZ g).obj y = y') {z : (D₂.Pins 1 1) _⦋0⦌} {R R' : x ⟶ y}
  (hR : edgeSource (pinned (labelCells Z 2) _⦋1⦌)
    ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = R.edge)
  (hR' : edgeTarget (pinned (labelCells Z 2) _⦋1⦌)
    ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = R'.edge)
  {P P' : e ⟶ x} {Q Q' : e ⟶ y} {V : P ≫ R ⟶ Q} {V' : P' ≫ R' ⟶ Q'} {ω : P ≅ P'} {η : Q ≅ Q'}

/-- The lower and upper rows of an image are the images of the rows. -/
theorem edge_rows :
    edgeSource (pinned (labelCells Z 1) _⦋1⦌) ((pullback.fst _ _ : D₁.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((L.pins 1 1).app (op ⦋0⦌) z)) = labelPin g (edgeSource (pinned (labelCells Z 2) _⦋1⦌)
      ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) ∧
    edgeTarget (pinned (labelCells Z 1) _⦋1⦌) ((pullback.fst _ _ : D₁.Pins 1 1 ⟶ _).app (op ⦋0⦌)
        ((L.pins 1 1).app (op ⦋0⦌) z)) = labelPin g (edgeTarget (pinned (labelCells Z 2) _⦋1⦌)
      ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) :=
  ⟨(congrArg (edgeSource _) (L.fst_pins_app z)).trans (edgeSource_map _ _),
    (congrArg (edgeTarget _) (L.fst_pins_app z)).trans (edgeTarget_map _ _)⟩

/-- The rows of an image lie over the images of the curves. -/
theorem squareRow_curve (j : Fin 2) :
    labelCut g ((D₂.squareRow j ≫ D₂.curve 1).app (op ⦋0⦌) z) =
      (D₁.squareRow j ≫ D₁.curve 1).app (op ⦋0⦌) ((L.pins 1 1).app (op ⦋0⦌) z) :=
  (L.curve_pins_app ((D₂.squareRow j).app (op ⦋0⦌) z)).symm.trans
    (congrArg ((D₁.curve 1).app (op ⦋0⦌))
      (congrArg (fun k : D₂.Pins 1 1 ⟶ D₁.Pins 1 0 ↦ k.app (op ⦋0⦌) z) (L.pins_pinMap _ _)))

/-- The columns of an image are the images of the columns. -/
theorem squareColumn_pins (v : Fin 2) :
    (L.pins 0 1).app (op ⦋0⦌) ((D₂.squareColumn v).app (op ⦋0⦌) z) =
      (D₁.squareColumn v).app (op ⦋0⦌) ((L.pins 1 1).app (op ⦋0⦌) z) :=
  congrArg (fun k : D₂.Pins 1 1 ⟶ D₁.Pins 0 1 ↦ k.app (op ⦋0⦌) z) (L.pins_pinMap _ _)

variable (hW₁ : IsStrictBoundary φ W 1 h₁)
  (hu₁ : imageAt (pinnedι _) (labelPin g u) = headValue h₁ 0)
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)
  (hV : IsRowValue W u ((D₂.squareRow 0 ≫ D₂.curve 1).app (op ⦋0⦌) z) V)
  (hV' : IsRowValue W u ((D₂.squareRow 1 ≫ D₂.curve 1).app (op ⦋0⦌) z) V')
  (hω : D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 0).app (op ⦋0⦌) z) ω)
  (hη : D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 1).app (op ⦋0⦌) z) η)

include hV hV' hω hη in
/-- **Two different arrows across the image** of a pinned square pass between the images of the
values on its rows, read at the upper boundaries. -/
theorem hasSquareTwoCells_iff :
    D₁.HasSquareTwoCells (hA := hA) hW₁ hu₁ hF hs ht ((L.pins 1 1).app (op ⦋0⦌) z) e' ↔
      HasTwoCells hA hs ht ((labelHom hZ g he hx).map ω.inv ▷ (labelHom hZ g hx hy).obj R ≫
          ((labelHomCompNat hZ g he hx hy).inv.app (P, R) ≫ (labelHom hZ g he hy).map V) ≫
          (labelHom hZ g he hy).map η.hom)
        ((labelHom hZ g he hx).obj P' ◁ (labelHom hZ g hx hy).map
            (HoPoint.edgeHom (p := R.point) (q := R'.point) _ hR hR' : R ⟶ R') ≫
          (labelHomCompNat hZ g he hx hy).inv.app (P', R') ≫
            (labelHom hZ g he hy).map V') := by
  obtain ⟨hS, hT, e⟩ := labelHom_map_edgeHom g hx hy _ hR hR'
  have hlo := hV.map_label g he hx hy
  have hup := hV'.map_label g he hx hy
  have hω' := hω.map_label L hW₁ hu₁ he hx
  have hη' := hη.map_label L hW₁ hu₁ he hy
  rw [L.squareRow_curve] at hlo hup
  rw [L.squareColumn_pins] at hω' hη'
  rw [D₁.hasSquareTwoCells_iff hW₁ hu₁ hF hs ht ⟨x', y', (labelHom hZ g hx hy).obj R,
    (labelHom hZ g hx hy).obj R',
    L.edge_rows.1.trans ((congrArg (labelPin g) hR).trans (edge_labelHom hZ g hx hy R).symm),
    L.edge_rows.2.trans ((congrArg (labelPin g) hR').trans (edge_labelHom hZ g hx hy R').symm),
    _, _, _, _, _, _, hlo, hup, _, _, hω', hη'⟩, e]
  refine Iff.of_eq (congrArg₂ (HasTwoCells hA hs ht) rfl ?_)
  refine congrArg (fun k ↦ _ ◁ k ≫ _) (HoPoint.arrow_injective ?_)
  exact (HoPoint.arrow_edgeHom _ _ _).trans ((congrArg HoArrow.ofEdge (L.fst_pins_app z)).trans
    (HoPoint.arrow_edgeHom _ _ _).symm)

include hW₁ hu₁ hV hV' hω hη in
/-- **Values on a degenerate image** agree along it. -/
theorem value_square (d : (D₁.members.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
    (hd : SSet.π₀.mk ((L.app 1 1).app (op ⦋0⦌)
        ((pullback.snd _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) = SSet.π₀.mk
      ((D₁.members.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d)) :
    (labelHom hZ g he hx).map ω.inv ▷ (labelHom hZ g hx hy).obj R ≫
        ((labelHomCompNat hZ g he hx hy).inv.app (P, R) ≫ (labelHom hZ g he hy).map V) ≫
        (labelHom hZ g he hy).map η.hom =
      (labelHom hZ g he hx).obj P' ◁ (labelHom hZ g hx hy).map
          (HoPoint.edgeHom (p := R.point) (q := R'.point) _ hR hR' : R ⟶ R') ≫
        (labelHomCompNat hZ g he hx hy).inv.app (P', R') ≫ (labelHom hZ g he hy).map V' := by
  obtain ⟨hS, hT, e⟩ := labelHom_map_edgeHom g hx hy _ hR hR'
  have hlo := hV.map_label g he hx hy
  have hup := hV'.map_label g he hx hy
  have hω' := hω.map_label L hW₁ hu₁ he hx
  have hη' := hη.map_label L hW₁ hu₁ he hy
  rw [L.squareRow_curve] at hlo hup
  rw [L.squareColumn_pins] at hω' hη'
  have hv := D₁.value_square hW₁ hu₁ hZ hF _ d ((congrArg SSet.π₀.mk (L.snd_pins_app z)).trans hd)
    (L.edge_rows.1.trans ((congrArg (labelPin g) hR).trans (edge_labelHom hZ g hx hy R).symm))
    (L.edge_rows.2.trans ((congrArg (labelPin g) hR').trans (edge_labelHom hZ g hx hy R').symm))
    hlo hup hω' hη'
  refine ((Bicategory.whiskerRightIso ((labelHom hZ g he hx).mapIso ω)
    ((labelHom hZ g hx hy).obj R)).inv_comp_eq.2 hv).trans ?_
  refine congrArg (fun k ↦ _ ◁ k ≫ _) (Eq.trans ?_ e.symm)
  refine HoPoint.arrow_injective ((HoPoint.arrow_edgeHom _ _ _).trans ?_)
  exact (congrArg HoArrow.ofEdge (L.fst_pins_app z)).trans (HoPoint.arrow_edgeHom _ _ _).symm

end Image

section Pair

variable {e p q T : LabelBicat hZ oneLabel} {ue : TensorObj hZ e e e} {wP : TensorObj hZ p q T}
  {z : (D₂.Pins 1 1) _⦋0⦌} {θ θ' : wP.pair ⟶ wP.pair}
  (hθ : edgeSource (pinned (labelCells Z 2) _⦋1⦌)
    ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = θ.edge)
  (hθ' : edgeTarget (pinned (labelCells Z 2) _⦋1⦌)
    ((pullback.fst _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = θ'.edge)
  {P P' Q Q' : ue.pair ⟶ wP.pair} {V : P ≫ θ ⟶ Q} {V' : P' ≫ θ' ⟶ Q'} {ω : P ≅ P'} {η : Q ≅ Q'}
  (hW₁ : IsStrictBoundary φ W 1 h₁)
  (hV : IsRowValue W u ((D₂.squareRow 0 ≫ D₂.curve 1).app (op ⦋0⦌) z) V)
  (hV' : IsRowValue W u ((D₂.squareRow 1 ≫ D₂.curve 1).app (op ⦋0⦌) z) V')
  (hω : D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 0).app (op ⦋0⦌) z) ω)
  (hη : D₂.IsTransport hW hu hZ hF ((D₂.squareColumn 1).app (op ⦋0⦌) z) η)

/-- The first component of the lower value read at the upper boundaries and moved. -/
theorem fstValue_moved (ν : Q' ⟶ P') :
    fstValue ue wP P' (ω.inv ▷ θ ≫ V ≫ η.hom ≫ ν) =
      ((labelHom hZ fstLabel ue.fst_eq wP.fst_eq).map ω.inv ▷
          (labelHom hZ fstLabel wP.fst_eq wP.fst_eq).obj θ ≫
        ((labelHomCompNat hZ fstLabel ue.fst_eq wP.fst_eq wP.fst_eq).inv.app (P, θ) ≫
          (labelHom hZ fstLabel ue.fst_eq wP.fst_eq).map V) ≫
        (labelHom hZ fstLabel ue.fst_eq wP.fst_eq).map η.hom) ≫
      (labelHom hZ fstLabel ue.fst_eq wP.fst_eq).map ν := by
  refine (labelTriangle_conj _ _ _ θ ω.inv V (η.hom ≫ ν)).trans ?_
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The second component of the lower value read at the upper boundaries and moved. -/
theorem sndValue_moved (ν : Q' ⟶ P') :
    sndValue ue wP P' (ω.inv ▷ θ ≫ V ≫ η.hom ≫ ν) =
      ((labelHom hZ sndLabel ue.snd_eq wP.snd_eq).map ω.inv ▷
          (labelHom hZ sndLabel wP.snd_eq wP.snd_eq).obj θ ≫
        ((labelHomCompNat hZ sndLabel ue.snd_eq wP.snd_eq wP.snd_eq).inv.app (P, θ) ≫
          (labelHom hZ sndLabel ue.snd_eq wP.snd_eq).map V) ≫
        (labelHom hZ sndLabel ue.snd_eq wP.snd_eq).map η.hom) ≫
      (labelHom hZ sndLabel ue.snd_eq wP.snd_eq).map ν := by
  refine (labelTriangle_conj _ _ _ θ ω.inv V (η.hom ≫ ν)).trans ?_
  simp only [Functor.map_comp, Category.assoc]
  rfl

variable {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z}
  (hs : i ≫ s = 𝟙 _) (ht : i ≫ t = 𝟙 _)

include hV hV' hω hη in
/-- **Two different arrows across the first component** pass between the first components of the
values read at one boundary of the pair. -/
theorem hasSquareTwoCells_iff_fstValue (L : LabelMap fstLabel D₂ D₁)
    (hu₁ : imageAt (pinnedι _) (labelPin fstLabel u) = headValue h₁ 0) (ν : Q' ≅ P') :
    D₁.HasSquareTwoCells (hA := hA) hW₁ hu₁ hF hs ht ((L.pins 1 1).app (op ⦋0⦌) z) e ↔
      HasTwoCells hA hs ht (fstValue ue wP P' (ω.inv ▷ θ ≫ V ≫ η.hom ≫ ν.hom))
        (((TensorObj.pairFun ue wP).obj P').1 ◁ (labelHom hZ fstLabel wP.fst_eq wP.fst_eq).map
            (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ') ≫
          fstValue ue wP P' (V' ≫ ν.hom)) := by
  rw [L.hasSquareTwoCells_iff ue.fst_eq wP.fst_eq wP.fst_eq hθ hθ' hW₁ hu₁ hs ht hV hV' hω hη,
    fstValue_moved, ← hasTwoCells_conj_iff hs ht (Iso.refl _)
      ((labelHom hZ fstLabel ue.fst_eq wP.fst_eq).mapIso ν)]
  simp [fstValue]
  refine Iff.of_eq (congrArg (HasTwoCells hA hs ht _) (congrArg (_ ≫ ·) ?_))
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)

include hV hV' hω hη hW₁ in
/-- **The second components agree along a square** whose second component is degenerate. -/
theorem sndValue_square (L : LabelMap sndLabel D₂ D₁)
    (hu₁ : imageAt (pinnedι _) (labelPin sndLabel u) = headValue h₁ 0) (ν : Q' ≅ P')
    (d : (D₁.members.obj (Local.Index.mk 1 (cellIndex 1 0))) _⦋0⦌)
    (hd : SSet.π₀.mk ((L.app 1 1).app (op ⦋0⦌)
        ((pullback.snd _ _ : D₂.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) = SSet.π₀.mk
      ((D₁.members.map (cellMap 1 (𝟙 ⦋1⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))).app (op ⦋0⦌) d)) :
    sndValue ue wP P' (ω.inv ▷ θ ≫ V ≫ η.hom ≫ ν.hom) =
      ((TensorObj.pairFun ue wP).obj P').2 ◁ (labelHom hZ sndLabel wP.snd_eq wP.snd_eq).map
          (HoPoint.edgeHom (p := θ.point) (q := θ'.point) _ hθ hθ' : θ ⟶ θ') ≫
        sndValue ue wP P' (V' ≫ ν.hom) := by
  rw [sndValue_moved,
    L.value_square ue.snd_eq wP.snd_eq wP.snd_eq hθ hθ' hW₁ hu₁ hV hV' hω hη d hd]
  simp [sndValue]
  exact congrArg (_ ≫ ·)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm))

end Pair

end FusionFieldTheory.Extension.RowMembers.LabelMap
