/-
The selection by loops of the halves of a family at the regular boundary of a part.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.PointFamilies
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.FamilyEdge
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.InvertibleEnd
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.LabelEquations
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.MiddleKernel
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.RestrictionClass
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionAtEnds
import Canon.FusionFieldTheory.Proofs.Extension.SectionTranspose
import Canon.FusionFieldTheory.Proofs.Powers.KernelRealisers

/-!
# The selection by loops at the regular boundary of a part

Let a family of maps of the cut circle into the model of a part be collapsed in the power by its
parameters, and let loops of parameters have classes at the middle corner that differ for
different elements of a group. In the frame of invertible ends, the middle of the halves is then
a family of 1-morphisms between labels of the part whose restrictions along the loops are
2-morphisms composing as the group and isomorphic only for equal elements. Descent along the
labels gives automorphisms of the composite of the two bimodule functors of the halves for which
constant cells over a label restricted along a loop select the composite of the halves exactly
when a non-zero transformation from the label is fixed.

## Main results

* `FusionFieldTheory.exists_separatedFamily`: **the separated family of the halves.**
* `FusionFieldTheory.exists_selectionCore`: **the selection by loops.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed
open MonoidalCategory (tensorRight)
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation objMap homSpace pathUple)
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DualLink (IsComponentInclusion)
open CobordismLow.Local (model)
open CobordismLow.Slices (directionSimplices circleVertex capColour)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex pointIndex)
open FusionFieldTheory.CircleValue (joinCurves collapsedCurves familyAt pointAt headRestrict
  tailRestrict pointFrom unitVertices cylinderStart cylinderStop cylinderProj)
open FusionFieldTheory.Extension (targetMap modelMap labelEdge partPoint IsRowValue cutsAt
  targetPin truncationPowerUnit targetCellsMap forgetColour familyHom HasTwoCells)
open FusionFieldTheory.Dualizable (arr pt zeroArrow labelReading EdgeClasses
  HasEdgesIn HomTransfer separableEdges)
open FusionFieldTheory.TwoDim
open FusionFieldTheory.Powers
open TensorCat hiding IsInvertible
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

section Bicat

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  {B'' : Type u₃} [Bicategory.{w₃, v₃} B'']

/-- Where the factors of a composite have the images of constants, so has the composite. -/
theorem exists_iso_map_map_of_factor (Φ : B ⥤ᵖ B') (T : B' ⥤ᵖ B'') {a b x y : B}
    {P : Φ.obj a ⟶ Φ.obj a} {p : a ⟶ a} (iP : T.map P ≅ T.map (Φ.map p))
    {Q R : Φ.obj a ⟶ Φ.obj b} (w : P ≫ R ≅ Q) {q₀ : a ⟶ x} {q₁ : y ⟶ b}
    {X : Φ.obj x ⟶ Φ.obj y} (iR : R ≅ Φ.map q₀ ≫ X ≫ Φ.map q₁) {m : x ⟶ y}
    (iX : T.map X ≅ T.map (Φ.map m)) :
    ∃ n : a ⟶ b, Nonempty (T.map Q ≅ T.map (Φ.map n)) := by
  obtain ⟨c₁⟩ := Extension.nonempty_iso_map_map_comp Φ T (g := q₁) iX (Iso.refl _)
  obtain ⟨c₂⟩ := Extension.nonempty_iso_map_map_comp Φ T (f := q₀) (Iso.refl _) c₁
  obtain ⟨c₃⟩ := Extension.nonempty_iso_map_map_comp Φ T iP (T.map₂Iso iR ≪≫ c₂)
  exact ⟨p ≫ q₀ ≫ m ≫ q₁, ⟨T.map₂Iso w.symm ≪≫ c₃⟩⟩

end Bicat

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {hA₂ : IsSymmetricMonoidalComplete (A ⋙ truncation 2 1)}
  {F₀ : Set (EdgeClasses A)} (hF₀ : F₀ ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn F₀ m K z)
  (hD : IsSymmetricMonoidalComplete D) (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {S : SSet.{0}}
  {hMS : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
  {hM : IsSymmetricMonoidalComplete
    (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))}
  {hMA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows D) ⋙ ihom circle))}

section Units

/-- The image in a power by parameters of the constants. -/
abbrev constImage (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)) {S : SSet.{0}}
    (hMS : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))) :=
  targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
    (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel

/-- The restriction along a map of parameters. -/
abbrev restrictImage (hMS : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S)))
    (hM : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle))) (f : circle ⟶ S) :=
  targetMap hMS hM (Functor.curry.map
    (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre f))) oneLabel

/-- A 1-morphism of the power with the edge of a family of 1-morphisms. -/
abbrev HasFamilyEdge (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    (hMS : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))) {x y : (D.obj oneLabel).Obj}
    (w : S ⟶ ((D.obj oneLabel).homSpace x y).core)
    (X : (constImage hC hMS).obj (partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) x)
      ⟶
      (constImage hC hMS).obj
        (partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) y)) : Prop :=
  X.edge = mapPoint (targetCellsMap (truncationPowerUnit S D))
    (labelEdge ((powerTarget S).obj D)
      (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) x y) (Canon.ihomVertex w) :
        ((((powerTarget S).obj D).obj oneLabel).homSpace (constObj S x) (constObj S y)).Obj))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
include hι hD in
/-- **The separated family of the halves.** Where the restriction of the edge of the boundary is
an image of a constant only along the loop of the identity, the middle of the halves, moved between
constant ends, is a family whose loops are 2-morphisms composing as `G`, isomorphic only for equal
elements. -/
theorem exists_separatedFamily (hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        ((toModelReading hN (labelReading P hA₂)).pt (FinTensorCat.vect k)))
    {xa xb : (D.obj oneLabel).Obj}
    [SSet.KanComplex ((homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice _⦋0⦌)]
    {q₀ : a ⟶ partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) xa}
    {q₁ : partPoint hC (Local.isSymmetricMonoidalComplete_curry_model hC) xb ⟶ b}
    (hq₀ : IsInvertible q₀) (hq₁ : IsInvertible q₁)
    {s : S _⦋0⦌} {G : Type} [Group G] (f : G → (circle ⟶ S))
    (hfl : ∀ g i, intervalVertex i ≫ circleProj ≫ f g = SSet.const s)
    (hmul : ∀ g h, HoArrow.IsComposite (pathArrow (circleProj ≫ f g))
      (pathArrow (circleProj ≫ f h)) (pathArrow (circleProj ≫ f (g * h))))
    {P₁ : (constImage hC hMS).obj a ⟶ (constImage hC hMS).obj a} (hP₁ : IsInvertible P₁)
    {Q₁ R₀ : (constImage hC hMS).obj a ⟶ (constImage hC hMS).obj b} (w₁ : P₁ ≫ R₀ ≅ Q₁)
    (hM : IsSymmetricMonoidalComplete
      (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom circle)))
    (hkerQ : ∀ γ, (∃ n : a ⟶ b, Nonempty ((restrictImage hMS hM (f γ)).map Q₁ ≅
        (restrictImage hMS hM (f γ)).map ((constImage hC hMS).map n))) →
      (∃ n : a ⟶ b, Nonempty ((restrictImage hMS hM (f 1)).map Q₁ ≅
        (restrictImage hMS hM (f 1)).map ((constImage hC hMS).map n))) → γ = 1) :
    ∃ (w' : S ⟶ ((D.obj oneLabel).homSpace xa xb).core) (X : _ ⟶ _)
      (am' : G → (homSpace (n := 0 + 1) (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb)
        (objMap (familyArrowValue s)
          (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb) (Canon.ihomVertex w')))
        (objMap (familyArrowValue s)
          (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
            (Canon.ihomVertex w')))).Obj),
      HasFamilyEdge hC hMS w' X ∧
      Nonempty (R₀ ≅ (constImage hC hMS).map q₀ ≫ X ≫ (constImage hC hMS).map q₁) ∧
      (∀ γ, zeroArrow (am' γ) =
        (pathSpaceArrow (L := (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice _⦋0⦌)
          ((pathUple (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb)).objZero
            (objMap (restrictArrows (n := 0) xa xb) (objMap (restrictFamily (f γ))
              (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
                (Canon.ihomVertex w')))))).map
          (constMap (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice)) ∧
      (∀ γ δ, Nonempty
        (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb) (am' γ) ≫
          arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb)
            (am' δ) ≅
        arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb)
          (am' (γ * δ)))) ∧
      Nonempty
        (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb) (am' 1) ≅
        𝟙 (pt (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb)
          (objMap (familyArrowValue s)
            (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
              (Canon.ihomVertex w'))))) ∧
      ∀ γ δ, Nonempty
        (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb) (am' γ) ≅
        arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb) (am' δ)) →
          γ = δ := by
  let Φ := constImage (S := S) hC hMS
  obtain ⟨d₀, ⟨i₀⟩, ⟨j₀⟩⟩ := hq₀
  obtain ⟨d₁, ⟨i₁⟩, ⟨j₁⟩⟩ := hq₁
  obtain ⟨w', X, hX, ⟨iX⟩⟩ := Extension.exists_familyEdge (hMS := hMS) hD hC
    (Φ.map d₀ ≫ R₀ ≫ Φ.map d₁)
  let iR : R₀ ≅ Φ.map q₀ ≫ X ≫ Φ.map q₁ := Iso.refl _ ≪⊗≫
    Bicategory.whiskerRightIso ((Φ.mapId a).symm ≪≫ Φ.map₂Iso i₀ ≪≫ Φ.mapComp q₀ d₀) R₀ ≪⊗≫
    Bicategory.whiskerLeftIso ((Φ.map q₀ ≫ Φ.map d₀) ≫ R₀)
      ((Φ.mapId b).symm ≪≫ Φ.map₂Iso j₁.symm ≪≫ Φ.mapComp d₁ q₁) ≪⊗≫
    Bicategory.whiskerLeftIso (Φ.map q₀) (Bicategory.whiskerRightIso iX (Φ.map q₁))
  have hconst : ∀ γ (e : (homSpace (n := 0 + 1) (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb)
        (objMap (familyArrowValue s)
          (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb) (Canon.ihomVertex w')))
        (objMap (familyArrowValue s)
          (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
            (Canon.ihomVertex w')))).Obj),
      zeroArrow e =
        (pathSpaceArrow (L := (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice _⦋0⦌)
          ((pathUple (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb)).objZero
            (objMap (restrictArrows (n := 0) xa xb) (objMap (restrictFamily (f γ))
              (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
                (Canon.ihomVertex w')))))).map
          (constMap (homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice) →
      Nonempty (arr (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb) e ≅
        𝟙 (pt (n := 0) (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb)
          (objMap (familyArrowValue s)
            (objMap (powerHomSpace (n := 0 + 2) S (D.obj oneLabel) xa xb)
              (Canon.ihomVertex w'))))) → ∃ n : a ⟶ b, Nonempty
                ((restrictImage hMS hM (f γ)).map Q₁ ≅
          (restrictImage hMS hM (f γ)).map (Φ.map n)) := by
    intro γ e he hone
    obtain ⟨m, ⟨im⟩⟩ :=
      (Extension.exists_iso_restrict_of_class_eq hD hC (hM := hM) hX (f γ) (hfl γ) he).1 hone
    obtain ⟨p, ⟨ip⟩⟩ :=
      Extension.exists_iso_restrict_of_isInvertible (hMK := hM) hι P hD hC e₀ hP₁ (f γ)
    exact exists_iso_map_map_of_factor Φ (restrictImage hMS hM (f γ)) ip w₁ iR im
  have hX' := hD.2 oneLabel
  with_reducible
    have h₁ := @Extension.exists_familyRealisers 0 (D.obj oneLabel) xa xb _
      hX' S w' s PUnit.{1} _ (fun _ ↦ f 1) (fun _ ↦ hfl 1)
      (fun _ _ ↦ by simpa only [mul_one] using hmul 1 1) (fun _ _ _ ↦ Subsingleton.elim _ _)
  obtain ⟨a₁, ha₁, -, hid₁, -⟩ := h₁
  have hone₁ := hconst 1 (a₁ 1) (ha₁ 1) hid₁
  with_reducible
    have hr := @Extension.exists_familyRealisers_of_kernel 0 (D.obj oneLabel) xa xb _
      hX' S w' s G _ f hfl hmul (fun γ e he hone ↦ hkerQ γ (hconst γ e he hone) hone₁)
  obtain ⟨am', ha', hcomp', hid', hinj'⟩ := hr
  exact ⟨w', X, am', hX, ⟨iR⟩, ha', hcomp', hid', hinj'⟩

end Units


section Core

variable {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
include hF₀ hι hD hC in
/-- **The selection by loops at the regular boundary of a part.** Where loops of parameters are
separated at every lift of the middle, some selected automorphisms of the composite of the two
squares fix a non-zero morphism from a label exactly when the constant cell over the label,
restricted along the loop, selects the composite of the halves. -/
theorem exists_selectionCore
    {pp : (((D ⋙ truncation 2 1).obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
    (s : directionSimplices _⦋0⦌)
    {f₁ : a ⟶ b} {f₂ : b ⟶ a}
    {q₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    -- the family, in the power by its parameters
    {W : joinCurves ⋙ tensorRight S ⟶ onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    (hh : W ≫ headRestrict (model (D ⋙ truncation 2 1)) =
      pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) pp)
    {φt : joinCurves ⟶ model (D ⋙ truncation 2 1)}
    (htl : W ≫ tailRestrict (model (D ⋙ truncation 2 1)) =
      Canon.mapSpace.proj joinCurves S ≫ φt)
    {WS : joinIndex ⋙ collapsedCurves ⟶
      onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom S)}
    {HS : joinCurves ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶
      onLevels shiftLevels ⋙ (model (D ⋙ truncation 2 1) ⋙ ihom S)}
    (hHS₀ : cylinderStart joinCurves ≫ HS = familyHom W (𝟙 S))
    (hHS₁ : cylinderStop joinCurves ≫ HS = Functor.whiskerLeft joinIndex CircleValue.collapse ≫ WS)
    (hHSh : HS ≫ headRestrict (model (D ⋙ truncation 2 1) ⋙ ihom S) =
      pointFrom _ ≫ unitVertices (D ⋙ truncation 2 1) pp ≫
        constPower (onLevels colLevels ⋙ model (D ⋙ truncation 2 1)) S)
    (hHSt : HS ≫ tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom S) =
      cylinderProj joinCurves ≫ familyHom W (𝟙 S) ≫
        tailRestrict (model (D ⋙ truncation 2 1) ⋙ ihom S))
    (s₀ : S _⦋0⦌)
    -- the halves at the member
    {E : FinTensorCat.{0, 0, 1} k} {xR : FinTensorCat.{0, 0, 1} k → LabelBicat hN oneLabel}
    (eR : ∀ B, Bicategory.Equivalence ((toModelReading hN (labelReading P hA₂)).pt B) (xR B))
    (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        (xR (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b) (xR E))
    {c cm : FinBimodCat k (FinTensorCat.vect k) E}
    {ev : FinBimodCat k E (FinTensorCat.vect k)}
    (j₁ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
        (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
      (e₀.hom ≫ ((toModelReading hN (labelReading P hA₂)).conj eR).one c) ≫ e₁.inv)
    (j₂ : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
        (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₂ ≅
      e₁.hom ≫ ((toModelReading hN (labelReading P hA₂)).conj eR).one ev ≫ e₀.inv)
    (adj' : Bicategory.Adjunction (((toModelReading hN (labelReading P hA₂)).conj eR).one ev)
      (((toModelReading hN (labelReading P hA₂)).conj eR).one c))
    {X₀ : xR (FinTensorCat.vect k) ⟶ xR E}
    {K : ((toModelReading hN (labelReading P hA₂)).conj eR).one c ⟶ X₀}
    {ev₀ : X₀ ≫ ((toModelReading hN (labelReading P hA₂)).conj eR).one ev ⟶ 𝟙 _}
    (iR : X₀ ≅ ((toModelReading hN (labelReading P hA₂)).conj eR).one cm)
    {u₁ : c ⟶ cm} {u₂ : cm ⟶ c}
    (hu₁ : ((toModelReading hN (labelReading P hA₂)).conj eR).two u₁ = K ≫ iR.hom)
    (hu₂ : ((toModelReading hN (labelReading P hA₂)).conj eR).two u₂ ▷
        ((toModelReading hN (labelReading P hA₂)).conj eR).one ev ≫ adj'.counit =
      iR.inv ▷ ((toModelReading hN (labelReading P hA₂)).conj eR).one ev ≫ ev₀)
    (hhalves : ∀ {Fa : a ⟶ a} {F₁ R₁ : a ⟶ b} (w : Fa ≫ R₁ ≅ F₁) {cf : f₁ ⟶ R₁}
        {cg : R₁ ≫ f₂ ⟶ 𝟙 a},
        IsRowValue (WS ≫ Functor.whiskerLeft (onLevels shiftLevels)
            (CircleValue.powerAt s₀ (model (D ⋙ truncation 2 1)))) q₀
          (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve CircleValue.collapse s))
          (Fa ◁ cf ≫ w.hom) →
        IsRowValue (WS ≫ Functor.whiskerLeft (onLevels shiftLevels)
            (CircleValue.powerAt s₀ (model (D ⋙ truncation 2 1)))) q₀
          (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve CircleValue.collapse s))
          (w.inv ▷ f₂ ≫ (α_ _ _ _).hom ≫ Fa ◁ cg ≫ (ρ_ Fa).hom) →
        ∃ m : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
            (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map R₁ ≅
              (e₀.hom ≫ X₀) ≫ e₁.inv,
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ cf ≫ m.hom =
            j₁.hom ≫ (e₀.hom ◁ K) ▷ e₁.inv ∧
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ cg ≫
              ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
                (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a).hom ≫
              e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
            (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC)
                hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ m j₂).hom ≫
              e₀.hom ◁ (ev₀ ▷ e₀.inv))
    -- the loops, separated at every lift of the middle
    {G : Type} [Group G] (r : G → (circle ⟶ S))
    (hr : (∀ γ, (r γ).app (op ⦋0⦌) circleBase = s₀) ∧
      (∀ γ i, intervalVertex i ≫ circleProj ≫ r γ = SSet.const s₀) ∧
      ∀ γ δ, HoArrow.IsComposite (pathArrow (circleProj ≫ r γ)) (pathArrow (circleProj ≫ r δ))
        (pathArrow (circleProj ≫ r (γ * δ))))
    (hsep : ∀ (T : S ⟶ (pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋1⦌) _⦋0⦌)
        (q : Fin 2 → levelPoint (pinned (labelCells (model (D ⋙ truncation 2 1)) 1)) 0),
      T ≫ ((pinnedι (labelCells (model (D ⋙ truncation 2 1)) 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
          familyAt W 1 (pointAt ((CircleValue.curves.map (CircleValue.corner 1)).app (op ⦋0⦌)
            (((forgetColour Slices.Directions).app _).app (op ⦋0⦌) (circleVertex capColour)))) →
      (∀ v : Fin 2, T ≫ vertexApp (pinned (labelCells (model (D ⋙ truncation 2 1)) 1))
          (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (q v)) →
      ∀ γ δ, (pathArrow ((circleProj ≫ r γ) ≫ T)).map
          (constMap (pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋1⦌)) =
        (pathArrow ((circleProj ≫ r δ) ≫ T)).map
          (constMap (pinned (labelCells (model (D ⋙ truncation 2 1)) 1) _⦋1⦌)) → γ = δ)
    (Sel : (G → (u₁ ≫ u₂ ⟶ u₁ ≫ u₂)) → Prop)
    (hsel : ∀ {B₂ : Type} [Bicategory.{0, 0} B₂] {p : Fin 2 → B₂} (T : HomTransfer ![c, cm] p)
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
                (T.compIso (i := 0) (j := 1) (l := 0) u₁ u₂).hom) ∧ Sel A') :
    ∀ {hMS : IsSymmetricMonoidalComplete
        (Functor.curry.obj (model (D ⋙ truncation 2 1) ⋙ ihom S))}
      (adjF : Bicategory.Adjunction f₂ f₁),
      (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
          (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ adjF.counit =
        (conjugateMapCompIso (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
            (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel) e₀ e₁ j₁ j₂).hom ≫
          e₀.hom ◁ (adj'.counit ▷ e₀.inv ≫ (λ_ e₀.inv).hom) ≫ e₀.unit.inv ≫
            ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).mapId a).inv →
      let ΦS := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model (D ⋙ truncation 2 1)) S)) oneLabel
      ∀ (P₁ : ΦS.obj a ⟶ ΦS.obj a) (Q : ΦS.obj a ⟶ ΦS.obj b), IsInvertible P₁ →
      ∀ (R₀ : ΦS.obj a ⟶ ΦS.obj b) (w : P₁ ≫ R₀ ≅ Q) (u' : ΦS.map f₁ ⟶ R₀)
        (c₂ : R₀ ≫ ΦS.map f₂ ⟶ 𝟙 (ΦS.obj a)) (u'' : R₀ ⟶ ΦS.map f₁),
      u'' = (ΦS.mapAdjunction adjF).homEquiv₂ c₂ ≫ (λ_ (ΦS.map f₁)).hom →
      IsRowValue WS (Extension.targetPin (constPower (model (D ⋙ truncation 2 1)) S) (m := 1) q₀)
        (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve CircleValue.collapse s))
        (Bicategory.whiskerLeft (c := ΦS.obj b) P₁ u' ≫ w.hom) →
      IsRowValue WS (Extension.targetPin (constPower (model (D ⋙ truncation 2 1)) S) (m := 1) q₀)
        (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve CircleValue.collapse s))
        (w.inv ▷ ΦS.map f₂ ≫ (α_ P₁ R₀ (ΦS.map f₂)).hom ≫
          Bicategory.whiskerLeft (c := ΦS.obj a) P₁ c₂ ≫ (ρ_ P₁).hom) →
      ∃ A₀ : G → (u₁ ≫ u₂ ⟶ u₁ ≫ u₂), Sel A₀ ∧
        ∀ (γ : G) (κ : f₁ ⟶ f₁) (l : c ⟶ c),
          (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
              (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map₂ κ ≫ j₁.hom =
            j₁.hom ≫ (e₀.hom ◁ ((toModelReading hN (labelReading P hA₂)).conj eR).two l) ▷ e₁.inv →
          let Tm := targetMap hMS hM (Functor.curry.map
            (Functor.whiskerLeft (model (D ⋙ truncation 2 1)) (pre (r γ)))) oneLabel
          (HasTwoCells hMA (modelPowerHom_comp_eq_id circle (identityArrow_arrowSource D))
              (modelPowerHom_comp_eq_id circle (identityArrow_arrowTarget D))
              (Tm.map₂ (ΦS.map₂ κ)) (Tm.map₂ (u' ≫ u'')) ↔
            ∃ σ : l ⟶ u₁ ≫ u₂, σ ≠ 0 ∧ σ ≫ A₀ γ = σ) := by
  let hMc := Local.isSymmetricMonoidalComplete_curry_model hC
  let Φ := targetMap hMc hN (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel
  let R' := toModelReading hN (labelReading P hA₂)
  -- the labels of the part
  have hE₀ : IsInvertible (e₀.hom ≫ (eR (FinTensorCat.vect k)).inv) :=
    IsInvertible.comp (isInvertible_iff_exists_equivalence.2 ⟨e₀, rfl⟩)
      ⟨(eR _).hom, ⟨(eR _).counit.symm⟩, ⟨(eR _).unit.symm⟩⟩
  have hE₁ : IsInvertible ((eR E).hom ≫ e₁.inv) :=
    IsInvertible.comp (isInvertible_iff_exists_equivalence.2 ⟨eR E, rfl⟩)
      ⟨e₁.hom, ⟨e₁.counit.symm⟩, ⟨e₁.unit.symm⟩⟩
  obtain ⟨xa, xb, hxa, hxb, Q₀, Q₁, Ψ, hQ₀, hQ₁, hfull, hess, hΨ, ⟨χ⟩⟩ :=
    Extension.exists_partLabels P hι hD hC (hM := hMc) hE₀ hE₁
  have : SSet.KanComplex ((homSpace (n := 0 + 2) (D.obj oneLabel) xa xb).zeroSlice _⦋0⦌) :=
    (isCompleteSegalSpace_zeroSlice
      (isCompleteNFoldSegal_homSpace (n := 0 + 2) (hD.2 oneLabel) xa xb)).1.1 0
  obtain ⟨hr, hl, hmul⟩ := hr
  intro hMS adjF hadjF ΦS P₁ Q₂ hP₁ R₀ w u' c₂ u'' hu'' hVf hVg
  -- the family of the halves, separated
  obtain ⟨eA, -⟩ := isInvertible_iff_exists_equivalence.1 hE₀
  let σ₁ := pointAt ((CircleValue.curves.map (CircleValue.corner 1)).app (op ⦋0⦌)
    (((forgetColour Slices.Directions).app _).app (op ⦋0⦌) (circleVertex capColour)))
  obtain ⟨z, hz⟩ := CircleValue.exists_ends_familyAt W hh htl 1 σ₁
  have : SSet.KanComplex ((labelCells (model (D ⋙ truncation 2 1)) 1 _⦋0⦌) _⦋0⦌) :=
    (isSegalSpace_cells_row hMc oneLabel (op ⦋0⦌)).kanComplex_obj (op ⦋0⦌)
  obtain ⟨Ξ, hΞ, hΞv⟩ := exists_pinned_lift
    (Y := labelCells (model (D ⋙ truncation 2 1)) 1) (a := op ⦋1⦌) (b := op ⦋0⦌)
    (familyAt W 1 σ₁) (fun v : Fin 2 ↦ (SSet.const (pinPoint (z v)) : S ⟶ _)) fun v ↦ by
      rw [SSet.const_comp, hz v]
      exact congrArg SSet.const (mapPoint_pinnedι_pinPoint _)
  obtain ⟨w', X, am', hX, ⟨iR'⟩, ha', hcomp', hid', hinj'⟩ := exists_separatedFamily P hι hD hC
    eA hQ₀ hQ₁ r hl hmul hP₁ w hM fun γ ⟨n, hn⟩ ⟨n₁, hn₁⟩ ↦ hsep Ξ _ hΞ hΞv γ 1
      ((Extension.pathArrow_middle_eq_id_of_iso_restrict hC W hHS₀ hHS₁ hHSh hHSt hh htl s hVf
        hΞ hΞv (hl γ) hn).trans
      (Extension.pathArrow_middle_eq_id_of_iso_restrict hC W hHS₀ hHS₁ hHSh hHSt hh htl s hVf
        hΞ hΞv (hl 1) hn₁).symm)
  -- the equations of labels at the parameter
  obtain ⟨P', Q', w₀, -, hf', hg'⟩ := Extension.exists_halves_section
    (CircleValue.constPower_powerAt s₀) hP₁ w u' c₂ hVf hVg
  obtain ⟨m₀, hm₁, hm₂⟩ := hhalves w₀ hf' hg'
  obtain ⟨m, hmu', hmu''⟩ := exists_label_equations Φ e₀ e₁ j₁ j₂ adj' adjF hadjF
    (Extension.transpose_section (CircleValue.constPower_powerAt s₀) adjF c₂ u'' hu'')
    m₀ hm₁ hm₂ iR hu₁ hu₂
  -- the selection
  have hU := Extension.exists_selectionAtEnds P hF₀ hι hD (hMS := hMS) (hMK := hM) (hMA := hMA)
    hE₀ hE₁ hQ₀ hQ₁ hΨ χ s₀ r hr hl hmul ha' hcomp' hid' hinj'
    (j₁ ≪≫ Extension.conjugateEndsIso e₀ e₁ (eR _) (eR _) (R'.one c)) u₁ u₂ hX iR' u' u''
    (m ≪≫ Extension.conjugateEndsIso e₀ e₁ (eR _) (eR _) (R'.one cm))
    ((Extension.comp_conjugateEndsIso_conj_iff R' eR e₀ e₁ j₁ m _ u₁).2 hmu')
    ((Extension.comp_conjugateEndsIso_conj_iff R' eR e₀ e₁ m j₁ _ u₂).2 hmu'')
    Sel hsel
  obtain ⟨A₀, hA₀, hiff⟩ := hU
  exact ⟨A₀, hA₀, fun γ κ l hκ ↦
    hiff γ κ l ((Extension.comp_conjugateEndsIso_conj_iff R' eR e₀ e₁ j₁ j₁ _ l).2 hκ)⟩

end Core

end FusionFieldTheory
