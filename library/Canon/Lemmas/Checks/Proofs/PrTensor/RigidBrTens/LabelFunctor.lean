/-
The pseudofunctor on labels of a map of presented spaces.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.AdjointPairs
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.MarkedComparison
import Canon.BraidedDualizability.BrFusDuals.Proofs.Reading.LabelsOne
import Canon.Lemmas.Checks.Proofs.PrTensor.RigidBrTens.ExactSpans
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.Chain
import Canon.PrTensor.FramedFieldTheory.Proofs.Rigid.Pointed.Basic
import Canon.PrTensor.FramedFieldTheory.Proofs.RigidTens.ArrowClasses
import Canon.PrTensor.Presentation.Proofs.Model4.Cut.SubCells

/-!
# The pseudofunctor on labels of a map of presented spaces

A map `F` from a space presented as a sub-4-category of `BrTens` to one presented as `BrTens` that
carries labels to labels gives a pseudofunctor from the labels of the first space to the homotopy
bicategory of the second, whose values are the images of the same labels.

* `BraidedDualizability.RigidSpace.labelFunctor`: the pseudofunctor.
* `BraidedDualizability.RigidSpace.labelFunctor_map₂_twoMor`: its values at labelled 2-morphisms.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ v u

open CategoryTheory Bicategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor
open Simplicial Opposite HigherCat.Bridge

namespace CategoryTheory.Pseudofunctor

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A pseudofunctor with other names for its values at objects and 1-morphisms. -/
def withNames (H : M ⥤ᵖ B) (P : M ⥤q B) (e : H.toPrefunctor = P) : M ⥤ᵖ B where
  obj := P.obj
  map := P.map
  map₂ {_ _ f g} η := cast (by subst e; rfl : (H.map f ⟶ H.map g) = (P.map f ⟶ P.map g)) (H.map₂ η)
  mapId a := cast (by subst e; rfl : (H.map (𝟙 a) ≅ 𝟙 (H.obj a)) = (P.map (𝟙 a) ≅ 𝟙 (P.obj a)))
    (H.mapId a)
  mapComp f g := cast (by subst e; rfl :
    (H.map (f ≫ g) ≅ H.map f ≫ H.map g) = (P.map (f ≫ g) ≅ P.map f ≫ P.map g)) (H.mapComp f g)
  map₂_id f := by subst e; exact H.map₂_id f
  map₂_comp η θ := by subst e; exact H.map₂_comp η θ
  map₂_whisker_left f _ _ η := by subst e; exact H.map₂_whisker_left f η
  map₂_whisker_right η g := by subst e; exact H.map₂_whisker_right η g
  map₂_associator f g h := by subst e; exact H.map₂_associator f g h
  map₂_left_unitor f := by subst e; exact H.map₂_left_unitor f
  map₂_right_unitor f := by subst e; exact H.map₂_right_unitor f

end CategoryTheory.Pseudofunctor

namespace BraidedDualizability.TransportData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {I : Type u₂}
  (D : TransportData.{w₁, v₁, u₁, w₂, v₂, u₂} B I)

/-- The comparison as a pseudofunctor. -/
def pseudofunctor : D.Index ⥤ᵖ B where
  obj a := D.obj a.val
  map {a b} f := (D.map a b).obj f
  map₂ {a b _ _} η := (D.map a b).map η
  mapId a := D.mapId a
  mapComp f g := D.mapComp f g
  map₂_whisker_left f _ _ η := D.map_whiskerLeft f η
  map₂_whisker_right η g := D.map_whiskerRight η g
  map₂_associator f g h := D.map_associator_hom f g h
  map₂_left_unitor f := D.map_leftUnitor_hom f
  map₂_right_unitor f := D.map_rightUnitor_hom f

end BraidedDualizability.TransportData

namespace BraidedDualizability.RigidSpace

open Reading LevelOne
open CobordismLow.DimensionTwo.DualPart
open RigidField (labelObj labelHom labelCell)

noncomputable section

variable {k : Type u} [Field k] {S : SubBrTens k} {A' A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- The bicategory of labels of a presented space. -/
abbrev LabelBicat (P : BrTensPresentation S A) : Type _ :=
  (oneLabels P).Bicat (markedComparison P.complete)

variable {P' : BrTensPresentation S A'} (P : BrTensPresentation (⊤ : SubBrTens k) A)

/-- A labelled object, with its label in `BrTens`. -/
abbrev topIndex (X : LabelBicat P') : LabelBicat P := ⟨topObj X.val⟩

/-- A labelled 1-morphism, with its label in `BrTens`. -/
abbrev topHom {X Y : LabelBicat P'} (f : X ⟶ Y) : topIndex P X ⟶ topIndex P Y :=
  topOne ((oneLabels P').label (markedComparison P'.complete) f)

variable (P') in
/-- The images of labelled objects and 1-morphisms have the same labels. -/
abbrev topPrefunctor : LabelBicat P' ⥤q levelHomotopyBicat P.complete.1.1 where
  obj X := labelObj P (markedComparison P.complete) (topIndex P X)
  map f := labelHom P (markedComparison P.complete) (topHom P f)

variable {P} {F : A' ⟶ A} (h : P'.toBrTensLabels.IsCarried P.toBrTensLabels F)

/-- Prefunctors to a bicategory of marks with the same marks and edges are equal. -/
theorem prefunctor_ext {W : SimplicialObject (SimplicialObject SSet.{v})} {T : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace T} {h : IsMarked σ} {Q : Type*} [Quiver Q]
    {G G' : Q ⥤q MarkedBicat h} (ho : ∀ x, (G.obj x).mark = (G'.obj x).mark)
    (he : ∀ {x y : Q} (f : x ⟶ y), (G.map f).edge = (G'.map f).edge) : G = G' := by
  obtain ⟨o, m⟩ := G
  obtain ⟨o', m'⟩ := G'
  obtain rfl : o = o' := funext fun x => congrArg MarkedBicat.mk (ho x)
  obtain rfl : @m = @m' := by
    funext x y f
    exact FFT.markedArr_ext (he f)
  rfl

/-- Other names for the values of a pseudofunctor do not change the classes of 2-morphisms. -/
theorem arrow_withNames_map₂ {W : SimplicialObject (SimplicialObject SSet.{v})} {T : Type v}
    {σ : W _⦋0⦌ ⟶ discreteSpace T} {h : IsMarked σ} {M : Type u₁} [Bicategory.{w₁, v₁} M]
    (H : M ⥤ᵖ MarkedBicat h) (G : M ⥤q MarkedBicat h) (e : H.toPrefunctor = G) {x y : M}
    {f g : x ⟶ y} (η : f ⟶ g) :
    HoPoint.arrow (p := (G.map f).point) (q := (G.map g).point) ((H.withNames G e).map₂ η) =
      HoPoint.arrow (p := (H.map f).point) (q := (H.map g).point) (H.map₂ η) := by
  subst e
  rfl

/-- The 1-morphism of the image of an arrow between two images, named as given objects. -/
theorem edge_objMap_homSpaceMapOfEq {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (γ : X ⟶ Y) {t t' : X.Obj}
    {c c' : Y.Obj} (e : objMap γ t = c) (e' : objMap γ t' = c') (u : (X.homSpace t t').Obj) :
    mapPoint (pinnedMap (cellsMap 1 γ)) ((markedHom hX t t').obj (hoCat.mk u)).edge =
      ((markedHom hY c c').obj (hoCat.mk (objMap (homSpaceMapOfEq γ e e') u))).edge := by
  subst e e'
  exact mapPoint_edge_markedHom hX hY γ u

/-- The class of the 2-morphism of an arrow between arrows. -/
theorem arrow_markedHom_homMk {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {a b : (X.homSpace x y).Obj}
    (d : ((X.homSpace x y).homSpace a b).Obj) :
    HoPoint.arrow ((markedHom hX x y).map (hoCat.homMk d)) = HoArrow.map (pinHom X x y)
      (⟨(X.homSpace x y).objZero a, (X.homSpace x y).objZero b, SSet.π₀.mk d⟩ :
        HoArrow (X.homSpace x y).zeroSlice) :=
  (HoPoint.arrow_map _ _).trans (congrArg (HoArrow.map _)
    (congrArg HoPoint.arrow (toPoints_map_homMk _ _)))

/-- The class of the 2-morphism of the image of an arrow between arrows, named as given. -/
theorem map_arrow_markedHom_homMk {n : ℕ} {X Y : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (hY : IsCompleteNFoldSegal Y) (γ : X ⟶ Y) {t t' : X.Obj}
    {c c' : Y.Obj} (e : objMap γ t = c) (e' : objMap γ t' = c') {a b : (X.homSpace t t').Obj}
    {p q : (Y.homSpace c c').Obj} (ea : objMap (homSpaceMapOfEq γ e e') a = p)
    (eb : objMap (homSpaceMapOfEq γ e e') b = q) (d : ((X.homSpace t t').homSpace a b).Obj) :
    HoArrow.map ((pinnedMap (cellsMap 1 γ)).app (op ⦋1⦌))
        (HoPoint.arrow ((markedHom hX t t').map (hoCat.homMk d))) =
      HoPoint.arrow ((markedHom hY c c').map
        (hoCat.homMk (objMap (homSpaceMapOfEq (homSpaceMapOfEq γ e e') ea eb) d))) := by
  subst e e' ea eb
  refine (congrArg (HoArrow.map _) (arrow_markedHom_homMk hX d)).trans
    (Eq.trans ?_ (arrow_markedHom_homMk hY _).symm)
  refine (HoArrow.map_map _ _ _).trans ((congrArg (fun s => HoArrow.map s _)
    (pinHom_comp_pinnedMap γ t t').symm).trans ((HoArrow.map_map _ _ _).symm.trans ?_))
  exact congrArg (HoArrow.map _) (FramedPointing.map_zeroSliceMap' (homSpaceMap γ t t') d)

include h in
/-- The map of homotopy bicategories carries labels to labels. -/
theorem toPrefunctor_eq :
    (((oneLabels P').transportData (markedComparison P'.complete)).pseudofunctor.comp
      (cellsPseudofunctor P'.complete.1.1 P.complete.1.1 (F.app (1 : ℕ)))).toPrefunctor =
        topPrefunctor P' P := by
  refine prefunctor_ext (fun X => ?_) fun {X Y} f => ?_
  · exact (mapPoint_levelObject (F.app (1 : ℕ)) (P'.obj X.val)).trans
      (congrArg levelObject (h.obj X.val))
  · refine (edge_objMap_homSpaceMapOfEq P'.complete P.complete (F.app (1 : ℕ)) (h.obj X.val)
      (h.obj Y.val) (P'.one f)).trans ?_
    exact congrArg (fun g => ((markedHom P.complete _ _).obj (hoCat.mk g)).edge) (h.one f)

/-- The pseudofunctor of a map of presented spaces on labels. -/
def labelFunctor : LabelBicat P' ⥤ᵖ levelHomotopyBicat P.complete.1.1 :=
  Pseudofunctor.withNames _ (topPrefunctor P' P) (toPrefunctor_eq h)

/-- It carries labelled 2-morphisms to those with the same labels. -/
theorem labelFunctor_map₂_twoMor {X Y : LabelBicat P'} {f g : X ⟶ Y}
    (M : S.Two ((oneLabels P').label _ f) ((oneLabels P').label _ g)) :
    (labelFunctor h).map₂ (twoMor P' (markedComparison P'.complete) M) =
      labelCell P (markedComparison P.complete) (f := topHom P f) (g := topHom P g)
        (twoMor P (markedComparison P.complete) (topTwo M)) := by
  refine HoPoint.arrow_injective ?_
  refine (arrow_withNames_map₂ _ _ (toPrefunctor_eq h) _).trans ?_
  refine (IsPinned.arrow_mapCell (isMarked_levelCells P'.complete.1.1).isPinned
    (isMarked_levelCells P.complete.1.1).isPinned (pinnedMap (cellsMap 1 (F.app (1 : ℕ))))
    (hx := rfl) (hy := rfl) ((markedHom P'.complete _ _).map (hoCat.homMk (P'.two M)))).trans ?_
  refine (map_arrow_markedHom_homMk P'.complete P.complete (F.app (1 : ℕ)) (h.obj X.val)
    (h.obj Y.val) (h.one _) (h.one _) (P'.two M)).trans ?_
  exact congrArg (fun d => HoPoint.arrow ((markedHom P.complete _ _).map (hoCat.homMk d))) (h.two M)

end

end BraidedDualizability.RigidSpace
