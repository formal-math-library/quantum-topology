/-
The associators of composable defects and of whiskers on objects of the categories of cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AssociatorNatural
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.LeftMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightMaps
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerComposite

/-!
# Associators on composable cells

For composable objects of the categories of defects and sectors the associator of defects and,
given presentations of the vacuum sectors of composites that respect maps of vacuum sectors, the
three associators of whiskers are natural in all morphisms of composable cells.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.compAssocIso`: the associator of composable defects.
* `FieldTheoryResults.ConformalNets.Operations.whiskerAssocRightIso`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerAssocLeftIso`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerAssocMiddleIso`: those of the whiskers.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.compAssocIso_natural`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerAssocRightIso_natural`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerAssocLeftIso_natural`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerAssocMiddleIso_natural`: they are natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

/-- A morphism of defects seen from the nets it has is itself. -/
theorem castHom_eq_self {Y Y' : DefectObj} (φ : Y.src ⟶ Y'.src) (g : Y ⟶ Y')
    (w : φ ≫ eqToHom (rfl : Y'.src = Y'.src) = eqToHom (rfl : Y.src = Y.src) ≫ g.src) :
    castHom rfl rfl φ g w = g :=
  DefectHom.ext ((Category.comp_id φ).symm.trans (w.trans (Category.id_comp _))) rfl fun _ _ => rfl

/-- A morphism of sectors seen from the nets it has is itself, however the map of nets is
presented. -/
theorem castSectorHom_eq_self {H H' : SectorObj} (φ : H.src ⟶ H'.src) (f : H ⟶ H')
    (w : φ ≫ eqToHom (rfl : H'.src = H'.src) = eqToHom (rfl : H.src = H.src) ≫ f.src) :
    castSectorHom rfl rfl φ f w = f := by
  obtain rfl : φ = f.src := (Category.comp_id φ).symm.trans (w.trans (Category.id_comp _))
  rfl

namespace Operations

variable (O : Operations)

/-- A chosen presentation of the vacuum sector of each composite. -/
abbrev PresentationFamily : Type 1 :=
  ∀ (X Y : DefectObj) (e : X.tgt = Y.src), O.VacuumPresentation X.defect (castSrc e)

/-- Chosen presentations respect the maps of vacuum sectors of all morphisms that agree on the
middle net. -/
abbrev IsNaturalFamily (p : O.PresentationFamily) : Prop :=
  ∀ {X X' Y Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (f : X ⟶ X')
    (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src),
    RespectsVacuumMaps (p X Y e) (p X' Y' e') f (castHom e e' f.tgt g w)
      (O.compMap e e' f g w)

/-- The associator of three composable defects. -/
def compAssocIso : ∀ (X Y Z : DefectObj) (e : X.tgt = Y.src) (e' : Y.tgt = Z.src),
    O.compObj (O.compObj X Y e) Z e' ≅ O.compObj X (O.compObj Y Z e') e
  | ⟨_, _, D⟩, ⟨_, _, E⟩, ⟨_, _, G⟩, rfl, rfl => O.compAssociator D E G

/-- It lies over the identities of the outer nets. -/
theorem compAssocIso_boundary : ∀ (X Y Z : DefectObj) (e : X.tgt = Y.src) (e' : Y.tgt = Z.src),
    DefectHom.src (O.compAssocIso X Y Z e e').hom = NetIso.id X.src.net ∧
      DefectHom.tgt (O.compAssocIso X Y Z e e').hom = NetIso.id Z.tgt.net
  | ⟨_, _, _⟩, ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => ⟨rfl, rfl⟩

/-- Composites of equal morphisms are equal. -/
theorem compMap_congr {X X' Y Y' : DefectObj} {e : X.tgt = Y.src} {e' : X'.tgt = Y'.src}
    {f f' : X ⟶ X'} {g g' : Y ⟶ Y'} (hf : f = f') (hg : g = g')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : f'.tgt ≫ eqToHom e' = eqToHom e ≫ g'.src) :
    O.compMap e e' f g w = O.compMap e e' f' g' w' := by
  subst hf hg
  rfl

/-- **The associator of composable defects is natural.** -/
theorem compAssocIso_natural {X Y Z X' Y' Z' : DefectObj} (e₁ : X.tgt = Y.src)
    (e₂ : Y.tgt = Z.src) (e₁' : X'.tgt = Y'.src) (e₂' : Y'.tgt = Z'.src) (f : X ⟶ X')
    (g : Y ⟶ Y') (h : Z ⟶ Z') (w₁ : f.tgt ≫ eqToHom e₁' = eqToHom e₁ ≫ g.src)
    (w₂ : g.tgt ≫ eqToHom e₂' = eqToHom e₂ ≫ h.src) :
    O.compMap (X := O.compObj X Y e₁) (X' := O.compObj X' Y' e₁') e₂ e₂'
        (O.compMap e₁ e₁' f g w₁) h w₂ ≫ (O.compAssocIso X' Y' Z' e₁' e₂').hom =
      (O.compAssocIso X Y Z e₁ e₂).hom ≫
        O.compMap (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁' f
          (O.compMap e₂ e₂' g h w₂) w₁ := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, C, E⟩ := Y
  obtain ⟨C₀, N, G⟩ := Z
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', C', E'⟩ := Y'
  obtain ⟨C₀', N', G'⟩ := Z'
  cases e₁
  cases e₂
  cases e₁'
  cases e₂'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Yo : DefectObj := ⟨B, C, E⟩
  let Zo : DefectObj := ⟨C, N, G⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo' : DefectObj := ⟨B', C', E'⟩
  let Zo' : DefectObj := ⟨C', N', G'⟩
  have hκ : IsFusedIso (O.fusion D E) (O.fusion D' E') f.iso
      (castSrcIso (Y := Yo) (Y' := Yo') rfl rfl f.tgt g w₁)
      (O.compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w₁).iso :=
    O.isFusedIso_compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w₁
  have hη : IsFusedIso (O.fusion E G) (O.fusion E' G')
      (castSrcIso (Y := Yo) (Y' := Yo') rfl rfl f.tgt g w₁)
      (castSrcIso (Y := Zo) (Y' := Zo') rfl rfl g.tgt h w₂)
      (castSrcIso (Y := O.compObj Yo Zo rfl) (Y' := O.compObj Yo' Zo' rfl) rfl rfl f.tgt
        (O.compMap (X := Yo) (X' := Yo') (Y := Zo) (Y' := Zo') rfl rfl g h w₂) w₁) :=
    O.isFusedIso_compMap (X := Yo) (X' := Yo') (Y := Zo) (Y' := Zo') rfl rfl g h w₂
  exact O.compAssociator_natural hκ hη
    (O.isFusedIso_compMap (X := O.compObj Xo Yo rfl) (X' := O.compObj Xo' Yo' rfl) (Y := Zo)
      (Y' := Zo') rfl rfl
      (O.compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w₁) h w₂)
    (O.isFusedIso_compMap (X := Xo) (X' := Xo') (Y := O.compObj Yo Zo rfl)
      (Y' := O.compObj Yo' Zo' rfl) rfl rfl f
      (O.compMap (X := Yo) (X' := Yo') (Y := Zo) (Y' := Zo') rfl rfl g h w₂) w₁)

variable {O}

/-- The associator of two right whiskers of a sector by composable defects. -/
def whiskerAssocRightIso (p : O.PresentationFamily) :
    ∀ (H : SectorObj) (Y Z : DefectObj) (e : H.tgt = Y.src) (e' : Y.tgt = Z.src),
      O.whiskerRightObj (O.whiskerRightObj H Y e) Z e' ≅
        O.whiskerRightObj H (O.compObj Y Z e') e
  | ⟨_, B, _, _, H⟩, ⟨_, C, E⟩, ⟨_, N, G⟩, rfl, rfl =>
    whiskerCompositeRight H (p ⟨B, C, E⟩ ⟨C, N, G⟩ rfl)

/-- It lies over the associators of the composite defects. -/
theorem whiskerAssocRightIso_boundary (p : O.PresentationFamily) :
    ∀ (H : SectorObj) (Y Z : DefectObj) (e : H.tgt = Y.src) (e' : Y.tgt = Z.src),
      upperFunctor.map (whiskerAssocRightIso p H Y Z e e').hom =
          (O.compAssocIso (upperFunctor.obj H) Y Z e e').hom ∧
        lowerFunctor.map (whiskerAssocRightIso p H Y Z e e').hom =
          (O.compAssocIso (lowerFunctor.obj H) Y Z e e').hom
  | ⟨_, B, _, _, H⟩, ⟨_, C, E⟩, ⟨_, N, G⟩, rfl, rfl =>
    ⟨(exists_whiskerCompositeRight H (p ⟨B, C, E⟩ ⟨C, N, G⟩ rfl)).choose_spec.1,
      (exists_whiskerCompositeRight H (p ⟨B, C, E⟩ ⟨C, N, G⟩ rfl)).choose_spec.2.1⟩

/-- **The associator of two right whiskers is natural.** -/
theorem whiskerAssocRightIso_natural {p : O.PresentationFamily} (hp : O.IsNaturalFamily p)
    {H H' : SectorObj} {Y Z Y' Z' : DefectObj} (e₁ : H.tgt = Y.src) (e₂ : Y.tgt = Z.src)
    (e₁' : H'.tgt = Y'.src) (e₂' : Y'.tgt = Z'.src) (f : H ⟶ H') (g : Y ⟶ Y') (h : Z ⟶ Z')
    (w₁ : f.tgt ≫ eqToHom e₁' = eqToHom e₁ ≫ g.src)
    (w₂ : g.tgt ≫ eqToHom e₂' = eqToHom e₂ ≫ h.src)
    (w₃ : SectorHom.tgt (O.whiskerRightMap e₁ e₁' f g w₁) ≫ eqToHom e₂' =
      eqToHom e₂ ≫ h.src) :
    O.whiskerRightMap (H := O.whiskerRightObj H Y e₁) (H' := O.whiskerRightObj H' Y' e₁') e₂ e₂'
        (O.whiskerRightMap e₁ e₁' f g w₁) h w₃ ≫ (whiskerAssocRightIso p H' Y' Z' e₁' e₂').hom =
      (whiskerAssocRightIso p H Y Z e₁ e₂).hom ≫
        O.whiskerRightMap (Y := O.compObj Y Z e₂) (Y' := O.compObj Y' Z' e₂') e₁ e₁' f
          (O.compMap e₂ e₂' g h w₂) w₁ := by
  obtain ⟨A, B, D, D₂, H⟩ := H
  obtain ⟨B₀, C, E⟩ := Y
  obtain ⟨C₀, N, G⟩ := Z
  obtain ⟨A', B', D', D₂', H'⟩ := H'
  obtain ⟨B₀', C', E'⟩ := Y'
  obtain ⟨C₀', N', G'⟩ := Z'
  cases e₁
  cases e₂
  cases e₁'
  cases e₂'
  let Ho : SectorObj := ⟨A, B, D, D₂, H⟩
  let Ho' : SectorObj := ⟨A', B', D', D₂', H'⟩
  let Yo : DefectObj := ⟨B, C, E⟩
  let Zo : DefectObj := ⟨C, N, G⟩
  let Yo' : DefectObj := ⟨B', C', E'⟩
  let Zo' : DefectObj := ⟨C', N', G'⟩
  let Po : DefectObj := O.compObj Yo Zo rfl
  let Po' : DefectObj := O.compObj Yo' Zo' rfl
  let m := O.whiskerRightMap (H := Ho) (H' := Ho') (Y := Yo) (Y' := Yo') rfl rfl f g w₁
  let Mo : SectorObj := O.whiskerRightObj Ho Yo rfl
  let Mo' : SectorObj := O.whiskerRightObj Ho' Yo' rfl
  let P := O.compMap (X := Yo) (X' := Yo') (Y := Zo) (Y' := Zo') rfl rfl g h w₂
  let k := O.whiskerRightMap (H := Mo) (H' := Mo') (Y := Zo) (Y' := Zo') rfl rfl m h w₃
  let l := O.whiskerRightMap (H := Ho) (H' := Ho') (Y := Po) (Y' := Po') rfl rfl f P w₁
  have hc : RespectsVacuumMaps (p Yo Zo rfl) (p Yo' Zo' rfl) g h P := by
    have := hp (X := Yo) (X' := Yo') (Y := Zo) (Y' := Zo') rfl rfl g h w₂
    rwa [castHom_eq_self] at this
  have v₁ := O.isRightWhiskerValue_whiskerRightMap (H := Ho) (H' := Ho') (Y := Yo) (Y' := Yo')
    rfl rfl f g w₁
  have v₃ := O.isRightWhiskerValue_whiskerRightMap (H := Mo) (H' := Mo') (Y := Zo) (Y' := Zo')
    rfl rfl m h w₃
  have v₄ := O.isRightWhiskerValue_whiskerRightMap (H := Ho) (H' := Ho') (Y := Po) (Y' := Po')
    rfl rfl f P w₁
  unfold IsRightWhiskerValue at v₁ v₃ v₄
  erw [castHom_eq_self] at v₁ v₃ v₄
  refine whiskerCompositeRight_natural (f := f) (e := g) (g := h) (κ := P) hc (m := m) rfl
    (k := k) (l := l) v₁ v₃ v₄ ?_ ?_
  · have hk : upperFunctor.map k = O.compMap
        (X := O.compObj (upperFunctor.obj Ho) Yo rfl)
        (X' := O.compObj (upperFunctor.obj Ho') Yo' rfl) (Y := Zo) (Y' := Zo') rfl rfl
        (O.compMap (X := upperFunctor.obj Ho) (X' := upperFunctor.obj Ho') (Y := Yo) (Y' := Yo')
          rfl rfl (upperFunctor.map f) g w₁) h w₂ :=
      (O.upper_whiskerRightMap rfl rfl m h w₃).trans
        (O.compMap_congr (O.upper_whiskerRightMap rfl rfl f g w₁) rfl _ _)
    have hl : upperFunctor.map l = O.compMap (X := upperFunctor.obj Ho)
        (X' := upperFunctor.obj Ho') (Y := Po) (Y' := Po') rfl rfl (upperFunctor.map f) P w₁ :=
      O.upper_whiskerRightMap rfl rfl f P w₁
    exact ((congrArg (· ≫ _) hk).trans (O.compAssocIso_natural (X := upperFunctor.obj Ho)
      (X' := upperFunctor.obj Ho') (Y := Yo) (Y' := Yo') (Z := Zo) (Z' := Zo') rfl rfl rfl rfl
      (upperFunctor.map f) g h w₁ w₂)).trans (congrArg (_ ≫ ·) hl.symm)
  · have hk : lowerFunctor.map k = O.compMap
        (X := O.compObj (lowerFunctor.obj Ho) Yo rfl)
        (X' := O.compObj (lowerFunctor.obj Ho') Yo' rfl) (Y := Zo) (Y' := Zo') rfl rfl
        (O.compMap (X := lowerFunctor.obj Ho) (X' := lowerFunctor.obj Ho') (Y := Yo) (Y' := Yo')
          rfl rfl (lowerFunctor.map f) g w₁) h w₂ :=
      (O.lower_whiskerRightMap rfl rfl m h w₃).trans
        (O.compMap_congr (O.lower_whiskerRightMap rfl rfl f g w₁) rfl _ _)
    have hl : lowerFunctor.map l = O.compMap (X := lowerFunctor.obj Ho)
        (X' := lowerFunctor.obj Ho') (Y := Po) (Y' := Po') rfl rfl (lowerFunctor.map f) P w₁ :=
      O.lower_whiskerRightMap rfl rfl f P w₁
    exact ((congrArg (· ≫ _) hk).trans (O.compAssocIso_natural (X := lowerFunctor.obj Ho)
      (X' := lowerFunctor.obj Ho') (Y := Yo) (Y' := Yo') (Z := Zo) (Z' := Zo') rfl rfl rfl rfl
      (lowerFunctor.map f) g h w₁ w₂)).trans (congrArg (_ ≫ ·) hl.symm)

/-- The associator of two left whiskers of a sector by composable defects. -/
def whiskerAssocLeftIso (p : O.PresentationFamily) :
    ∀ (X Y : DefectObj) (H : SectorObj) (e : X.tgt = Y.src) (e' : Y.tgt = H.src),
      O.whiskerLeftObj (O.compObj X Y e) H e' ≅ O.whiskerLeftObj X (O.whiskerLeftObj Y H e') e
  | ⟨A, B, D⟩, ⟨_, C, E⟩, ⟨_, _, _, _, K⟩, rfl, rfl =>
    whiskerCompositeLeft (p ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) K

/-- It lies over the associators of the composite defects. -/
theorem whiskerAssocLeftIso_boundary (p : O.PresentationFamily) :
    ∀ (X Y : DefectObj) (H : SectorObj) (e : X.tgt = Y.src) (e' : Y.tgt = H.src),
      upperFunctor.map (whiskerAssocLeftIso p X Y H e e').hom =
          (O.compAssocIso X Y (upperFunctor.obj H) e e').hom ∧
        lowerFunctor.map (whiskerAssocLeftIso p X Y H e e').hom =
          (O.compAssocIso X Y (lowerFunctor.obj H) e e').hom
  | ⟨A, B, D⟩, ⟨_, C, E⟩, ⟨_, _, _, _, K⟩, rfl, rfl =>
    ⟨(exists_whiskerCompositeLeft (p ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) K).choose_spec.1,
      (exists_whiskerCompositeLeft (p ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) K).choose_spec.2.1⟩

/-- **The associator of two left whiskers is natural.** -/
theorem whiskerAssocLeftIso_natural {p : O.PresentationFamily} (hp : O.IsNaturalFamily p)
    {X Y X' Y' : DefectObj} {H H' : SectorObj} (e₁ : X.tgt = Y.src) (e₂ : Y.tgt = H.src)
    (e₁' : X'.tgt = Y'.src) (e₂' : Y'.tgt = H'.src) (d : X ⟶ X') (g : Y ⟶ Y') (f : H ⟶ H')
    (w₁ : d.tgt ≫ eqToHom e₁' = eqToHom e₁ ≫ g.src)
    (w₂ : g.tgt ≫ eqToHom e₂' = eqToHom e₂ ≫ f.src)
    (w₃ : d.tgt ≫ eqToHom e₁' = eqToHom e₁ ≫ SectorHom.src (O.whiskerLeftMap e₂ e₂' g f w₂)) :
    O.whiskerLeftMap (Y := O.compObj X Y e₁) (Y' := O.compObj X' Y' e₁') e₂ e₂'
        (O.compMap e₁ e₁' d g w₁) f w₂ ≫ (whiskerAssocLeftIso p X' Y' H' e₁' e₂').hom =
      (whiskerAssocLeftIso p X Y H e₁ e₂).hom ≫
        O.whiskerLeftMap (H := O.whiskerLeftObj Y H e₂) (H' := O.whiskerLeftObj Y' H' e₂') e₁ e₁'
          d (O.whiskerLeftMap e₂ e₂' g f w₂) w₃ := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, C, E⟩ := Y
  obtain ⟨C₀, N, G, G₂, K⟩ := H
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', C', E'⟩ := Y'
  obtain ⟨C₀', N', G', G₂', K'⟩ := H'
  cases e₁
  cases e₂
  cases e₁'
  cases e₂'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo : DefectObj := ⟨B, C, E⟩
  let Yo' : DefectObj := ⟨B', C', E'⟩
  let Ho : SectorObj := ⟨C, N, G, G₂, K⟩
  let Ho' : SectorObj := ⟨C', N', G', G₂', K'⟩
  let m := O.whiskerLeftMap (Y := Yo) (Y' := Yo') (H := Ho) (H' := Ho') rfl rfl g f w₂
  let Po : DefectObj := O.compObj Xo Yo rfl
  let Po' : DefectObj := O.compObj Xo' Yo' rfl
  let Mo : SectorObj := O.whiskerLeftObj Yo Ho rfl
  let Mo' : SectorObj := O.whiskerLeftObj Yo' Ho' rfl
  let P := O.compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl d g w₁
  let k := O.whiskerLeftMap (Y := Po) (Y' := Po') (H := Ho) (H' := Ho') rfl rfl P f w₂
  let l := O.whiskerLeftMap (Y := Xo) (Y' := Xo') (H := Mo) (H' := Mo') rfl rfl d m w₃
  have hm : SectorHom.src m = g.src :=
    congrArg DefectHom.src
      (O.upper_whiskerLeftMap (Y := Yo) (Y' := Yo') (H := Ho) (H' := Ho') rfl rfl g f w₂)
  have hc : RespectsVacuumMaps (p Xo Yo rfl) (p Xo' Yo' rfl) d g P := by
    have := hp (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl d g w₁
    rwa [castHom_eq_self] at this
  have v₂ := O.isLeftWhiskerValue_whiskerLeftMap (Y := Yo) (Y' := Yo') (H := Ho) (H' := Ho')
    rfl rfl g f w₂
  have v₃ := O.isLeftWhiskerValue_whiskerLeftMap (Y := Po) (Y' := Po') (H := Ho) (H' := Ho')
    rfl rfl P f w₂
  have v₄ := O.isLeftWhiskerValue_whiskerLeftMap (Y := Xo) (Y' := Xo') (H := Mo) (H' := Mo')
    rfl rfl d m w₃
  unfold IsLeftWhiskerValue at v₂ v₃ v₄
  erw [castSectorHom_eq_self] at v₂ v₃ v₄
  refine whiskerCompositeLeft_natural (d := d) (e := g) (g := f) (κ := P) hc (m := m) hm
    (k := k) (l := l) v₂ v₃ v₄ ?_ ?_
  · have hl : upperFunctor.map l = O.compMap (X := Xo) (X' := Xo')
        (Y := O.compObj Yo (upperFunctor.obj Ho) rfl)
        (Y' := O.compObj Yo' (upperFunctor.obj Ho') rfl) rfl rfl d
        (O.compMap (X := Yo) (X' := Yo') (Y := upperFunctor.obj Ho)
          (Y' := upperFunctor.obj Ho') rfl rfl g (upperFunctor.map f) w₂) w₁ :=
      (O.upper_whiskerLeftMap rfl rfl d m w₃).trans
        (O.compMap_congr rfl (O.upper_whiskerLeftMap rfl rfl g f w₂) _ _)
    exact ((congrArg (· ≫ _) (O.upper_whiskerLeftMap rfl rfl P f w₂)).trans (O.compAssocIso_natural
      (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') (Z := upperFunctor.obj Ho)
      (Z' := upperFunctor.obj Ho') rfl rfl rfl rfl d g (upperFunctor.map f) w₁ w₂)).trans
      (congrArg (_ ≫ ·) hl.symm)
  · have hl : lowerFunctor.map l = O.compMap (X := Xo) (X' := Xo')
        (Y := O.compObj Yo (lowerFunctor.obj Ho) rfl)
        (Y' := O.compObj Yo' (lowerFunctor.obj Ho') rfl) rfl rfl d
        (O.compMap (X := Yo) (X' := Yo') (Y := lowerFunctor.obj Ho)
          (Y' := lowerFunctor.obj Ho') rfl rfl g (lowerFunctor.map f) w₂) w₁ :=
      (O.lower_whiskerLeftMap rfl rfl d m w₃).trans
        (O.compMap_congr rfl (O.lower_whiskerLeftMap rfl rfl g f w₂) _ _)
    exact ((congrArg (· ≫ _) (O.lower_whiskerLeftMap rfl rfl P f w₂)).trans (O.compAssocIso_natural
      (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') (Z := lowerFunctor.obj Ho)
      (Z' := lowerFunctor.obj Ho') rfl rfl rfl rfl d g (lowerFunctor.map f) w₁ w₂)).trans
      (congrArg (_ ≫ ·) hl.symm)

/-- The associator of a left and a right whisker of a sector by defects on its two sides. -/
def whiskerAssocMiddleIso (O : Operations) :
    ∀ (X : DefectObj) (H : SectorObj) (Z : DefectObj) (e : X.tgt = H.src) (e' : H.tgt = Z.src),
      O.whiskerRightObj (O.whiskerLeftObj X H e) Z e' ≅
        O.whiskerLeftObj X (O.whiskerRightObj H Z e') e
  | ⟨_, _, D⟩, ⟨_, _, _, _, K⟩, ⟨_, _, G⟩, rfl, rfl => O.whiskerAssociator D K G

/-- It lies over the associators of the composite defects. -/
theorem whiskerAssocMiddleIso_boundary (O : Operations) :
    ∀ (X : DefectObj) (H : SectorObj) (Z : DefectObj) (e : X.tgt = H.src) (e' : H.tgt = Z.src),
      upperFunctor.map (O.whiskerAssocMiddleIso X H Z e e').hom =
          (O.compAssocIso X (upperFunctor.obj H) Z e e').hom ∧
        lowerFunctor.map (O.whiskerAssocMiddleIso X H Z e e').hom =
          (O.compAssocIso X (lowerFunctor.obj H) Z e e').hom
  | ⟨_, _, D⟩, ⟨_, _, _, _, K⟩, ⟨_, _, G⟩, rfl, rfl =>
    ⟨(O.exists_whiskerAssociator D K G).choose_spec.1,
      (O.exists_whiskerAssociator D K G).choose_spec.2.1⟩

/-- **The associator of a left and a right whisker is natural.** -/
theorem whiskerAssocMiddleIso_natural {X Z X' Z' : DefectObj} {H H' : SectorObj}
    (e₁ : X.tgt = H.src) (e₂ : H.tgt = Z.src) (e₁' : X'.tgt = H'.src) (e₂' : H'.tgt = Z'.src)
    (d : X ⟶ X') (f : H ⟶ H') (h : Z ⟶ Z')
    (w₁ : d.tgt ≫ eqToHom e₁' = eqToHom e₁ ≫ f.src)
    (w₂ : f.tgt ≫ eqToHom e₂' = eqToHom e₂ ≫ h.src)
    (w₃ : SectorHom.tgt (O.whiskerLeftMap e₁ e₁' d f w₁) ≫ eqToHom e₂' = eqToHom e₂ ≫ h.src)
    (w₄ : d.tgt ≫ eqToHom e₁' =
      eqToHom e₁ ≫ (upperFunctor.map (O.whiskerRightMap e₂ e₂' f h w₂)).src) :
    O.whiskerRightMap (H := O.whiskerLeftObj X H e₁) (H' := O.whiskerLeftObj X' H' e₁') e₂ e₂'
        (O.whiskerLeftMap e₁ e₁' d f w₁) h w₃ ≫
          (O.whiskerAssocMiddleIso X' H' Z' e₁' e₂').hom =
      (O.whiskerAssocMiddleIso X H Z e₁ e₂).hom ≫
        O.whiskerLeftMap (H := O.whiskerRightObj H Z e₂) (H' := O.whiskerRightObj H' Z' e₂') e₁
          e₁' d (O.whiskerRightMap e₂ e₂' f h w₂) w₄ := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, C, E, E₂, K⟩ := H
  obtain ⟨C₀, N, G⟩ := Z
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', C', E', E₂', K'⟩ := H'
  obtain ⟨C₀', N', G'⟩ := Z'
  cases e₁
  cases e₂
  cases e₁'
  cases e₂'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Ho : SectorObj := ⟨B, C, E, E₂, K⟩
  let Ho' : SectorObj := ⟨B', C', E', E₂', K'⟩
  let Zo : DefectObj := ⟨C, N, G⟩
  let Zo' : DefectObj := ⟨C', N', G'⟩
  let m₁ := O.whiskerLeftMap (Y := Xo) (Y' := Xo') (H := Ho) (H' := Ho') rfl rfl d f w₁
  let m₂ := O.whiskerRightMap (H := Ho) (H' := Ho') (Y := Zo) (Y' := Zo') rfl rfl f h w₂
  let Lo : SectorObj := O.whiskerLeftObj Xo Ho rfl
  let Lo' : SectorObj := O.whiskerLeftObj Xo' Ho' rfl
  let Ro : SectorObj := O.whiskerRightObj Ho Zo rfl
  let Ro' : SectorObj := O.whiskerRightObj Ho' Zo' rfl
  let k := O.whiskerRightMap (H := Lo) (H' := Lo') (Y := Zo) (Y' := Zo') rfl rfl m₁ h w₃
  let l := O.whiskerLeftMap (Y := Xo) (Y' := Xo') (H := Ro) (H' := Ro') rfl rfl d m₂ w₄
  have h₂ : SectorHom.src m₂ = f.src := congrArg DefectHom.src
    (O.upper_whiskerRightMap (H := Ho) (H' := Ho') (Y := Zo) (Y' := Zo') rfl rfl f h w₂)
  have v₁ := O.isLeftWhiskerValue_whiskerLeftMap (Y := Xo) (Y' := Xo') (H := Ho) (H' := Ho')
    rfl rfl d f w₁
  have v₂ := O.isRightWhiskerValue_whiskerRightMap (H := Ho) (H' := Ho') (Y := Zo) (Y' := Zo')
    rfl rfl f h w₂
  have v₃ := O.isRightWhiskerValue_whiskerRightMap (H := Lo) (H' := Lo') (Y := Zo) (Y' := Zo')
    rfl rfl m₁ h w₃
  have v₄ := O.isLeftWhiskerValue_whiskerLeftMap (Y := Xo) (Y' := Xo') (H := Ro) (H' := Ro')
    rfl rfl d m₂ w₄
  unfold IsLeftWhiskerValue at v₁ v₄
  unfold IsRightWhiskerValue at v₂ v₃
  erw [castSectorHom_eq_self] at v₁ v₄
  erw [castHom_eq_self] at v₂ v₃
  refine O.whiskerAssociator_natural (D := D) (K := K) (G := G) (D' := D') (K' := K') (G' := G')
    d f h m₁ m₂ h₂ (k := k) (l := l) v₁ v₂ v₃ v₄ ?_ ?_
  · have hk : upperFunctor.map k = O.compMap (X := O.compObj Xo (upperFunctor.obj Ho) rfl)
        (X' := O.compObj Xo' (upperFunctor.obj Ho') rfl) (Y := Zo) (Y' := Zo') rfl rfl
        (O.compMap (X := Xo) (X' := Xo') (Y := upperFunctor.obj Ho)
          (Y' := upperFunctor.obj Ho') rfl rfl d (upperFunctor.map f) w₁) h w₂ :=
      (O.upper_whiskerRightMap rfl rfl m₁ h w₃).trans
        (O.compMap_congr (O.upper_whiskerLeftMap rfl rfl d f w₁) rfl _ _)
    have hl : upperFunctor.map l = O.compMap (X := Xo) (X' := Xo')
        (Y := O.compObj (upperFunctor.obj Ho) Zo rfl)
        (Y' := O.compObj (upperFunctor.obj Ho') Zo' rfl) rfl rfl d
        (O.compMap (X := upperFunctor.obj Ho) (X' := upperFunctor.obj Ho') (Y := Zo)
          (Y' := Zo') rfl rfl (upperFunctor.map f) h w₂) w₁ :=
      (O.upper_whiskerLeftMap rfl rfl d m₂ w₄).trans
        (O.compMap_congr rfl (O.upper_whiskerRightMap rfl rfl f h w₂) _ _)
    exact ((congrArg (· ≫ _) hk).trans (O.compAssocIso_natural (X := Xo) (X' := Xo')
      (Y := upperFunctor.obj Ho) (Y' := upperFunctor.obj Ho') (Z := Zo) (Z' := Zo')
      rfl rfl rfl rfl d (upperFunctor.map f) h w₁ w₂)).trans (congrArg (_ ≫ ·) hl.symm)
  · have hk : lowerFunctor.map k = O.compMap (X := O.compObj Xo (lowerFunctor.obj Ho) rfl)
        (X' := O.compObj Xo' (lowerFunctor.obj Ho') rfl) (Y := Zo) (Y' := Zo') rfl rfl
        (O.compMap (X := Xo) (X' := Xo') (Y := lowerFunctor.obj Ho)
          (Y' := lowerFunctor.obj Ho') rfl rfl d (lowerFunctor.map f) w₁) h w₂ :=
      (O.lower_whiskerRightMap rfl rfl m₁ h w₃).trans
        (O.compMap_congr (O.lower_whiskerLeftMap rfl rfl d f w₁) rfl _ _)
    have hl : lowerFunctor.map l = O.compMap (X := Xo) (X' := Xo')
        (Y := O.compObj (lowerFunctor.obj Ho) Zo rfl)
        (Y' := O.compObj (lowerFunctor.obj Ho') Zo' rfl) rfl rfl d
        (O.compMap (X := lowerFunctor.obj Ho) (X' := lowerFunctor.obj Ho') (Y := Zo)
          (Y' := Zo') rfl rfl (lowerFunctor.map f) h w₂) w₁ :=
      (O.lower_whiskerLeftMap rfl rfl d m₂ w₄).trans
        (O.compMap_congr rfl (O.lower_whiskerRightMap rfl rfl f h w₂) _ _)
    exact ((congrArg (· ≫ _) hk).trans (O.compAssocIso_natural (X := Xo) (X' := Xo')
      (Y := lowerFunctor.obj Ho) (Y' := lowerFunctor.obj Ho') (Z := Zo) (Z' := Zo')
      rfl rfl rfl rfl d (lowerFunctor.map f) h w₁ w₂)).trans (congrArg (_ ≫ ·) hl.symm)

end Operations

end FieldTheoryResults.ConformalNets

end
