/-
The identity expansions and the flip on composable cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Expansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityCells

/-!
# Identity expansions on composable cells

At every composable pair of defects the identity sectors of the first or second expand to those
of the composite, and the flip turns one into the other, over the associators and the identities
and naturally in the pair. The swap is natural in the net.

## Main definitions

* `FieldTheoryResults.ConformalNets.Choices.idExpandLeft`, `FieldTheoryResults.ConformalNets.Choices.idExpandRight`,
  `FieldTheoryResults.ConformalNets.Choices.flip`: these cells.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.idExpandLeft_boundary` and its companions: their boundaries.
* `FieldTheoryResults.ConformalNets.Choices.idExpandLeft_natural` and its companions: they are natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (C : Choices)

/-- The left identity of a defect whiskered on the right is that of the composite. -/
def idExpandLeft : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
    C.op.whiskerRightObj (C.op.leftUnitObj X) Y e ≅ C.op.leftUnitObj (C.op.compObj X Y e)
  | ⟨_, _, D⟩, ⟨_, _, E⟩, rfl => C.leftExpansionIso D E

/-- It lies over the associator and the identity. -/
theorem idExpandLeft_boundary : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
    upperFunctor.map (C.idExpandLeft X Y e).hom =
        (C.op.compAssocIso (identityFunctor.obj X.src) X Y rfl e).hom ∧
      lowerFunctor.map (C.idExpandLeft X Y e).hom = 𝟙 (C.op.compObj X Y e)
  | ⟨_, _, D⟩, ⟨_, _, E⟩, rfl =>
    ⟨(C.leftExpansionIso_spec D E).1, (C.leftExpansionIso_spec D E).2.1⟩

/-- **The left identity expansion is natural.** -/
theorem idExpandLeft_natural {X Y X' Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    (f : X ⟶ X') (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : SectorHom.tgt ((C.op.leftUnitFunctor C.isLeftTwist).map f) ≫ eqToHom e' =
      eqToHom e ≫ g.src) :
    C.op.whiskerRightMap e e' ((C.op.leftUnitFunctor C.isLeftTwist).map f) g w' ≫
        (C.idExpandLeft X' Y' e').hom =
      (C.idExpandLeft X Y e).hom ≫
        (C.op.leftUnitFunctor C.isLeftTwist).map (C.op.compMap e e' f g w) := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, N, E⟩ := Y
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', N', E'⟩ := Y'
  cases e
  cases e'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Yo : DefectObj := ⟨B, N, E⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo' : DefectObj := ⟨B', N', E'⟩
  let L := C.op.leftUnitFunctor C.isLeftTwist
  let κ := C.op.compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w
  obtain ⟨hfu, hfl, hft⟩ := (C.op.leftTwisting C.isLeftTwist).functor_map_spec f
  obtain ⟨hκu, hκl, hκt⟩ := (C.op.leftTwisting C.isLeftTwist).functor_map_spec κ
  obtain ⟨hu, hl, hW⟩ := C.leftExpansionIso_spec D E
  obtain ⟨hu', hl', hW'⟩ := C.leftExpansionIso_spec D' E'
  have hk₁ := C.op.upper_whiskerRightMap (H := C.op.leftUnitObj Xo)
    (H' := C.op.leftUnitObj Xo') (Y := Yo) (Y' := Yo') rfl rfl (L.map f) g w'
  have hk₂ := C.op.lower_whiskerRightMap (H := C.op.leftUnitObj Xo)
    (H' := C.op.leftUnitObj Xo') (Y := Yo) (Y' := Yo') rfl rfl (L.map f) g w'
  have hk₃ := C.op.isRightWhiskerValue_whiskerRightMap (H := C.op.leftUnitObj Xo)
    (H' := C.op.leftUnitObj Xo') (Y := Yo) (Y' := Yo') rfl rfl (L.map f) g w'
  dsimp only [Operations.IsRightWhiskerValue] at hk₃
  have ht : SectorHom.tgt (L.map f) = f.tgt := congrArg DefectHom.tgt hfl
  rw [castHom_congr (Y := Yo) (Y' := Yo') (e := rfl) (e' := rfl) ht g w' w] at hk₃
  show C.op.whiskerRightMap (H := C.op.leftUnitObj Xo) (H' := C.op.leftUnitObj Xo') (Y := Yo)
      (Y' := Yo') rfl rfl (L.map f) g w' ≫ (C.leftExpansionIso D' E').hom =
    (C.leftExpansionIso D E).hom ≫ L.map κ
  have hm : ∀ v, SectorHom.toCLM (L.map f) (C.leftVacuumTwist D v) = C.leftVacuumTwist D'
      (SectorHom.toCLM (C.op.vacuumFunctor.map f) v) :=
    twist_comp_vacuumFunctor (D := D) (D' := D') (d := f) (u := C.leftTwist D)
      (u' := C.leftTwist D') (k := SectorHom.toCLM (L.map f)) hft
  have hn : ∀ v, SectorHom.toCLM (L.map κ) (C.leftVacuumTwist (C.op.comp D E) v) =
      C.leftVacuumTwist (C.op.comp D' E') (SectorHom.toCLM (C.op.vacuumFunctor.map κ) v) :=
    twist_comp_vacuumFunctor (D := C.op.comp D E) (D' := C.op.comp D' E') (d := κ)
      (u := C.leftTwist (C.op.comp D E)) (u' := C.leftTwist (C.op.comp D' E'))
      (k := SectorHom.toCLM (L.map κ)) hκt
  refine IsLeftIdentityExpansion.comm (O := C.op) (D := D) (E := E) (D' := D') (E' := E')
    (hc := C.gap.isGapCollapse_left) (d := f)
    (e := castHom (Y := Yo) (Y' := Yo') rfl rfl f.tgt g w)
    (κ := κ) (m := L.map f) (i := (C.leftExpansionIso D E).hom) hW
    (i' := (C.leftExpansionIso D' E').hom) hW'
    (C.isLeftTwist_leftVacuumTwist D) (C.isLeftTwist_leftVacuumTwist D')
    (C.respectsVacuumMaps f g.tgt (castSrcIso (Y := Yo) (Y' := Yo') rfl rfl f.tgt g w) κ.iso
      (C.op.isFusedIso_compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w))
    hm hk₃ hn ?_ ?_
  · refine (congrArg₂ (· ≫ ·) (hk₁.trans (C.op.compMap_congr hfu rfl w' w)) hu').trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) hu hκu).symm)
    exact C.op.compAssocIso_natural (X := identityFunctor.obj A) (Y := Xo) (Z := Yo)
      (X' := identityFunctor.obj A') (Y' := Xo') (Z' := Yo') rfl rfl rfl rfl
      (identityFunctor.map f.src) f g (comp_eqToHom_refl _) w
  · exact (congrArg₂ (· ≫ ·) (hk₂.trans (C.op.compMap_congr (X := Xo) (X' := Xo') hfl rfl w' w))
      hl').trans (((Category.comp_id _).trans (Category.id_comp _).symm).trans
        (congrArg₂ (· ≫ ·) hl hκl).symm)

/-- The right identity of a defect whiskered on the left is that of the composite. -/
def idExpandRight : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
    C.op.whiskerLeftObj X (C.op.rightUnitObj Y) e ≅ C.op.rightUnitObj (C.op.compObj X Y e)
  | ⟨_, _, D⟩, ⟨_, _, E⟩, rfl => C.rightExpansionIso D E

/-- It lies over the inverse associator and the identity. -/
theorem idExpandRight_boundary : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
    upperFunctor.map (C.idExpandRight X Y e).hom =
        (C.op.compAssocIso X Y (identityFunctor.obj Y.tgt) e rfl).inv ∧
      lowerFunctor.map (C.idExpandRight X Y e).hom = 𝟙 (C.op.compObj X Y e)
  | ⟨_, _, D⟩, ⟨_, _, E⟩, rfl =>
    ⟨(C.rightExpansionIso_spec D E).1, (C.rightExpansionIso_spec D E).2.1⟩

/-- **The right identity expansion is natural.** -/
theorem idExpandRight_natural {X Y X' Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    (f : X ⟶ X') (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : f.tgt ≫ eqToHom e' =
      eqToHom e ≫ SectorHom.src ((C.op.rightUnitFunctor C.isRightTwist).map g)) :
    C.op.whiskerLeftMap e e' f ((C.op.rightUnitFunctor C.isRightTwist).map g) w' ≫
        (C.idExpandRight X' Y' e').hom =
      (C.idExpandRight X Y e).hom ≫
        (C.op.rightUnitFunctor C.isRightTwist).map (C.op.compMap e e' f g w) := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, N, E⟩ := Y
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', N', E'⟩ := Y'
  cases e
  cases e'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Yo : DefectObj := ⟨B, N, E⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo' : DefectObj := ⟨B', N', E'⟩
  let R := C.op.rightUnitFunctor C.isRightTwist
  let κ := C.op.compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w
  obtain ⟨hgu, hgl, hgt⟩ := (C.op.rightTwisting C.isRightTwist).functor_map_spec g
  obtain ⟨hκu, hκl, hκt⟩ := (C.op.rightTwisting C.isRightTwist).functor_map_spec κ
  obtain ⟨hu, hl, hW⟩ := C.rightExpansionIso_spec D E
  obtain ⟨hu', hl', hW'⟩ := C.rightExpansionIso_spec D' E'
  have hk₁ := C.op.upper_whiskerLeftMap (Y := Xo) (Y' := Xo') (H := C.op.rightUnitObj Yo)
    (H' := C.op.rightUnitObj Yo') rfl rfl f (R.map g) w'
  have hk₂ := C.op.lower_whiskerLeftMap (Y := Xo) (Y' := Xo') (H := C.op.rightUnitObj Yo)
    (H' := C.op.rightUnitObj Yo') rfl rfl f (R.map g) w'
  have hk₃ := C.op.isLeftWhiskerValue_whiskerLeftMap (Y := Xo) (Y' := Xo')
    (H := C.op.rightUnitObj Yo) (H' := C.op.rightUnitObj Yo') rfl rfl f (R.map g) w'
  dsimp only [Operations.IsLeftWhiskerValue] at hk₃
  rw [castSectorHom_eq_self (H := C.op.rightUnitObj Yo) (H' := C.op.rightUnitObj Yo') f.tgt
    (R.map g) w'] at hk₃
  have hms : SectorHom.src (R.map g) = g.src := congrArg DefectHom.src hgl
  show C.op.whiskerLeftMap (Y := Xo) (Y' := Xo') (H := C.op.rightUnitObj Yo)
      (H' := C.op.rightUnitObj Yo') rfl rfl f (R.map g) w' ≫ (C.rightExpansionIso D' E').hom =
    (C.rightExpansionIso D E).hom ≫ R.map κ
  have hm : ∀ v, SectorHom.toCLM (R.map g) (C.rightVacuumTwist E v) = C.rightVacuumTwist E'
      (SectorHom.toCLM (C.op.vacuumFunctor.map g) v) :=
    twist_comp_vacuumFunctor (D := E) (D' := E') (d := g) (u := C.rightTwist E)
      (u' := C.rightTwist E') (k := SectorHom.toCLM (R.map g)) hgt
  have hn : ∀ v, SectorHom.toCLM (R.map κ) (C.rightVacuumTwist (C.op.comp D E) v) =
      C.rightVacuumTwist (C.op.comp D' E') (SectorHom.toCLM (C.op.vacuumFunctor.map κ) v) :=
    twist_comp_vacuumFunctor (D := C.op.comp D E) (D' := C.op.comp D' E') (d := κ)
      (u := C.rightTwist (C.op.comp D E)) (u' := C.rightTwist (C.op.comp D' E'))
      (k := SectorHom.toCLM (R.map κ)) hκt
  have hp : Operations.RespectsVacuumMaps (C.presentation D E) (C.presentation D' E') f g κ := by
    have h := C.respectsVacuumMaps f g.tgt (castSrcIso (Y := Yo) (Y' := Yo') rfl rfl f.tgt g w)
      κ.iso (C.op.isFusedIso_compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w)
    rw [← castHom_eq_self (Y := Yo) (Y' := Yo') f.tgt g w]
    exact h
  refine IsRightIdentityExpansion.comm (O := C.op) (D := D) (E := E) (D' := D') (E' := E')
    (d := f) (e := g) (κ := κ) (m := R.map g) (i := (C.rightExpansionIso D E).hom) hW
    (i' := (C.rightExpansionIso D' E').hom) hW' hms hp hm hk₃ hn ?_ ?_
  · refine (congrArg₂ (· ≫ ·) (hk₁.trans (C.op.compMap_congr (Y := C.op.rightPairFunctor.obj Yo)
      (Y' := C.op.rightPairFunctor.obj Yo') rfl hgu w' w)) hu').trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) hu hκu).symm)
    refine (?_ : ∀ {a a' b b' : DefectObj} (i : a ≅ b) (i' : a' ≅ b') (x : a ⟶ a')
      (y : b ⟶ b'), x ≫ i'.hom = i.hom ≫ y → y ≫ i'.inv = i.inv ≫ x) _ _ _ _
        (C.op.compAssocIso_natural (X := Xo) (Y := Yo) (Z := identityFunctor.obj N)
      (X' := Xo') (Y' := Yo') (Z' := identityFunctor.obj N') rfl rfl rfl rfl f g
      (identityFunctor.map g.tgt) w (comp_eqToHom_refl _))
    intro a a' b b' i i' x y h
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
  · exact (congrArg₂ (· ≫ ·) (hk₂.trans (C.op.compMap_congr (Y := Yo) (Y' := Yo') rfl hgl w' w))
      hl').trans (((Category.comp_id _).trans (Category.id_comp _).symm).trans
        (congrArg₂ (· ≫ ·) hl hκl).symm)

/-- A right identity whiskered on the right is the left identity whiskered on the left. -/
def flip : ∀ (X Y : DefectObj) (e : X.tgt = Y.src),
    C.op.whiskerRightObj (C.op.rightUnitObj X) Y e ≅ C.op.whiskerLeftObj X (C.op.leftUnitObj Y) e
  | ⟨_, _, D⟩, ⟨_, _, E⟩, rfl => C.flipIso D E

/-- It lies over the identity below, and over the associator above, where the two nets in the
middle are one. -/
theorem flip_boundary {A B N : FiniteNet} (D : Defect A B) (E : Defect B N) :
    upperFunctor.map (C.flip ⟨A, B, D⟩ ⟨B, N, E⟩ rfl).hom =
        (C.op.compAssocIso ⟨A, B, D⟩ (identityFunctor.obj B) ⟨B, N, E⟩ rfl rfl).hom ∧
      lowerFunctor.map (C.flip ⟨A, B, D⟩ ⟨B, N, E⟩ rfl).hom =
        𝟙 (C.op.compObj ⟨A, B, D⟩ ⟨B, N, E⟩ rfl) :=
  ⟨(C.flipIso_spec D E).1, (C.flipIso_spec D E).2.1⟩

/-- **The flip is natural.** -/
theorem flip_natural {X Y X' Y' : DefectObj} (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src)
    (f : X ⟶ X') (g : Y ⟶ Y') (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w₁ : SectorHom.tgt ((C.op.rightUnitFunctor C.isRightTwist).map f) ≫ eqToHom e' =
      eqToHom e ≫ g.src)
    (w₂ : f.tgt ≫ eqToHom e' =
      eqToHom e ≫ SectorHom.src ((C.op.leftUnitFunctor C.isLeftTwist).map g)) :
    C.op.whiskerRightMap e e' ((C.op.rightUnitFunctor C.isRightTwist).map f) g w₁ ≫
        (C.flip X' Y' e').hom =
      (C.flip X Y e).hom ≫
        C.op.whiskerLeftMap e e' f ((C.op.leftUnitFunctor C.isLeftTwist).map g) w₂ := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B₀, N, E⟩ := Y
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₀', N', E'⟩ := Y'
  cases e
  cases e'
  let Xo : DefectObj := ⟨A, B, D⟩
  let Yo : DefectObj := ⟨B, N, E⟩
  let Xo' : DefectObj := ⟨A', B', D'⟩
  let Yo' : DefectObj := ⟨B', N', E'⟩
  let L := C.op.leftUnitFunctor C.isLeftTwist
  let R := C.op.rightUnitFunctor C.isRightTwist
  let κ := C.op.compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w
  obtain ⟨hfu, hfl, hft⟩ := (C.op.rightTwisting C.isRightTwist).functor_map_spec f
  obtain ⟨hgu, hgl, hgt⟩ := (C.op.leftTwisting C.isLeftTwist).functor_map_spec g
  obtain ⟨hu, hl, hW⟩ := C.flipIso_spec D E
  obtain ⟨hu', hl', hW'⟩ := C.flipIso_spec D' E'
  have hk₁ := C.op.upper_whiskerRightMap (H := C.op.rightUnitObj Xo)
    (H' := C.op.rightUnitObj Xo') (Y := Yo) (Y' := Yo') rfl rfl (R.map f) g w₁
  have hk₂ := C.op.lower_whiskerRightMap (H := C.op.rightUnitObj Xo)
    (H' := C.op.rightUnitObj Xo') (Y := Yo) (Y' := Yo') rfl rfl (R.map f) g w₁
  have hk₃ := C.op.isRightWhiskerValue_whiskerRightMap (H := C.op.rightUnitObj Xo)
    (H' := C.op.rightUnitObj Xo') (Y := Yo) (Y' := Yo') rfl rfl (R.map f) g w₁
  have hl₁ := C.op.upper_whiskerLeftMap (Y := Xo) (Y' := Xo') (H := C.op.leftUnitObj Yo)
    (H' := C.op.leftUnitObj Yo') rfl rfl f (L.map g) w₂
  have hl₂ := C.op.lower_whiskerLeftMap (Y := Xo) (Y' := Xo') (H := C.op.leftUnitObj Yo)
    (H' := C.op.leftUnitObj Yo') rfl rfl f (L.map g) w₂
  have hl₃ := C.op.isLeftWhiskerValue_whiskerLeftMap (Y := Xo) (Y' := Xo')
    (H := C.op.leftUnitObj Yo) (H' := C.op.leftUnitObj Yo') rfl rfl f (L.map g) w₂
  dsimp only [Operations.IsRightWhiskerValue] at hk₃
  rw [castHom_eq_self (Y := Yo) (Y' := Yo') (SectorHom.tgt (R.map f)) g w₁] at hk₃
  dsimp only [Operations.IsLeftWhiskerValue] at hl₃
  rw [castSectorHom_eq_self (H := C.op.leftUnitObj Yo) (H' := C.op.leftUnitObj Yo') f.tgt
    (L.map g) w₂] at hl₃
  have hfg : f.tgt = g.src := (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
  have hms : SectorHom.src (L.map g) = g.src := congrArg DefectHom.src hgl
  show C.op.whiskerRightMap (H := C.op.rightUnitObj Xo) (H' := C.op.rightUnitObj Xo') (Y := Yo)
      (Y' := Yo') rfl rfl (R.map f) g w₁ ≫ (C.flipIso D' E').hom =
    (C.flipIso D E).hom ≫ C.op.whiskerLeftMap (Y := Xo) (Y' := Xo') (H := C.op.leftUnitObj Yo)
      (H' := C.op.leftUnitObj Yo') rfl rfl f (L.map g) w₂
  have hm : ∀ v, SectorHom.toCLM (R.map f) (C.rightVacuumTwist D v) = C.rightVacuumTwist D'
      (SectorHom.toCLM (C.op.vacuumFunctor.map f) v) :=
    twist_comp_vacuumFunctor (D := D) (D' := D') (d := f) (u := C.rightTwist D)
      (u' := C.rightTwist D') (k := SectorHom.toCLM (R.map f)) hft
  have hn : ∀ v, SectorHom.toCLM (L.map g) (C.leftVacuumTwist E v) = C.leftVacuumTwist E'
      (SectorHom.toCLM (C.op.vacuumFunctor.map g) v) :=
    twist_comp_vacuumFunctor (D := E) (D' := E') (d := g) (u := C.leftTwist E)
      (u' := C.leftTwist E') (k := SectorHom.toCLM (L.map g)) hgt
  have hκ := C.op.isFusedIso_compMap (X := Xo) (X' := Xo') (Y := Yo) (Y' := Yo') rfl rfl f g w
  have hp : Operations.RespectsVacuumMaps (C.presentation D E) (C.presentation D' E') f g κ := by
    have h := C.respectsVacuumMaps f g.tgt (castSrcIso (Y := Yo) (Y' := Yo') rfl rfl f.tgt g w)
      κ.iso hκ
    rw [← castHom_eq_self (Y := Yo) (Y' := Yo') f.tgt g w]
    exact h
  refine IsFlipMap.comm (O := C.op) (D := D) (E := E) (D' := D') (E' := E') (G := C.gap)
    (d := f) (e := g) (κ := κ) (m₁ := R.map f) (m₂ := L.map g)
    (i := (C.flipIso D E).hom) hW (i' := (C.flipIso D' E').hom) hW'
    (C.isRightTwist_rightVacuumTwist D) (C.isRightTwist_rightVacuumTwist D') hfg hms hp
    (fun x => (hκ BiInterval.standard).1 x)
    (fun z => (hκ BiInterval.standard).2 z)
    hm hn hk₃ hl₃ ?_ ?_
  · refine (congrArg₂ (· ≫ ·) (hk₁.trans (C.op.compMap_congr hfu rfl w₁ w)) hu').trans
      (Eq.trans ?_ (congrArg₂ (· ≫ ·) hu (hl₁.trans (C.op.compMap_congr
        (Y := C.op.leftPairFunctor.obj Yo) (Y' := C.op.leftPairFunctor.obj Yo') rfl hgu w₂ w))
        ).symm)
    refine (C.op.compAssocIso_natural (X := Xo) (Y := identityFunctor.obj B) (Z := Yo)
      (X' := Xo') (Y' := identityFunctor.obj B') (Z' := Yo') rfl rfl rfl rfl f
      (identityFunctor.map f.tgt) g (comp_eqToHom_refl _) w).trans
      (congrArg (_ ≫ ·) (C.op.compMap_congr (Y := C.op.leftPairFunctor.obj Yo)
        (Y' := C.op.leftPairFunctor.obj Yo') rfl ?_ _ w))
    exact C.op.compMap_congr (congrArg identityFunctor.map hfg) rfl _ _
  · exact (congrArg₂ (· ≫ ·) (hk₂.trans (C.op.compMap_congr (X := Xo) (X' := Xo') hfl rfl w₁ w))
      hl').trans (((Category.comp_id _).trans (Category.id_comp _).symm).trans
        (congrArg₂ (· ≫ ·) hl (hl₂.trans (C.op.compMap_congr (Y := Yo) (Y' := Yo') rfl hgl w₂ w))
          ).symm)

/-- **The swap is natural** in isomorphisms of nets. -/
theorem swapIso_natural {A A' : FiniteNet} (α : A ⟶ A') :
    (C.op.leftUnitFunctor C.isLeftTwist).map (identityFunctor.map α) ≫ (C.swapIso A').hom =
      (C.swapIso A).hom ≫
        (C.op.rightUnitFunctor C.isRightTwist).map (identityFunctor.map α) := by
  let f := identityFunctor.map α
  obtain ⟨hfu, hfl, hft⟩ := (C.op.leftTwisting C.isLeftTwist).functor_map_spec f
  obtain ⟨hgu, hgl, hgt⟩ := (C.op.rightTwisting C.isRightTwist).functor_map_spec f
  obtain ⟨hu, hl, hT⟩ := C.swapIso_spec A
  obtain ⟨hu', hl', hT'⟩ := C.swapIso_spec A'
  refine Operations.sectorHom_eq ?_ ?_ fun v => DFunLike.congr_fun
    (hT.natural hT' α (K := SectorHom.toCLM ((C.op.leftUnitFunctor C.isLeftTwist).map f))
      (L := SectorHom.toCLM ((C.op.rightUnitFunctor C.isRightTwist).map f)) hft hgt) v
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hfu hu')).trans
      (Eq.trans ?_ ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hu hgu)).symm)
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hfl hl')).trans
      (Eq.trans ?_ ((Functor.map_comp _ _ _).trans (congrArg₂ (· ≫ ·) hl hgl)).symm)
    exact (Category.comp_id _).trans (Category.id_comp _).symm

end Choices

end FieldTheoryResults.ConformalNets

end
