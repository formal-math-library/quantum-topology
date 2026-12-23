/-
The coherence of identity expansions and flips of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.IdentityExpansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityNaturality.ExpansionAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.MonoidalWhiskers.RightFunctor
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FlipAssociativity

/-!
# Identity expansions, flips and associators at cells

For the chosen twists and presentations the identity expansions and the flip satisfy the axioms
that compare them with the associators.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.idExpandLeft_assoc`,
  `FieldTheoryResults.ConformalNets.Choices.idExpandRight_assoc`: the axiom [D3-25] and its variant.
* `FieldTheoryResults.ConformalNets.Choices.flip_assoc_expandLeft`,
  `FieldTheoryResults.ConformalNets.Choices.flip_assoc_expandRight`: the axiom [D3-26] and its variant.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Operations

/-- The inverse associator lies over the identities of the outer nets. -/
theorem compAssociator_inv_boundary (O : Operations) {A B C N : FiniteNet} (D : Defect A B)
    (E : Defect B C) (F : Defect C N) :
    (O.compAssociator D E F).inv.src = NetIso.id A.net ∧
      (O.compAssociator D E F).inv.tgt = NetIso.id N.net := by
  have h := (O.compAssociator D E F).inv_hom_id
  exact ⟨(Category.comp_id (X := A) (Y := A) _).symm.trans (congrArg DefectHom.src h),
    (Category.comp_id (X := N) (Y := N) _).symm.trans (congrArg DefectHom.tgt h)⟩

/-- The fusion of an identity of a net with a morphism is the fusion with the identity defect. -/
theorem isFusedSecond_compMap_identityFunctor (O : Operations) {A B : FiniteNet}
    {D D' : Defect A B} (φ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩) (hs : φ.src = NetIso.id A.net)
    (ht : φ.tgt = NetIso.id B.net) :
    O.IsFusedSecond (Defect.identity A) φ (O.leftPairFunctor.map φ) := by
  have w : DefectHom.tgt (𝟙 (⟨A, A, Defect.identity A⟩ : DefectObj)) ≫ eqToHom (rfl : A = A) =
      eqToHom (rfl : A = A) ≫ φ.src :=
    (comp_eqToHom_refl (𝟙 A)).trans (congrArg (eqToHom (rfl : A = A) ≫ ·) hs.symm)
  have h : identityFunctor.map (X := A) (Y := A) φ.src = 𝟙 (identityFunctor.obj A) :=
    (congrArg identityFunctor.map hs).trans (identityFunctor.map_id A)
  have e : O.leftPairFunctor.map φ = O.compMap (X := identityFunctor.obj A)
      (X' := identityFunctor.obj A) (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D'⟩) rfl rfl (𝟙 _) φ w :=
    O.compMap_congr (X := identityFunctor.obj A) (X' := identityFunctor.obj A) (Y := ⟨A, B, D⟩)
      (Y' := ⟨A, B, D'⟩) h rfl (comp_eqToHom_refl _) w
  rw [e]
  exact O.isFusedSecond_id_compMap (Defect.identity A) ht w

/-- The fusion of a morphism with an identity of a net is the fusion with the identity defect. -/
theorem isFusedFirst_compMap_identityFunctor (O : Operations) {A B : FiniteNet}
    {D D' : Defect A B} (φ : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A, B, D'⟩) (hs : φ.src = NetIso.id A.net)
    (ht : φ.tgt = NetIso.id B.net) :
    O.IsFusedFirst φ (Defect.identity B) (O.rightPairFunctor.map φ) := by
  have w : φ.tgt ≫ eqToHom (rfl : B = B) = eqToHom (rfl : B = B) ≫
      DefectHom.src (𝟙 (⟨B, B, Defect.identity B⟩ : DefectObj)) :=
    (congrArg (· ≫ eqToHom (rfl : B = B)) ht).trans (comp_eqToHom_refl (𝟙 B))
  have h : identityFunctor.map (X := B) (Y := B) φ.tgt = 𝟙 (identityFunctor.obj B) :=
    (congrArg identityFunctor.map ht).trans (identityFunctor.map_id B)
  have e : O.rightPairFunctor.map φ = O.compMap (X := ⟨A, B, D⟩) (X' := ⟨A, B, D'⟩)
      (Y := identityFunctor.obj B) (Y' := identityFunctor.obj B) rfl rfl φ (𝟙 _) w :=
    O.compMap_congr (X := ⟨A, B, D⟩) (X' := ⟨A, B, D'⟩) (Y := identityFunctor.obj B)
      (Y' := identityFunctor.obj B) rfl h (comp_eqToHom_refl _) w
  rw [e]
  exact O.isFusedFirst_compMap_id hs (Defect.identity B) w

end Operations

namespace Choices

variable (K : Choices) {A B C N : FiniteNet}

/-- **[D3-25]: the left identity expansions and the associators.** -/
theorem idExpandLeft_assoc (D : Defect A B) (E : Defect B C) (F : Defect C N)
    (w : SectorHom.tgt (K.idExpandLeft ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj))) :
    K.op.whiskerRightMap
        (H := K.op.whiskerRightObj (K.op.leftUnitObj ⟨A, B, D⟩) ⟨B, C, E⟩ rfl)
        (H' := K.op.leftUnitObj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl)) (Y := ⟨C, N, F⟩)
        (Y' := ⟨C, N, F⟩) rfl rfl (K.idExpandLeft ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom (𝟙 _) w ≫
      (K.idExpandLeft (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F⟩ rfl).hom ≫
        (K.op.leftUnitFunctor K.isLeftTwist).map
          (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom =
      (Operations.whiskerAssocRightIso K.presentationFamily (K.op.leftUnitObj ⟨A, B, D⟩)
        ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom ≫
        (K.idExpandLeft ⟨A, B, D⟩ (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl).hom := by
  obtain ⟨hu, hl, hW⟩ := K.leftExpansionIso_spec D E
  obtain ⟨hu₂, hl₂, hW₂⟩ := K.leftExpansionIso_spec (K.op.comp D E) F
  obtain ⟨hu₃, hl₃, hW₃⟩ := K.leftExpansionIso_spec D (K.op.comp E F)
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerRight (K.op.leftUnit D) E) (H' := K.op.leftUnit (K.op.comp D E))
    (K.idExpandLeft ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom F
    (φ := (K.op.compAssociator (Defect.identity A) D E).hom) (φ₂ := 𝟙 _) hu hl rfl w
  let α := (K.op.compAssociator D E F).hom
  obtain ⟨hαu, hαl, hαt⟩ := (K.op.leftTwisting K.isLeftTwist).functor_map_spec α
  have hmu : Operations.IsFusedSecond K.op (Defect.identity A) α
      (upperFunctor.map ((K.op.leftUnitFunctor K.isLeftTwist).map α)) := by
    have e : upperFunctor.map ((K.op.leftUnitFunctor K.isLeftTwist).map α) =
        K.op.leftPairFunctor.map α := hαu
    rw [e]
    exact K.op.isFusedSecond_compMap_identityFunctor α rfl rfl
  exact IsLeftIdentityExpansion.assoc (K.isAssociativeTriple D E F)
    (K.isLeftTwist_leftVacuumTwist D) (K.isLeftTwist_leftVacuumTwist (K.op.comp D E)) hW
    hu₂ hl₂ hW₂ hu₃ hl₃ hW₃ h₁ h₂.eq_id h₃ hmu hαl
    (twist_comp_vacuumFunctor (d := α) (u := K.leftTwist _) (u' := K.leftTwist _) hαt)

/-- **[D3-25], the variant: the right identity expansions and the associators.** -/
theorem idExpandRight_assoc (D : Defect A B) (E : Defect B C) (F : Defect C N)
    (w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫
        SectorHom.src (K.idExpandRight ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom) :
    (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
        (K.op.rightUnitObj ⟨C, N, F⟩) rfl rfl).hom ≫
      K.op.whiskerLeftMap
          (H := K.op.whiskerLeftObj ⟨B, C, E⟩ (K.op.rightUnitObj ⟨C, N, F⟩) rfl)
          (H' := K.op.rightUnitObj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl))
          (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (𝟙 _)
          (K.idExpandRight ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom w ≫
        (K.idExpandRight ⟨A, B, D⟩ (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl).hom =
      (K.idExpandRight (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F⟩ rfl).hom ≫
        (K.op.rightUnitFunctor K.isRightTwist).map
          (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom := by
  obtain ⟨hu, hl, hW⟩ := K.rightExpansionIso_spec E F
  obtain ⟨hu₂, hl₂, hW₂⟩ := K.rightExpansionIso_spec D (K.op.comp E F)
  obtain ⟨hu₃, hl₃, hW₃⟩ := K.rightExpansionIso_spec (K.op.comp D E) F
  have hx₁ := K.op.upper_whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
    (H := K.op.whiskerLeftObj ⟨B, C, E⟩ (K.op.rightUnitObj ⟨C, N, F⟩) rfl)
    (H' := K.op.rightUnitObj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl)) rfl rfl (𝟙 _)
    (K.idExpandRight ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom w
  obtain ⟨-, h₂, h₃⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerLeft E (K.op.rightUnit F)) (K' := K.op.rightUnit (K.op.comp E F))
    (K.idExpandRight ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom
    (φ := (K.op.compAssociator E F (Defect.identity N)).inv) (φ₂ := 𝟙 _) hu hl
    (K.op.compAssociator_inv_boundary E F (Defect.identity N)).2 w
  let α := (K.op.compAssociator D E F).hom
  obtain ⟨hαu, hαl, hαt⟩ := (K.op.rightTwisting K.isRightTwist).functor_map_spec α
  have hmu : Operations.IsFusedFirst K.op α (Defect.identity N)
      (upperFunctor.map ((K.op.rightUnitFunctor K.isRightTwist).map α)) := by
    have e : upperFunctor.map ((K.op.rightUnitFunctor K.isRightTwist).map α) =
        K.op.rightPairFunctor.map α := hαu
    rw [e]
    exact K.op.isFusedFirst_compMap_identityFunctor α rfl rfl
  let g := K.op.compFunctor.mapIso (StrictPullback.isoMk
    (x := (⟨⟨A, B, D⟩, ⟨B, N, K.op.comp (K.op.comp E F) (Defect.identity N)⟩, rfl⟩ : DefectPairs))
    (y := ⟨⟨A, B, D⟩, ⟨B, N, K.op.comp E (K.op.comp F (Defect.identity N))⟩, rfl⟩)
    (Iso.refl _) (K.op.compAssociator E F (Defect.identity N)) rfl)
  refine IsRightIdentityExpansion.assoc (K.isAssociativeTriple D E F) hl hW hu₂ hl₂ hW₂ hu₃ hl₃
    hW₃ (g := g) (K.op.isFusedSecond_id_compMap D rfl _) ?_ h₂.eq_id h₃ hmu hαl
    (twist_comp_vacuumFunctor (d := α) (u := K.rightTwist _) (u' := K.rightTwist _) hαt)
  exact hx₁.trans (K.op.compMap_congr rfl hu w ((comp_eqToHom_refl (𝟙 B)).trans
    (congrArg (eqToHom (rfl : B = B) ≫ ·)
      (K.op.compAssociator_inv_boundary E F (Defect.identity N)).1.symm)))

/-- **[D3-26]: flips, left identity expansions and the associators.** -/
theorem flip_assoc_expandLeft (D : Defect A B) (E : Defect B C) (F : Defect C N)
    (w : SectorHom.tgt (K.flip ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫
        SectorHom.src (K.idExpandLeft ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom) :
    K.op.whiskerRightMap
        (H := K.op.whiskerRightObj (K.op.rightUnitObj ⟨A, B, D⟩) ⟨B, C, E⟩ rfl)
        (H' := K.op.whiskerLeftObj ⟨A, B, D⟩ (K.op.leftUnitObj ⟨B, C, E⟩) rfl) (Y := ⟨C, N, F⟩)
        (Y' := ⟨C, N, F⟩) rfl rfl (K.flip ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom (𝟙 _) w ≫
      (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩ (K.op.leftUnitObj ⟨B, C, E⟩) ⟨C, N, F⟩ rfl rfl).hom ≫
        K.op.whiskerLeftMap
          (H := K.op.whiskerRightObj (K.op.leftUnitObj ⟨B, C, E⟩) ⟨C, N, F⟩ rfl)
          (H' := K.op.leftUnitObj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl))
          (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (𝟙 _)
          (K.idExpandLeft ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom w' =
      (Operations.whiskerAssocRightIso K.presentationFamily (K.op.rightUnitObj ⟨A, B, D⟩)
        ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom ≫
        (K.flip ⟨A, B, D⟩ (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl).hom := by
  obtain ⟨hu, hl, hW⟩ := K.flipIso_spec D E
  obtain ⟨hu', hl', hW'⟩ := K.flipIso_spec D (K.op.comp E F)
  obtain ⟨hxu, hxl, hx⟩ := K.leftExpansionIso_spec E F
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerRight (K.op.rightUnit D) E) (H' := K.op.whiskerLeft D (K.op.leftUnit E))
    (K.flip ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom F
    (φ := (K.op.compAssociator D (Defect.identity B) E).hom) (φ₂ := 𝟙 _) hu hl rfl w
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerRight (K.op.leftUnit E) F) (K' := K.op.leftUnit (K.op.comp E F))
    (K.idExpandLeft ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom
    (φ := (K.op.compAssociator (Defect.identity B) E F).hom) (φ₂ := 𝟙 _) hxu hxl rfl w'
  exact flip_assoc_left K.gap (K.isAssociativeTriple D E F) (K.isRightTwist_rightVacuumTwist D)
    (K.isLeftTwist_leftVacuumTwist E) hW hu' hl' hW' (congrArg DefectHom.src hxl) hx h₁
    h₂.eq_id h₃ h₁' h₂'.eq_id h₃'

/-- **[D3-26], the variant: flips, right identity expansions and the associators.** -/
theorem flip_assoc_expandRight (D : Defect A B) (E : Defect B C) (F : Defect C N)
    (w : SectorHom.tgt (K.idExpandRight ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (K.flip ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom) :
    K.op.whiskerRightMap
        (H := K.op.whiskerLeftObj ⟨A, B, D⟩ (K.op.rightUnitObj ⟨B, C, E⟩) rfl)
        (H' := K.op.rightUnitObj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl)) (Y := ⟨C, N, F⟩)
        (Y' := ⟨C, N, F⟩) rfl rfl (K.idExpandRight ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom (𝟙 _) w ≫
      (K.flip (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F⟩ rfl).hom ≫
        (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
          (K.op.leftUnitObj ⟨C, N, F⟩) rfl rfl).hom =
      (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩ (K.op.rightUnitObj ⟨B, C, E⟩) ⟨C, N, F⟩
        rfl rfl).hom ≫
        K.op.whiskerLeftMap
          (H := K.op.whiskerRightObj (K.op.rightUnitObj ⟨B, C, E⟩) ⟨C, N, F⟩ rfl)
          (H' := K.op.whiskerLeftObj ⟨B, C, E⟩ (K.op.leftUnitObj ⟨C, N, F⟩) rfl)
          (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (𝟙 _)
          (K.flip ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom w' := by
  obtain ⟨hu, hl, hW⟩ := K.flipIso_spec E F
  obtain ⟨hu', hl', hW'⟩ := K.flipIso_spec (K.op.comp D E) F
  obtain ⟨hxu, hxl, hx⟩ := K.rightExpansionIso_spec D E
  obtain ⟨-, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerLeft D (K.op.rightUnit E)) (H' := K.op.rightUnit (K.op.comp D E))
    (K.idExpandRight ⟨A, B, D⟩ ⟨B, C, E⟩ rfl).hom F
    (φ := (K.op.compAssociator D E (Defect.identity C)).inv) (φ₂ := 𝟙 _) hxu hxl
    (K.op.compAssociator_inv_boundary D E (Defect.identity C)).1 w
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerRight (K.op.rightUnit E) F) (K' := K.op.whiskerLeft E (K.op.leftUnit F))
    (K.flip ⟨B, C, E⟩ ⟨C, N, F⟩ rfl).hom
    (φ := (K.op.compAssociator E (Defect.identity C) F).hom) (φ₂ := 𝟙 _) hu hl rfl w'
  let i := K.idExpandRight ⟨A, B, D⟩ ⟨B, C, E⟩ rfl
  let k := K.op.whiskerRightFunctor.mapIso (StrictPullback.isoMk
    (x := (⟨K.op.whiskerLeftObj ⟨A, B, D⟩ (K.op.rightUnitObj ⟨B, C, E⟩) rfl, ⟨C, N, F⟩, rfl⟩ :
      RightWhiskerPairs))
    (y := ⟨K.op.rightUnitObj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl), ⟨C, N, F⟩, rfl⟩)
    i (Iso.refl _) w)
  have hiu : upperFunctor.map i.inv = (K.op.compAssociator D E (Defect.identity C)).hom :=
    congrArg Iso.inv (Iso.ext hxu :
      upperFunctor.mapIso i = (K.op.compAssociator D E (Defect.identity C)).symm)
  have w₀ : SectorHom.tgt i.inv ≫ eqToHom (rfl : C = C) =
      eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj)) :=
    (congrArg (· ≫ eqToHom (rfl : C = C)) ((congrArg DefectHom.tgt hiu).trans
      (K.op.compAssocIso_boundary ⟨A, B, D⟩ ⟨B, C, E⟩ (identityFunctor.obj C) rfl rfl).2 :
        SectorHom.tgt i.inv = NetIso.id C.net)).trans (comp_eqToHom_refl (𝟙 C))
  obtain ⟨hv, -, -⟩ := K.op.whiskerRightMap_id_spec (H := K.op.rightUnit (K.op.comp D E))
    (H' := K.op.whiskerLeft D (K.op.rightUnit E)) i.inv F
    (φ := (K.op.compAssociator D E (Defect.identity C)).hom) hiu rfl rfl w₀
  have hk₁ : Operations.IsFusedFirst K.op (K.op.compAssociator D E (Defect.identity C)).hom F
      (upperFunctor.map k.inv) := hv
  exact flip_assoc_right K.gap (K.isAssociativeTriple D E F) (K.isRightTwist_rightVacuumTwist E)
    (K.isRightTwist_rightVacuumTwist (K.op.comp D E)) (congrArg DefectHom.src hl) hW hu' hl' hW'
    hx (k := k) hk₁ h₂.eq_id h₃ h₁' h₂'.eq_id h₃'

end Choices

end FieldTheoryResults.ConformalNets

end
