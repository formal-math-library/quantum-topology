/-
The coherence of the expansions and associators of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Expansions
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.WhiskeredCells
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.WhiskerPentagon

/-!
# Expansions, associators and their pentagons at cells

For the chosen presentations the values of the whiskers at expansions and associators satisfy the
axioms on vertical identity expansions and associators and the pentagons.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.expandRight_assoc`,
  `FieldTheoryResults.ConformalNets.Choices.expandLeft_assoc`,
  `FieldTheoryResults.ConformalNets.Choices.expand_middle_assoc`: expansions and associators.
* `FieldTheoryResults.ConformalNets.Choices.whiskerAssocRight_pentagon`,
  `FieldTheoryResults.ConformalNets.Choices.whiskerAssocLeft_pentagon`,
  `FieldTheoryResults.ConformalNets.Choices.whiskerAssocMiddle_right`,
  `FieldTheoryResults.ConformalNets.Choices.whiskerAssocMiddle_left`,
  `FieldTheoryResults.ConformalNets.Choices.compAssocIso_pentagon`: the pentagons.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (K : Choices) {A B C N M : FiniteNet}

/-- The chosen presentations at composable objects of the category of defects. -/
abbrev presentationFamily : K.op.PresentationFamily :=
  fun X _ e => K.presentation X.defect (castSrc e)

/-- They respect the maps of vacuum sectors. -/
theorem isNaturalFamily_presentationFamily : K.op.IsNaturalFamily K.presentationFamily :=
  fun e e' f g w => K.respectsVacuumMaps f g.tgt (castSrcIso e e' f.tgt g w)
    (K.op.compMap e e' f g w).iso (K.op.isFusedIso_compMap e e' f g w)


/-- **[D3-9]: the right expansions and the associators of right whiskers.** -/
theorem expandRight_assoc (D : Defect A B) (E : Defect B C) (F : Defect C N)
    (w : SectorHom.tgt (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj))) :
    K.op.whiskerRightMap
        (H := K.op.whiskerRightObj (K.op.vacuumFunctor.obj ⟨A, B, D⟩) ⟨B, C, E⟩ rfl)
        (H' := K.op.vacuumFunctor.obj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl)) (Y := ⟨C, N, F⟩)
        (Y' := ⟨C, N, F⟩) rfl rfl
        (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom (𝟙 _) w ≫
      (K.expandRight (X := K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) (Y := ⟨C, N, F⟩) rfl).hom ≫
        K.op.vacuumFunctor.map (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom =
      (Operations.whiskerAssocRightIso K.presentationFamily (K.op.vacuumFunctor.obj ⟨A, B, D⟩)
        ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom ≫
        (K.expandRight (X := ⟨A, B, D⟩) (Y := K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl).hom := by
  obtain ⟨hu, hl⟩ := K.expandRight_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerRight (K.op.vacuum D) E) (H' := K.op.vacuum (K.op.comp D E))
    (K.expandRight (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom F hu hl rfl w
  exact Operations.expansionRight_assoc (K.isAssociativeTriple D E F)
    h₁.eq_id h₂.eq_id h₃

/-- **[D3-9], the variant: the left expansions and the associators of left whiskers.** -/
theorem expandLeft_assoc (D : Defect A B) (E : Defect B C) (F : Defect C N)
    (w : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫
        SectorHom.src (K.expandLeft (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl).hom) :
    (K.expandLeft (X := K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) (Y := ⟨C, N, F⟩) rfl).hom ≫
        K.op.vacuumFunctor.map (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom =
      (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
        (K.op.vacuumFunctor.obj ⟨C, N, F⟩) rfl rfl).hom ≫
        K.op.whiskerLeftMap
          (H := K.op.whiskerLeftObj ⟨B, C, E⟩ (K.op.vacuumFunctor.obj ⟨C, N, F⟩) rfl)
          (H' := K.op.vacuumFunctor.obj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl))
          (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (𝟙 _)
          (K.expandLeft (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl).hom w ≫
        (K.expandLeft (X := ⟨A, B, D⟩) (Y := K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl).hom := by
  obtain ⟨hu, hl⟩ := K.expandLeft_boundary (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerLeftMap_id_spec D (K := K.op.whiskerLeft E (K.op.vacuum F))
    (K' := K.op.vacuum (K.op.comp E F))
    (K.expandLeft (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl).hom hu hl rfl w
  exact Operations.expansionLeft_assoc (K.isAssociativeTriple D E F) h₁.eq_id h₂.eq_id h₃

/-- **[D3-10]: the two expansions and the middle associator.** -/
theorem expand_middle_assoc (D : Defect A B) (E : Defect B C) (F : Defect C N)
    (w : SectorHom.tgt (K.expandLeft (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom ≫
      eqToHom (rfl : C = C) = eqToHom (rfl : C = C) ≫ DefectHom.src (𝟙 (⟨C, N, F⟩ : DefectObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫
        SectorHom.src (K.expandRight (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl).hom) :
    K.op.whiskerRightMap
        (H := K.op.whiskerLeftObj ⟨A, B, D⟩ (K.op.vacuumFunctor.obj ⟨B, C, E⟩) rfl)
        (H' := K.op.vacuumFunctor.obj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl)) (Y := ⟨C, N, F⟩)
        (Y' := ⟨C, N, F⟩) rfl rfl
        (K.expandLeft (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom (𝟙 _) w ≫
      (K.expandRight (X := K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) (Y := ⟨C, N, F⟩) rfl).hom ≫
        K.op.vacuumFunctor.map (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom =
      (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩ (K.op.vacuumFunctor.obj ⟨B, C, E⟩) ⟨C, N, F⟩
        rfl rfl).hom ≫
        K.op.whiskerLeftMap
          (H := K.op.whiskerRightObj (K.op.vacuumFunctor.obj ⟨B, C, E⟩) ⟨C, N, F⟩ rfl)
          (H' := K.op.vacuumFunctor.obj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl))
          (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩) rfl rfl (𝟙 _)
          (K.expandRight (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl).hom w' ≫
        (K.expandLeft (X := ⟨A, B, D⟩) (Y := K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl).hom := by
  obtain ⟨hu, hl⟩ := K.expandLeft_boundary (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerLeft D (K.op.vacuum E)) (H' := K.op.vacuum (K.op.comp D E))
    (K.expandLeft (X := ⟨A, B, D⟩) (Y := ⟨B, C, E⟩) rfl).hom F hu hl rfl w
  obtain ⟨hu', hl'⟩ := K.expandRight_boundary (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerRight (K.op.vacuum E) F) (K' := K.op.vacuum (K.op.comp E F))
    (K.expandRight (X := ⟨B, C, E⟩) (Y := ⟨C, N, F⟩) rfl).hom hu' hl' rfl w'
  exact Operations.expansion_middle_assoc (K.isAssociativeTriple D E F) h₁.eq_id h₂.eq_id h₃
    h₁'.eq_id h₂'.eq_id h₃'

/-- **[D3-17]: the pentagon of composable defects.** -/
theorem compAssocIso_pentagon (D : Defect A B) (E : Defect B C) (F : Defect C N) (G : Defect N M)
    (w : DefectHom.tgt (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom ≫
      eqToHom (rfl : N = N) = eqToHom (rfl : N = N) ≫ DefectHom.src (𝟙 (⟨N, M, G⟩ : DefectObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫
        DefectHom.src (K.op.compAssocIso ⟨B, C, E⟩ ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom) :
    (K.op.compAssocIso (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom ≫
        (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ (K.op.compObj ⟨C, N, F⟩ ⟨N, M, G⟩ rfl)
          rfl rfl).hom =
      K.op.compMap (X := K.op.compObj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F⟩ rfl)
          (X' := K.op.compObj ⟨A, B, D⟩ (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl)
          (Y := ⟨N, M, G⟩) (Y' := ⟨N, M, G⟩) rfl rfl
          (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom (𝟙 _) w ≫
        (K.op.compAssocIso ⟨A, B, D⟩ (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) ⟨N, M, G⟩
          rfl rfl).hom ≫
        K.op.compMap (X := ⟨A, B, D⟩) (X' := ⟨A, B, D⟩)
          (Y := K.op.compObj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) ⟨N, M, G⟩ rfl)
          (Y' := K.op.compObj ⟨B, C, E⟩ (K.op.compObj ⟨C, N, F⟩ ⟨N, M, G⟩ rfl) rfl) rfl rfl
          (𝟙 _) (K.op.compAssocIso ⟨B, C, E⟩ ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom w' :=
  Operations.compAssociator_pentagon
    (K.op.isFusedFirst_compMap_id (φ := (K.op.compAssociator D E F).hom) rfl G w)
    (K.op.isFusedSecond_id_compMap D (φ := (K.op.compAssociator E F G).hom) rfl w')

/-- **[D3-15]: the pentagon of right whiskers.** -/
theorem whiskerAssocRight_pentagon {D D₂ : Defect A B} (H : DefectSector D D₂) (E : Defect B C)
    (F : Defect C N) (G : Defect N M)
    (w : SectorHom.tgt (Operations.whiskerAssocRightIso K.presentationFamily ⟨A, B, D, D₂, H⟩
        ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom ≫ eqToHom (rfl : N = N) =
      eqToHom (rfl : N = N) ≫ DefectHom.src (𝟙 (⟨N, M, G⟩ : DefectObj)))
    (w' : SectorHom.tgt (𝟙 (⟨A, B, D, D₂, H⟩ : SectorObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫
        DefectHom.src (K.op.compAssocIso ⟨B, C, E⟩ ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom) :
    (Operations.whiskerAssocRightIso K.presentationFamily
        (K.op.whiskerRightObj ⟨A, B, D, D₂, H⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom ≫
      (Operations.whiskerAssocRightIso K.presentationFamily ⟨A, B, D, D₂, H⟩ ⟨B, C, E⟩
        (K.op.compObj ⟨C, N, F⟩ ⟨N, M, G⟩ rfl) rfl rfl).hom =
      K.op.whiskerRightMap
          (H := K.op.whiskerRightObj (K.op.whiskerRightObj ⟨A, B, D, D₂, H⟩ ⟨B, C, E⟩ rfl)
            ⟨C, N, F⟩ rfl)
          (H' := K.op.whiskerRightObj ⟨A, B, D, D₂, H⟩ (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl)
          (Y := ⟨N, M, G⟩) (Y' := ⟨N, M, G⟩) rfl rfl
          (Operations.whiskerAssocRightIso K.presentationFamily ⟨A, B, D, D₂, H⟩ ⟨B, C, E⟩
            ⟨C, N, F⟩ rfl rfl).hom (𝟙 _) w ≫
        (Operations.whiskerAssocRightIso K.presentationFamily ⟨A, B, D, D₂, H⟩
          (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) ⟨N, M, G⟩ rfl rfl).hom ≫
        K.op.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A, B, D, D₂, H⟩)
          (Y := K.op.compObj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) ⟨N, M, G⟩ rfl)
          (Y' := K.op.compObj ⟨B, C, E⟩ (K.op.compObj ⟨C, N, F⟩ ⟨N, M, G⟩ rfl) rfl) rfl rfl
          (𝟙 _) (K.op.compAssocIso ⟨B, C, E⟩ ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom w' := by
  obtain ⟨hu, hl⟩ := Operations.whiskerAssocRightIso_boundary K.presentationFamily
    ⟨A, B, D, D₂, H⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerRight (K.op.whiskerRight H E) F)
    (H' := K.op.whiskerRight H (K.op.comp E F))
    (φ := (K.op.compAssociator D E F).hom) (φ₂ := (K.op.compAssociator D₂ E F).hom)
    (Operations.whiskerAssocRightIso K.presentationFamily ⟨A, B, D, D₂, H⟩ ⟨B, C, E⟩
      ⟨C, N, F⟩ rfl rfl).hom G hu hl rfl w
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerRightMap_id_left_spec H
    (K.op.compAssociator E F G).hom rfl w'
  exact Operations.whiskerCompositeRight_pentagon H (K.isAssociativeTriple E F G) h₁ h₂ h₃ h₁'
    h₂' h₃'

/-- **[D3-15], the variant: the pentagon of left whiskers.** -/
theorem whiskerAssocLeft_pentagon (D : Defect A B) (E : Defect B C) (F : Defect C N)
    {G G₂ : Defect N M} (L : DefectSector G G₂)
    (w : DefectHom.tgt (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom ≫
      eqToHom (rfl : N = N) =
        eqToHom (rfl : N = N) ≫ SectorHom.src (𝟙 (⟨N, M, G, G₂, L⟩ : SectorObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (Operations.whiskerAssocLeftIso K.presentationFamily
        ⟨B, C, E⟩ ⟨C, N, F⟩ ⟨N, M, G, G₂, L⟩ rfl rfl).hom) :
    (Operations.whiskerAssocLeftIso K.presentationFamily (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl)
        ⟨C, N, F⟩ ⟨N, M, G, G₂, L⟩ rfl rfl).hom ≫
      (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
        (K.op.whiskerLeftObj ⟨C, N, F⟩ ⟨N, M, G, G₂, L⟩ rfl) rfl rfl).hom =
      K.op.whiskerLeftMap
          (Y := K.op.compObj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F⟩ rfl)
          (Y' := K.op.compObj ⟨A, B, D⟩ (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) rfl)
          (H := ⟨N, M, G, G₂, L⟩) (H' := ⟨N, M, G, G₂, L⟩) rfl rfl
          (K.op.compAssocIso ⟨A, B, D⟩ ⟨B, C, E⟩ ⟨C, N, F⟩ rfl rfl).hom (𝟙 _) w ≫
        (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩
          (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) ⟨N, M, G, G₂, L⟩ rfl rfl).hom ≫
        K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
          (H := K.op.whiskerLeftObj (K.op.compObj ⟨B, C, E⟩ ⟨C, N, F⟩ rfl) ⟨N, M, G, G₂, L⟩ rfl)
          (H' := K.op.whiskerLeftObj ⟨B, C, E⟩
            (K.op.whiskerLeftObj ⟨C, N, F⟩ ⟨N, M, G, G₂, L⟩ rfl) rfl) rfl rfl (𝟙 _)
          (Operations.whiskerAssocLeftIso K.presentationFamily ⟨B, C, E⟩ ⟨C, N, F⟩
            ⟨N, M, G, G₂, L⟩ rfl rfl).hom w' := by
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerLeftMap_id_right_spec
    (K.op.compAssociator D E F).hom rfl L w
  obtain ⟨hu, hl⟩ := Operations.whiskerAssocLeftIso_boundary K.presentationFamily
    ⟨B, C, E⟩ ⟨C, N, F⟩ ⟨N, M, G, G₂, L⟩ rfl rfl
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerLeft (K.op.comp E F) L) (K' := K.op.whiskerLeft E (K.op.whiskerLeft F L))
    (φ := (K.op.compAssociator E F G).hom) (φ₂ := (K.op.compAssociator E F G₂).hom)
    (Operations.whiskerAssocLeftIso K.presentationFamily ⟨B, C, E⟩ ⟨C, N, F⟩
      ⟨N, M, G, G₂, L⟩ rfl rfl).hom hu hl rfl w'
  exact Operations.whiskerCompositeLeft_pentagon L (K.isAssociativeTriple D E F) h₁ h₂ h₃ h₁'
    h₂' h₃'

/-- **[D3-16]: the pentagon of a left whisker and two right ones.** -/
theorem whiskerAssocMiddle_right (D : Defect A B) {E E₂ : Defect B C} (H : DefectSector E E₂)
    (F : Defect C N) (G : Defect N M)
    (w : SectorHom.tgt (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩ ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩
        rfl rfl).hom ≫ eqToHom (rfl : N = N) =
      eqToHom (rfl : N = N) ≫ DefectHom.src (𝟙 (⟨N, M, G⟩ : DefectObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (Operations.whiskerAssocRightIso K.presentationFamily
        ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom) :
    (Operations.whiskerAssocRightIso K.presentationFamily
        (K.op.whiskerLeftObj ⟨A, B, D⟩ ⟨B, C, E, E₂, H⟩ rfl) ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl).hom ≫
      (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩ ⟨B, C, E, E₂, H⟩
        (K.op.compObj ⟨C, N, F⟩ ⟨N, M, G⟩ rfl) rfl rfl).hom =
      K.op.whiskerRightMap
          (H := K.op.whiskerRightObj (K.op.whiskerLeftObj ⟨A, B, D⟩ ⟨B, C, E, E₂, H⟩ rfl)
            ⟨C, N, F⟩ rfl)
          (H' := K.op.whiskerLeftObj ⟨A, B, D⟩
            (K.op.whiskerRightObj ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩ rfl) rfl)
          (Y := ⟨N, M, G⟩) (Y' := ⟨N, M, G⟩) rfl rfl
          (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩ ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩ rfl rfl).hom (𝟙 _)
          w ≫
        (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩
          (K.op.whiskerRightObj ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩ rfl) ⟨N, M, G⟩ rfl rfl).hom ≫
        K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
          (H := K.op.whiskerRightObj (K.op.whiskerRightObj ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩ rfl)
            ⟨N, M, G⟩ rfl)
          (H' := K.op.whiskerRightObj ⟨B, C, E, E₂, H⟩ (K.op.compObj ⟨C, N, F⟩ ⟨N, M, G⟩ rfl) rfl)
          rfl rfl (𝟙 _)
          (Operations.whiskerAssocRightIso K.presentationFamily ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩
            ⟨N, M, G⟩ rfl rfl).hom w' := by
  obtain ⟨hu, hl⟩ := K.op.whiskerAssocMiddleIso_boundary ⟨A, B, D⟩ ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩
    rfl rfl
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerRight (K.op.whiskerLeft D H) F)
    (H' := K.op.whiskerLeft D (K.op.whiskerRight H F))
    (φ := (K.op.compAssociator D E F).hom) (φ₂ := (K.op.compAssociator D E₂ F).hom)
    (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩ ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩ rfl rfl).hom G hu hl rfl w
  obtain ⟨hu', hl'⟩ := Operations.whiskerAssocRightIso_boundary K.presentationFamily
    ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩ ⟨N, M, G⟩ rfl rfl
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerRight (K.op.whiskerRight H F) G)
    (K' := K.op.whiskerRight H (K.op.comp F G))
    (φ := (K.op.compAssociator E F G).hom) (φ₂ := (K.op.compAssociator E₂ F G).hom)
    (Operations.whiskerAssocRightIso K.presentationFamily ⟨B, C, E, E₂, H⟩ ⟨C, N, F⟩
      ⟨N, M, G⟩ rfl rfl).hom hu' hl' rfl w'
  exact Operations.whiskerAssociator_pentagon_right D H (K.presentation F G) h₁ h₂ h₃ h₁' h₂' h₃'

/-- **[D3-16], the variant: the pentagon of two left whiskers and a right one.** -/
theorem whiskerAssocMiddle_left (D : Defect A B) (E : Defect B C) {F F₂ : Defect C N}
    (H : DefectSector F F₂) (G : Defect N M)
    (w : SectorHom.tgt (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
        ⟨C, N, F, F₂, H⟩ rfl rfl).hom ≫ eqToHom (rfl : N = N) =
      eqToHom (rfl : N = N) ≫ DefectHom.src (𝟙 (⟨N, M, G⟩ : DefectObj)))
    (w' : DefectHom.tgt (𝟙 (⟨A, B, D⟩ : DefectObj)) ≫ eqToHom (rfl : B = B) =
      eqToHom (rfl : B = B) ≫ SectorHom.src (K.op.whiskerAssocMiddleIso ⟨B, C, E⟩
        ⟨C, N, F, F₂, H⟩ ⟨N, M, G⟩ rfl rfl).hom) :
    (K.op.whiskerAssocMiddleIso (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F, F₂, H⟩
        ⟨N, M, G⟩ rfl rfl).hom ≫
      (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
        (K.op.whiskerRightObj ⟨C, N, F, F₂, H⟩ ⟨N, M, G⟩ rfl) rfl rfl).hom =
      K.op.whiskerRightMap
          (H := K.op.whiskerLeftObj (K.op.compObj ⟨A, B, D⟩ ⟨B, C, E⟩ rfl) ⟨C, N, F, F₂, H⟩ rfl)
          (H' := K.op.whiskerLeftObj ⟨A, B, D⟩
            (K.op.whiskerLeftObj ⟨B, C, E⟩ ⟨C, N, F, F₂, H⟩ rfl) rfl)
          (Y := ⟨N, M, G⟩) (Y' := ⟨N, M, G⟩) rfl rfl
          (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
            ⟨C, N, F, F₂, H⟩ rfl rfl).hom (𝟙 _) w ≫
        (K.op.whiskerAssocMiddleIso ⟨A, B, D⟩
          (K.op.whiskerLeftObj ⟨B, C, E⟩ ⟨C, N, F, F₂, H⟩ rfl) ⟨N, M, G⟩ rfl rfl).hom ≫
        K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A, B, D⟩)
          (H := K.op.whiskerRightObj (K.op.whiskerLeftObj ⟨B, C, E⟩ ⟨C, N, F, F₂, H⟩ rfl)
            ⟨N, M, G⟩ rfl)
          (H' := K.op.whiskerLeftObj ⟨B, C, E⟩
            (K.op.whiskerRightObj ⟨C, N, F, F₂, H⟩ ⟨N, M, G⟩ rfl) rfl)
          rfl rfl (𝟙 _)
          (K.op.whiskerAssocMiddleIso ⟨B, C, E⟩ ⟨C, N, F, F₂, H⟩ ⟨N, M, G⟩ rfl rfl).hom w' := by
  obtain ⟨hu, hl⟩ := Operations.whiskerAssocLeftIso_boundary K.presentationFamily ⟨A, B, D⟩
    ⟨B, C, E⟩ ⟨C, N, F, F₂, H⟩ rfl rfl
  obtain ⟨h₁, h₂, h₃⟩ := K.op.whiskerRightMap_id_spec
    (H := K.op.whiskerLeft (K.op.comp D E) H)
    (H' := K.op.whiskerLeft D (K.op.whiskerLeft E H))
    (φ := (K.op.compAssociator D E F).hom) (φ₂ := (K.op.compAssociator D E F₂).hom)
    (Operations.whiskerAssocLeftIso K.presentationFamily ⟨A, B, D⟩ ⟨B, C, E⟩
      ⟨C, N, F, F₂, H⟩ rfl rfl).hom G hu hl rfl w
  obtain ⟨hu', hl'⟩ := K.op.whiskerAssocMiddleIso_boundary ⟨B, C, E⟩ ⟨C, N, F, F₂, H⟩
    ⟨N, M, G⟩ rfl rfl
  obtain ⟨h₁', h₂', h₃'⟩ := K.op.whiskerLeftMap_id_spec D
    (K := K.op.whiskerRight (K.op.whiskerLeft E H) G)
    (K' := K.op.whiskerLeft E (K.op.whiskerRight H G))
    (φ := (K.op.compAssociator E F G).hom) (φ₂ := (K.op.compAssociator E F₂ G).hom)
    (K.op.whiskerAssocMiddleIso ⟨B, C, E⟩ ⟨C, N, F, F₂, H⟩ ⟨N, M, G⟩ rfl rfl).hom hu' hl' rfl w'
  exact Operations.whiskerAssociator_pentagon_left (K.presentation D E) H G h₁ h₂ h₃ h₁' h₂' h₃'

end Choices

end FieldTheoryResults.ConformalNets

end
