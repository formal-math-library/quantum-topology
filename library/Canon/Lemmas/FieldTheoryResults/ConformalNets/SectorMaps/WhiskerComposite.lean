/-
Whiskers with composites and with vacuum sectors.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AssociatorNatural
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.FusionComparison
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.TripleAssociator
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum

/-!
# Whiskers with composites

Once the vacuum sector of a composite defect is presented as the horizontal fusion of the two
vacuum sectors, a whiskered vacuum sector is the vacuum sector of the composite, and a whisker
with a composite is an iterated whisker. Both isomorphisms are natural in all morphisms for which
the presentations are.

## Main definitions

* `FieldTheoryResults.ConformalNets.Operations.expansionRight`,
  `FieldTheoryResults.ConformalNets.Operations.expansionLeft`: whiskered vacuum sectors are vacuum sectors.
* `FieldTheoryResults.ConformalNets.Operations.whiskerCompositeRight`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerCompositeLeft`: whiskers with composites are iterated
  whiskers.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.expansionRight_natural`,
  `FieldTheoryResults.ConformalNets.Operations.expansionLeft_natural`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerCompositeRight_natural`,
  `FieldTheoryResults.ConformalNets.Operations.whiskerCompositeLeft_natural`: they are natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

namespace Operations

variable (op : Operations) {A B C N A' B' C' N' : FiniteNet}

/-- The vacuum sector of the composite of two defects, presented as the horizontal fusion of the
two vacuum sectors. -/
abbrev VacuumPresentation (D : Defect A B) (E : Defect B C) :=
  HorizontalFusion (op.middle B) (op.fusion D E) (op.fusion D E) (op.vacuum D).sector
    (op.vacuum E).sector (op.vacuum (op.comp D E)).sector

variable {op}

/-- Presentations of two pairs of defects respect morphisms `d`, `e` and `κ`: the map of vacuum
sectors of `κ` is the fusion of those of `d` and `e`. -/
abbrev RespectsVacuumMaps {D : Defect A B} {E : Defect B C} {D' : Defect A' B'}
    {E' : Defect B' C'} (c : op.VacuumPresentation D E) (c' : op.VacuumPresentation D' E')
    (d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩) (e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩)
    (κ : DefectHom ⟨A, C, op.comp D E⟩ ⟨A', C', op.comp D' E'⟩) : Prop :=
  IsHorizontalValue c c' (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d)
    (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e)
    (SectorHom.toCLM (op.vacuumFunctor.map (X := ⟨A, C, op.comp D E⟩)
      (Y := ⟨A', C', op.comp D' E'⟩) κ))

/-- The map of vacuum sectors lies over the isomorphism on both defects. -/
theorem vacuumFunctor_map_boundary (op : Operations) {X Y : DefectObj} (f : X ⟶ Y) :
    SectorObj.upperFunctor.map (op.vacuumFunctor.map f) = f ∧
      SectorObj.lowerFunctor.map (op.vacuumFunctor.map f) = f :=
  ⟨(op.exists_vacuumHom f).choose_spec.1, (op.exists_vacuumHom f).choose_spec.2.1⟩

/-- A vacuum sector whiskered on the right is the vacuum sector of the composite. -/
def expansionRight {D : Defect A B} {E : Defect B C} (c : op.VacuumPresentation D E) :
    (⟨A, C, _, _, op.whiskerRight (op.vacuum D) E⟩ : SectorObj) ≅
      op.vacuumObj ⟨A, C, op.comp D E⟩ :=
  (exists_fusionComparison (op.rightFusion (op.vacuum D) E) c).choose

/-- A vacuum sector whiskered on the left is the vacuum sector of the composite. -/
def expansionLeft {D : Defect A B} {E : Defect B C} (c : op.VacuumPresentation D E) :
    (⟨A, C, _, _, op.whiskerLeft D (op.vacuum E)⟩ : SectorObj) ≅
      op.vacuumObj ⟨A, C, op.comp D E⟩ :=
  (exists_fusionComparison (op.leftFusion D (op.vacuum E)) c).choose

section

variable {D : Defect A B} {E : Defect B C} {D' : Defect A' B'} {E' : Defect B' C'}
  {c : op.VacuumPresentation D E} {c' : op.VacuumPresentation D' E'}
  {d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩} {e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩}
  {κ : DefectHom ⟨A, C, op.comp D E⟩ ⟨A', C', op.comp D' E'⟩}

/-- **The right expansion is natural.** -/
theorem expansionRight_natural (hc : RespectsVacuumMaps c c' d e κ)
    {k : (⟨A, C, _, _, op.whiskerRight (op.vacuum D) E⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.whiskerRight (op.vacuum D') E'⟩}
    (hu : SectorObj.upperFunctor.map k = κ) (hl : SectorObj.lowerFunctor.map k = κ)
    (hk : IsHorizontalValue (op.rightFusion (op.vacuum D) E) (op.rightFusion (op.vacuum D') E')
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d)
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) (SectorHom.toCLM k)) :
    k ≫ (expansionRight c').hom = (expansionRight c).hom ≫ op.vacuumFunctor.map κ := by
  obtain ⟨h₁, h₂, h₃⟩ := (exists_fusionComparison (op.rightFusion (op.vacuum D) E) c).choose_spec
  obtain ⟨h₁', h₂', h₃'⟩ :=
    (exists_fusionComparison (op.rightFusion (op.vacuum D') E') c').choose_spec
  exact fusionComparison_natural h₁ h₂ h₃ h₁' h₂' h₃'
    (hu.trans (op.vacuumFunctor_map_boundary κ).1.symm)
    (hl.trans (op.vacuumFunctor_map_boundary κ).2.symm) hk hc

/-- **The left expansion is natural.** -/
theorem expansionLeft_natural (hc : RespectsVacuumMaps c c' d e κ)
    {k : (⟨A, C, _, _, op.whiskerLeft D (op.vacuum E)⟩ : SectorObj) ⟶
      ⟨A', C', _, _, op.whiskerLeft D' (op.vacuum E')⟩}
    (hu : SectorObj.upperFunctor.map k = κ) (hl : SectorObj.lowerFunctor.map k = κ)
    (hk : IsHorizontalValue (op.leftFusion D (op.vacuum E)) (op.leftFusion D' (op.vacuum E'))
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d)
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) (SectorHom.toCLM k)) :
    k ≫ (expansionLeft c').hom = (expansionLeft c).hom ≫ op.vacuumFunctor.map κ := by
  obtain ⟨h₁, h₂, h₃⟩ := (exists_fusionComparison (op.leftFusion D (op.vacuum E)) c).choose_spec
  obtain ⟨h₁', h₂', h₃'⟩ :=
    (exists_fusionComparison (op.leftFusion D' (op.vacuum E')) c').choose_spec
  exact fusionComparison_natural h₁ h₂ h₃ h₁' h₂' h₃'
    (hu.trans (op.vacuumFunctor_map_boundary κ).1.symm)
    (hl.trans (op.vacuumFunctor_map_boundary κ).2.symm) hk hc

end

/-- A sector whiskered on the right twice is whiskered by the composite, over the associators. -/
theorem exists_whiskerCompositeRight {D D₂ : Defect A B} (H : DefectSector D D₂) {E : Defect B C}
    {G : Defect C N} (c : op.VacuumPresentation E G) :
    ∃ e : (⟨A, N, _, _, op.whiskerRight (op.whiskerRight H E) G⟩ : SectorObj) ≅
        ⟨A, N, _, _, op.whiskerRight H (op.comp E G)⟩,
      SectorObj.upperFunctor.map e.hom = (op.compAssociator D E G).hom ∧
      SectorObj.lowerFunctor.map e.hom = (op.compAssociator D₂ E G).hom ∧
      IsTripleAssociator (op.rightFusion H E) (op.rightFusion (op.whiskerRight H E) G) c
        (op.rightFusion H (op.comp E G)) (SectorHom.toCLM e.hom) :=
  exists_tripleAssociatorIso _ _ _ _ (op.exists_compAssociator D E G).choose_spec
    (op.exists_compAssociator D₂ E G).choose_spec

/-- A sector whiskered on the left by a composite is whiskered twice, over the associators. -/
theorem exists_whiskerCompositeLeft {D : Defect A B} {E : Defect B C}
    (c : op.VacuumPresentation D E) {G G₂ : Defect C N} (K : DefectSector G G₂) :
    ∃ e : (⟨A, N, _, _, op.whiskerLeft (op.comp D E) K⟩ : SectorObj) ≅
        ⟨A, N, _, _, op.whiskerLeft D (op.whiskerLeft E K)⟩,
      SectorObj.upperFunctor.map e.hom = (op.compAssociator D E G).hom ∧
      SectorObj.lowerFunctor.map e.hom = (op.compAssociator D E G₂).hom ∧
      IsTripleAssociator c (op.leftFusion (op.comp D E) K) (op.leftFusion E K)
        (op.leftFusion D (op.whiskerLeft E K)) (SectorHom.toCLM e.hom) :=
  exists_tripleAssociatorIso _ _ _ _ (op.exists_compAssociator D E G).choose_spec
    (op.exists_compAssociator D E G₂).choose_spec

/-- The associator of two right whiskers. -/
def whiskerCompositeRight {D D₂ : Defect A B} (H : DefectSector D D₂) {E : Defect B C}
    {G : Defect C N} (c : op.VacuumPresentation E G) :
    (⟨A, N, _, _, op.whiskerRight (op.whiskerRight H E) G⟩ : SectorObj) ≅
      ⟨A, N, _, _, op.whiskerRight H (op.comp E G)⟩ :=
  (exists_whiskerCompositeRight H c).choose

/-- The associator of two left whiskers. -/
def whiskerCompositeLeft {D : Defect A B} {E : Defect B C} (c : op.VacuumPresentation D E)
    {G G₂ : Defect C N} (K : DefectSector G G₂) :
    (⟨A, N, _, _, op.whiskerLeft (op.comp D E) K⟩ : SectorObj) ≅
      ⟨A, N, _, _, op.whiskerLeft D (op.whiskerLeft E K)⟩ :=
  (exists_whiskerCompositeLeft c K).choose

/-- **The associator of two right whiskers is natural**, as soon as the associators of the
composite defects commute with its values on the two defects. -/
theorem whiskerCompositeRight_natural {D D₂ : Defect A B} {H : DefectSector D D₂}
    {E : Defect B C} {G : Defect C N} {D' D₂' : Defect A' B'} {H' : DefectSector D' D₂'}
    {E' : Defect B' C'} {G' : Defect C' N'} {c : op.VacuumPresentation E G}
    {c' : op.VacuumPresentation E' G'} {f : SectorHom ⟨A, B, D, D₂, H⟩ ⟨A', B', D', D₂', H'⟩}
    {e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩} {g : DefectHom ⟨C, N, G⟩ ⟨C', N', G'⟩}
    {κ : DefectHom ⟨B, N, op.comp E G⟩ ⟨B', N', op.comp E' G'⟩}
    (hc : RespectsVacuumMaps c c' e g κ)
    {m : SectorHom ⟨A, C, _, _, op.whiskerRight H E⟩ ⟨A', C', _, _, op.whiskerRight H' E'⟩}
    (hκ : κ.src = e.src)
    {k : (⟨A, N, _, _, op.whiskerRight (op.whiskerRight H E) G⟩ : SectorObj) ⟶
      ⟨A', N', _, _, op.whiskerRight (op.whiskerRight H' E') G'⟩}
    {l : (⟨A, N, _, _, op.whiskerRight H (op.comp E G)⟩ : SectorObj) ⟶
      ⟨A', N', _, _, op.whiskerRight H' (op.comp E' G')⟩}
    (v₁ : IsHorizontalValue (op.rightFusion H E) (op.rightFusion H' E') f
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) m.toCLM)
    (v₃ : IsHorizontalValue (op.rightFusion (op.whiskerRight H E) G)
      (op.rightFusion (op.whiskerRight H' E') G') m
      (op.vacuumFunctor.map (X := ⟨C, N, G⟩) (Y := ⟨C', N', G'⟩) g) (SectorHom.toCLM k))
    (v₄ : IsHorizontalValue (op.rightFusion H (op.comp E G)) (op.rightFusion H' (op.comp E' G')) f
      (op.vacuumFunctor.map (X := ⟨B, N, op.comp E G⟩) (Y := ⟨B', N', op.comp E' G'⟩) κ)
      (SectorHom.toCLM l))
    (hu : SectorObj.upperFunctor.map k ≫ (op.compAssociator D' E' G').hom =
      (op.compAssociator D E G).hom ≫ SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k ≫ (op.compAssociator D₂' E' G').hom =
      (op.compAssociator D₂ E G).hom ≫ SectorObj.lowerFunctor.map l) :
    k ≫ (whiskerCompositeRight H' c').hom = (whiskerCompositeRight H c).hom ≫ l := by
  obtain ⟨hu₁, hl₁, hW⟩ := (exists_whiskerCompositeRight H c).choose_spec
  obtain ⟨hu₁', hl₁', hW'⟩ := (exists_whiskerCompositeRight H' c').choose_spec
  have hes := congrArg DefectHom.src
    (op.vacuumFunctor_map_boundary (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e).1
  have hκs := congrArg DefectHom.src (op.vacuumFunctor_map_boundary
    (X := ⟨B, N, op.comp E G⟩) (Y := ⟨B', N', op.comp E' G'⟩) κ).1
  exact hW.comm hW' (hκs.trans (hκ.trans hes.symm)) v₁ hc v₃ v₄
    ((congrArg (_ ≫ ·) hu₁').trans (hu.trans (congrArg (· ≫ _) hu₁).symm))
    ((congrArg (_ ≫ ·) hl₁').trans (hl.trans (congrArg (· ≫ _) hl₁).symm))

/-- **The associator of two left whiskers is natural**, as soon as the associators of the
composite defects commute with its values on the two defects. -/
theorem whiskerCompositeLeft_natural {D : Defect A B} {E : Defect B C} {G G₂ : Defect C N}
    {K : DefectSector G G₂} {D' : Defect A' B'} {E' : Defect B' C'} {G' G₂' : Defect C' N'}
    {K' : DefectSector G' G₂'} {c : op.VacuumPresentation D E}
    {c' : op.VacuumPresentation D' E'} {d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩}
    {e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩}
    {g : SectorHom ⟨C, N, G, G₂, K⟩ ⟨C', N', G', G₂', K'⟩}
    {κ : DefectHom ⟨A, C, op.comp D E⟩ ⟨A', C', op.comp D' E'⟩}
    (hc : RespectsVacuumMaps c c' d e κ)
    {m : SectorHom ⟨B, N, _, _, op.whiskerLeft E K⟩ ⟨B', N', _, _, op.whiskerLeft E' K'⟩}
    (hm : m.src = e.src)
    {k : (⟨A, N, _, _, op.whiskerLeft (op.comp D E) K⟩ : SectorObj) ⟶
      ⟨A', N', _, _, op.whiskerLeft (op.comp D' E') K'⟩}
    {l : (⟨A, N, _, _, op.whiskerLeft D (op.whiskerLeft E K)⟩ : SectorObj) ⟶
      ⟨A', N', _, _, op.whiskerLeft D' (op.whiskerLeft E' K')⟩}
    (v₂ : IsHorizontalValue (op.leftFusion E K) (op.leftFusion E' K')
      (op.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) g m.toCLM)
    (v₃ : IsHorizontalValue (op.leftFusion (op.comp D E) K) (op.leftFusion (op.comp D' E') K')
      (op.vacuumFunctor.map (X := ⟨A, C, op.comp D E⟩) (Y := ⟨A', C', op.comp D' E'⟩) κ) g
      (SectorHom.toCLM k))
    (v₄ : IsHorizontalValue (op.leftFusion D (op.whiskerLeft E K))
      (op.leftFusion D' (op.whiskerLeft E' K'))
      (op.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) m (SectorHom.toCLM l))
    (hu : SectorObj.upperFunctor.map k ≫ (op.compAssociator D' E' G').hom =
      (op.compAssociator D E G).hom ≫ SectorObj.upperFunctor.map l)
    (hl : SectorObj.lowerFunctor.map k ≫ (op.compAssociator D' E' G₂').hom =
      (op.compAssociator D E G₂).hom ≫ SectorObj.lowerFunctor.map l) :
    k ≫ (whiskerCompositeLeft c' K').hom = (whiskerCompositeLeft c K).hom ≫ l := by
  obtain ⟨hu₁, hl₁, hW⟩ := (exists_whiskerCompositeLeft c K).choose_spec
  obtain ⟨hu₁', hl₁', hW'⟩ := (exists_whiskerCompositeLeft c' K').choose_spec
  have hes := congrArg DefectHom.src
    (op.vacuumFunctor_map_boundary (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e).1
  exact hW.comm hW' (hm.trans hes.symm) hc v₂ v₃ v₄
    ((congrArg (_ ≫ ·) hu₁').trans (hu.trans (congrArg (· ≫ _) hu₁).symm))
    ((congrArg (_ ≫ ·) hl₁').trans (hl.trans (congrArg (· ≫ _) hl₁).symm))

end Operations

end FieldTheoryResults.ConformalNets

end
