/-
The dewhiskers and switches on morphisms of cells.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.AssociatorCoherence
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Switch

/-!
# Dewhiskers and switches of the 3-category of conformal nets

For the chosen presentations the dewhiskers and the switch commute with the whiskers of all
morphisms of composable cells and their vertical composites.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.dewhiskerRight_whiskerMaps`: the right dewhisker is natural.
* `FieldTheoryResults.ConformalNets.Choices.dewhiskerLeft_whiskerMaps`: the left dewhisker is natural.
* `FieldTheoryResults.ConformalNets.Choices.switchIso_whiskerMaps`: the switch is natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

namespace Choices

variable (K : Choices) {A A' B B' C C' : FiniteNet}

/-- The presentations respect the composite of two morphisms of defects. -/
theorem respectsVacuumMaps_compMap {D : Defect A B} {E : Defect B C} {D' : Defect A' B'}
    {E' : Defect B' C'} (d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', D'⟩)
    (e : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B', C', E'⟩)
    (w : (d.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ e.src) :
    Operations.RespectsVacuumMaps (K.presentation D E) (K.presentation D' E') d e
      (K.op.compMap (X := ⟨A, B, D⟩) (X' := ⟨A', B', D'⟩) (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', E'⟩)
        rfl rfl d e w) :=
  (congrArg (fun v => Operations.RespectsVacuumMaps (K.presentation D E) (K.presentation D' E') d
      v (K.op.compMap (X := ⟨A, B, D⟩) (X' := ⟨A', B', D'⟩) (Y := ⟨B, C, E⟩)
        (Y' := ⟨B', C', E'⟩) rfl rfl d e w))
    (castHom_eq_self (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', E'⟩) d.tgt e w)).mp
    (K.isNaturalFamily_presentationFamily (X := ⟨A, B, D⟩) (X' := ⟨A', B', D'⟩)
      (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', E'⟩) rfl rfl d e w)

/-- **The right dewhisker is natural in the whiskers.** -/
theorem dewhiskerRight_whiskerMaps {D D₂ D₃ : Defect A B} {H : DefectSector D D₂}
    {H' : DefectSector D₂ D₃} {Dt D₂t D₃t : Defect A' B'} {Ht : DefectSector Dt D₂t}
    {Ht' : DefectSector D₂t D₃t} {E : Defect B C} {Et : Defect B' C'}
    {f : (⟨A, B, D, D₂, H⟩ : SectorObj) ⟶ ⟨A', B', Dt, D₂t, Ht⟩}
    {f' : (⟨A, B, D₂, D₃, H'⟩ : SectorObj) ⟶ ⟨A', B', D₂t, D₃t, Ht'⟩}
    (hf : lowerFunctor.map f = upperFunctor.map f')
    {fV : (⟨A, B, D, D₃, K.op.vertical H H'⟩ : SectorObj) ⟶
      ⟨A', B', Dt, D₃t, K.op.vertical Ht Ht'⟩}
    (hfV : upperFunctor.map fV = upperFunctor.map f)
    (hfV' : lowerFunctor.map fV = lowerFunctor.map f') (vV : K.op.IsVerticalValue f f' fV.toCLM)
    (g : (⟨B, C, E⟩ : DefectObj) ⟶ ⟨B', C', Et⟩)
    (w : (f.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g.src)
    (w' : (f'.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g.src)
    (wV : (fV.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g.src)
    {fX : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerRight H' E)⟩ :
        SectorObj) ⟶
      ⟨A', C', _, _, K.op.vertical (K.op.whiskerRight Ht Et) (K.op.whiskerRight Ht' Et)⟩}
    (hX : upperFunctor.map fX = upperFunctor.map (K.op.whiskerRightMap
      (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', Dt, D₂t, Ht⟩) (Y := ⟨B, C, E⟩)
      (Y' := ⟨B', C', Et⟩) rfl rfl f g w))
    (hX' : lowerFunctor.map fX = lowerFunctor.map (K.op.whiskerRightMap
      (H := ⟨A, B, D₂, D₃, H'⟩) (H' := ⟨A', B', D₂t, D₃t, Ht'⟩) (Y := ⟨B, C, E⟩)
      (Y' := ⟨B', C', Et⟩) rfl rfl f' g w'))
    (vX : K.op.IsVerticalValue
      (K.op.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', Dt, D₂t, Ht⟩)
        (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', Et⟩) rfl rfl f g w)
      (K.op.whiskerRightMap (H := ⟨A, B, D₂, D₃, H'⟩) (H' := ⟨A', B', D₂t, D₃t, Ht'⟩)
        (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', Et⟩) rfl rfl f' g w') fX.toCLM) :
    K.op.whiskerRightMap (H := ⟨A, B, D, D₃, K.op.vertical H H'⟩)
        (H' := ⟨A', B', Dt, D₃t, K.op.vertical Ht Ht'⟩) (Y := ⟨B, C, E⟩)
        (Y' := ⟨B', C', Et⟩) rfl rfl fV g wV ≫
      (Operations.dewhiskerRight Ht Ht' (K.presentation D₂t Et)).hom =
      (Operations.dewhiskerRight H H' (K.presentation D₂ E)).hom ≫ fX := by
  let H₁ : SectorObj := ⟨A, B, D, D₂, H⟩
  let H₂ : SectorObj := ⟨A, B, D₂, D₃, H'⟩
  let T₁ : SectorObj := ⟨A', B', Dt, D₂t, Ht⟩
  let T₂ : SectorObj := ⟨A', B', D₂t, D₃t, Ht'⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', Et⟩
  let V : SectorObj := ⟨A, B, D, D₃, K.op.vertical H H'⟩
  let Vt : SectorObj := ⟨A', B', Dt, D₃t, K.op.vertical Ht Ht'⟩
  obtain ⟨α, γ, ε⟩ := g
  obtain rfl : f.tgt = α := (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
  let g : Y ⟶ Y' := ⟨f.tgt, γ, ε⟩
  let d : (⟨A, B, D₂⟩ : DefectObj) ⟶ ⟨A', B', D₂t⟩ := lowerFunctor.map f
  let κ := K.op.compMap (X := ⟨A, B, D₂⟩) (X' := ⟨A', B', D₂t⟩) (Y := Y) (Y' := Y') rfl rfl d g w
  have hc := K.respectsVacuumMaps d γ ε κ.iso
    (K.op.isFusedIso_compMap (X := ⟨A, B, D₂⟩) (X' := ⟨A', B', D₂t⟩) (Y := Y) (Y' := Y') rfl rfl d
      g w)
  have value : ∀ (φ : B ⟶ B')
      (wφ : φ ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g.src),
      K.op.vacuumFunctor.map (castHom (Y := Y) (Y' := Y') rfl rfl φ g wφ) =
        K.op.vacuumFunctor.map g :=
    fun φ wφ => congrArg K.op.vacuumFunctor.map (castHom_eq_self φ g wφ)
  refine Operations.dewhiskerRight_natural (e := g) (κ := κ) hc hf.symm ?_ vV ?_ ?_ ?_ vX ?_ ?_
  · exact (K.op.upper_whiskerRightMap (H := H₂) (H' := T₂) (Y := Y) (Y' := Y') rfl rfl f' g
      w').trans (K.op.compMap_congr (X := ⟨A, B, D₂⟩) (X' := ⟨A', B', D₂t⟩) (Y := Y) (Y' := Y')
        (e := rfl) (e' := rfl) hf.symm rfl w' w)
  · exact value f.tgt w ▸ K.op.isRightWhiskerValue_whiskerRightMap (H := H₁) (H' := T₁) (Y := Y)
      (Y' := Y') rfl rfl f g w
  · exact value f'.tgt w' ▸ K.op.isRightWhiskerValue_whiskerRightMap (H := H₂) (H' := T₂) (Y := Y)
      (Y' := Y') rfl rfl f' g w'
  · exact value fV.tgt wV ▸ K.op.isRightWhiskerValue_whiskerRightMap (H := V) (H' := Vt) (Y := Y)
      (Y' := Y') rfl rfl fV g wV
  · refine (K.op.upper_whiskerRightMap (H := V) (H' := Vt) (Y := Y) (Y' := Y') rfl rfl fV g
      wV).trans (Eq.trans ?_ ((K.op.upper_whiskerRightMap (H := H₁) (H' := T₁) (Y := Y) (Y' := Y')
        rfl rfl f g w).symm.trans hX.symm))
    exact K.op.compMap_congr (X := ⟨A, B, D⟩) (X' := ⟨A', B', Dt⟩) (Y := Y) (Y' := Y')
      (e := rfl) (e' := rfl) hfV rfl wV w
  · refine (K.op.lower_whiskerRightMap (H := V) (H' := Vt) (Y := Y) (Y' := Y') rfl rfl fV g
      wV).trans (Eq.trans ?_ ((K.op.lower_whiskerRightMap (H := H₂) (H' := T₂) (Y := Y) (Y' := Y')
        rfl rfl f' g w').symm.trans hX'.symm))
    exact K.op.compMap_congr (X := ⟨A, B, D₃⟩) (X' := ⟨A', B', D₃t⟩) (Y := Y) (Y' := Y')
      (e := rfl) (e' := rfl) hfV' rfl wV w'

/-- **The left dewhisker is natural in the whiskers.** -/
theorem dewhiskerLeft_whiskerMaps {E E₂ E₃ : Defect B C} {L : DefectSector E E₂}
    {L' : DefectSector E₂ E₃} {Et E₂t E₃t : Defect B' C'} {Lt : DefectSector Et E₂t}
    {Lt' : DefectSector E₂t E₃t} {D : Defect A B} {Dt : Defect A' B'}
    {g : (⟨B, C, E, E₂, L⟩ : SectorObj) ⟶ ⟨B', C', Et, E₂t, Lt⟩}
    {g' : (⟨B, C, E₂, E₃, L'⟩ : SectorObj) ⟶ ⟨B', C', E₂t, E₃t, Lt'⟩}
    (hg : lowerFunctor.map g = upperFunctor.map g')
    {fW : (⟨B, C, E, E₃, K.op.vertical L L'⟩ : SectorObj) ⟶
      ⟨B', C', Et, E₃t, K.op.vertical Lt Lt'⟩}
    (hfW : upperFunctor.map fW = upperFunctor.map g)
    (hfW' : lowerFunctor.map fW = lowerFunctor.map g') (vW : K.op.IsVerticalValue g g' fW.toCLM)
    (d : (⟨A, B, D⟩ : DefectObj) ⟶ ⟨A', B', Dt⟩)
    (w : (d.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g.src)
    (w' : (d.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g'.src)
    (wW : (d.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ fW.src)
    {fX : (⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D L) (K.op.whiskerLeft D L')⟩ :
        SectorObj) ⟶
      ⟨A', C', _, _, K.op.vertical (K.op.whiskerLeft Dt Lt) (K.op.whiskerLeft Dt Lt')⟩}
    (hX : upperFunctor.map fX = upperFunctor.map (K.op.whiskerLeftMap
      (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', Dt⟩) (H := ⟨B, C, E, E₂, L⟩)
      (H' := ⟨B', C', Et, E₂t, Lt⟩) rfl rfl d g w))
    (hX' : lowerFunctor.map fX = lowerFunctor.map (K.op.whiskerLeftMap
      (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', Dt⟩) (H := ⟨B, C, E₂, E₃, L'⟩)
      (H' := ⟨B', C', E₂t, E₃t, Lt'⟩) rfl rfl d g' w'))
    (vX : K.op.IsVerticalValue
      (K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', Dt⟩) (H := ⟨B, C, E, E₂, L⟩)
        (H' := ⟨B', C', Et, E₂t, Lt⟩) rfl rfl d g w)
      (K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', Dt⟩) (H := ⟨B, C, E₂, E₃, L'⟩)
        (H' := ⟨B', C', E₂t, E₃t, Lt'⟩) rfl rfl d g' w') fX.toCLM) :
    K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', Dt⟩)
        (H := ⟨B, C, E, E₃, K.op.vertical L L'⟩)
        (H' := ⟨B', C', Et, E₃t, K.op.vertical Lt Lt'⟩) rfl rfl d fW wW ≫
      (Operations.dewhiskerLeft Lt Lt' (K.presentation Dt E₂t)).hom =
      (Operations.dewhiskerLeft L L' (K.presentation D E₂)).hom ≫ fX := by
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', Dt⟩
  let L₁ : SectorObj := ⟨B, C, E, E₂, L⟩
  let L₂ : SectorObj := ⟨B, C, E₂, E₃, L'⟩
  let T₁ : SectorObj := ⟨B', C', Et, E₂t, Lt⟩
  let T₂ : SectorObj := ⟨B', C', E₂t, E₃t, Lt'⟩
  let V : SectorObj := ⟨B, C, E, E₃, K.op.vertical L L'⟩
  let Vt : SectorObj := ⟨B', C', Et, E₃t, K.op.vertical Lt Lt'⟩
  let e : (⟨B, C, E₂⟩ : DefectObj) ⟶ ⟨B', C', E₂t⟩ := lowerFunctor.map g
  have hc := K.respectsVacuumMaps_compMap d e w
  refine Operations.dewhiskerLeft_natural hc rfl hg.symm (congrArg DefectHom.src hfW) ?_ vW ?_ ?_
    ?_ vX ?_ ?_
  · exact (K.op.upper_whiskerLeftMap (Y := X) (Y' := X') (H := L₂) (H' := T₂) rfl rfl d g'
      w').trans (K.op.compMap_congr (X := X) (X' := X') (Y := ⟨B, C, E₂⟩) (Y' := ⟨B', C', E₂t⟩)
        (e := rfl) (e' := rfl) rfl hg.symm w' w)
  · exact (congrArg (fun v => IsHorizontalValue _ _ (K.op.vacuumFunctor.map d) v _)
      (castSectorHom_eq_self (H := L₁) (H' := T₁) d.tgt g w)).mp
      (K.op.isLeftWhiskerValue_whiskerLeftMap (Y := X) (Y' := X') (H := L₁) (H' := T₁) rfl rfl d
        g w)
  · exact (congrArg (fun v => IsHorizontalValue _ _ (K.op.vacuumFunctor.map d) v _)
      (castSectorHom_eq_self (H := L₂) (H' := T₂) d.tgt g' w')).mp
      (K.op.isLeftWhiskerValue_whiskerLeftMap (Y := X) (Y' := X') (H := L₂) (H' := T₂) rfl rfl d
        g' w')
  · exact (congrArg (fun v => IsHorizontalValue _ _ (K.op.vacuumFunctor.map d) v _)
      (castSectorHom_eq_self (H := V) (H' := Vt) d.tgt fW wW)).mp
      (K.op.isLeftWhiskerValue_whiskerLeftMap (Y := X) (Y' := X') (H := V) (H' := Vt) rfl rfl d
        fW wW)
  · refine (K.op.upper_whiskerLeftMap (Y := X) (Y' := X') (H := V) (H' := Vt) rfl rfl d fW
      wW).trans (Eq.trans ?_ ((K.op.upper_whiskerLeftMap (Y := X) (Y' := X') (H := L₁) (H' := T₁)
        rfl rfl d g w).symm.trans hX.symm))
    exact K.op.compMap_congr (X := X) (X' := X') (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', Et⟩)
      (e := rfl) (e' := rfl) rfl hfW wW w
  · refine (K.op.lower_whiskerLeftMap (Y := X) (Y' := X') (H := V) (H' := Vt) rfl rfl d fW
      wW).trans (Eq.trans ?_ ((K.op.lower_whiskerLeftMap (Y := X) (Y' := X') (H := L₂) (H' := T₂)
        rfl rfl d g' w').symm.trans hX'.symm))
    exact K.op.compMap_congr (X := X) (X' := X') (Y := ⟨B, C, E₃⟩) (Y' := ⟨B', C', E₃t⟩)
      (e := rfl) (e' := rfl) rfl hfW' wW w'

/-- **The switch is natural in the whiskers.** -/
theorem switchIso_whiskerMaps {D D₂ : Defect A B} {E E₂ : Defect B C} {H : DefectSector D D₂}
    {L : DefectSector E E₂} {Dt D₂t : Defect A' B'} {Et E₂t : Defect B' C'}
    {Ht : DefectSector Dt D₂t} {Lt : DefectSector Et E₂t}
    (f : (⟨A, B, D, D₂, H⟩ : SectorObj) ⟶ ⟨A', B', Dt, D₂t, Ht⟩)
    (g : (⟨B, C, E, E₂, L⟩ : SectorObj) ⟶ ⟨B', C', Et, E₂t, Lt⟩)
    (w : (f.tgt : B ⟶ B') ≫ eqToHom (rfl : B' = B') = eqToHom (rfl : B = B) ≫ g.src)
    {k : (⟨A, C, _, _, K.op.vertical (K.op.whiskerRight H E) (K.op.whiskerLeft D₂ L)⟩ :
        SectorObj) ⟶
      ⟨A', C', _, _, K.op.vertical (K.op.whiskerRight Ht Et) (K.op.whiskerLeft D₂t Lt)⟩}
    {k' : (⟨A, C, _, _, K.op.vertical (K.op.whiskerLeft D L) (K.op.whiskerRight H E₂)⟩ :
        SectorObj) ⟶
      ⟨A', C', _, _, K.op.vertical (K.op.whiskerLeft Dt Lt) (K.op.whiskerRight Ht E₂t)⟩}
    (hku : upperFunctor.map k = upperFunctor.map (K.op.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩)
      (H' := ⟨A', B', Dt, D₂t, Ht⟩) (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', Et⟩) rfl rfl f
      (upperFunctor.map g) w))
    (hkl : lowerFunctor.map k = lowerFunctor.map (K.op.whiskerLeftMap (Y := ⟨A, B, D₂⟩)
      (Y' := ⟨A', B', D₂t⟩) (H := ⟨B, C, E, E₂, L⟩) (H' := ⟨B', C', Et, E₂t, Lt⟩) rfl rfl
      (lowerFunctor.map f) g w))
    (hku' : upperFunctor.map k' = upperFunctor.map (K.op.whiskerLeftMap (Y := ⟨A, B, D⟩)
      (Y' := ⟨A', B', Dt⟩) (H := ⟨B, C, E, E₂, L⟩) (H' := ⟨B', C', Et, E₂t, Lt⟩) rfl rfl
      (upperFunctor.map f) g w))
    (hkl' : lowerFunctor.map k' = lowerFunctor.map (K.op.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩)
      (H' := ⟨A', B', Dt, D₂t, Ht⟩) (Y := ⟨B, C, E₂⟩) (Y' := ⟨B', C', E₂t⟩) rfl rfl f
      (lowerFunctor.map g) w))
    (vk : K.op.IsVerticalValue
      (K.op.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', Dt, D₂t, Ht⟩)
        (Y := ⟨B, C, E⟩) (Y' := ⟨B', C', Et⟩) rfl rfl f (upperFunctor.map g) w)
      (K.op.whiskerLeftMap (Y := ⟨A, B, D₂⟩) (Y' := ⟨A', B', D₂t⟩) (H := ⟨B, C, E, E₂, L⟩)
        (H' := ⟨B', C', Et, E₂t, Lt⟩) rfl rfl (lowerFunctor.map f) g w) k.toCLM)
    (vk' : K.op.IsVerticalValue
      (K.op.whiskerLeftMap (Y := ⟨A, B, D⟩) (Y' := ⟨A', B', Dt⟩) (H := ⟨B, C, E, E₂, L⟩)
        (H' := ⟨B', C', Et, E₂t, Lt⟩) rfl rfl (upperFunctor.map f) g w)
      (K.op.whiskerRightMap (H := ⟨A, B, D, D₂, H⟩) (H' := ⟨A', B', Dt, D₂t, Ht⟩)
        (Y := ⟨B, C, E₂⟩) (Y' := ⟨B', C', E₂t⟩) rfl rfl f (lowerFunctor.map g) w) k'.toCLM) :
    k ≫ (Operations.switchIso Ht Lt (K.presentation D₂t Et) (K.presentation Dt E₂t)).hom =
      (Operations.switchIso H L (K.presentation D₂ E) (K.presentation D E₂)).hom ≫ k' := by
  let P : SectorObj := ⟨A, B, D, D₂, H⟩
  let P' : SectorObj := ⟨A', B', Dt, D₂t, Ht⟩
  let Q : SectorObj := ⟨B, C, E, E₂, L⟩
  let Q' : SectorObj := ⟨B', C', Et, E₂t, Lt⟩
  let X : DefectObj := ⟨A, B, D⟩
  let X' : DefectObj := ⟨A', B', Dt⟩
  let X₂ : DefectObj := ⟨A, B, D₂⟩
  let X₂' : DefectObj := ⟨A', B', D₂t⟩
  let Y : DefectObj := ⟨B, C, E⟩
  let Y' : DefectObj := ⟨B', C', Et⟩
  let Y₂ : DefectObj := ⟨B, C, E₂⟩
  let Y₂' : DefectObj := ⟨B', C', E₂t⟩
  have hm : f.tgt = g.src := (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
  refine Operations.switchIso_natural hm
    (K.op.compMap (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl (upperFunctor.map f)
      (upperFunctor.map g) w).iso
    (K.op.compMap (X := X₂) (X' := X₂') (Y := Y₂) (Y' := Y₂') rfl rfl (lowerFunctor.map f)
      (lowerFunctor.map g) w).iso
    (K.op.isFusedIso_compMap (X := X) (X' := X') (Y := Y) (Y' := Y') rfl rfl (upperFunctor.map f)
      (upperFunctor.map g) w)
    (K.op.isFusedIso_compMap (X := X₂) (X' := X₂') (Y := Y₂) (Y' := Y₂') rfl rfl
      (lowerFunctor.map f) (lowerFunctor.map g) w)
    (K.respectsVacuumMaps_compMap (lowerFunctor.map f) (upperFunctor.map g) w)
    (K.respectsVacuumMaps_compMap (upperFunctor.map f) (lowerFunctor.map g) w)
    (K.op.upper_whiskerLeftMap (Y := X₂) (Y' := X₂') (H := Q) (H' := Q') rfl rfl _ g w)
    (K.op.upper_whiskerRightMap (H := P) (H' := P') (Y := Y₂) (Y' := Y₂') rfl rfl f _ w)
    ?_ ?_ ?_ ?_ vk vk' ?_ ?_ ?_ ?_
  · exact (congrArg (fun v : Y ⟶ Y' => IsHorizontalValue (K.op.rightFusion H E)
        (K.op.rightFusion Ht Et) f (K.op.vacuumFunctor.map v) _)
      (castHom_eq_self (Y := Y) (Y' := Y') f.tgt (upperFunctor.map g) w)).mp
      (K.op.isRightWhiskerValue_whiskerRightMap (H := P) (H' := P') (Y := Y) (Y' := Y') rfl rfl f
        (upperFunctor.map g) w)
  · exact (congrArg (fun v => IsHorizontalValue _ _ (K.op.vacuumFunctor.map (lowerFunctor.map f))
        v _) (castSectorHom_eq_self (H := Q) (H' := Q') f.tgt g w)).mp
      (K.op.isLeftWhiskerValue_whiskerLeftMap (Y := X₂) (Y' := X₂') (H := Q) (H' := Q') rfl rfl
        (lowerFunctor.map f) g w)
  · exact (congrArg (fun v => IsHorizontalValue _ _ (K.op.vacuumFunctor.map (upperFunctor.map f))
        v _) (castSectorHom_eq_self (H := Q) (H' := Q') f.tgt g w)).mp
      (K.op.isLeftWhiskerValue_whiskerLeftMap (Y := X) (Y' := X') (H := Q) (H' := Q') rfl rfl
        (upperFunctor.map f) g w)
  · exact (congrArg (fun v : Y₂ ⟶ Y₂' => IsHorizontalValue (K.op.rightFusion H E₂)
        (K.op.rightFusion Ht E₂t) f (K.op.vacuumFunctor.map v) _)
      (castHom_eq_self (Y := Y₂) (Y' := Y₂') f.tgt (lowerFunctor.map g) w)).mp
      (K.op.isRightWhiskerValue_whiskerRightMap (H := P) (H' := P') (Y := Y₂) (Y' := Y₂') rfl rfl
        f (lowerFunctor.map g) w)
  · exact hku.trans (K.op.upper_whiskerRightMap (H := P) (H' := P') (Y := Y) (Y' := Y') rfl rfl f
      _ w)
  · exact hkl.trans (K.op.lower_whiskerLeftMap (Y := X₂) (Y' := X₂') (H := Q) (H' := Q') rfl rfl
      (lowerFunctor.map f) g w)
  · exact hku'.trans (K.op.upper_whiskerLeftMap (Y := X) (Y' := X') (H := Q) (H' := Q') rfl rfl
      (upperFunctor.map f) g w)
  · exact hkl'.trans (K.op.lower_whiskerRightMap (H := P) (H' := P') (Y := Y₂) (Y' := Y₂') rfl rfl
      f _ w)

end Choices

end FieldTheoryResults.ConformalNets
