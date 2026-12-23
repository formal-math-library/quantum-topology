/-
The vertical identity expansions of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Associators
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Assembly.Choices

/-!
# The vertical identity expansions

At every composable pair of defects the whisker of a vacuum sector is the vacuum sector of the
composite, over the identities and naturally in the pair.

## Main definitions

* `FieldTheoryResults.ConformalNets.Choices.expandRight`, `FieldTheoryResults.ConformalNets.Choices.expandLeft`: the
  expansions.

## Main results

* `FieldTheoryResults.ConformalNets.Choices.expandRight_boundary`,
  `FieldTheoryResults.ConformalNets.Choices.expandLeft_boundary`: they lie over the identities.
* `FieldTheoryResults.ConformalNets.Choices.expandRight_natural`,
  `FieldTheoryResults.ConformalNets.Choices.expandLeft_natural`: they are natural.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open SectorObj (upperFunctor lowerFunctor)

/-- Equal morphisms seen from equal nets are equal. -/
theorem castHom_congr {Y Y' : DefectObj} {P P' : FiniteNet} {e : P = Y.src} {e' : P' = Y'.src}
    {φ φ' : P ⟶ P'} (h : φ = φ') (g : Y ⟶ Y') (w : φ ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : φ' ≫ eqToHom e' = eqToHom e ≫ g.src) :
    castHom e e' φ g w = castHom e e' φ' g w' := by
  subst h
  rfl

namespace Choices

variable (C : Choices) {X X' Y Y' : DefectObj}

/-- A vacuum sector whiskered on the right is the vacuum sector of the composite. -/
def expandRight (e : X.tgt = Y.src) :
    C.op.whiskerRightObj (C.op.vacuumFunctor.obj X) Y e ≅
      C.op.vacuumFunctor.obj (C.op.compObj X Y e) :=
  Operations.expansionRight (C.presentation X.defect (castSrc e))

/-- A vacuum sector whiskered on the left is the vacuum sector of the composite. -/
def expandLeft (e : X.tgt = Y.src) :
    C.op.whiskerLeftObj X (C.op.vacuumFunctor.obj Y) e ≅
      C.op.vacuumFunctor.obj (C.op.compObj X Y e) := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B', N, E⟩ := Y
  change B = B' at e
  subst e
  exact Operations.expansionLeft (C.presentation D E)

/-- The right expansion lies over the identities. -/
theorem expandRight_boundary (e : X.tgt = Y.src) :
    upperFunctor.map (C.expandRight e).hom = 𝟙 (C.op.compObj X Y e) ∧
      lowerFunctor.map (C.expandRight e).hom = 𝟙 (C.op.compObj X Y e) :=
  have h := (exists_fusionComparison (C.op.rightFusion (C.op.vacuum X.defect) (castSrc e))
    (C.presentation X.defect (castSrc e))).choose_spec
  ⟨h.1, h.2.1⟩

/-- The left expansion lies over the identities. -/
theorem expandLeft_boundary (e : X.tgt = Y.src) :
    upperFunctor.map (C.expandLeft e).hom = 𝟙 (C.op.compObj X Y e) ∧
      lowerFunctor.map (C.expandLeft e).hom = 𝟙 (C.op.compObj X Y e) := by
  obtain ⟨A, B, D⟩ := X
  obtain ⟨B', N, E⟩ := Y
  change B = B' at e
  subst e
  have h := (exists_fusionComparison (C.op.leftFusion D (C.op.vacuum E))
    (C.presentation D E)).choose_spec
  exact ⟨h.1, h.2.1⟩

/-- **The right expansion is natural.** -/
theorem expandRight_natural (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (f : X ⟶ X') (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : SectorHom.tgt (C.op.vacuumFunctor.map f) ≫ eqToHom e' = eqToHom e ≫ g.src) :
    C.op.whiskerRightMap e e' (C.op.vacuumFunctor.map f) g w' ≫ (C.expandRight e').hom =
      (C.expandRight e).hom ≫ C.op.vacuumFunctor.map (C.op.compMap e e' f g w) := by
  obtain ⟨hu, hl⟩ := C.op.vacuumFunctor_map_boundary f
  refine Operations.expansionRight_natural (d := f) (e := castHom e e' f.tgt g w)
    (C.respectsVacuumMaps f g.tgt (castSrcIso e e' f.tgt g w) (C.op.compMap e e' f g w).iso
      (C.op.isFusedIso_compMap e e' f g w)) ?_ ?_ ?_
  · exact (C.op.upper_whiskerRightMap e e' _ g w').trans (C.op.compMap_congr hu rfl _ w)
  · exact (C.op.lower_whiskerRightMap e e' _ g w').trans (C.op.compMap_congr hl rfl _ w)
  · have h := C.op.isRightWhiskerValue_whiskerRightMap e e' (C.op.vacuumFunctor.map f) g w'
    dsimp only [Operations.IsRightWhiskerValue] at h
    rw [castHom_congr (C.op.tgt_vacuumFunctor_map f) g w' w] at h
    exact h

/-- **The left expansion is natural.** -/
theorem expandLeft_natural (e : X.tgt = Y.src) (e' : X'.tgt = Y'.src) (f : X ⟶ X') (g : Y ⟶ Y')
    (w : f.tgt ≫ eqToHom e' = eqToHom e ≫ g.src)
    (w' : f.tgt ≫ eqToHom e' = eqToHom e ≫ SectorHom.src (C.op.vacuumFunctor.map g)) :
    C.op.whiskerLeftMap e e' f (C.op.vacuumFunctor.map g) w' ≫ (C.expandLeft e').hom =
      (C.expandLeft e).hom ≫ C.op.vacuumFunctor.map (C.op.compMap e e' f g w) := by
  have h₁ := C.op.upper_whiskerLeftMap (H := C.op.vacuumFunctor.obj Y)
    (H' := C.op.vacuumFunctor.obj Y') e e' f (C.op.vacuumFunctor.map g) w'
  have h₂ := C.op.lower_whiskerLeftMap (H := C.op.vacuumFunctor.obj Y)
    (H' := C.op.vacuumFunctor.obj Y') e e' f (C.op.vacuumFunctor.map g) w'
  have h₃ := C.op.isLeftWhiskerValue_whiskerLeftMap (H := C.op.vacuumFunctor.obj Y)
    (H' := C.op.vacuumFunctor.obj Y') e e' f (C.op.vacuumFunctor.map g) w'
  obtain ⟨hu, hl⟩ := C.op.vacuumFunctor_map_boundary g
  have h₁' : upperFunctor.map (C.op.whiskerLeftMap e e' f (C.op.vacuumFunctor.map g) w') =
      C.op.compMap e e' f g w :=
    h₁.trans (C.op.compMap_congr (Y := Y) (Y' := Y') rfl hu w' w)
  have h₂' : lowerFunctor.map (C.op.whiskerLeftMap e e' f (C.op.vacuumFunctor.map g) w') =
      C.op.compMap e e' f g w :=
    h₂.trans (C.op.compMap_congr (Y := Y) (Y' := Y') rfl hl w' w)
  clear h₁ h₂ hu hl
  obtain ⟨A, B, D⟩ := X
  obtain ⟨A', B', D'⟩ := X'
  obtain ⟨B₁, N, E⟩ := Y
  obtain ⟨B₁', N', E'⟩ := Y'
  change B = B₁ at e
  change B' = B₁' at e'
  subst e e'
  obtain ⟨α, γ, ε⟩ := g
  obtain rfl : f.tgt = α := (Category.comp_id _).symm.trans (w.trans (Category.id_comp _))
  have hc := C.respectsVacuumMaps f γ ε _
    (C.op.isFusedIso_compMap (Y := ⟨B, N, E⟩) (Y' := ⟨B', N', E'⟩) rfl rfl f ⟨f.tgt, γ, ε⟩ w)
  exact Operations.expansionLeft_natural hc h₁' h₂'
    ((congrArg (fun v => IsHorizontalValue (C.op.leftFusion D (C.op.vacuum E))
      (C.op.leftFusion D' (C.op.vacuum E')) (C.op.vacuumFunctor.map f) v _)
      (castSectorHom_eq_self (H := C.op.vacuumFunctor.obj ⟨B, N, E⟩)
        (H' := C.op.vacuumFunctor.obj ⟨B', N', E'⟩) f.tgt _ w')).mp h₃)

end Choices

end FieldTheoryResults.ConformalNets
