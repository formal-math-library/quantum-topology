/-
The two whiskers on morphisms.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Horizontal
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SectorMaps.Vacuum

/-!
# Whiskers on morphisms

A whisker is a horizontal fusion with a vacuum sector, so a morphism of sectors and an isomorphism
of defects that agree on the middle net induce one morphism of whiskers over any isomorphisms of
the composite defects that respect their parts: the horizontal fusion with the map of vacuum
sectors.

## Main results

* `FieldTheoryResults.ConformalNets.Operations.exists_whiskerRightHom`,
  `FieldTheoryResults.ConformalNets.Operations.exists_whiskerLeftHom`: the morphisms of whiskers.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar instHomCoe
  ConformalNet.instElementsCoe ConformalNet.instElementsRepCoe

namespace Operations

variable (O : Operations) {A B C A' B' C' : FiniteNet}

/-- **A morphism of sectors and an isomorphism of defects induce one of right whiskers.** -/
theorem exists_whiskerRightHom {D D₂ : Defect A B} {E : Defect B C} {D' D₂' : Defect A' B'}
    {E' : Defect B' C'} {H : DefectSector D D₂} {H' : DefectSector D' D₂'}
    (f : SectorHom ⟨A, B, D, D₂, H⟩ ⟨A', B', D', D₂', H'⟩)
    (e : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩) (hm : f.tgt = e.src)
    (κ₁ : DefectIsoOver f.src e.tgt (O.comp D E).net (O.comp D' E').net)
    (κ₂ : DefectIsoOver f.src e.tgt (O.comp D₂ E).net (O.comp D₂' E').net)
    (h₁ : ∀ I, (∀ x, κ₁.hom I ((O.fusion D E).left I x) =
        (O.fusion D' E').left I (f.upper.hom I.leftPart x)) ∧
      ∀ y, κ₁.hom I ((O.fusion D E).right I y) =
        (O.fusion D' E').right I (e.iso.hom I.rightPart y))
    (h₂ : ∀ I, (∀ x, κ₂.hom I ((O.fusion D₂ E).left I x) =
        (O.fusion D₂' E').left I (f.lower.hom I.leftPart x)) ∧
      ∀ y, κ₂.hom I ((O.fusion D₂ E).right I y) =
        (O.fusion D₂' E').right I (e.iso.hom I.rightPart y)) :
    ∃ k : SectorHom ⟨A, C, O.comp D E, O.comp D₂ E, O.whiskerRight H E⟩
        ⟨A', C', O.comp D' E', O.comp D₂' E', O.whiskerRight H' E'⟩,
      k.src = f.src ∧ k.tgt = e.tgt ∧ (∀ I x, k.upper.hom I x = κ₁.hom I x) ∧
        (∀ I x, k.lower.hom I x = κ₂.hom I x) ∧
          IsHorizontalValue (O.rightFusion H E) (O.rightFusion H' E') f
            (O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e) k.toCLM := by
  let v : SectorHom ⟨B, C, E, E, O.vacuum E⟩ ⟨B', C', E', E', O.vacuum E'⟩ :=
    O.vacuumFunctor.map (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e
  obtain ⟨hu, hl, -⟩ := (O.exists_vacuumHom (X := ⟨B, C, E⟩) (Y := ⟨B', C', E'⟩) e).choose_spec
  have hs : v.src = e.src := congrArg DefectHom.src hu
  have ht : v.tgt = e.tgt := congrArg DefectHom.tgt hu
  have hvu : ∀ I x, v.upper.hom I x = e.iso.hom I x := fun I x =>
    congrArg (fun h : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩ => h.iso.hom I x) hu
  have hvl : ∀ I x, v.lower.hom I x = e.iso.hom I x := fun I x =>
    congrArg (fun h : DefectHom ⟨B, C, E⟩ ⟨B', C', E'⟩ => h.iso.hom I x) hl
  obtain ⟨k, k₁, k₂, k₃, k₄, k₅⟩ := exists_horizontalHom_over (O.rightFusion H E)
    (O.rightFusion H' E') f v (hm.trans hs.symm)
    ⟨κ₁.hom, κ₁.bijective, κ₁.natural, κ₁.natural_white,
      fun g x => (κ₁.natural_black g x).trans (by rw [ht])⟩
    ⟨κ₂.hom, κ₂.bijective, κ₂.natural, κ₂.natural_white,
      fun g x => (κ₂.natural_black g x).trans (by rw [ht])⟩
    (h₁ _).1 (fun y => ((h₁ _).2 y).trans (congrArg _ (hvu _ y).symm))
    (h₂ _).1 (fun y => ((h₂ _).2 y).trans (congrArg _ (hvl _ y).symm))
  exact ⟨k, k₁, k₂.trans ht, k₃, k₄, k₅⟩

/-- **An isomorphism of defects and a morphism of sectors induce one of left whiskers.** -/
theorem exists_whiskerLeftHom {D : Defect A B} {E E₂ : Defect B C} {D' : Defect A' B'}
    {E' E₂' : Defect B' C'} {K : DefectSector E E₂} {K' : DefectSector E' E₂'}
    (d : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩)
    (g : SectorHom ⟨B, C, E, E₂, K⟩ ⟨B', C', E', E₂', K'⟩) (hm : d.tgt = g.src)
    (κ₁ : DefectIsoOver d.src g.tgt (O.comp D E).net (O.comp D' E').net)
    (κ₂ : DefectIsoOver d.src g.tgt (O.comp D E₂).net (O.comp D' E₂').net)
    (h₁ : ∀ I, (∀ x, κ₁.hom I ((O.fusion D E).left I x) =
        (O.fusion D' E').left I (d.iso.hom I.leftPart x)) ∧
      ∀ y, κ₁.hom I ((O.fusion D E).right I y) =
        (O.fusion D' E').right I (g.upper.hom I.rightPart y))
    (h₂ : ∀ I, (∀ x, κ₂.hom I ((O.fusion D E₂).left I x) =
        (O.fusion D' E₂').left I (d.iso.hom I.leftPart x)) ∧
      ∀ y, κ₂.hom I ((O.fusion D E₂).right I y) =
        (O.fusion D' E₂').right I (g.lower.hom I.rightPart y)) :
    ∃ k : SectorHom ⟨A, C, O.comp D E, O.comp D E₂, O.whiskerLeft D K⟩
        ⟨A', C', O.comp D' E', O.comp D' E₂', O.whiskerLeft D' K'⟩,
      k.src = d.src ∧ k.tgt = g.tgt ∧ (∀ I x, k.upper.hom I x = κ₁.hom I x) ∧
        (∀ I x, k.lower.hom I x = κ₂.hom I x) ∧
          IsHorizontalValue (O.leftFusion D K) (O.leftFusion D' K')
            (O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d) g k.toCLM := by
  let v : SectorHom ⟨A, B, D, D, O.vacuum D⟩ ⟨A', B', D', D', O.vacuum D'⟩ :=
    O.vacuumFunctor.map (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d
  obtain ⟨hu, hl, -⟩ := (O.exists_vacuumHom (X := ⟨A, B, D⟩) (Y := ⟨A', B', D'⟩) d).choose_spec
  have hs : v.src = d.src := congrArg DefectHom.src hu
  have ht : v.tgt = d.tgt := congrArg DefectHom.tgt hu
  have hvu : ∀ I x, v.upper.hom I x = d.iso.hom I x := fun I x =>
    congrArg (fun h : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩ => h.iso.hom I x) hu
  have hvl : ∀ I x, v.lower.hom I x = d.iso.hom I x := fun I x =>
    congrArg (fun h : DefectHom ⟨A, B, D⟩ ⟨A', B', D'⟩ => h.iso.hom I x) hl
  obtain ⟨k, k₁, k₂, k₃, k₄, k₅⟩ := exists_horizontalHom_over (O.leftFusion D K)
    (O.leftFusion D' K') v g (ht.trans hm)
    ⟨κ₁.hom, κ₁.bijective, κ₁.natural,
      fun q x => (κ₁.natural_white q x).trans (by rw [hs]), κ₁.natural_black⟩
    ⟨κ₂.hom, κ₂.bijective, κ₂.natural,
      fun q x => (κ₂.natural_white q x).trans (by rw [hs]), κ₂.natural_black⟩
    (fun x => ((h₁ _).1 x).trans (congrArg _ (hvu _ x).symm)) (h₁ _).2
    (fun x => ((h₂ _).1 x).trans (congrArg _ (hvl _ x).symm)) (h₂ _).2
  exact ⟨k, k₁.trans hs, k₂, k₃, k₄, k₅⟩

end Operations

end FieldTheoryResults.ConformalNets

end
