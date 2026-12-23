/-
Bar-Natan's cobordisms without ends as seamless disoriented surfaces.
-/
import Canon.Bridge.Proofs.BarNatan.Relations
import Canon.Bridge.Proofs.ClarkMorrisonWalker.RelabelledHoms
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ChangeRing
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.UndottedFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.InducedMaps

/-!
# Cobordisms without ends as seamless surfaces

The category `Cob³/l(∅)` maps additively to disoriented cobordisms over any ring and unit: a
smoothing goes to its circles without marks, a cobordism to the same surface without seams and
dots.  The functor is that of the older development read along the identification of circles.

## Main results

* `Export.plainHomRead`: the value at a morphism; `Export.plainHomRead_homMk`: at a cobordism;
* `Export.plainHomRead_id`, `Export.plainHomRead_comp`, `Export.plainHomRead_add`.
-/

noncomputable section

open CategoryTheory
open ClarkMorrisonWalker (DisCob homEquivOfRelabellings)
open BarNatan (Cob3l Smoothing toUndotted otherSmoothing otherCob)
open Canon.ClarkMorrisonWalker (Relabelling dottedMap plainFunctor)
open Canon.ClarkMorrisonWalker.DisorientedSurface (plainSurface)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

/-- The circles of a smoothing without ends, in the two parts of the library. -/
def plainRelabelling (O : Smoothing 0) :
    Relabelling (ClarkMorrisonWalker.DisorientedSmoothing.ofCircles O.Loop).toOther
      (Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
        (otherSmoothing O).Circle) where
  circle := Equiv.refl O.Loop
  mark := @Equiv.equivOfIsEmpty _ _ ⟨Sum.elim PEmpty.elim PEmpty.elim⟩ _
  isSink_mark m := m.elim PEmpty.elim PEmpty.elim
  interval_mark x := x.1.elim PEmpty.elim PEmpty.elim

variable (R : Type) [CommRing R] (ω : Rˣ)

/-- The seamless surfaces of a morphism of `Cob³/l(∅)`. -/
def plainHomRead {X Y : Cob3l 0} (f : X ⟶ Y) :
    (DisCob.of (ClarkMorrisonWalker.DisorientedSmoothing.ofCircles X.smoothing.Loop) :
        DisCob R ω) ⟶
      DisCob.of (ClarkMorrisonWalker.DisorientedSmoothing.ofCircles Y.smoothing.Loop) :=
  (homEquivOfRelabellings R ω (plainRelabelling X.smoothing) (plainRelabelling Y.smoothing)).symm
    (dottedMap ((plainFunctor R ω).map
      ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map (toUndotted.map f))))

variable {R ω}

/-- The defining property of the reading. -/
theorem homEquiv_plainHomRead {X Y : Cob3l 0} (f : X ⟶ Y) :
    homEquivOfRelabellings R ω (plainRelabelling X.smoothing) (plainRelabelling Y.smoothing)
        (plainHomRead R ω f) =
      dottedMap ((plainFunctor R ω).map
        ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map (toUndotted.map f))) :=
  LinearEquiv.apply_symm_apply _ _

/-- The reading respects composites. -/
theorem plainHomRead_comp {X Y Z : Cob3l 0} (f : X ⟶ Y) (g : Y ⟶ Z) :
    plainHomRead R ω (f ≫ g) = plainHomRead R ω f ≫ plainHomRead R ω g := by
  refine (homEquivOfRelabellings R ω (plainRelabelling X.smoothing)
    (plainRelabelling Z.smoothing)).injective ?_
  rw [ClarkMorrisonWalker.homEquivOfRelabellings_comp _ (plainRelabelling Y.smoothing),
    homEquiv_plainHomRead, homEquiv_plainHomRead, homEquiv_plainHomRead, Functor.map_comp,
    Functor.map_comp, Functor.map_comp, Canon.ClarkMorrisonWalker.dottedMap_comp]
  rfl

/-- The reading of an identity is the identity. -/
theorem plainHomRead_id (X : Cob3l 0) : plainHomRead R ω (𝟙 X) = 𝟙 _ := by
  refine (homEquivOfRelabellings R ω (plainRelabelling X.smoothing)
    (plainRelabelling X.smoothing)).injective ?_
  refine (homEquiv_plainHomRead (𝟙 X)).trans ?_
  refine Eq.trans ?_ (ClarkMorrisonWalker.homEquivOfRelabellings_apply _ _ _).symm
  refine Eq.trans (Eq.trans (congrArg (fun z => dottedMap ((plainFunctor R ω).map
      ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map z)))
        (toUndotted.map_id X)) ?_) ((congrArg (fun z => ClarkMorrisonWalker.otherClass _ ≫ z ≫
      ClarkMorrisonWalker.otherClass _) ((ClarkMorrisonWalker.toOtherDisCob R ω).map_id _)).trans
    ((congrArg (ClarkMorrisonWalker.otherClass _ ≫ ·) (Category.id_comp _)).trans
      (ClarkMorrisonWalker.otherClass_lower_upper _))).symm
  exact (congrArg (fun z => dottedMap ((plainFunctor R ω).map z))
    ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map_id _)).trans
      ((congrArg (fun z => dottedMap z) ((plainFunctor R ω).map_id _)).trans
        (CategoryTheory.Functor.map_id _ _))

/-- The reading respects sums. -/
theorem plainHomRead_add {X Y : Cob3l 0} (f g : X ⟶ Y) :
    plainHomRead R ω (f + g) = plainHomRead R ω f + plainHomRead R ω g := by
  simp only [plainHomRead, Functor.map_add]
  exact map_add _ _ _

/-- The reading of zero is zero. -/
theorem plainHomRead_zero (X Y : Cob3l 0) : plainHomRead R ω (0 : X ⟶ Y) = 0 := by
  simp only [plainHomRead, Functor.map_zero]
  exact map_zero _

/-- A cobordism is read as any surface that has, relabelled, the regions of its seamless one. -/
theorem plainHomRead_homMk {O O' : Smoothing 0} (C : BarNatan.Cobordism O O')
    (Y : ClarkMorrisonWalker.DisorientedSurface
      (ClarkMorrisonWalker.DisorientedSmoothing.ofCircles O.Loop)
      (ClarkMorrisonWalker.DisorientedSmoothing.ofCircles O'.Loop))
    (hY : (Y.toOther.relabel (plainRelabelling O) (plainRelabelling O')).IsHomeomorphic
      (plainSurface (S := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles
          (otherSmoothing O).Circle)
        (T := Canon.ClarkMorrisonWalker.DisorientedSmoothing.ofCircles (otherSmoothing O').Circle)
        (Canon.ClarkMorrisonWalker.circlesCobordism (otherCob C)))) :
    plainHomRead R ω (Cob3l.homMk C) = DisCob.ofSurface Y := by
  refine (homEquivOfRelabellings R ω (plainRelabelling O) (plainRelabelling O')).injective ?_
  refine Eq.trans ?_ (ClarkMorrisonWalker.homEquivOfRelabellings_ofSurface _ _ Y).symm
  refine (homEquiv_plainHomRead (Cob3l.homMk C)).trans ?_
  have h : toUndotted.map (Cob3l.homMk C) = Canon.BarNatan.UndottedCob.ofCobordism
      (otherCob C) (BarNatan.isUndotted_otherCob C) :=
    Subtype.ext (BarNatan.toUndotted_map_homMk C)
  refine (congrArg (fun z => dottedMap ((plainFunctor R ω).map
    ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map z))) h).trans ?_
  refine (congrArg (fun z => dottedMap ((plainFunctor R ω).map z))
    (Canon.BarNatan.UndottedCob.changeRing_map_ofCobordism (Int.castRingHom R) _ _)).trans ?_
  refine (congrArg (fun z => dottedMap z)
    (Canon.ClarkMorrisonWalker.plainFunctor_map_ofCobordism _ _)).trans ?_
  exact congrArg Canon.ClarkMorrisonWalker.DisorientedLocalCob.ofCombination
    (congrArg (Finsupp.single · 1) (Quotient.sound hY.symm))

end Export

end
