/-
The entries of a lifted Gaussian class, conjugates by the comparisons at the states.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeRead
import Canon.Bridge.Proofs.Export.LinkHom.StateEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.NormalisedLift

/-!
# The entries of a lifted Gaussian class

A chain map of disoriented complexes whose entries are a scalar times the conjugates, by the
isomorphisms of two comparisons at the states, of the seamless readings of the entries of a formal
map has the class of that scalar times the lift of the Gaussian class of the formal map.

## Main result

* `Export.quotient_map_eq_readClass_liftClass`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Cob3l)
open Canon.ClarkMorrisonWalker (FormalComparison plainFunctor dottedMap gaussianUnitI)
open ClarkMorrisonWalker

attribute [local instance] Mat_.linear

attribute [local instance] DisorientedSmoothing.circleFintype
  DisorientedSmoothing.sourceFintype DisorientedSmoothing.sinkFintype

namespace Export

/-- **A map with conjugate entries has the lifted class.** -/
theorem quotient_map_eq_readClass_liftClass {X Y : OrientedTangleDiagram []}
    {hX : X.linkTangle.IsPlanar} {hY : Y.linkTangle.IsPlanar}
    (κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2)
      (plainFunctor GaussianInt gaussianUnitI) hX)
    (κ' : FormalComparison (D := Y.toCode.1.toLinkDiagram Y.toCode.2)
      (plainFunctor GaussianInt gaussianUnitI) hY)
    (c : GaussianInt) (f : X.linkTangle.bracket ℤ hX ⟶ Y.linkTangle.bracket ℤ hY)
    (x : ∀ (s : X.State) (t : Y.State), Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t))
    (hx : ∀ (r : ℤ) (s : X.State) (t : Y.State) hs ht,
      f.f r (⟨X.stateSet s, hs⟩ : X.linkTangle.Layer r)
          (⟨Y.stateSet t, ht⟩ : Y.linkTangle.Layer r) =
        OrientedTangleDiagram.codeEntry hX hY (x s t))
    {Φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y}
    (hΦ : ∀ s t, Y.toCode.1.stateHeight Y.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 s →
      chainEntry Φ s t = c • ((stateComparisonIso X κ s).inv ≫
        (LinkHom.seamlessCob GaussianInt gaussianUnitI).map (x s t) ≫
          (stateComparisonIso Y κ' t).hom)) :
    (HomotopyCategory.quotient _ _).map Φ =
      Diagram.PD.readClass (R := GaussianInt) (ω := gaussianI)
        (o := X.toCode.2) (o' := Y.toCode.2)
        (κ.liftClass κ'
          (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
          (c • Canon.VirtualTangleDiagram.gaussianClass f)) := by
  refine Eq.trans ?_ ((congrArg (fun z => Diagram.PD.readClass (R := GaussianInt) (ω := gaussianI)
      (o := X.toCode.2) (o' := Y.toCode.2) z)
    ((congrArg (fun z => κ.liftClass κ' z) (Functor.map_smul _ _ _).symm).trans
      (κ.liftClass_quotient_map κ'
        (c • Canon.VirtualTangleDiagram.changeRingHom (Int.castRingHom GaussianInt) f)))).trans
    (Diagram.PD.readClass_quotient_map _)).symm
  refine congrArg (HomotopyCategory.quotient _ _).map (eq_readChainMap fun s t => ?_)
  by_cases hr : Y.toCode.1.stateHeight Y.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 s
  · rw [hΦ s t hr]
    refine (map_smul _ c _).trans ?_
    refine (congrArg (c • ·) (recordHom_conj_stateComparisonIso κ κ' s t (x s t))).trans ?_
    refine (Canon.ClarkMorrisonWalker.dottedMap_smul c _).symm.trans (congrArg dottedMap ?_)
    refine (κ.entry_smul κ' c _).symm.trans ?_
    have hr' : Canon.ClarkMorrisonWalker.stateHeight Y.linkCode (Y.toCode.1.stateFinset t) =
        Canon.ClarkMorrisonWalker.stateHeight X.linkCode (X.toCode.1.stateFinset s) := by
      rw [Diagram.PD.stateHeight_eq_card, Diagram.PD.stateHeight_eq_card] at hr
      exact hr
    refine Eq.trans ?_ (dif_pos hr').symm
    refine Eq.trans ?_ (κ.lift_f_apply κ'
      (c • Canon.VirtualTangleDiagram.changeRingHom (Int.castRingHom GaussianInt) f)
      (Canon.ClarkMorrisonWalker.stateHeight X.linkCode (X.toCode.1.stateFinset s))
      ⟨X.toCode.1.stateFinset s, rfl⟩ ⟨Y.toCode.1.stateFinset t, hr'⟩).symm
    refine congrArg (κ.entry κ') ?_
    refine Eq.trans ?_ (congrFun₂ (HomologicalComplex.smul_f_apply c
      (Canon.VirtualTangleDiagram.changeRingHom (Int.castRingHom GaussianInt) f) _).symm
      ⟨X.toCode.1.stateFinset s, rfl⟩ ⟨Y.toCode.1.stateFinset t, hr'⟩)
    refine congrArg (c • ·) (Eq.trans ?_
      (Canon.VirtualTangleDiagram.changeRingHom_apply (Int.castRingHom GaussianInt) f _
        ⟨X.toCode.1.stateFinset s, rfl⟩ ⟨Y.toCode.1.stateFinset t, hr'⟩).symm)
    have h := hx (Canon.ClarkMorrisonWalker.stateHeight X.linkCode (X.toCode.1.stateFinset s))
      s t rfl hr'
    exact congrArg (fun z =>
      (Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom GaussianInt) 0).map z) h.symm
  · refine Eq.trans ?_ ((congrArg dottedMap (Canon.ClarkMorrisonWalker.mapEntry_eq_zero _
      fun h => hr ?_)).trans (Canon.ClarkMorrisonWalker.dottedMap_zero _ _)).symm
    · rw [chainEntry, dif_neg hr, map_zero]
    · rw [Diagram.PD.stateHeight_eq_card, Diagram.PD.stateHeight_eq_card]
      exact h

end Export

end
