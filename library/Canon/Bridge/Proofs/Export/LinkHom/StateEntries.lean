/-
Entries between comparisons of drawn codes, read on the states of two tangle diagrams.
-/
import Canon.Bridge.Proofs.BarNatan.StepEntry
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseEntries
import Canon.Bridge.Proofs.Export.LinkHom.SeamlessReading
import Canon.Bridge.Proofs.Export.LinkHom.StateComparisons
import Canon.Lemmas.Export.LinkHom.BaseChange

/-!
# Entries between comparisons at the states of two diagrams

A morphism of `Cob³/l(∅)` between two smoothings, conjugated by the isomorphisms of two
comparisons at the states, is on the codes what the comparisons make of the morphism of the codes.
Seamless readings commute with changes of coefficients.

## Main results

* `Export.recordHom_conj_stateComparisonIso`: the conjugate of a morphism on the codes;
* `Export.disCobBaseChange_seamlessCob`: a seamless reading over other coefficients.
-/

noncomputable section

open CategoryTheory
open ClarkMorrisonWalker (DisCob recordHom)
open BarNatan (OrientedTangleDiagram Cob3l toUndotted)
open Canon.ClarkMorrisonWalker (dottedMap plainFunctor FormalComparison)

attribute [local instance] ClarkMorrisonWalker.DisorientedSmoothing.circleFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sourceFintype
  ClarkMorrisonWalker.DisorientedSmoothing.sinkFintype

namespace Export

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- **The conjugate of a morphism by two comparisons** is, on the codes, what the comparisons make
of the morphism of the codes. -/
theorem recordHom_conj_stateComparisonIso {X Y : OrientedTangleDiagram []}
    {hX : X.linkTangle.IsPlanar} {hY : Y.linkTangle.IsPlanar}
    (κ : FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2) (plainFunctor R ω) hX)
    (κ' : FormalComparison (D := Y.toCode.1.toLinkDiagram Y.toCode.2) (plainFunctor R ω) hY)
    (s : X.State) (t : Y.State) (f : Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t)) :
    recordHom R ω X Y s t
        ((stateComparisonIso X κ s).inv ≫ (LinkHom.seamlessCob R ω).map f ≫
          (stateComparisonIso Y κ' t).hom) =
      dottedMap (κ.entry κ' (B := X.stateSet s) (B' := Y.stateSet t)
        ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map
          (OrientedTangleDiagram.codeEntry hX hY f))) := by
  refine (congrArg (fun z => recordHom R ω X Y s t ((stateComparisonIso X κ s).inv ≫ z ≫
    (stateComparisonIso Y κ' t).hom)) (seamlessCob_map_eq_plainHomRead f)).trans ?_
  refine (ClarkMorrisonWalker.homEquivOfRelabellings_comp _ (plainRelabelling (X.smoothing s))
    _ _ _).trans ((congrArg₂ (· ≫ ·) (homEquiv_stateComparisonInv X κ s)
      ((ClarkMorrisonWalker.homEquivOfRelabellings_comp _ (plainRelabelling (Y.smoothing t))
        _ _ _).trans (congrArg₂ (· ≫ ·) (homEquiv_plainHomRead f)
          (homEquiv_stateComparisonHom Y κ' t)))).trans ?_)
  refine ((congrArg (_ ≫ ·) (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm).trans
    (Canon.ClarkMorrisonWalker.dottedMap_comp _ _).symm).trans (congrArg dottedMap ?_)
  simp only [plainStateIso, FormalComparison.entry, OrientedTangleDiagram.codeEntry,
    Functor.mapIso_hom, Functor.mapIso_inv]
  have key : ∀ {A B C E : Canon.BarNatan.UndottedCob ℤ 0} (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ E)
      {Z : Canon.ClarkMorrisonWalker.UndottedDisorientedCob R ω}
      (b : (Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0 ⋙ plainFunctor R ω).obj E ⟶
        Z),
      (plainFunctor R ω).map ((Canon.BarNatan.UndottedCob.changeRing _ 0).map p) ≫
          (plainFunctor R ω).map ((Canon.BarNatan.UndottedCob.changeRing _ 0).map q) ≫
            (plainFunctor R ω).map ((Canon.BarNatan.UndottedCob.changeRing _ 0).map r) ≫ b =
        (plainFunctor R ω).map
          ((Canon.BarNatan.UndottedCob.changeRing (Int.castRingHom R) 0).map (p ≫ q ≫ r)) ≫ b := by
    intro A B C E p q r Z b
    simp [Functor.map_comp, Category.assoc]
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (key _ _ _ _))

variable {S : Type} [CommRing S] {ω' : Sˣ} {f : R →+* S}

/-- **A seamless reading with other coefficients is the seamless reading.** -/
theorem disCobBaseChange_seamlessCob (hω : f ω = ω') {X Y : Cob3l 0} (x : X ⟶ Y) :
    (disCobBaseChange hω).map ((LinkHom.seamlessCob R ω).map x) =
      (LinkHom.seamlessCob S ω').map x := by
  obtain ⟨g, rfl⟩ : ∃ g : BarNatan.Cob3.freeOf X.smoothing ⟶ BarNatan.Cob3.freeOf Y.smoothing,
      (Cob3l.quotient 0).map g = x := by
    obtain ⟨g⟩ := x
    exact ⟨g, rfl⟩
  induction g using Finsupp.induction_linear with
  | zero =>
    exact (congrArg (fun z => (disCobBaseChange hω).map ((LinkHom.seamlessCob R ω).map z))
      ((Cob3l.quotient 0).map_zero _ _)).trans ((congrArg _ (Functor.map_zero _ _ _)).trans
        (((disCobBaseChange hω).map_zero _ _).trans ((congrArg (LinkHom.seamlessCob S ω').map
          ((Cob3l.quotient 0).map_zero _ _)).trans (Functor.map_zero _ _ _)).symm))
  | add g h hg hh =>
    exact (congrArg (fun z => (disCobBaseChange hω).map ((LinkHom.seamlessCob R ω).map z))
      (Cob3l.quotient 0).map_add).trans ((congrArg _ (LinkHom.seamlessCob R ω).map_add).trans
        (((disCobBaseChange hω).map_add).trans ((congrArg₂ (· + ·) hg hh).trans
          ((congrArg (LinkHom.seamlessCob S ω').map (Cob3l.quotient 0).map_add).trans
            (LinkHom.seamlessCob S ω').map_add).symm)))
  | single C n =>
    have e : (Cob3l.quotient 0).map (Finsupp.single C n :
        BarNatan.Cob3.freeOf X.smoothing ⟶ BarNatan.Cob3.freeOf Y.smoothing) =
        n • Cob3l.homMk C := by
      refine Eq.trans (congrArg (Cob3l.quotient 0).map ?_) ((Cob3l.quotient 0).map_zsmul)
      exact ((Finsupp.smul_single n C (1 : ℤ)).trans
        (congrArg _ (smul_eq_mul n 1 |>.trans (mul_one n)))).symm
    refine (congrArg (fun z => (disCobBaseChange hω).map ((LinkHom.seamlessCob R ω).map z))
      e).trans ((congrArg _ (LinkHom.seamlessCob R ω).map_zsmul).trans
        (((disCobBaseChange hω).map_zsmul).trans ?_))
    refine Eq.trans (congrArg (n • ·) ?_) ((congrArg (LinkHom.seamlessCob S ω').map e).trans
      (LinkHom.seamlessCob S ω').map_zsmul).symm
    exact (congrArg _ (LinkHom.seamlessCob_map_homMk R ω C)).trans
      ((disCobBaseChange_ofSurface hω _).trans (LinkHom.seamlessCob_map_homMk S ω' C).symm)

end Export

end
