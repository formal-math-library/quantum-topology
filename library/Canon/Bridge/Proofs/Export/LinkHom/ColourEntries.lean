/-
Left colours read from the regions and chain maps with conjugate entries.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeRead
import Canon.Bridge.Proofs.Export.LinkHom.StateEntries
import Canon.Export.LinkHom.RegionColour

/-!
# Colours of records and conjugate entries

A colour read from the regions is the colour on the left in the record, the oriented state is the
oriented layer of the code, and for any scalar the conjugate entries of a map of brackets form a
chain map of disoriented complexes.

## Main results

* `Export.IsRegionColour.eq_leftColour`;
* `Export.exists_chainEntry_eq_smul_conj`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Cob3l)
open Canon.ClarkMorrisonWalker (plainFunctor gaussianUnitI)
open ClarkMorrisonWalker

attribute [local instance] Mat_.linear

attribute [local instance] DisorientedSmoothing.circleFintype
  DisorientedSmoothing.sourceFintype DisorientedSmoothing.sinkFintype

namespace Export

variable {X Y : OrientedTangleDiagram []}

/-- A colour read from the regions is the colour on the left in the record. -/
theorem IsRegionColour.eq_leftColour {k : CodePoint X.toCode → Bool} (hk : IsRegionColour X k) :
    X.leftColour = fun p => k (codePoint X p) := by
  obtain ⟨χ, h₀, h₁, h₂, hd, hl⟩ := hk
  obtain rfl := X.eq_regionColour h₀ h₁ h₂
  funext p
  rcases p with x | l
  · exact (hd (Sum.inr ⟨_, _⟩)).symm
  · exact (hl l).symm

/-- The oriented state is the oriented layer of the code. -/
theorem stateSet_orientedState_eq :
    X.stateSet (X.toCode.1.orientedState X.toCode.2) =
      (Canon.VirtualTangleDiagram.ofLinkDiagram X.linkCode).orientedLayer.1 := by
  let P := X.toCode.1
  let o := X.toCode.2
  refine Finset.ext fun c => ?_
  have hm := P.mem_stateFinset (P.orientedState o) c
  have hne : ¬Canon.ClarkMorrisonWalker.IsDisorientedAt (P.toLinkDiagram o)
      (P.stateFinset (P.orientedState o)) c := fun e =>
    (P.isDisorientedAt_toLinkDiagram o (P.mem_stateFinset _) c).1 e rfl
  unfold Canon.ClarkMorrisonWalker.IsDisorientedAt at hne
  have key : ∀ s p : Bool, s ≠ p → (s = true ↔ p = false) := by decide
  refine (hm.trans (key _ ((P.toLinkDiagram o).isPositive c) fun e => hne ?_)).trans ?_
  pick_goal 2
  · exact ⟨fun h => Finset.mem_filter.2 ⟨Finset.mem_univ c, h⟩,
      fun h => (Finset.mem_filter.1 h).2⟩
  exact ((decide_eq_decide.2 hm).trans (Bool.decide_coe _)).trans e

/-- **Conjugate entries form a chain map.** For a scalar and a map of brackets given by entries
there is a chain map of the disoriented complexes whose entries are that scalar times the
conjugates of the entries by two comparisons. -/
theorem exists_chainEntry_eq_smul_conj {hX : X.linkTangle.IsPlanar} {hY : Y.linkTangle.IsPlanar}
    (κ : Canon.ClarkMorrisonWalker.FormalComparison (D := X.toCode.1.toLinkDiagram X.toCode.2)
      (plainFunctor GaussianInt gaussianUnitI) hX)
    (κ' : Canon.ClarkMorrisonWalker.FormalComparison (D := Y.toCode.1.toLinkDiagram Y.toCode.2)
      (plainFunctor GaussianInt gaussianUnitI) hY)
    (c : GaussianInt) (f : X.linkTangle.bracket ℤ hX ⟶ Y.linkTangle.bracket ℤ hY)
    (x : ∀ (s : X.State) (t : Y.State), Cob3l.of (X.smoothing s) ⟶ Cob3l.of (Y.smoothing t))
    (hx : ∀ (r : ℤ) (s : X.State) (t : Y.State) hs ht,
      f.f r (⟨X.stateSet s, hs⟩ : X.linkTangle.Layer r)
          (⟨Y.stateSet t, ht⟩ : Y.linkTangle.Layer r) =
        OrientedTangleDiagram.codeEntry hX hY (x s t)) :
    ∃ Φ : recordComplex GaussianInt gaussianI X ⟶ recordComplex GaussianInt gaussianI Y,
      ∀ s t, Y.toCode.1.stateHeight Y.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 s →
        chainEntry Φ s t = c • ((stateComparisonIso X κ s).inv ≫
          (LinkHom.seamlessCob GaussianInt gaussianUnitI).map (x s t) ≫
            (stateComparisonIso Y κ' t).hom) := by
  refine ⟨Diagram.PD.readChainMap (R := GaussianInt) (ω := gaussianI)
    (o := X.toCode.2) (o' := Y.toCode.2)
    (κ.lift κ' (h := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
      (h' := Canon.ClarkMorrisonWalker.isSquareZero _ _ _)
      (c • Canon.VirtualTangleDiagram.changeRingHom (Int.castRingHom GaussianInt) f)),
    fun s t hr => (recordHom GaussianInt gaussianI X Y s t).injective ?_⟩
  refine (recordHom_chainEntry_readChainMap _ s t).trans ?_
  refine Eq.symm ?_
  refine (map_smul _ c _).trans ?_
  refine (congrArg (c • ·) (recordHom_conj_stateComparisonIso κ κ' s t (x s t))).trans ?_
  refine (Canon.ClarkMorrisonWalker.dottedMap_smul c _).symm.trans
    (congrArg Canon.ClarkMorrisonWalker.dottedMap ?_)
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

end Export

end
