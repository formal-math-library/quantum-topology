/-
The morphism that a planar arc diagram induces from a morphism in its hole `0`: chain maps go to
chain maps, identities to identities, and the entries vanish off the diagonal of the other
holes.
-/
import Canon.Lemmas.BarNatan.MovieChainMap

/-!
# The morphism induced by a planar arc diagram

Facts about `BarNatan.OrientedPlanarArcCode.actEntry`, the entries of the morphism
`D(Ψ, I, …, I)` between the brackets of two composite diagrams.

## Main results

* `BarNatan.OrientedPlanarArcCode.isChainMap_actEntry`: entries that commute with the
  differentials induce entries that commute with the differentials.
* `BarNatan.OrientedPlanarArcCode.actEntry_eq_zero_of_ne`: an entry between states that differ
  outside the hole `0` is zero.
* `BarNatan.OrientedPlanarArcCode.actEntry_zero`: zero entries induce zero entries.
* `BarNatan.OrientedPlanarArcCode.actEntry_cubeDelta`: the identity induces the identity.
-/

open CategoryTheory

namespace BarNatan

/-- A multiple of a composite whose middle factor is zero is zero. -/
theorem zsmul_comp_comp_eq_zero {C : Type*} [Category C] [Preadditive C] {W X Y Z : C} (s : ℤ)
    (f : W ⟶ X) {g : X ⟶ Y} (k : Y ⟶ Z) (hg : g = 0) : s • (f ≫ g ≫ k) = 0 := by
  rw [hg, Limits.zero_comp, Limits.comp_zero, smul_zero]

/-- A composite of the two directions of an isomorphism around an identity, with the
multiplier `1`, is an identity. -/
theorem zsmul_hom_comp_inv_eq_id {C : Type*} [Category C] [Preadditive C] {X Y : C} {s : ℤ}
    (e : X ≅ Y) {g : Y ⟶ Y} (hs : s = 1) (hg : g = 𝟙 Y) : s • (e.hom ≫ g ≫ e.inv) = 𝟙 X := by
  rw [hs, hg, Category.id_comp, Iso.hom_inv_id, one_smul]

namespace OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀}
  (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')

/-- A morphism induces a morphism: if the entries `f` between the smoothings of `L` and of `L'`
commute with the differentials of the two brackets, then the entries that `D` induces commute
with the differentials of the brackets of the two composite diagrams. -/
theorem isChainMap_actEntry (hf : IsChainMap L L' f) :
    IsChainMap (D.composite (withActive L T) J ν hJ) (D.composite (withActive L' T) J' ν' hJ')
      (D.actEntry f T J ν hJ J' ν' hJ') := by
  have h := isChainMap_wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1
    D.oriented f T ν ν' hf
  have h' : D.actEntry f T J ν hJ J' ν' hJ' =
      wireActEntry D.toPlanarArcCode.toArcDiagram D.toPlanarArcCode.isRegions.1 f T ν ν' :=
    funext fun a => funext fun a' => D.actEntry_eq f T J ν hJ J' ν' hJ' a a'
  rw [h']
  exact h

variable (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The entry that `D` induces between two states that differ at a crossing outside the hole
`0` is zero: the morphism is the identity in the other holes. -/
theorem actEntry_eq_zero_of_ne {j : Fin d}
    (h : pieceState (withActive L T) a j.succ ≠ pieceState (withActive L' T) a' j.succ) :
    D.actEntry f T J ν hJ J' ν' hJ' a a' = 0 := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  refine (D.actEntry_eq f T J ν hJ J' ν' hJ' a a').trans ?_
  have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
      (actFamily f T
        (pieceState (withActive L T) a)
        (pieceState (withActive L' T) a')) = 0 := by
    refine (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp hD).map_eq_zero _ j.succ ?_
    show cubeDelta (fun v => Cob3l.of ((T j).smoothing v))
      (pieceState (withActive L T) a j.succ) (pieceState (withActive L' T) a' j.succ) = 0
    exact cubeDelta_of_ne _ h
  exact zsmul_comp_comp_eq_zero _ _ _ h0

/-- Zero entries induce zero entries. -/
theorem actEntry_zero :
    D.actEntry (fun (b : L.State) (b' : L'.State) =>
      (0 : Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))) T J ν hJ J' ν' hJ' a a' = 0 := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  refine (D.actEntry_eq _ T J ν hJ J' ν' hJ' a a').trans ?_
  have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
      (actFamily (fun (b : L.State) (b' : L'.State) =>
          (0 : Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))) T
        (pieceState (withActive L T) a)
        (pieceState (withActive L' T) a')) = 0 := by
    refine (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp hD).map_eq_zero _ 0 ?_
    show (0 : Cob3l.of (L.smoothing (pieceState (withActive L T) a 0)) ⟶
      Cob3l.of (L'.smoothing (pieceState (withActive L' T) a' 0))) = 0
    rfl
  exact zsmul_comp_comp_eq_zero _ _ _ h0

/-- The identity induces the identity: the entries that `D` induces from the identity of the
bracket of `L` are those of the identity of the bracket of the composite diagram. -/
theorem actEntry_cubeDelta (a a' : (D.composite (withActive L T) J ν hJ).State) :
    D.actEntry (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T J ν hJ J ν hJ
        a a' =
      cubeDelta (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) a a' := by
  have hD : D.toPlanarArcCode.toArcDiagram.IsDrawable := D.toPlanarArcCode.isRegions.1
  by_cases h : a = a'
  · subst h
    refine Eq.trans ?_ (cubeDelta_self
      (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) a).symm
    refine (D.actEntry_eq _ T J ν hJ J ν hJ a a).trans ?_
    have hs : entrySign T (L.numNegative + L.numNegative) (pieceState (withActive L T) a) = 1 :=
      Even.neg_one_pow (Even.mul_right (Even.add_self L.numNegative) _)
    have hf : actFamily (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T
        (pieceState (withActive L T) a) (pieceState (withActive L T) a) = fun j => 𝟙 _ := by
      funext j
      refine Fin.cases ?_ (fun l => ?_) j
      · exact cubeDelta_self (fun u => Cob3l.of (L.smoothing u)) (pieceState (withActive L T) a 0)
      · exact cubeDelta_self (fun u => Cob3l.of ((T l).smoothing u))
          (pieceState (withActive L T) a l.succ)
    have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
        (actFamily (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T
          (pieceState (withActive L T) a) (pieceState (withActive L T) a)) = 𝟙 _ :=
      (congrArg (D.toPlanarArcCode.toArcDiagram.coblMap hD) hf).trans
        (D.toPlanarArcCode.toArcDiagram.coblMap_id hD _)
    exact zsmul_hom_comp_inv_eq_id
      (D.toPlanarArcCode.toArcDiagram.sameCurveIso hD (pieces L T) ν a) hs h0
  · refine Eq.trans ?_ (cubeDelta_of_ne
      (fun u => Cob3l.of ((D.composite (withActive L T) J ν hJ).smoothing u)) h).symm
    obtain ⟨j, hj⟩ : ∃ j, pieceState (withActive L T) a j ≠ pieceState (withActive L T) a' j := by
      by_contra hne
      exact h ((D.toPlanarArcCode.toArcDiagram.pieceStateEquiv hD (pieces L T)).injective
        (funext fun j => not_not.1 (not_exists.1 hne j)))
    revert hj
    refine Fin.cases (fun hj => ?_) (fun l hj => ?_) j
    · refine (D.actEntry_eq _ T J ν hJ J ν hJ a a').trans ?_
      have h0 : D.toPlanarArcCode.toArcDiagram.coblMap hD
          (actFamily (fun b b' => cubeDelta (fun u => Cob3l.of (L.smoothing u)) b b') T
            (pieceState (withActive L T) a) (pieceState (withActive L T) a')) = 0 := by
        refine (D.toPlanarArcCode.toArcDiagram.isSlotAdditive_coblOp hD).map_eq_zero _ 0 ?_
        show cubeDelta (fun u => Cob3l.of (L.smoothing u)) (pieceState (withActive L T) a 0)
          (pieceState (withActive L T) a' 0) = 0
        exact cubeDelta_of_ne _ hj
      exact zsmul_comp_comp_eq_zero _ _ _ h0
    · exact D.actEntry_eq_zero_of_ne _ T J ν hJ J ν hJ a a' hj

end OrientedPlanarArcCode

end BarNatan
