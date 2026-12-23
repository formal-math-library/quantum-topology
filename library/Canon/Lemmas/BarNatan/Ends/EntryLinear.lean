/-
Integral multiples of entries give integral multiples of the chain maps with these entries, for
tangle diagrams with ends.
-/
import Canon.Lemmas.BarNatan.BracketMapHom
import Canon.Lemmas.BarNatan.Ends.ActEntry

/-!
# Linearity in the entries, for tangle diagrams with ends

* `BarNatan.OrientedPlanarArcCode.tangleActEntry_zsmul`: the entries that a planar arc diagram
  induces are linear in the entries of the morphism in its hole `0`.
* `BarNatan.bracketMap_zsmul_of_ends`: a chain map between two brackets is linear in its entries.

For diagrams without ends see `Canon.Lemmas.BarNatan.EntryLinear`.
-/

open CategoryTheory

namespace BarNatan

/-- The entries that a wiring diagram induces from `n` times a family of entries are `n` times
those that it induces from the family. -/
theorem wireEntry_zsmul {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} {s : List Bool}
    (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length) s.length)
    (hD : D.IsDrawable) {L L' : OrientedTangleDiagram s₀} (n : ℤ)
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (T : ∀ j, OrientedTangleDiagram (ss j))
    (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
      D.SubstLoop fun j => (pieces L T j).arcs)
    (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
      D.SubstLoop fun j => (pieces L' T j).arcs)
    (a : (D.wireAct hD (pieces L T)).State) (a' : (D.wireAct hD (pieces L' T)).State) :
    wireEntry D hD (fun b b' => n • f b b') T ν ν' a a' = n • wireEntry D hD f T ν ν' a a' := by
  rw [wireEntry_eq D hD _ T, wireEntry_eq D hD f T, partMap_actFamily_eq_partDeltaHom,
    partMap_actFamily_eq_partDeltaHom, map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    smul_comm]

/-- The entries that `D` induces from `n` times a family of entries are `n` times those that it
induces from the family. -/
theorem OrientedPlanarArcCode.tangleActEntry_zsmul {d : ℕ} {s₀ : List Bool}
    {ss : Fin d → List Bool} {s : List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) s)
    {L L' : OrientedTangleDiagram s₀} (n : ℤ)
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b'))
    (T : ∀ j, OrientedTangleDiagram (ss j))
    {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
    (hJ : D.IsRegionGluing (withActive L T) J)
    {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
    (hJ' : D.IsRegionGluing (withActive L' T) J')
    (a : (D.composite (withActive L T) J ν hJ).State)
    (a' : (D.composite (withActive L' T) J' ν' hJ').State) :
    D.tangleActEntry (fun b b' => n • f b b') T J ν hJ J' ν' hJ' a a' =
      n • D.tangleActEntry f T J ν hJ J' ν' hJ' a a' := by
  refine (D.tangleActEntry_eq _ T J ν hJ J' ν' hJ' a a').trans (Eq.trans ?_
    (congrArg (n • ·) (D.tangleActEntry_eq f T J ν hJ J' ν' hJ' a a')).symm)
  exact wireEntry_zsmul _ _ n f T ν ν' a a'

/-- The chain map with entries `n` times a family of entries is `n` times the chain map with the
entries of the family. -/
theorem bracketMap_zsmul_of_ends {s : List Bool} {X Y : OrientedTangleDiagram s}
    (so : LinearOrder X.State) (so' : LinearOrder Y.State) (n : ℤ)
    {m m' : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')}
    (h : ∀ a a', m' a a' = n • m a a') (hm : IsChainMap X Y m) (hm' : IsChainMap X Y m') :
    bracketMap X Y so so' m' hm' = n • bracketMap X Y so so' m hm := by
  refine ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun j => ?_)
  change (bracketMap X Y so so' m' hm').hom.f j = n • (bracketMap X Y so so' m hm).hom.f j
  rw [bracketMap_hom_f X Y so so' m' hm' j, bracketMap_hom_f X Y so so' m hm j,
    show cubeMatrix m' so X.numNegative j so' Y.numNegative j =
      n • cubeMatrix m so X.numNegative j so' Y.numNegative j from funext fun a => funext fun b =>
        h _ _]
  exact (congrArg (_ ≫ ·) (Preadditive.zsmul_comp ..)).trans (Preadditive.comp_zsmul ..)

end BarNatan
