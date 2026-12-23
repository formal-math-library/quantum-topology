/-
The sign pairing of a step beside an unchanged record.
-/
import Canon.Bridge.Proofs.BarNatan.UnionColour
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepSign
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.MovieCompEntry
import Canon.Lemmas.Export.LinkHom.ColourUnion

/-!
# The pairing of a step beside an unchanged record

If the entry of a step of a union between the oriented states is `c` times that of a step of the
first part beside the product of the second, then its value between the colours on the left is `c`
times that of the step of the part: the colours of the loops are those of the parts, values
multiply, and the product has value one.

## Main results

* `ClarkMorrisonWalker.stepPairing_eq_colourValue_entry`;
* `ClarkMorrisonWalker.stepPairing_union`, `ClarkMorrisonWalker.stepPairing_union_beside`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram Movie MovieStep Cob3 Cob3l)

namespace ClarkMorrisonWalker

variable {so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool)}

/-- **The pairing of a step** is the value of its entry between the oriented states at the
colours on the left. -/
theorem stepPairing_eq_colourValue_entry {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    {F : Knot.Frame X.toCode} {G : Knot.Frame Y.toCode} (hX : X.IsPlaneRecord F)
    (hY : Y.IsPlaneRecord G) {s : X.State} {t : Y.State}
    (hs : X.toCode.1.orientedState X.toCode.2 = s) (ht : Y.toCode.1.orientedState Y.toCode.2 = t)
    (z : Cob3.freeOf (X.smoothing s) ⟶ Cob3.freeOf (Y.smoothing t))
    (hz : (Cob3l.quotient 0).map z = σ.entry s t) :
    stepPairing so σ F G =
      Export.colourValue (Export.loopColour X s X.codeColour)
        (Export.loopColour Y t Y.codeColour) z := by
  subst hs ht
  refine stepPairing_eq_colourValue hX hY σ.entry (fun r a b => ?_) z hz
  have h : ((Movie.nil X).snoc σ).map so = σ.map (so X) (so Y) := Category.id_comp _
  rw [h]
  show (BarNatan.bracketMap X Y (so X) (so Y) σ.entry σ.isChainMap_entry).hom.f r a b = _
  rw [BarNatan.bracketMap_hom_f]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- **The pairing of a step of a union of parts that both change**: if its entry between the
oriented states is `c` times that of a step of the first part beside one cobordism `D` of the
second, its pairing is `c` times the pairing of that step times the value of `D`. -/
theorem stepPairing_union_beside {X Y Z X' Y' Z' : OrientedTangleDiagram []}
    (u : OrientedTangleDiagram.Union X Y Z) (u' : OrientedTangleDiagram.Union X' Y' Z')
    {σ : MovieStep X X'} {τ : MovieStep Z Z'} {F : Knot.Frame X.toCode} {G : Knot.Frame X'.toCode}
    {FZ : Knot.Frame Z.toCode} {GZ : Knot.Frame Z'.toCode} (hF : X.IsPlaneRecord F)
    (hG : X'.IsPlaneRecord G) (hFZ : Z.IsPlaneRecord FZ) (hGZ : Z'.IsPlaneRecord GZ) {c : ℤ}
    (D : BarNatan.Cobordism (Y.smoothing (Y.toCode.1.orientedState Y.toCode.2))
      (Y'.smoothing (Y'.toCode.1.orientedState Y'.toCode.2)))
    (h : ∀ z : Cob3.freeOf (X.smoothing (X.toCode.1.orientedState X.toCode.2)) ⟶
        Cob3.freeOf (X'.smoothing (X'.toCode.1.orientedState X'.toCode.2)),
      (Cob3l.quotient 0).map z =
          σ.entry (X.toCode.1.orientedState X.toCode.2) (X'.toCode.1.orientedState X'.toCode.2) →
        τ.entry
            (u.state (X.toCode.1.orientedState X.toCode.2) (Y.toCode.1.orientedState Y.toCode.2))
            (u'.state (X'.toCode.1.orientedState X'.toCode.2)
              (Y'.toCode.1.orientedState Y'.toCode.2)) =
          c • (Cob3l.quotient 0).map
            ((Finsupp.mapDomain (fun C => (C.disjointUnion D).transport
                (u.smoothingIso _ _) (u'.smoothingIso _ _))
              (z : BarNatan.Cobordism _ _ →₀ ℤ) : BarNatan.Cobordism _ _ →₀ ℤ) :
              Cob3.freeOf _ ⟶ Cob3.freeOf _)) :
    stepPairing so τ FZ GZ = (c : GaussianInt) * (stepPairing so σ F G *
      Export.cobordismValue (Export.loopColour Y _ Y.codeColour)
        (Export.loopColour Y' _ Y'.codeColour) D) := by
  obtain ⟨z, hz⟩ := Quot.exists_rep
    (σ.entry (X.toCode.1.orientedState X.toCode.2) (X'.toCode.1.orientedState X'.toCode.2))
  have hτ := h z hz
  rw [← Functor.map_zsmul] at hτ
  rw [stepPairing_eq_colourValue_entry hFZ hGZ u.orientedState_eq u'.orientedState_eq _ hτ.symm,
    stepPairing_eq_colourValue_entry hF hG rfl rfl z hz]
  refine ((Export.colourValueHom _ _).map_zsmul _ _).trans ?_
  rw [zsmul_eq_mul]
  refine congrArg (_ * ·) (Export.colourValue_mapDomain _ (fun C => ?_) z)
  refine (Export.cobordismValue_transport (u.smoothingIso _ _) (u'.smoothingIso _ _) _ _ _).trans ?_
  exact (congrArg₂ (fun a b => Export.cobordismValue a b (C.disjointUnion D))
    (u.loopColour_codeColour _ _) (u'.loopColour_codeColour _ _)).trans
      (Export.cobordismValue_disjointUnion _ _ _ _ C D)

/-- **The pairing of a step of a union** whose entry between the oriented states is `c` times
that of a step of the first part beside the product of the second is `c` times the pairing of
that step. -/
theorem stepPairing_union {X Y Z X' Z' : OrientedTangleDiagram []}
    (u : OrientedTangleDiagram.Union X Y Z) (u' : OrientedTangleDiagram.Union X' Y Z')
    {σ : MovieStep X X'} {τ : MovieStep Z Z'} {F : Knot.Frame X.toCode} {G : Knot.Frame X'.toCode}
    {FZ : Knot.Frame Z.toCode} {GZ : Knot.Frame Z'.toCode} (hF : X.IsPlaneRecord F)
    (hG : X'.IsPlaneRecord G) (hFZ : Z.IsPlaneRecord FZ) (hGZ : Z'.IsPlaneRecord GZ) {c : ℤ}
    (h : ∀ z : Cob3.freeOf (X.smoothing (X.toCode.1.orientedState X.toCode.2)) ⟶
        Cob3.freeOf (X'.smoothing (X'.toCode.1.orientedState X'.toCode.2)),
      (Cob3l.quotient 0).map z =
          σ.entry (X.toCode.1.orientedState X.toCode.2) (X'.toCode.1.orientedState X'.toCode.2) →
        τ.entry
            (u.state (X.toCode.1.orientedState X.toCode.2) (Y.toCode.1.orientedState Y.toCode.2))
            (u'.state (X'.toCode.1.orientedState X'.toCode.2)
              (Y.toCode.1.orientedState Y.toCode.2)) =
          c • (Cob3l.quotient 0).map
            ((Finsupp.mapDomain (fun C => (C.disjointUnion (Y.cubeCob
                (Y.toCode.1.orientedState Y.toCode.2) (Y.toCode.1.orientedState Y.toCode.2))).transport
                (u.smoothingIso _ _) (u'.smoothingIso _ _))
              (z : BarNatan.Cobordism _ _ →₀ ℤ) : BarNatan.Cobordism _ _ →₀ ℤ) :
              Cob3.freeOf _ ⟶ Cob3.freeOf _)) :
    stepPairing so τ FZ GZ = (c : GaussianInt) * stepPairing so σ F G := by
  rw [stepPairing_union_beside u u' hF hG hFZ hGZ _ h, Y.cubeCob_self Y.hasComposedArcs,
    Export.cobordismValue_id, mul_one]

end ClarkMorrisonWalker

end
