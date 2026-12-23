import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcRigid
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Tangential
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Zigzag
import Canon.Lemmas.CobordismLow.Transfer.DisjUnion

/-!
# Cusps of the framed elbows

The two zigzags of the tangential elbows are connected and tangential, so they are isomorphic to
the identities of the two points. The tangential coevaluation has no automorphisms.

## Main results

* `CobordismLow.FramedModel.nonempty_cuspPlus`, `nonempty_cuspMinus`: the cusps.
* `CobordismLow.FramedModel.eq_id_coev`: automorphisms of the coevaluation are trivial.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

/-- Bordisms with the same oriented curve and length have the same rigidity. -/
theorem eq_id_of_toSubmanifold_eq {X X' Y Y' : Canon.BordismPoints ℤˣ} (hX : X = X') (hY : Y = Y')
    {A : Canon.MooreBordism X Y} {B : Canon.MooreBordism X' Y'} (hl : A.length = B.length)
    (h : A.toSubmanifold = B.toSubmanifold) (hB : ∀ t : B ⟶ B, IsIso t → t = 𝟙 _) :
    ∀ t : A ⟶ A, IsIso t → t = 𝟙 _ := by
  subst hX hY
  obtain rfl := Canon.MooreBordism.ext hl h
  exact hB

namespace FramedModel

open Canon.Bord2.Oriented (pointCellData)

/-- An automorphism of the coevaluation is the identity. -/
theorem eq_id_coev (x : coev ⟶ coev) [IsIso x] : x = 𝟙 coev :=
  FramedTwoCell.eq_id_of_isIso_oriented reachesEnds_coev
    (eq_id_of_toSubmanifold_eq FramedPoints.orientedPoints_empty orientedPoints_pairEnd
      (B := (pointCellData (1 : ℤˣ)).coev) rfl toSubmanifold_oriented_coev
      fun t ht ↦ @eq_id_of_isIso_coevaluation 1 t ht)
    x (inferInstanceAs (IsIso ((orientedFunctor _ _).map x)))

/-- The evaluation has no circle. -/
theorem isArcs_oriented_ev : ev.oriented.IsArcs :=
  FramedBordism.isArcs_of_reachesEnds reachesEnds_ev

/-- The coevaluation followed by arcs over a bijection has no circle. -/
theorem isArcs_oriented_coev_comp {Z : FramedPoints} (β : pairEnd.Bijection Z) :
    (coev.comp (FramedBordism.arcs β)).oriented.IsArcs :=
  FramedBordism.isArcs_oriented_comp_arcs (FramedBordism.isArcs_of_reachesEnds reachesEnds_coev) β

/-- A union of tangential points is tangential. -/
theorem isTangential_disjUnion {X Y : FramedPoints} (hX : X.IsTangential) (hY : Y.IsTangential) :
    (X.disjUnion Y).IsTangential := fun x hx ↦ by
  rcases FramedPoints.mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [FramedPoints.frame_disjUnion_pointTag_zero]
    exact hX u hu
  · rw [FramedPoints.frame_disjUnion_pointTag_one]
    exact hY u hu

/-- No points are tangential. -/
theorem isTangential_empty : FramedPoints.empty.IsTangential :=
  fun x hx ↦ absurd hx (Finset.notMem_empty x)

open FramedPoints (positive negative empty)

/-- The cusp of the positive point: a zigzag on it is isomorphic to the identity. -/
theorem nonempty_cuspPlus {r : positive.Bijection (positive.disjUnion empty)}
    {β : pairEnd.Bijection (negative.disjUnion positive)}
    {s : (positive.disjUnion (negative.disjUnion positive)).Bijection
      ((positive.disjUnion negative).disjUnion positive)}
    {l : (empty.disjUnion positive).Bijection positive}
    (hr : r.toFun 0 = pointTag 0 0)
    (hs : s.toFun (pointTag 1 (pointTag 1 0)) = pointTag 1 0)
    (hl : l.toFun (pointTag 1 0) = 0) :
    Nonempty ((FramedBordism.arcs r).comp
        (((FramedBordism.id positive).disjUnion (coev.comp (FramedBordism.arcs β))).comp
          ((FramedBordism.arcs s).comp ((ev.disjUnion (FramedBordism.id positive)).comp
            (FramedBordism.arcs l)))) ≅ FramedBordism.id positive) := by
  have hp := isTangential_positive
  have hn := isTangential_negative
  have hi := FramedBordism.isTangential_id hp
  obtain ⟨h, h'⟩ := FramedBordism.isPreconnected_zigzagFst (x := 0) (y := 0) rfl rfl
    isArcs_oriented_ev (isArcs_oriented_coev_comp β) hr hs hl
  obtain ⟨g, g'⟩ := FramedBordism.isPreconnected_curve_of_isArcs (x := 0) rfl
    (M := FramedBordism.id positive) (FramedBordism.oriented_id positive ▸
      Canon.MooreBordism.isArcs_id _)
  exact FramedBordism.nonempty_iso_of_isTangential
    ((FramedBordism.isTangential_arcs r hp).comp
      ((hi.disjUnion (isTangential_coev.comp
          (FramedBordism.isTangential_arcs β (isTangential_disjUnion hp hn)))).comp
        ((FramedBordism.isTangential_arcs s
            (isTangential_disjUnion hp (isTangential_disjUnion hn hp))).comp
          ((isTangential_ev.disjUnion hi).comp
            (FramedBordism.isTangential_arcs l (isTangential_disjUnion isTangential_empty hp))))))
    hi h g h' g'

/-- The cusp of the negative point: a zigzag on it is isomorphic to the identity. -/
theorem nonempty_cuspMinus {r : negative.Bijection (empty.disjUnion negative)}
    {β : pairEnd.Bijection (negative.disjUnion positive)}
    {s : ((negative.disjUnion positive).disjUnion negative).Bijection
      (negative.disjUnion (positive.disjUnion negative))}
    {l : (negative.disjUnion empty).Bijection negative}
    (hr : r.toFun 0 = pointTag 1 0)
    (hs : s.toFun (pointTag 0 (pointTag 0 0)) = pointTag 0 0)
    (hl : l.toFun (pointTag 0 0) = 0) :
    Nonempty ((FramedBordism.arcs r).comp
        (((coev.comp (FramedBordism.arcs β)).disjUnion (FramedBordism.id negative)).comp
          ((FramedBordism.arcs s).comp (((FramedBordism.id negative).disjUnion ev).comp
            (FramedBordism.arcs l)))) ≅ FramedBordism.id negative) := by
  have hp := isTangential_positive
  have hn := isTangential_negative
  have hi := FramedBordism.isTangential_id hn
  obtain ⟨h, h'⟩ := FramedBordism.isPreconnected_zigzagSnd (x := 0) (y := 0) rfl rfl
    isArcs_oriented_ev (isArcs_oriented_coev_comp β) hr hs hl
  obtain ⟨g, g'⟩ := FramedBordism.isPreconnected_curve_of_isArcs (x := 0) rfl
    (M := FramedBordism.id negative) (FramedBordism.oriented_id negative ▸
      Canon.MooreBordism.isArcs_id _)
  exact FramedBordism.nonempty_iso_of_isTangential
    ((FramedBordism.isTangential_arcs r hn).comp
      (((isTangential_coev.comp
          (FramedBordism.isTangential_arcs β (isTangential_disjUnion hp hn))).disjUnion hi).comp
        ((FramedBordism.isTangential_arcs s
            (isTangential_disjUnion (isTangential_disjUnion hn hp) hn)).comp
          ((hi.disjUnion isTangential_ev).comp
            (FramedBordism.isTangential_arcs l (isTangential_disjUnion hn isTangential_empty))))))
    hi h g h' g'

end FramedModel

end CobordismLow
