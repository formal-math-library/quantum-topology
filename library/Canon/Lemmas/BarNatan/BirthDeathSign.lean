/-
The sign of the chain map of the birth of a circle.
-/
import Canon.BarNatan.MovieMap
import Canon.Lemmas.BarNatan.BracketMap
import Canon.Lemmas.BarNatan.CrossinglessBracket
import Canon.Lemmas.BarNatan.KhovanovDetect
import Canon.Lemmas.BarNatan.PlanarOperation

/-!
# The sign of the chain map of a birth

In a planar arc diagram with one hole there is no crossing outside the hole, so the entries
that it induces from classes of cobordisms are classes of cobordisms, with no sign.  The chain
map of the birth of a circle in such a diagram therefore has the class of a cobordism as its
entry, and its negative is not the chain map whose entry is the class of a cobordism with a
nonzero matrix entry under Khovanov's topological field theory: the matrix entries of a
cobordism are not negative.

## Main results

* `BarNatan.OrientedPlanarArcCode.exists_actEntry_eq_homMk`: the entries in a diagram with one
  hole.
* `BarNatan.neg_map_act_ne_bracketHom`: minus the chain map of an interaction without crossings
  whose entries are classes of cobordisms, in a diagram with one hole, is not the chain map of
  a family of cobordisms one of which has a nonzero matrix entry.
* `BarNatan.neg_map_birth_ne_bracketHom`: the case of the birth of a circle.
-/

open CategoryTheory

namespace BarNatan

open OrientedTangleDiagram (circles)

section OneHole

variable {s₀ : List Bool}
  (D : OrientedPlanarArcCode (Fin (0 + 1)) (withActiveString s₀ fun i : Fin 0 => i.elim0) [])
  {L L' : OrientedTangleDiagram s₀}

/-- A composite diagram with one hole has the crossings of the diagram in the hole. -/
theorem OrientedPlanarArcCode.numCrossings_composite_oneHole (hL : L.numCrossings = 0) {m : ℕ}
    (J : D.PieceRegion (withActive L fun j : Fin 0 => j.elim0) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive L fun j : Fin 0 => j.elim0))) ≃
      D.SeamLoop (withActive L fun j : Fin 0 => j.elim0))
    (hJ : D.IsRegionGluing (withActive L fun j : Fin 0 => j.elim0) J) :
    (D.composite (withActive L fun j : Fin 0 => j.elim0) J ν hJ).numCrossings = 0 :=
  (Fin.sum_univ_succ _).trans (hL.trans rfl)

variable
  (C : ∀ (b : L.State) (b' : L'.State), Cobordism (L.smoothing b) (L'.smoothing b'))
  {m : ℕ} (J : D.PieceRegion (withActive L fun j : Fin 0 => j.elim0) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L fun j : Fin 0 => j.elim0))) ≃
    D.SeamLoop (withActive L fun j : Fin 0 => j.elim0))
  (hJ : D.IsRegionGluing (withActive L fun j : Fin 0 => j.elim0) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' fun j : Fin 0 => j.elim0) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' fun j : Fin 0 => j.elim0))) ≃
    D.SeamLoop (withActive L' fun j : Fin 0 => j.elim0))
  (hJ' : D.IsRegionGluing (withActive L' fun j : Fin 0 => j.elim0) J')

/-- In an arc diagram with one hole, the entry that the diagram induces from entries that are
classes of cobordisms is the class of a cobordism: there is no crossing outside the hole, hence
no sign. -/
theorem OrientedPlanarArcCode.exists_actEntry_eq_homMk
    (a : (D.composite (withActive L fun j : Fin 0 => j.elim0) J ν hJ).State)
    (a' : (D.composite (withActive L' fun j : Fin 0 => j.elim0) J' ν' hJ').State) :
    ∃ W : Cobordism ((D.composite (withActive L fun j : Fin 0 => j.elim0) J ν hJ).smoothing a)
        ((D.composite (withActive L' fun j : Fin 0 => j.elim0) J' ν' hJ').smoothing a'),
      D.actEntry (fun b b' => Cob3l.homMk (C b b')) (fun j : Fin 0 => j.elim0) J ν hJ J' ν' hJ'
        a a' = Cob3l.homMk W := by
  refine ⟨(Cobordism.ofRel
      (D.SameCurve (withActive L fun j : Fin 0 => j.elim0) J ν hJ a)).comp
    ((D.toPlanarArcCode.toArcDiagram.map (Fin.cases
        (motive := fun j => Cobordism ((withActive L (fun j : Fin 0 => j.elim0) j).smoothing
            (pieceState (withActive L fun j : Fin 0 => j.elim0) a j))
          ((withActive L' (fun j : Fin 0 => j.elim0) j).smoothing
            (pieceState (withActive L' fun j : Fin 0 => j.elim0) a' j)))
        (C (pieceState (withActive L fun j : Fin 0 => j.elim0) a 0)
          (pieceState (withActive L' fun j : Fin 0 => j.elim0) a' 0))
        (fun j => j.elim0))).comp
      (Cobordism.ofRel (Function.swap
        (D.SameCurve (withActive L' fun j : Fin 0 => j.elim0) J' ν' hJ' a')))), ?_⟩
  unfold OrientedPlanarArcCode.actEntry
  rw [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, pow_zero, one_smul]
  have hM := D.toPlanarArcCode.toArcDiagram.coblOp_map D.toPlanarArcCode.isRegions.1
    (Fin.cases
      (motive := fun j => Cobordism ((withActive L (fun j : Fin 0 => j.elim0) j).smoothing
          (pieceState (withActive L fun j : Fin 0 => j.elim0) a j))
        ((withActive L' (fun j : Fin 0 => j.elim0) j).smoothing
          (pieceState (withActive L' fun j : Fin 0 => j.elim0) a' j)))
      (C (pieceState (withActive L fun j : Fin 0 => j.elim0) a 0)
        (pieceState (withActive L' fun j : Fin 0 => j.elim0) a' 0))
      (fun j => j.elim0))
  simp only [ArcDiagram.coblOp] at hM
  refine (congrArg (fun g => Cob3l.homMk _ ≫ g ≫ Cob3l.homMk _)
    ((congrArg (D.toPlanarArcCode.toArcDiagram.coblMap D.toPlanarArcCode.isRegions.1)
      (funext fun j => ?_)).trans hM)).trans
    ((congrArg (Cob3l.homMk _ ≫ ·) (Cob3l.homMk_comp _ _)).trans (Cob3l.homMk_comp _ _))
  exact Fin.cases rfl (fun j => j.elim0) j

/-- The chain map between the brackets of two diagrams without crossings, when it is not the
zero default of `bracketHom`: all entries commute with the differentials, which are zero. -/
theorem bracketHom_eq_crossinglessHom_of_crossingless {s : List Bool}
    {X Y : OrientedTangleDiagram s} (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0)
    (so : LinearOrder X.State) (so' : LinearOrder Y.State)
    (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) :
    bracketHom X Y so so' f = crossinglessHom hX hY so so' f := by
  unfold bracketHom
  rw [dif_pos ⟨isCommCube_of_crossingless hX, isCommCube_of_crossingless hY,
    cubeEdge_comm_of_crossingless hX hY f⟩]
  rfl

/-- The negative of the chain map with the entries `f` between the brackets of two diagrams
without crossings is the chain map with the entries `-f`. -/
theorem neg_crossinglessHom {s : List Bool} {X Y : OrientedTangleDiagram s}
    (hX : X.numCrossings = 0) (hY : Y.numCrossings = 0) (so : LinearOrder X.State)
    (so' : LinearOrder Y.State)
    (f : ∀ (a : X.State) (a' : Y.State), Cob3l.of (X.smoothing a) ⟶ Cob3l.of (Y.smoothing a')) :
    -crossinglessHom hX hY so so' f = crossinglessHom hX hY so so' fun a a' => -f a a' := by
  have h := crossinglessHom_comp hX hX hY so so so'
    (fun a c => (-1 : ℤ) • cubeDelta (fun u => Cob3l.of (X.smoothing u)) a c) f
  rw [crossinglessHom_zsmul_cubeDelta hX so (-1), neg_one_zsmul, Preadditive.neg_comp,
    Category.id_comp] at h
  refine h.trans (congrArg (crossinglessHom hX hY so so') (funext fun a => funext fun a' => ?_))
  obtain rfl := state_eq_of_crossingless hX (crossinglessState hX) a
  rw [cubeDelta_self, neg_one_zsmul, Preadditive.neg_comp, Category.id_comp]

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))

/-- **The sign of an interaction without crossings in a diagram with one hole.**  Let `σ` be an
elementary string interaction between two diagrams without crossings whose entries are classes
of cobordisms, taking place in the only hole of a planar arc diagram.  Minus the chain map of
the movie with this only step is not the chain map whose entries are the classes of a family of
cobordisms one of which has a nonzero matrix entry under Khovanov's topological field theory:
the entry of the step is the class of a cobordism, and the matrix entries of cobordisms are not
negative. -/
theorem neg_map_act_ne_bracketHom (σ : LocalStep L L') (hL : L.numCrossings = 0)
    (hL' : L'.numCrossings = 0) (hσ : σ.entry = fun b b' => Cob3l.homMk (C b b'))
    (W : ∀ (a : (D.composite (withActive L fun j : Fin 0 => j.elim0) J ν hJ).State)
      (a' : (D.composite (withActive L' fun j : Fin 0 => j.elim0) J' ν' hJ').State),
      Cobordism ((D.composite (withActive L fun j : Fin 0 => j.elim0) J ν hJ).smoothing a)
        ((D.composite (withActive L' fun j : Fin 0 => j.elim0) J' ν' hJ').smoothing a'))
    (hW : ∃ a a' S S', (W a a').khovanovEntry S S' ≠ 0) :
    -Movie.map so ((Movie.nil _).snoc
        (.act D σ (fun j : Fin 0 => j.elim0) J ν hJ J' ν' hJ')) ≠
      bracketHom _ _ (so _) (so _) fun a a' => Cob3l.homMk (W a a') := by
  intro h
  have hX := D.numCrossings_composite_oneHole hL J ν hJ
  have hY := D.numCrossings_composite_oneHole hL' J' ν' hJ'
  have e : Movie.map so ((Movie.nil _).snoc
      (.act D σ (fun j : Fin 0 => j.elim0) J ν hJ J' ν' hJ')) =
      crossinglessHom hX hY (so _) (so _)
        (D.actEntry σ.entry (fun j : Fin 0 => j.elim0) J ν hJ J' ν' hJ') :=
    (Category.id_comp _).trans ((MovieStep.map_eq_bracketHom _ (so _) (so _)).trans
      (bracketHom_eq_crossinglessHom_of_crossingless hX hY (so _) (so _) _))
  rw [e, neg_crossinglessHom, bracketHom_eq_crossinglessHom_of_crossingless hX hY] at h
  obtain ⟨a, a', S, S', hne⟩ := hW
  have h1 := eq_of_quotient_map_crossinglessHom_eq hX hY (so _) (so _)
    (congrArg (KomH.quotient (Mat_ (Cob3l 0))).map h) a a'
  obtain ⟨V, hV⟩ := D.exists_actEntry_eq_homMk C J ν hJ J' ν' hJ' a a'
  rw [hσ, hV] at h1
  have h2 : Cob3l.khovanovCoeff (-Cob3l.homMk V) S S' =
      Cob3l.khovanovCoeff (Cob3l.homMk (W a a')) S S' :=
    congrArg (fun f => Cob3l.khovanovCoeff f S S') h1
  rw [Cob3l.khovanovCoeff_neg, Cob3l.khovanovCoeff_homMk, Cob3l.khovanovCoeff_homMk] at h2
  have h3 := Cobordism.khovanovEntry_nonneg V S S'
  have h4 := Cobordism.khovanovEntry_nonneg (W a a') S S'
  omega

end OneHole

section Birth

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  (D : OrientedPlanarArcCode (Fin (0 + 1)) (withActiveString [] fun i : Fin 0 => i.elim0) [])
  (b : Bool)
  {m : ℕ} (J : D.PieceRegion (withActive (circles 0 Fin.elim0) fun j : Fin 0 => j.elim0) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop
      (withActive (circles 0 Fin.elim0) fun j : Fin 0 => j.elim0))) ≃
    D.SeamLoop (withActive (circles 0 Fin.elim0) fun j : Fin 0 => j.elim0))
  (hJ : D.IsRegionGluing (withActive (circles 0 Fin.elim0) fun j : Fin 0 => j.elim0) J)
  {m' : ℕ}
  (J' : D.PieceRegion (withActive (circles 1 fun _ => b) fun j : Fin 0 => j.elim0) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop
      (withActive (circles 1 fun _ => b) fun j : Fin 0 => j.elim0))) ≃
    D.SeamLoop (withActive (circles 1 fun _ => b) fun j : Fin 0 => j.elim0))
  (hJ' : D.IsRegionGluing (withActive (circles 1 fun _ => b) fun j : Fin 0 => j.elim0) J')

/-- **The birth of a circle carries no sign.**  For the birth of a circle in the empty hole of
a planar arc diagram with one hole, between any two numbered composites, minus the chain map of
the movie with this only step is not the chain map whose entries are the classes of a family of
cobordisms one of which has a nonzero matrix entry under Khovanov's topological field theory. -/
theorem neg_map_birth_ne_bracketHom
    (W : ∀ (a : (D.composite (withActive (circles 0 Fin.elim0) fun j : Fin 0 => j.elim0)
        J ν hJ).State)
      (a' : (D.composite (withActive (circles 1 fun _ => b) fun j : Fin 0 => j.elim0)
        J' ν' hJ').State),
      Cobordism ((D.composite (withActive (circles 0 Fin.elim0) fun j : Fin 0 => j.elim0)
          J ν hJ).smoothing a)
        ((D.composite (withActive (circles 1 fun _ => b) fun j : Fin 0 => j.elim0)
          J' ν' hJ').smoothing a'))
    (hW : ∃ a a' S S', (W a a').khovanovEntry S S' ≠ 0) :
    -Movie.map so ((Movie.nil _).snoc
        (.act D (.birth b) (fun j : Fin 0 => j.elim0) J ν hJ J' ν' hJ')) ≠
      bracketHom _ _ (so _) (so _) fun a a' => Cob3l.homMk (W a a') :=
  neg_map_act_ne_bracketHom D
    (fun _ _ => Cobordism.ofLabel (fun _ => ()) (fun _ => rfl) (fun _ => rfl)) J ν hJ J' ν' hJ'
    so (.birth b) rfl rfl rfl W hW

end Birth

end BarNatan
