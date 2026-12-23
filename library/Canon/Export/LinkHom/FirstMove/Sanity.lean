/-
Tests for first Reidemeister moves as steps of movies.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.MovieCode
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.FirstMove
import Canon.Lemmas.Export.LinkHom.FirstMoveLaws

/-!
# Tests for first Reidemeister moves

* A circle gets a curl of either crossing and either sign, in either direction.
* A first move makes one crossing and keeps the others with their signs and over strands; both
  diagrams draw the same tangle, with as many closed components.
* Births, renumberings and taking a curl out are no first moves.
-/

namespace Export.FirstMoveSanity

open BarNatan CategoryTheory
open BarNatan.MovieSanity (loop loopKink loopStrand)
open BarNatan.OrientedTangleDiagram (kink strand)

/-- The crossing of the curl that a step puts in, if it puts one in. -/
def madeCurl : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → Option (Bool × Bool)
  | _, _, .act _ (.r1Inv b a) _ _ _ _ _ _ _ => some (b, a)
  | _, _, _ => none

/-- Putting a curl in is a first move, whatever the crossing, the direction of the strand, the
diagram around it and the numbering. -/
theorem curl_mem : ∀ (b a : Bool) {d : ℕ} {ss : Fin d → List Bool}
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive (strand a) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
      D.SeamLoop (withActive (strand a) T))
    (hJ : D.IsRegionGluing (withActive (strand a) T) J) {m' : ℕ}
    (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
      D.SeamLoop (withActive (kink b a) T))
    (hJ' : D.IsRegionGluing (withActive (kink b a) T) J'),
    IsFirstMove (.act D (.r1Inv b a) T J ν hJ J' ν' hJ')
      (.act D (.r1 b a) T J' ν' hJ' J ν hJ) :=
  fun b a _ _ D T _ J ν hJ _ J' ν' hJ' => .curl b a D T J ν hJ J' ν' hJ'

/-- Every kind of curl occurs: a circle gets a curl of either crossing in either direction, and
both steps are Reidemeister moves. -/
theorem exists_curl (b a : Bool) :
    ∃ (X Y : OrientedTangleDiagram []) (σ : MovieStep X Y) (τ : MovieStep Y X),
      IsFirstMove σ τ ∧ madeCurl σ = some (b, a) ∧ madeCurl τ = none ∧
        σ.toKnot.kind = .reidemeister ∧ τ.toKnot.kind = .reidemeister ∧
        X.numCrossings = 0 ∧ Y.numCrossings = 1 :=
  ⟨_, _, _, _, .curl b a (loop a) (fun j : Fin 0 => j.elim0) (loopStrand a).region
    (loopStrand a).seam (loopStrand a).isRegionGluing (loopKink b a).region (loopKink b a).seam
    (loopKink b a).isRegionGluing, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A first move makes one crossing and both steps are Reidemeister moves. -/
theorem numCrossings_eq {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    (H : IsFirstMove σ τ) :
    Y.numCrossings = X.numCrossings + 1 ∧ σ.toKnot.kind = .reidemeister ∧
      τ.toKnot.kind = .reidemeister := by
  obtain ⟨b, a, D, T, J, ν, hJ, J', ν', hJ'⟩ := H
  refine ⟨?_, rfl, rfl⟩
  show ∑ i, (withActive (kink b a) T i).numCrossings =
    (∑ i, (withActive (strand a) T i).numCrossings) + 1
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_right_comm]
  rfl

/-- A circle gets a curl of either sign: its diagram then has one crossing of this sign. -/
theorem exists_sign (s : Bool) :
    ∃ (X Y : OrientedTangleDiagram []) (σ : MovieStep X Y) (τ : MovieStep Y X),
      IsFirstMove σ τ ∧ X.numCrossings = 0 ∧ Y.numPositive = (bif s then 1 else 0) ∧
        Y.numNegative = bif s then 0 else 1 := by
  refine ⟨_, _, _, _, .curl (!s) true (loop true) (fun j : Fin 0 => j.elim0)
    (loopStrand true).region (loopStrand true).seam (loopStrand true).isRegionGluing
    (loopKink (!s) true).region (loopKink (!s) true).seam (loopKink (!s) true).isRegionGluing,
    rfl, ?_, ?_⟩ <;> cases s <;> decide +kernel

/-- A first move makes one crossing. All others keep their signs and their over strands. -/
theorem exists_crossing {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    (H : IsFirstMove σ τ) :
    ∃ (e : Fin X.numCrossings ↪ Fin Y.numCrossings) (c : Fin Y.numCrossings),
      Set.range e = {c}ᶜ ∧ ∀ x, Y.sign (e x) = X.sign x ∧ Y.oddOver (e x) = X.oddOver x := by
  obtain ⟨e, c, he, hs, ho⟩ := H.exists_crossing
  exact ⟨e, c, he, fun x => ⟨hs x, ho x⟩⟩

/-- The two diagrams of a first move draw the same oriented tangle, and so have equally many closed
components. -/
theorem mk_eq_mk {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    (H : IsFirstMove σ τ) : OrientedTangle.mk X = OrientedTangle.mk Y ∧
      X.toTangleDiagram.numClosed = Y.toTangleDiagram.numClosed :=
  ⟨H.mk_eq_mk, H.numClosed_eq⟩

/-- Taking a curl out is no move of this sense, so the two steps cannot be exchanged. -/
theorem not_swapped {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    (H : IsFirstMove σ τ) : ¬ IsFirstMove τ σ := fun H' => by
  have h := (numCrossings_eq H).1
  have h' := (numCrossings_eq H').1
  omega

/-- A renumbering of a diagram is no first move. -/
theorem not_relabel {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (hr : X.IsRelabelling Y e r π) (τ : MovieStep Y X) :
    ¬ IsFirstMove (.relabel e r π hr) τ := fun H => by
  have h := (numCrossings_eq H).1
  have h' : X.numCrossings = Y.numCrossings := by simpa using Fintype.card_congr e
  omega

/-- A birth of a circle is no first move, as it makes no crossing. -/
theorem not_birth {d : ℕ} {ss : Fin d → List Bool} (b : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop
        (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T))
    (hJ : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T) J) {m' : ℕ}
    (J' : D.PieceRegion (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop
        (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T))) ≃
      D.SeamLoop (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T))
    (hJ' : D.IsRegionGluing (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T) J')
    (τ) : ¬ IsFirstMove (.act D (.birth b) T J ν hJ J' ν' hJ') τ := fun H => by
  have h := (numCrossings_eq H).1
  change ∑ i, (withActive (OrientedTangleDiagram.circles 1 fun _ => b) T i).numCrossings =
    (∑ i, (withActive (OrientedTangleDiagram.circles 0 Fin.elim0) T i).numCrossings) + 1 at h
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, add_assoc] at h
  exact Nat.succ_ne_self _ (add_left_cancel h).symm

/-- The maps of taking the curl out are the homotopy inverses of the maps of putting it in. -/
theorem isStepMap_back {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    {σ : MovieStep X Y} {τ : MovieStep Y X} (H : IsFirstMove σ τ)
    (ψ : ClarkMorrisonWalker.recordComplex R ω Y ⟶ ClarkMorrisonWalker.recordComplex R ω X) :
    ClarkMorrisonWalker.IsStepMap τ ψ ↔ (ω : R) ^ 2 = -1 ∧ ∃ e : HomotopyEquiv _ _,
      e.hom = ψ ∧ ClarkMorrisonWalker.IsStepMap σ e.inv := by
  cases H
  exact ⟨fun ⟨hω, e, he, hi⟩ => ⟨hω, e, he, hω, hi⟩, fun ⟨hω, e, he, _, hi⟩ => ⟨hω, e, he, hi⟩⟩

end Export.FirstMoveSanity
