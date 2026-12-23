/-
The signs of a third move named at the apex, read in the hole.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleSigns
import Canon.Bridge.Proofs.ClarkMorrisonWalker.ApexHole
import Canon.Bridge.Proofs.Export.LinkHom.ApexTables

/-!
# The numberings with the apex last

A numbering of the crossings that has the corners last, the apex as the very last, and the one of
the second composite in which the corners on the lowest strand exchange their places have, at
states that agree outside the hole, the signs of the places of the corners.

## Main results

* `ClarkMorrisonWalker.apex_sign_firstRecord`, `apex_sign_secondRecord`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.OrientedPlanarArcCode BarNatan.MovieStep
open BarNatan.OrientedTangleDiagram (triangle triangle' numCrossings_triangle stateOnes placeSign
  placeParity)
open Canon.LinkDiagram (SlidTriangle)
open Canon.LinkHomology (lastThreeCrossing inversionsOn)
open Triangle (corner cornerIndex slidIndex cornerIndex_facts)

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')
  (σ : Equiv.Perm (Fin (firstRecord D T J ν hJ).linkCode.numCrossings))
  (h3 : 3 ≤ (firstRecord D T J ν hJ).linkCode.numCrossings)
  (hσ : ∀ i, σ ((apexTriangle D T J ν hJ J' ν' hJ').corner i) = lastThreeCrossing h3 i)

/-- The numbering of the second composite, the apex being last. -/
abbrev apexNumbering :
    Fin (secondRecord D T J' ν' hJ').numCrossings ≃ Fin (firstRecord D T J ν hJ).numCrossings :=
  SlidTriangle.slidNumbering (D := (firstRecord D T J ν hJ).linkCode)
    (D' := (secondRecord D T J' ν' hJ').linkCode)
    (e := triangleCrossing D T J ν hJ J' ν' hJ') σ h3

include hσ in
/-- In the hole the numbering has the corners in their places at the end. -/
theorem numbering_apexCrossing (x : Fin 3) :
    σ (D.holeCrossing (L := triangle h a b c) T J ν hJ x) =
      lastThreeCrossing h3 (cornerIndex h x) := by
  have e := lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ (cornerIndex h x)
  refine Eq.trans (congrArg σ ?_) e.symm
  refine Fin.ext ?_
  rw [D.val_holeCrossing (L := triangle h a b c) T J ν hJ x]
  show (x : ℕ) = (holeIndex D (L := triangle h a b c) T J ν hJ (corner h (cornerIndex h x)) : ℕ)
  rw [(cornerIndex_facts h).1 x]
  exact (D.val_holeCrossing (L := triangle h a b c) T J ν hJ x).symm

include hσ in
/-- In the hole the second numbering has the corners on the lowest strand exchanged. -/
theorem apexNumbering_holeCrossing (x : Fin 3) :
    apexNumbering D T J ν hJ J' ν' hJ' σ h3
        (D.holeCrossing (L := triangle' h a b c) T J' ν' hJ' x) =
      lastThreeCrossing h3 (slidIndex h x) := by
  rw [← triangleCrossing_holeCrossing D T J ν hJ J' ν' hJ' x]
  refine (SlidTriangle.slidNumbering_apply σ h3 _).trans ?_
  rw [numbering_apexCrossing D T J ν hJ J' ν' hJ' σ h3 hσ x]
  exact Function.Injective.swap_apply
    (fun i j e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))) 0 1 _

include hσ in
/-- Outside the hole the numbers are below the last three. -/
theorem numbering_apex_outside (o : Fin (firstRecord D T J ν hJ).numCrossings) (ho : 3 ≤ (o : ℕ))
    (i : Fin 3) : σ o < lastThreeCrossing h3 i := by
  by_contra hle
  have h1 : (firstRecord D T J ν hJ).numCrossings - 3 + (i : ℕ) ≤ (σ o : ℕ) := Nat.not_lt.1 hle
  have h2 := (σ o).isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, σ o = lastThreeCrossing h3 j :=
    ⟨⟨(σ o : ℕ) - ((firstRecord D T J ν hJ).linkCode.numCrossings - 3), by
      change (σ o : ℕ) < (firstRecord D T J ν hJ).linkCode.numCrossings at h2
      change (firstRecord D T J ν hJ).linkCode.numCrossings - 3 + (i : ℕ) ≤ _ at h1
      omega⟩, Fin.ext (by
      change (σ o : ℕ) < (firstRecord D T J ν hJ).linkCode.numCrossings at h2
      change (firstRecord D T J ν hJ).linkCode.numCrossings - 3 + (i : ℕ) ≤ _ at h1
      show (σ o : ℕ) = _ + ((σ o : ℕ) - _)
      omega)⟩
  rw [lastThreeCrossing_eq D T J ν hJ J' ν' hJ' σ h3 hσ j] at hj
  have h4 : (o : ℕ) = corner h j :=
    (congrArg Fin.val (σ.injective hj)).trans
      (D.val_holeCrossing (L := triangle h a b c) T J ν hJ _)
  have := (corner h j).isLt
  omega

include hσ in
/-- Outside the hole the two numberings agree. -/
theorem apexNumbering_outside (o : Fin (firstRecord D T J ν hJ).numCrossings)
    (o' : Fin (secondRecord D T J' ν' hJ').numCrossings) (ho : 3 ≤ (o : ℕ)) (he : (o' : ℕ) = o) :
    (apexNumbering D T J ν hJ J' ν' hJ' σ h3 o' : ℕ) = σ o := by
  obtain rfl : o' = triangleCrossing D T J ν hJ J' ν' hJ' o :=
    Fin.ext (he.trans (val_triangleCrossing D T J ν hJ J' ν' hJ' o ho).symm)
  refine congrArg Fin.val ((SlidTriangle.slidNumbering_apply σ h3 _).trans
    (Equiv.swap_apply_of_ne_of_ne ?_ ?_))
  all_goals exact (numbering_apex_outside D T J ν hJ J' ν' hJ' σ h3 hσ o ho _).ne

variable {s u : (firstRecord D T J ν hJ).State} {t : (secondRecord D T J' ν' hJ').State}

include hσ in
/-- **The signs between states of the first composite.** -/
theorem apex_sign_firstRecord
    (hs : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s u)
    (hc : (stateOnes (pieceState (withActive (triangle h a b c) T) s 0)).card =
      (stateOnes (pieceState (withActive (triangle h a b c) T) u 0)).card) :
    (-1 : ℤ) ^ (inversionsOn σ ((firstRecord D T J ν hJ).stateSet s) +
          inversionsOn σ ((firstRecord D T J ν hJ).stateSet u)) =
        placeSign (cornerIndex h) (cornerIndex h)
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle h a b c) T) u 0) ∧
      (-1 : ℤ) ^ ((∑ x ∈ (firstRecord D T J ν hJ).stateSet s, (σ x : ℕ)) +
          ∑ x ∈ (firstRecord D T J ν hJ).stateSet u, (σ x : ℕ)) =
        placeParity (cornerIndex h) (cornerIndex h)
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle h a b c) T) u 0) := by
  have hf := numbering_apexCrossing D T J ν hJ J' ν' hJ' σ h3 hσ
  exact ⟨D.neg_one_pow_inversionsOn_hole (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
      J ν hJ (strictMono_lastThree h3) (strictMono_lastThree h3) hf hf rfl
      (numbering_apex_outside D T J ν hJ J' ν' hJ' σ h3 hσ) (fun o o' _ e => by rw [Fin.ext e])
      (fun _ => rfl) hs hc,
    D.neg_one_pow_sum_hole (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ
      J ν hJ (fun x => congrArg Fin.val (hf x)) (fun x => congrArg Fin.val (hf x)) rfl
      (fun o o' _ e => by rw [Fin.ext e]) hs hc⟩

include hσ in
/-- **The signs between states of the two composites.** -/
theorem apex_sign_secondRecord
    (hs : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ' s t)
    (hc : (stateOnes (pieceState (withActive (triangle h a b c) T) s 0)).card =
      (stateOnes (pieceState (withActive (triangle' h a b c) T) t 0)).card) :
    (-1 : ℤ) ^ (inversionsOn σ ((firstRecord D T J ν hJ).stateSet s) +
          inversionsOn (apexNumbering D T J ν hJ J' ν' hJ' σ h3)
            ((secondRecord D T J' ν' hJ').stateSet t)) =
        placeSign (cornerIndex h) (slidIndex h)
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0) ∧
      (-1 : ℤ) ^ ((∑ x ∈ (firstRecord D T J ν hJ).stateSet s, (σ x : ℕ)) +
          ∑ x ∈ (secondRecord D T J' ν' hJ').stateSet t,
            (apexNumbering D T J ν hJ J' ν' hJ' σ h3 x : ℕ)) =
        placeParity (cornerIndex h) (slidIndex h)
          (pieceState (withActive (triangle h a b c) T) s 0)
          (pieceState (withActive (triangle' h a b c) T) t 0) := by
  have hf := numbering_apexCrossing D T J ν hJ J' ν' hJ' σ h3 hσ
  have hg := apexNumbering_holeCrossing D T J ν hJ J' ν' hJ' σ h3 hσ
  have hout := apexNumbering_outside D T J ν hJ J' ν' hJ' σ h3 hσ
  exact ⟨D.neg_one_pow_inversionsOn_hole (L := triangle h a b c) (L' := triangle' h a b c) T J
      ν hJ J' ν' hJ' (strictMono_lastThree h3) (strictMono_lastThree h3) hf hg
      (numCrossings_triangle h a b c) (numbering_apex_outside D T J ν hJ J' ν' hJ' σ h3 hσ)
      hout (fun _ => rfl) hs hc,
    D.neg_one_pow_sum_hole (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ
      J' ν' hJ' (fun x => congrArg Fin.val (hf x)) (fun x => congrArg Fin.val (hg x))
      (numCrossings_triangle h a b c) hout hs hc⟩

end ClarkMorrisonWalker

end
