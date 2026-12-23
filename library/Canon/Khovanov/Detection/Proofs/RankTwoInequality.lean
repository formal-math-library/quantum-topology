/-
The rank inequality over two elements.
-/
import Canon.Khovanov.Detection.Proofs.DesignedBound
import Canon.Khovanov.Detection.Proofs.DesignedMirror
import Canon.Lemmas.FloerApplications.KhovanovRank.EndgameGrid
import Canon.Lemmas.Grid.SpinSign
import Canon.Lemmas.Khovanov.ReducedKnotInvariance

/-!
# The rank inequality over two elements

Every knot has a braid word whose designed grid presents the mirror image while the closure of
the changed word is a diagram of the knot.  The tilde complex of that grid has homology at most
`2 ^ (n - 1)` times the reduced Khovanov homology of the closure, both over two elements, so
the total hat grid homology of every grid diagram of a knot is at most the total reduced
Khovanov homology of every diagram of the knot.

## Main results

* `FarFloer.KhovanovRank.finrank_hat_le_finrank_reducedHomology`: the inequality.
-/

open scoped Manifold DirectSum
open Metric Grid.BraidGrid FurtherProofs.TrefoilDetection

namespace FarFloer.KhovanovRank

/-- The total reduced Khovanov homology of a knot does not depend on the diagram or the arc. -/
theorem finrank_directSum_reducedHomology_eq {R : Type} [CommRing R]
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D D' : Diagram.PD}
    {o : D.Orientation} {o' : D'.Orientation} (hD : D.IsDiagramOfSphere o K)
    (hD' : D'.IsDiagramOfSphere o' K) (p : D.Edge) (p' : D'.Edge) :
    Module.finrank R (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology R D o p hq.1 hq.2) =
      Module.finrank R (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology R D' o' p' hq.1 hq.2) :=
  (DirectSum.congrLinearEquiv fun hq : ℤ × ℤ =>
    (KhovanovB.nonempty_reducedHomology_equiv_of_isDiagramOfSphere (R := R) hD hD' p p'
      hq.1 hq.2).some).finrank_eq

/-- **The rank inequality over two elements** between hat grid homology and reduced Khovanov
homology of a knot. -/
theorem finrank_hat_le_finrank_reducedHomology
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (E : Diagram.PD)
    (u : E.Orientation) (hE : E.IsDiagramOfSphere u K) (p : E.Edge) (n : ℕ) (G : Grid.Diagram n)
    (hG : G.Presents K) (S : Grid.SignAssignment n) (c : Fin n) :
    Module.finrank (ZMod 2)
        (⨁ MA : ℤ × ℤ, G.gridHomology (ZMod 2) S.sign {c} MA.1 fun _ => (MA.2 : ℚ)) ≤
      Module.finrank (ZMod 2)
        (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology (ZMod 2) E u p hq.1 hq.2) := by
  obtain ⟨m, w, hD, hD'⟩ := exists_braidWord_mirror K
  obtain ⟨k, hk⟩ := hD'.exists_add_two
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rcases w with _ | ⟨a, w⟩
      · simp [size] at hk
      · exact a.1.elim0
    · exact h
  obtain ⟨T⟩ := Grid.nonempty_signAssignment (size w)
  let w₀ : Fin (size w) × Fin (size w) → ZMod 2 := fun x =>
    if x.2 = (diagram w (crossings w)).O x.1 ∨ x.2 = (diagram w (crossings w)).X x.1 then 0 else 1
  obtain ⟨p₀, hb⟩ := exists_finrank_tilde_le w hm hD' T w₀ (fun i => by simp [w₀])
    (fun i => by simp [w₀]) (fun x h h' => by simp [w₀, h, h'])
  refine (finrank_hat_le_of_tilde_bound hD' hG T S c (fun i => by simp [w₀])
    (fun i => by simp [w₀]) (fun x h h' => by simp [w₀, h, h']) hb).trans_eq ?_
  exact finrank_directSum_reducedHomology_eq hD hE p₀ p

end FarFloer.KhovanovRank
