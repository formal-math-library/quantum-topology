/-
Proof of the rank inequality between knot Floer and reduced Khovanov homology.
-/
import Canon.KnotFloer.KhovanovSpectralSequence.Statements
import Canon.Lemmas.Dowlin.DesignedCore
import Canon.Lemmas.Dowlin.DesignedCube
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.HatHomology

/-!
# The rank inequality

The designed grid of a braid word of the mirror image carries cube data, so its tilde homology is
bounded by reduced Khovanov homology in every `δ`-grading; the inequality of the total dimensions
follows for every grid by invariance and mirroring, and for hat knot Floer homology, as this is the
grid homology with signs of every grid of the knot.

## Main results

* `KnotFloer.finrank_hatHomology_le_finrank_reducedKhovanov_proved`.
-/

open scoped Manifold DirectSum
open Grid
open FurtherNotions.KnotFloer (IsHatHomology exists_isHatHomology)

namespace KnotFloer

/-- **Rasmussen's rank inequality.**

Route: Dowlin reads the inequality off the spectral sequence.  Departure: it is deduced from the
inequality in every `δ`-grading for the mirror image, from which that sequence comes here too
(`KnotFloer.exists_core_of_designedCube`, `KnotFloer.rankInequality_of_bound`).  In place of the
duality of knot Floer homology under mirroring,
`KnotFloer.finrank_hatHomology_le_of_finrank_mirror_le` compares a grid with that of its mirror
image.  Hat knot Floer homology, counted by holomorphic disks, is the signed homology of every grid
by `FurtherNotions.KnotFloer.IsHatHomology.nonempty_linearEquiv_gridHomology`. -/
theorem finrank_hatHomology_le_finrank_reducedKhovanov_proved
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ (D : _root_.Diagram.PD) (o : D.Orientation) (_ : D.Edge), D.IsDiagramOfSphere o K) ∧
      (∀ (D D' : _root_.Diagram.PD) (o : D.Orientation) (o' : D'.Orientation),
        D.IsDiagramOfSphere o K → D'.IsDiagramOfSphere o' K → ∀ (p : D.Edge) (p' : D'.Edge)
          (h q : ℤ), Nonempty (KhovanovB.reducedHomology ℚ D o p h q ≃ₗ[ℚ]
            KhovanovB.reducedHomology ℚ D' o' p' h q)) ∧
      (∃ H, IsHatHomology ℚ K H) ∧
      (∀ H H', IsHatHomology ℚ K H → IsHatHomology ℚ K H' →
        ∀ M A : ℤ, Nonempty (H M A ≃ₗ[ℚ] H' M A)) ∧
      ∀ (D : _root_.Diagram.PD) (o : D.Orientation), D.IsDiagramOfSphere o K → ∀ (p : D.Edge)
        (H : ℤ → ℤ → ModuleCat.{0} ℚ), IsHatHomology ℚ K H →
          Module.Finite ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) ∧
          Module.Finite ℚ (⨁ MA : ℤ × ℤ, H MA.1 MA.2) ∧
          Module.finrank ℚ (⨁ MA : ℤ × ℤ, H MA.1 MA.2) ≤
            Module.finrank ℚ (⨁ hq : ℤ × ℤ, KhovanovB.reducedHomology ℚ D o p hq.1 hq.2) := by
  obtain ⟨hD, ⟨n, G, hG, ⟨S⟩⟩, h⟩ := rankInequality_of_designedCube K fun m w hm S hG =>
    exists_isDesignedCube_of_presents m w hm S hG
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  refine ⟨hD, fun _ _ _ _ => KhovanovB.nonempty_reducedHomology_equiv_of_isDiagramOfSphere,
    exists_isHatHomology ℚ K, fun _ _ hH hH' => hH.nonempty_linearEquiv hH',
    fun D o hD p H hH => ?_⟩
  have e := fun M A => (hH.nonempty_linearEquiv_gridHomology hG S 0 M A).some
  obtain ⟨hKh, hfin, hle⟩ := h D o hD p _ G hG S 0
  have f : (⨁ MA : ℤ × ℤ, H MA.1 MA.2) ≃ₗ[ℚ]
      ⨁ MA : ℤ × ℤ, G.gridHomology ℚ S.sign {0} MA.1 fun _ => (MA.2 : ℚ) :=
    DFinsupp.mapRange.linearEquiv fun MA => e MA.1 MA.2
  exact ⟨hKh, Module.Finite.equiv f.symm, f.finrank_eq.trans_le hle⟩

end KnotFloer
