/-
The top knot Floer group of a fibred knot, from the invariance of the signed complexes.
-/
import Canon.KnotFloer.Proofs.Fibred.FibredExterior
import Canon.KnotFloer.Proofs.Fibred.OneTopGenerator
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.FibredDegree
import Canon.Lemmas.FloerApplications.KnotFibred.Proofs.GenusZeroTop
import Canon.Lemmas.FloerApplications.Signs.TopLevel.Proofs.SingleTop
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.KnotTransport

/-!
# The top group of a fibred knot

A fibred knot of positive genus is, up to isotopy and the direction, the boundary of a fibre
with regular angle, so a doubly pointed diagram of it or of its reverse has one generator of
greatest level.  As transposition of a grid diagram keeps the top group over the integers, the
orientation does not matter, and the top group is infinite cyclic if moves keep a line at the
greatest level and the torus diagrams count rectangles.  That the line sits at the genus is read
off the Alexander polynomial, which has degree the genus for a fibred knot.

## Main results

* `FarFloer.FibredDetection.exists_hasSingleTop_of_isFibred`
* `FarFloer.FibredDetection.nonempty_top_addEquiv_int_of_isFibred`
-/

noncomputable section

open Set FloerAnalysis
open _root_.Grid (Diagram SignAssignment)
open scoped Manifold ContDiff DirectSum

namespace FarFloer.FibredDetection

/-- **A diagram of a fibred knot.**  For a fibred knot of positive genus some knot isotopic to it up
to the direction has an admissible doubly pointed diagram with one generator of greatest level. -/
theorem exists_hasSingleTop_of_isFibred
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFibred K) (hpos : 0 < Knot.genus K) :
    ∃ (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (D : PointedDiagram) (z : Fin D.k → D.Surface),
      K.UnorientedEquivalent L ∧ D.k = 1 ∧
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z L ∧ D.IsAdmissible ∧
      Signs.HasSingleTop D (Set.finite_range z).toFinset := by
  obtain ⟨k, F, τ, E, φ, hk, hF, -, hX, hreg⟩ := exists_surfaceExterior_of_isFibred hK
  obtain ⟨L, D, z, hL, h⟩ := exists_hasSingleTop_of_regular hX (fun x hx h0 => by
    obtain ⟨v, hv⟩ := hreg x hx
    simp [mvfderiv, h0] at hv) hpos hF
  exact ⟨L, D, z, hk.unorientedEquivalent_of_carrier_eq hL, h⟩

/-- **The top group of a fibred knot** is infinite cyclic, given that moves keep a line at the
greatest level and that the torus diagrams count rectangles. -/
theorem nonempty_top_addEquiv_int_of_isFibred
    (hmove : Signs.IsKeptByRigidMoves fun P _ => Signs.HasTopLine P)
    (hrect : ∀ {n : ℕ} (G : Diagram n) (hn : n ≠ 0), Signs.HasRectangleCounts G hn)
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFibred K) {n : ℕ} (G : Diagram n) (hG : G.Presents K) (S : SignAssignment n)
    (i : Fin n) :
    Nonempty
      ((⨁ d : ℤ, G.gridHomology ℤ S.sign {i} d fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+ ℤ) := by
  rcases Nat.eq_zero_or_pos (Knot.genus K) with h0 | hpos
  · exact top_addEquiv_int_of_genus_eq_zero K h0 G hG S i
  obtain ⟨L, D, z, hKL, hk, hD, hA, htop⟩ := exists_hasSingleTop_of_isFibred hK hpos
  rcases Knot.Link.unorientedEquivalent_iff.1 hKL with h | h
  · -- the diagram is one of `K`, so the transpose of `G` has the top group
    obtain ⟨e⟩ := Signs.nonempty_top_addEquiv_int_of_hasSingleTop hmove (K := K.reverse)
      ⟨D, z, hk, by rw [Knot.Link.reverse_reverse]; exact hD.of_isotopicB h.symm, hA, htop⟩
      G.transpose (GridConcordance.presents_transpose hG) (fun hn => hrect _ hn) S (G.O i)
      (exists_nontrivial_gridHomology_genus_of_isFibred (Knot.isFibred_reverse_iff.2 hK)
        (GridConcordance.presents_transpose hG) S (G.O i))
    have key : ∀ d : ℤ, Nonempty (G.gridHomology ℤ S.sign {i} d
        (fun _ => ((Knot.genus K : ℕ) : ℚ)) ≃+
        G.transpose.gridHomology ℤ S.sign {G.O i} d
          fun _ => ((Knot.genus K.reverse : ℕ) : ℚ)) := fun d => by
      obtain ⟨f⟩ := Diagram.nonempty_gridHomology_linearEquiv_of_inv (G := G) (G' := G.transpose)
        ℤ rfl rfl S S {i} d (s := fun _ => ((Knot.genus K : ℕ) : ℚ))
        (s' := fun _ => ((Knot.genus K.reverse : ℕ) : ℚ)) fun _ => by rw [Knot.genus_reverse]
      rw [Finset.map_singleton] at f
      exact ⟨f.toAddEquiv⟩
    exact ⟨(DFinsupp.mapRange.addEquiv fun d => (key d).some).trans e⟩
  · exact Signs.nonempty_top_addEquiv_int_of_hasSingleTop hmove
      ⟨D, z, hk, hD.of_isotopicB h.symm, hA, htop⟩ G hG (fun hn => hrect G hn) S i
      (exists_nontrivial_gridHomology_genus_of_isFibred hK hG S i)

end FarFloer.FibredDetection

end
