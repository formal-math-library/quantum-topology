/-
One diagram and one grid of every knot with bounded tilde homology modulo two.
-/
import Canon.Lemmas.Dowlin.DesignedPresents
import Canon.Lemmas.TopologicalTheories.KH.Assembly.Model
import Canon.Lemmas.TopologicalTheories.KH.Endgame.Bound
import Canon.Khovanov.UnknotDetection.Proofs.TildeMatrix
import Canon.Lemmas.TopologicalTheories.KH.Unoriented.DesignedPieces
import Canon.Lemmas.Grid.SpinSign

/-!
# The bound on tilde homology modulo two

Every knot has a braid word whose designed grid presents the mirror image while the closure
diagram of the changed word is a diagram of the knot.  Over two elements the skein resolution of
that grid is a cube model of that diagram which, with all variables at zero, is equivalent to the
tilde complex of the grid.  So tilde homology of the grid, of grid number `n`, is at most
`2 ^ (n - 1)` times reduced Khovanov cohomology of the diagram.

## Main results

* `FarTopology.KH.exists_tilde_bound`.
-/

open Function Grid Grid.BraidGrid Dowlin
open MvPolynomial (X)
open scoped Manifold DirectSum

noncomputable section

namespace FarTopology.KH

/-- A homotopy equivalence embeds the homology of the second endomorphism into that of the
first. -/
theorem finrank_homology_le_of_homotopyEquivalence {k V W : Type*} [Field k] [AddCommGroup V]
    [Module k V] [Module.Finite k V] [AddCommGroup W] [Module k W] {d : V →ₗ[k] V}
    {d' : W →ₗ[k] W} (e : LinearMap.HomotopyEquivalence d d') :
    Module.finrank k (Homology d') ≤ Module.finrank k (Homology d) := by
  have hg : ∀ v ∈ LinearMap.ker d', e.invMap v ∈ LinearMap.ker d := fun v hv => by
    rw [LinearMap.mem_ker, e.invMap_comm, LinearMap.mem_ker.1 hv, map_zero]
  refine LinearMap.finrank_le_finrank_of_injective
    (f := Submodule.mapQ _ _ (e.invMap.restrict hg) ?_) ?_
  · rintro ⟨v, hv⟩ ⟨u, hu⟩
    refine ⟨e.invMap u, ?_⟩
    show d (e.invMap u) = e.invMap v
    rw [e.invMap_comm, hu]
    rfl
  · refine LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ ?_)
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
    rintro ⟨v, hv⟩ ⟨u, hu⟩
    refine ⟨e.toMap u - e.homotopy' v, ?_⟩
    have h := e.toMap_invMap v
    rw [LinearMap.mem_ker.1 hv, map_zero, add_zero] at h
    change d u = e.invMap v at hu
    show d' (e.toMap u - e.homotopy' v) = v
    rw [map_sub, e.toMap_comm, hu, h, add_sub_cancel_right]

/-- **Every knot has a diagram and a grid of its mirror image with bounded tilde homology**: over
two elements it is at most `2 ^ (n - 1)` times reduced Khovanov cohomology of the diagram. -/
theorem exists_tilde_bound
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ (D : _root_.Diagram.PD) (o : D.Orientation) (p : D.Edge) (n : ℕ) (G : Grid.Diagram n),
      D.IsDiagramOfSphere o K ∧ (G.Presents K ∨ G.Presents K.sphereMirror) ∧
      Module.finrank (ZMod 2) (⨁ MA : ℤ × ℤ,
          G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ MA.1 fun _ => (MA.2 : ℚ)) ≤
        2 ^ (n - 1) * Module.finrank (ZMod 2)
          (⨁ b : ℤ × ℤ, KhovanovB.reducedHomology (ZMod 2) D o p b.1 b.2) := by
  obtain ⟨m, w, hD, hG⟩ := exists_designed_mirror K
  obtain ⟨k, hk⟩ := hG.exists_add_two
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rcases w with _ | ⟨a, w⟩
      · simp [size] at hk
      · exact a.1.elim0
    · exact h
  obtain ⟨S⟩ := nonempty_signAssignment (size w)
  obtain ⟨f, a, hw⟩ := exists_isSkewWeights w
  choose gen hgen using fun s => exists_cyclic_gen hm S hw s
  let M := IsSkewWeights.model hm S hw gen hgen
  let i : Fin (size w) := ⟨0, by omega⟩
  let p := colArc w (flipWord w) i
  refine ⟨_, Braid.closureOrientation (flipWord w), p, _, _, hD, Or.inr hG, ?_⟩
  have hbound := M.finrank_constant_le i (Braid.closureOrientation (flipWord w))
    (arcsTwo_X w i : M.arcs (X i) = X p)
  rw [Fintype.card_fin] at hbound
  refine le_trans ?_ hbound
  rw [← finrank_weightedMatrix_homology hG S (fun c => if_pos (Or.inl rfl))
    (fun c => if_pos (Or.inr rfl)) (fun q h1 h2 => if_neg (not_or.2 ⟨h1, h2⟩)),
    ← MvPolynomial.eval_zero]
  exact finrank_homology_le_of_homotopyEquivalence
    (matrixEquiv_map_skewMatrix hm S hw).homotopyEquivalence.some

end FarTopology.KH

end
