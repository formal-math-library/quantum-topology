/-
The Clifford torus in a model of the three-sphere carries the torus diagrams of all grids.
-/
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Lemmas.FloerAnalysis.Grid.DiagramDiffeomorph
import Canon.Lemmas.FloerAnalysis.LINK.GridColumns
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.PlacedWithPairs
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.GridDiagram
import Canon.Lemmas.Manifold.SphereConnected

/-!
# The square frame

A model of the three-sphere has a node of genus one on whose frontier the torus diagrams of all
grids are placed, by the image of the Clifford torus.  There every grid with numbered components
has a link which it presents and for which its torus diagram, with the pairs along the columns, is
placed.

## Main results

* `FloerAnalysis.Link.exists_squareFrame`: the node, the torus and the placed grids.
-/

noncomputable section

open Set Function Metric Topology
open scoped Manifold ContDiff

namespace FloerAnalysis.Link

open Canon MOV
open FloerAnalysis.Grid (cliffordInclusion gridPoint)
open _root_.Grid (Diagram)

variable {n : ℕ}

/-- The middle line of a row of the torus avoids the horizontal circles. -/
theorem gridPoint_middle_notMem (j : Fin n) (x : ℝ) :
    gridPoint n (x, (j : ℝ) + 1 / 2) ∉ ⋃ i, range (Grid.horizontal n i) := fun h => by
  obtain ⟨i, hi⟩ := Grid.mem_circleSet_horizontal.1 h
  exact Grid.gridAngle_ne_of_mem_Ioo (i := j) (k := i)
    (x := (j : ℝ) + 1 / 2) ⟨by linarith, by linarith⟩ hi

/-- **The square frame**: in a model of the three-sphere a node and a torus on which every grid
with numbered components is placed for a link which it presents. -/
theorem exists_squareFrame {M : Canon.ClosedOrientedManifold 3}
    (Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier)
    (hΦ : (Manifold.sphereOrientation 3).Preserves
      (Manifold.Orientation.ofOther M.orientation) Φ) :
    ∃ (N : SplittingNode M) (ι₀ : HeegaardFloer.AngleTorus → M.carrier),
      (∀ (n : ℕ) (G : Diagram n) (hn : n ≠ 0),
        MOV.IsPlaced (Grid.torusDiagram G hn) ∅ N.middle.lowSide ι₀) ∧
      ∀ {l n : ℕ} (G : Diagram n) (hn : n ≠ 0) (start : Fin l → Fin n)
        (e : G.Component ≃ Fin l), (∀ i, e (G.comp (start i)) = i) →
        ∃ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
          G.PresentsAt start K' ∧ (gridColumns G hn).IsPlacedFor (K'.mapDiffeo Φ)
            (fun k => e (G.comp (G.O.symm k))) N.middle.lowSide ι₀ := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    Manifold.connectedSpace_sphere 3
  have : ConnectedSpace M.carrier := Φ.surjective.connectedSpace Φ.continuous
  let G₀ : Diagram 2 := ⟨1, Equiv.swap 0 1, by decide⟩
  have hs := ((Grid.isComplexHeegaardDiagram_cliffordGrid G₀ two_ne_zero).map_diffeomorph Φ
    hΦ).complexStructure
  obtain ⟨N, -, hN₁, hN₂⟩ := Bridge.exists_node_of_isSmoothHeegaardSplitting
    (Grid.isSmoothHeegaardSplitting_of_isEmbedding hs.isHeegaardSplitting hs.contMDiff
      hs.isEmbedding hs.injective_mfderiv hs.range_eq)
  have hlow : N.middle.lowSide = interior (Φ '' Manifold3.cliffordLowerSide) := by
    rw [interior_fst_eq hs.isHeegaardSplitting, ← hN₂, compl_compl]
  have hgrid : ∀ {l n : ℕ} (G : Diagram n) (hn : n ≠ 0) (start : Fin l → Fin n)
      (e : G.Component ≃ Fin l), (∀ i, e (G.comp (start i)) = i) →
      ∃ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l,
        G.PresentsAt start K' ∧ (gridColumns G hn).IsPlacedFor (K'.mapDiffeo Φ)
          (fun k => e (G.comp (G.O.symm k))) N.middle.lowSide (Φ ∘ cliffordInclusion) := by
    intro l n G hn start e he
    have hcomp : G.comp ∘ start = e.symm :=
      funext fun i => e.injective ((he i).trans (e.apply_symm_apply i).symm)
    have hbij : Bijective (G.comp ∘ start) := hcomp ▸ e.symm.bijective
    have hG : G.IsGridLink (G.gridLink start hbij.1) start :=
      ⟨hbij, _root_.Grid.Diagram.isGridCurve_gridLink G start hbij.1⟩
    obtain ⟨L', hL', hiso⟩ := Grid.exists_rolled_gridLink_isotopicB (Nat.pos_of_ne_zero hn)
      (_root_.Grid.Diagram.presentsAt_toSphere hbij
        (_root_.Grid.Diagram.isGridCurve_gridLink G start hbij.1))
    refine ⟨L', ⟨_, hG, hiso.symm⟩, ?_⟩
    obtain ⟨τ, -, hτ⟩ := LinkPointed.exists_perm_isPlacedFor
      (P := gridPointed G.transpose hn) (L := L'.mapDiffeo Φ)
      (comp := fun k => e (G.comp (G.O.symm k))) (ι := Φ ∘ cliffordInclusion)
      ((Grid.isComplexHeegaardDiagram_cliffordGrid G.transpose hn).map_diffeomorph Φ hΦ)
      ((Grid.isLinkDiagram_rolled hn hG hL').map_homeomorph Φ.toHomeomorph fun _ _ => rfl)
      fun k => by
        refine ⟨?_, ?_⟩
        · obtain ⟨t, ht⟩ := (gridPointed_mem_range hn hG hL' e he k).1
          exact ⟨t, congrArg Φ ht⟩
        · obtain ⟨t, ht⟩ := (gridPointed_mem_range hn hG hL' e he k).2
          exact ⟨t, congrArg Φ ht⟩
    rw [← hlow] at hτ
    -- the further point at the lower arc is the `X` of the same column
    suffices hτ' : (G.O.symm.trans G.X) = τ by
      rw [← hτ'] at hτ
      exact hτ
    refine Equiv.ext fun a => ?_
    obtain ⟨j, rfl⟩ := G.O.surjective a
    set C : Set (HeegaardFloer.AngleTorus) :=
      range fun x : ℝ => gridPoint n (x, (j : ℝ) + 1 / 2) with hC
    have hcont : Continuous fun x : ℝ => gridPoint n (x, (j : ℝ) + 1 / 2) :=
      Grid.continuous_gridPoint.comp (continuous_id.prodMk continuous_const)
    obtain ⟨hwj, hzj⟩ := gridColumns_apply G hn j
    obtain ⟨i, hi⟩ := τ.surjective ((G.O.symm.trans G.X) (G.O j))
    refine hi.symm.trans (congrArg τ ?_)
    refine hτ.eq_of_mem_band (C := C) (isPreconnected_range hcont)
      (disjoint_left.2 ?_) ?_ ⟨_, hwj.symm⟩
    · rintro _ ⟨x, rfl⟩
      exact gridPoint_middle_notMem j x
    · show (gridPointed G.transpose hn).z (τ i) ∈ C
      rw [hi]
      exact ⟨_, hzj.symm⟩
  refine ⟨N, Φ ∘ cliffordInclusion, fun n G hn => ?_, hgrid⟩
  obtain ⟨start, hstart⟩ : ∃ start : Fin (Fintype.card G.transpose.Component) → Fin n,
      ∀ i, Fintype.equivFin G.transpose.Component (G.transpose.comp (start i)) = i := by
    choose f hf using fun c : G.transpose.Component => Quotient.exists_rep c
    exact ⟨fun i => f ((Fintype.equivFin _).symm i), fun i => by
      exact (congrArg (Fintype.equivFin G.transpose.Component) (hf _)).trans
        (Equiv.apply_symm_apply _ _)⟩
  obtain ⟨_, -, h⟩ := hgrid G.transpose hn start (Fintype.equivFin _) hstart
  exact { h.toIsPlaced with
    lower_null := fun i => by
      obtain ⟨F, hF, hFu⟩ := h.lower_null i
      exact ⟨F, hF.trans (sdiff_subset_sdiff_right (empty_subset _)), hFu⟩
    upper_null := fun i => by
      obtain ⟨F, hF, hFu⟩ := h.upper_null i
      exact ⟨F, hF.trans (sdiff_subset_sdiff_right (empty_subset _)), hFu⟩ }

end FloerAnalysis.Link

end
