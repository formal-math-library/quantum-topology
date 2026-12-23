/-
The complex over states of a link diagram from codes that carry resolutions.
-/
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.PartialUnlink
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CoverTransfer
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.FaceHomology
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.GradedCube
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.TwinCube
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.VertexGrading
import Canon.Lemmas.Khovanov.ReducedEuler

/-!
# The complex over states of a diagram of a link

Let every connected diagram without free circles have one code that carries the double covers of
its resolutions.  Then this code gives a graded cube, since the resolutions that enter present
trivial links, and so the mirror of every marked diagram of a link has a complex over states for
the link.

Ozsváth and Szabó, *On the Heegaard Floer homology of branched double-covers*, Theorem 6.3.

## Main results

* `FloerAnalysis.BDC.hasStateCube_mirror_of_carriesResolutions`.
-/

open Set Function Metric Manifold3 Diagram HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BDC

open CodeDarts (IsDartCode)
open CodeCells (CountsPolygons)

universe u

/-- **The complex over states of a diagram of a link.** -/
theorem hasStateCube_mirror_of_carriesResolutions (I : BP.MoveInputs)
    (hcounts : ∀ (D : PointedDiagram) (A : AnalyticData D),
      Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) →
        A.HoldsForGenericPath fun J => CountsPolygons D J)
    (hjoin : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : Manifold.Orientation (𝓡 3) M) (D D' : PointedDiagram), D.k = 1 → D'.k = 1 →
        D.IsDiagramOf o → D'.IsDiagramOf o → D.IsAdmissible → D'.IsAdmissible →
          D.AreJoinedByAdmissibleMoves ∅ D' ∅)
    (hcode : ∀ E : PD, E.loops = 0 → E.IsConnected → 0 < E.numCrossings →
      ∃ (m g : ℕ) (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (circ : Fin m × Bool → Fin g)
        (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4))
        (o : E.Crossing → Fin m × ZMod 4) (L k N : E.Crossing → ℕ),
        CarriesResolutions E hc P o L k N)
    {n : ℕ} (L₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (D : PD) (oD : D.Orientation) (hD : D.IsDiagramOfSphere oD L₀) (p : D.mirror.Edge) :
    HasStateCube.{u} D.mirror p L₀.carrier := by
  classical
  obtain ⟨oM, Lk, hLk, hLkL⟩ := exists_isDiagramOfSphere_mirror_coarseEquivalent hD
  have hn : 1 ≤ n := by
    rw [← hLk.numComponents_eq]
    exact KhovanovB.numComponentsB_pos_of_edge p
  refine hasStateCube_of_isGradedCube p fun E hl hconn hpos => ?_
  obtain ⟨m, g, edge, circ, hc, P, o, L, k, N, H⟩ := hcode E hl hconn hpos
  have hd := H.cube_comp_self ⟨0, hpos⟩ hcounts
  -- the trivial links of the resolutions with few crossings
  have hcirc : ∀ s : E.State, 1 ≤ Rigidity.circles s := fun s =>
    Fintype.card_pos_iff.2 ⟨E.dartCircle s (⟨0, hpos⟩, 0)⟩
  have hfew : ∀ (S : Finset E.Crossing) (s : E.State) (R : PD) (r : ℕ),
      E.IsResolution (fun c => if c ∈ S then some (s c) else none) R →
      (S = Finset.univ ∧ r + 1 = Rigidity.circles s ∨
        (∃ c, S = Finset.univ.erase c ∧ s c = false ∧
          r + 1 = min (Rigidity.circles s) (Rigidity.circles (PD.toggle s c))) ∨
        (∃ a b, S = Finset.univ \ {a, b} ∧ a ≠ b ∧ s a = false ∧ s b = false ∧
          ¬ E.IsSelfMeet s a ∧ ¬ E.IsSelfMeet s b ∧ ¬ E.IsSelfMeet (PD.toggle s a) b ∧
          r + 3 = Rigidity.circles s) ∨
        (∃ a b, S = Finset.univ \ {a, b} ∧ a ≠ b ∧ s a = false ∧ s b = false ∧
          E.IsSelfMeet s a ∧ E.IsSelfMeet s b ∧ E.IsSelfMeet (PD.toggle s a) b ∧
          r + 1 = Rigidity.circles s) ∨
        ∃ a b, S = Finset.univ \ {a, b} ∧ s a = false ∧ s b = false ∧ Rigidity.circles s = 1 ∧
          Rigidity.Interlace s a b ∧ r = 1) →
      ∃ (oR : R.Orientation)
        (Lk : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (r + 1)),
        R.IsDiagramOfSphere oR Lk ∧ Lk.IsotopicB (Knot.unlink (r + 1)).toSphere := by
    intro S s R r hR hS
    obtain ⟨oR⟩ := R.nonempty_orientation
    refine ⟨oR, _, hR.isDiagramOfSphere_unlink_of_few ?_ oR, Knot.Link.IsotopicB.refl _⟩
    rcases hS with ⟨h1, h2⟩ | ⟨c, h1, -, h2⟩ | ⟨a, b, h1, h2, -, -, h3, h4, h5, h6⟩ |
      ⟨a, b, h1, h2, -, -, h3, h4, h5, h6⟩ | ⟨a, b, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨c, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, h1, h2, h3, h4, h5, h6⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, h1, h2, h3, h4, h5, h6⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨a, b, h1, h5.1, h2, h3, h4, h5.2,
        show r + 1 = 2 by omega⟩)))
  obtain ⟨parts, hparts⟩ := exists_isGradedCube H hd
    (H.finrank_face_of_unlink I hcounts hjoin) hfew fun s => by
      obtain ⟨R, hR⟩ := PD.exists_isResolution E fun c => some (s c)
      have hR' : E.IsResolution (fun c => if c ∈ Finset.univ then some (s c) else none) R := by
        simpa using hR
      obtain ⟨oR, Lk', h1, h2⟩ := hfew Finset.univ s R (Rigidity.circles s - 1) hR'
        (Or.inl ⟨rfl, Nat.sub_add_cancel (hcirc s)⟩)
      exact exists_isGradedVertex_of_unlink I hcounts hjoin H
        (a := fun i => Gadget.pt hc (o i) (k i)) (b := fun i => Gadget.pt hc (o i) 0)
        (fun _ => ⟨rfl, rfl⟩) s hR oR Lk' h1 h2
  refine ⟨_, inferInstance, Gadget.cubePos H.strip, _, hd, cubePos_mono H, parts, hparts,
    fun cr base hs Y _ _ π hπ => ?_⟩
  obtain ⟨φ, hφ⟩ := hLkL
  obtain ⟨π', hπ'⟩ := exists_isDoubleBranchedCover_of_coarseEquivalent
    (B' := Lk.carrier) ⟨φ.symm, by rw [← hφ, φ.image_symm, φ.preimage_image]⟩ hπ
  have hres : E.IsResolution
      (fun c => if c ∈ (Finset.univ.filter fun e => e ∉ range cr) then some (base c) else none)
      D.mirror :=
    hs.isResolution (fun d => if_neg (by simp)) fun e he => if_pos (by simp_all)
  have hset : {v : E.State | ∀ j ∈ (Finset.univ.filter fun e => e ∉ range cr), v j = base j} =
      {v | ∀ e, e ∉ range cr → v e = base e} := by
    ext v; simp
  exact hset ▸ H.isHatHomology_face hres hn hLk Y π' hπ'

end FloerAnalysis.BDC

end
