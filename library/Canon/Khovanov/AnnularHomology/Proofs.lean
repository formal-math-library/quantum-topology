/-
Invariance of sutured annular Khovanov homology: proof.
-/
import Canon.Khovanov.AnnularHomology.Statements
import Canon.Lemmas.Diagram.AnnularExists
import Canon.Lemmas.Khovanov.AnnularFiltration
import Canon.Lemmas.Khovanov.AnnularInvariance

/-!
# Invariance of sutured annular Khovanov homology: proof

The proof of the invariance theorem, through weighted Gauss codes.
-/

open scoped Manifold

namespace KhovanovB

/-- **Sutured annular Khovanov homology is an invariant of oriented annular links.**

Route: a generic shear and a transversal ray give every annular link an annular diagram
(`Diagram.AnnularPD.exists_isDiagramOf`); no entry of the cube raises `k`
(`KhovanovB.kDegree_le_of_cubeIncidence_ne_zero`).  The source deduces invariance from
Reidemeister's theorem, the independence of the order of the crossings and the three moves.  In
place of Reidemeister's theorem on the annulus, the link is enlarged by a strand along the ray and
two markers and an annular isotopy gives moves of weighted Gauss codes
(`Reidemeister.reducedChain_hitCode`), which is a departure; the homology of the annular part of
the cube is kept under renumberings (`Reidemeister.WeightedCode.move_map`), changes of the
weights (`Reidemeister.WeightedCode.move_gauge`), kinks
(`Reidemeister.WeightedCode.homologyEquiv_kink`), bigons (`Reidemeister.WeightedCode.move_bigon`)
and triangles (`Reidemeister.WeightedCode.homologyEquiv_triangle`). -/
theorem nonempty_skhPiece_addEquiv_of_annularIsotopic_proved {n : ℕ} :
    (∀ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, L.IsAnnular →
        ∃ (A : Diagram.AnnularPD) (o : A.toPD.Orientation), A.IsDiagramOf o L) ∧
      (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (A : Diagram.AnnularPD)
          (o : A.toPD.Orientation), A.IsDiagramOf o L →
        (∀ i j k : ℤ, ∀ f ∈ annularPiece ℤ A o i j k,
          differential ℤ A.toPD f ∈ ⨆ k' ≤ k, annularPiece ℤ A o (i + 1) j k') ∧
        (∀ p : ℤ, ∀ f ∈ annularFiltration ℤ A p,
          differential ℤ A.toPD f ∈ annularFiltration ℤ A p) ∧
        annularDifferential ℤ A ∘ₗ annularDifferential ℤ A = 0 ∧
        DirectSum.IsInternal fun t : ℤ × ℤ × ℤ => skhPiece ℤ A o t.1 t.2.1 t.2.2) ∧
      ∀ (L L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n), L.AnnularIsotopic L' →
        ∀ (A A' : Diagram.AnnularPD) (o : A.toPD.Orientation) (o' : A'.toPD.Orientation),
          A.IsDiagramOf o L → A'.IsDiagramOf o' L' →
            ∀ i j k : ℤ, Nonempty (skhPiece ℤ A o i j k ≃+ skhPiece ℤ A' o' i j k) := by
  refine ⟨fun L hL => Diagram.AnnularPD.exists_isDiagramOf L hL, fun L A o _ => ⟨fun i j k f hf =>
    differential_mem_of_mem_annularPiece A ℤ o hf, fun p f hf =>
    differential_mem_annularFiltration A ℤ hf, annularDifferential_comp_self A ℤ,
    isInternal_skhPiece A ℤ o⟩, fun L L' h A A' o o' hA hA' i j k => ?_⟩
  obtain ⟨e, he⟩ := exists_linearEquiv_map_skhPiece_of_planarEquiv (isAnnularWeight_arcSign A)
    (isAnnularWeight_arcSign A') o o' (planarEquiv_of_annularIsotopic (R := ℤ) h hA hA')
  obtain ⟨e'⟩ := nonempty_skhPiece_linearEquiv e he i j k
  exact ⟨e'.toAddEquiv⟩

end KhovanovB
