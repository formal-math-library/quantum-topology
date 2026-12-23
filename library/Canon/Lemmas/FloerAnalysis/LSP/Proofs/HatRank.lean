/-
Existence and rank of the hat Floer homology of a closed oriented three-manifold.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.FloerAnalysis.HatSquaresToZero.Proofs
import Canon.HeegaardFloer.LSpace
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CodeSquare
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.DiagramHomology
import Canon.Lemmas.FloerAnalysis.BDC.SignedCrossings
import Canon.Lemmas.FloerAnalysis.INV.Proofs.NiceReference
import Canon.Lemmas.FloerAnalysis.LSP.NiceCode
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Manifold3.RationalHomologySphere

/-!
# Hat Floer homology of closed oriented three-manifolds

Every closed connected oriented smooth three-manifold has a nice admissible diagram, hence a
hat Floer homology in the combinatorial sense.  Its dimension is at least the order of the first
homology, since the generators, counted with signs, add up to the determinant of the intersection
matrix of the two families of circles.

## Main results

* `HeegaardFloer.exists_isHatHomology_of_smooth`: existence.
* `HeegaardFloer.IsHatHomology.firstHomologyOrder_le_finrank`: the bound.
* `HeegaardFloer.not_isLSpace_iff_forall_lt_finrank`: for a rational homology sphere, failing to
  be an L-space is strict inequality for every hat Floer homology.
-/

noncomputable section

open Set FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace HeegaardFloer

/-- The circles of a pointed diagram with one basepoint form a Heegaard diagram, whatever they
are numbered by. -/
theorem isHeegaardDiagram_of_isPointed {M : Type*} [TopologicalSpace M] [T2Space M] {g k d : ℕ}
    (hk : k = 1) (hd : g + k - 1 = d) {H₁ H₂ : Set M} {α β : Fin d → Circle → M}
    {w : Fin k → M}
    (h : Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ (fun i => α (Fin.cast hd i))
      (fun i => β (Fin.cast hd i)) w) :
    Manifold3.IsHeegaardDiagram d H₁ H₂ α β := by
  subst hk hd
  exact h.isHeegaardDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Hat Floer homology exists**: a closed connected oriented smooth three-manifold has a nice
admissible Heegaard diagram, and with it a hat Floer homology. -/
theorem exists_isHatHomology_of_smooth (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V), IsHatHomology M V := by
  obtain ⟨D, hk, -, hA, ⟨H₁, H₂, ι, hD⟩, hn⟩ := INV.exists_isNiceDiagram o
  have hrange : range D.w = {D.w ⟨0, by omega⟩} := by
    ext y
    refine ⟨?_, fun h => h ▸ mem_range_self _⟩
    rintro ⟨i, rfl⟩
    exact congrArg D.w (Fin.ext (by have := i.isLt; omega))
  have hoff : D.w ⟨0, by omega⟩ ∈ (Cells.cellPair D).off :=
    Cells.range_w_subset_off D (mem_range_self _)
  have hnice := Cells.isNice_cellPair hn
  rw [hrange] at hnice
  have hadm := hA
  rw [PointedDiagram.IsAdmissible, hrange] at hadm
  obtain ⟨m, edge, circ, B, hcode, hbs, hadm'⟩ :=
    CodeCells.exists_isCellCode (Cells.cellPair D) hoff hnice hadm
  refine ⟨hatHomology edge circ B, inferInstance, inferInstance, D.d, H₁, H₂,
    fun i => ι ∘ D.lower i, fun i => ι ∘ D.upper i, ι (D.w ⟨0, by omega⟩), m, edge, circ, B,
    isHeegaardDiagram_of_isPointed hk D.genus_add_k_sub_one hD.isPointed, ?_, hbs, hadm',
    ⟨LinearEquiv.refl _ _⟩⟩
  have h := hcode.image hD.complexStructure.isEmbedding
  rw [image_univ, hD.complexStructure.range_eq] at h
  exact h

/-- **The order of the first homology bounds the rank of hat Floer homology**: for every hat
Floer homology `V` of a closed connected oriented smooth three-manifold, `|H₁(M; ℤ)| ≤ dim V`,
the left side being zero when `H₁` is infinite.

Route: Sarkar–Wang's identification of the combinatorial complex with the Floer complex makes
its differential square to zero, and the Euler characteristic of the complex is the determinant
of the intersection matrix, which presents `H₁`. -/
theorem IsHatHomology.firstHomologyOrder_le_finrank (o : Manifold.Orientation (𝓡 3) M)
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] (hV : IsHatHomology M V) :
    Manifold3.firstHomologyOrder M ≤ Module.finrank (ZMod 2) V := by
  obtain ⟨g, H₁, H₂, a, b, w, m, edge, circ, B, hd, hcode, hbs, hadm, ⟨e⟩⟩ := hV
  obtain ⟨s, hs, hcard⟩ := BDC.exists_endOrientation_natCard_eq hd hcode
  obtain ⟨hdart, hsq⟩ := BDC.isDartCode_and_comp_self_of_homeomorph o
    (fun D hD A => by
      obtain ⟨G, h1, h2, hG⟩ := hatDifferential_finite_comp_self_eq_zero_and_filtered_proved D hD A
      exact ⟨G, h1, h2, fun J hJ => (hG J hJ).2.2.1⟩)
    (fun D hD A => by
      obtain ⟨G, h1, h2, hG⟩ := counts_in_nice_diagrams_polygonDomain D A hD
      exact ⟨G, h1, h2, fun J hJ x y φ hw hi =>
        ⟨fun f hf hp => ((hG J hJ x y φ hw hi).1 f hf hp).2, (hG J hJ x y φ hw hi).2⟩⟩)
    (fun _ => CodeCells.indexOneDomainsArePolygons) (Homeomorph.refl M) hd hcode hbs hadm
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨x⟩ : Nonempty M := inferInstance
  rw [e.finrank_eq, Manifold3.firstHomologyOrder,
    ← Nat.card_congr (Hurewicz.hurewiczAddEquiv ULift.moduleEquiv x).toEquiv, hcard x]
  exact BDC.natAbs_det_le_finrank_hatHomology hdart hbs hs hsq

/-- A closed oriented rational homology sphere is not an L-space exactly when every hat Floer
homology of it has dimension greater than the order of its first homology. -/
theorem not_isLSpace_iff_forall_lt_finrank (o : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M) :
    ¬ IsLSpace M ↔ ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V], IsHatHomology M V →
      Manifold3.firstHomologyOrder M < Module.finrank (ZMod 2) V := by
  refine ⟨fun h V _ _ hV => lt_of_le_of_ne (hV.firstHomologyOrder_le_finrank o) fun he => ?_,
    fun h hL => ?_⟩
  · have := hM.2.2.2.2.2
    exact h ⟨Nat.card_pos, V, inferInstance, inferInstance, hV, he.symm⟩
  · obtain ⟨-, V, _, _, hV, he⟩ := hL
    exact (h V hV).ne' he

end HeegaardFloer

end
