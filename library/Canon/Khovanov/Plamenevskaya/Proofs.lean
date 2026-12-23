/-
Plamenevskaya's cycle in the Khovanov complex of a closed braid: proofs.
-/
import Canon.Khovanov.Plamenevskaya.Statements
import Canon.Knot.Transverse.Proofs
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureBridge
import Canon.Lemmas.Braid.ClosureDiagram.Components
import Canon.Lemmas.Diagram.PresentsNatural
import Canon.Lemmas.Khovanov.Torsion.LinkTorsion
import Canon.Lemmas.Khovanov.Transverse.OrientedCycle
import Canon.Lemmas.Knot.Transverse.SelfLinkingIsotopy

/-!
# Plamenevskaya's element of a closed braid: proofs

* In the oriented resolution of a planar diagram every crossing joins two different circles, so
  every edge of the cube that starts at Plamenevskaya's element merges two circles labelled `x`.
* Its bidegree is read off the numbers of positive and negative crossings and of Seifert circles;
  the self-linking number of a transverse closed braid is the exponent sum less the number of
  strands, and closed braids of words of one braid are isotopic.
-/

open scoped Manifold

namespace KhovanovB

/-- Plamenevskaya's element is a cycle of homological degree `0` and quantum degree the writhe
less the number of strands. -/
theorem plamenevskayaChain_mem_shiftedCycles (R : Type*) [CommRing R] {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    plamenevskayaChain R w ∈ shiftedCycles R (Braid.closureDiagram w) (Braid.closureOrientation w)
      0 ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) := by
  refine ⟨differential_single_allX_seifertResolution R (Braid.isPlanar_closureDiagram w) _, ?_⟩
  have h := single_allX_mem_bracketPiece_closureDiagram R w
  rw [← sub_add] at h
  exact h

/-- A link equivalent to a closed braid that represents the braid of a word has the closure
diagram of the word as a diagram. -/
theorem _root_.Knot.Link.RepresentsBraid.isDiagramOf_closureDiagram {m n : ℕ}
    {L X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {w : List (Fin (n - 1) × Bool)}
    (hX : X.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w))) (hLX : L.Equivalent X) :
    (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L := by
  obtain ⟨w', C, σ, F, hw, hC, hF, h0, h1, -⟩ := hX
  obtain ⟨C', hC', hCC'⟩ := hC.exists_isotopic_of_mk_eq hw
  have hXC : X.Equivalent C := ⟨σ, F, hF, h0, h1⟩
  obtain ⟨τ, hτ⟩ := (hLX.trans hXC).trans hCC'.equivalent
  have h := (hC'.isDiagramOf.of_isotopic hτ.symm).reindex τ⁻¹
  rwa [Knot.Link.reindex_reindex, mul_inv_cancel, Knot.Link.reindex_one] at h

/-- **Plamenevskaya's element is a Khovanov cycle.**

Route: at every crossing of the oriented resolution of a planar diagram two different circles
meet (`Diagram.PD.IsPlanar.dartCircle_seifertResolution_ne`), so the differential only merges
circles labelled `x` (`KhovanovB.differential_single_allX_seifertResolution`); the closure diagram
has one Seifert circle for each strand
(`KhovanovB.numCircles_seifertResolution_closureDiagram`); the groups of any diagram of a link
are its Khovanov groups (`KhovanovB.nonempty_khovanovCohomology_addEquiv`). -/
theorem differential_plamenevskayaChain_eq_zero_proved {n : ℕ} (_hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    differential ℤ (Braid.closureDiagram w) (plamenevskayaChain ℤ w) = 0 ∧
      (Braid.closureDiagram w).numCircles
        ((Braid.closureDiagram w).seifertResolution (Braid.closureOrientation w)) = n ∧
      (∃ i j : ℤ, plamenevskayaChain ℤ w ∈
        shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j) ∧
      ∀ (k : ℕ) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L →
          ∀ i j : ℤ, Nonempty
            (homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) i j ≃+
              L.khovanovCohomology i j) :=
  ⟨differential_single_allX_seifertResolution ℤ (Braid.isPlanar_closureDiagram w) _,
    numCircles_seifertResolution_closureDiagram w,
    ⟨_, _, plamenevskayaChain_mem_shiftedCycles ℤ w⟩,
    fun _ L hL i j => (nonempty_khovanovCohomology_addEquiv L _ _ hL i j).map AddEquiv.symm⟩

/-- **The bidegree of Plamenevskaya's class.**

Route: the oriented resolution has height `n₋` and `n` circles, all labelled `x`
(`KhovanovB.plamenevskayaChain_mem_shiftedCycles`); a transverse closed braid has self-linking
number exponent sum less `n` (`Knot.Link.isTransverseSelfLinkingNumber_exponentSum_sub_proved`),
which a transverse isotopy keeps; closed braids of words of one braid are isotopic
(`Braid.IsClosedBraid.exists_isotopic_of_mk_eq`), so the closure diagram is a diagram of the
link. -/
theorem plamenevskayaChain_mem_shiftedCycles_selfLinking_proved {n : ℕ} (_hn : 1 ≤ n)
    (w : List (Fin (n - 1) × Bool)) :
    plamenevskayaChain ℤ w ∈ shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w)
        0 ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) ∧
      ∀ (k : ℕ) (L X : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k),
        L.IsTransverse → X.IsTransverse →
        X.RepresentsBraid (Braid.BraidGroup.mk n (FreeGroup.mk w)) → L.TransverselyIsotopic X →
          L.IsTransverseSelfLinkingNumber
              ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) ∧
            (Braid.closureDiagram w).IsDiagramOf (Braid.closureOrientation w) L ∧
            ∀ z : ℤ, L.IsTransverseSelfLinkingNumber z →
              plamenevskayaChain ℤ w ∈
                  shiftedCycles ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 z ∧
                Nonempty (homology ℤ (Braid.closureDiagram w) (Braid.closureOrientation w) 0 z ≃+
                  L.khovanovCohomology 0 z) := by
  refine ⟨plamenevskayaChain_mem_shiftedCycles ℤ w, fun k L X hL hX hXw hLX => ?_⟩
  have hsl : L.IsTransverseSelfLinkingNumber
      ((Braid.closureDiagram w).writhe (Braid.closureOrientation w) - n) := by
    rw [Braid.writhe_closureOrientation]
    exact hLX.isTransverseSelfLinkingNumber hL
      (X.isTransverseSelfLinkingNumber_exponentSum_sub_proved _ hX hXw)
  have hD := hXw.isDiagramOf_closureDiagram hLX.equivalent
  refine ⟨hsl, hD, fun z hz => ?_⟩
  obtain rfl := hz.unique hsl
  exact ⟨plamenevskayaChain_mem_shiftedCycles ℤ w,
    (nonempty_khovanovCohomology_addEquiv L _ _ hD 0 _).map AddEquiv.symm⟩

end KhovanovB
