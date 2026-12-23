/-
The edge path groupoids of the two cuts of a pulled piece.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.CutNullPath
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FlatLifts
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.LevelTransport

/-!
# The equivalence of the cut pieces

The map by walks of the list of a pulled cut to its target off the surface is an equivalence of
edge path groupoids: a closed path with null image is null with twins identified, hence null in
the cut piece, and paths off the surface lift.

## Main results

* `LowDimensionalTopology.Tower.cut_equivalence`: the equivalence.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The groupoids of the cut.** -/
theorem cut_equivalence {s w j : ℕ} {dY d : ℕ × List (List ℕ)} {X g P f π}
    {V : Fin (tetraList dY).length → Fin 4 → Fin (dY.1 + 1)}
    {y : Fin (tetraList dY).length × Fin 10 → ℕ} {Vd x d₁ L q f₁ π₁ G}
    (hY : IsTetrahedronList dY)
    (hp : IsMatchedPiece s dY X g d P f π) (hy : IsTargetCut s j dY V y)
    (hmark : IsMarking (listFace dY) (IsCrossed V y)) {Φ : ℕ → ℕ}
    (hfill : ∀ {p q : Fin (dY.1 + 1) × Fin (dY.1 + 1)} {k k' : ℕ}
      {l r l' r' : List (Fin (dY.1 + 1))},
      SlideWalk (listFace dY) (IsCrossed V y) p q k l r →
      SlideWalk (listFace dY) (IsCrossed V y) p q k' l' r' →
      (∃ i, MovesWithin (listFace dY) i r r') →
      MovesWithin (offFaces (listFace dY) (IsCrossed V y)) (Φ (k + k')) l l')
    (hU : IsPulledCut w dY V y X d P f Vd x d₁ L q f₁ π₁)
    (hG : IsStraightenedCut w dY V y X g d P (placedBand Vd x {0}) d₁ q f₁ π₁ G) :
    (∀ (a : Fin (d₁.1 + 1)) (l : List (Fin (d₁.1 + 1))),
      (a :: l).IsChain (fun u v => listFace d₁ u u v) → (a :: l).getLast? = some a →
      (∃ n, MovesWithin (offFaces (listFace dY) (IsCrossed V y)) n
        (walkImage f₁ π₁ (a :: l)) [f₁ a]) → IsNullPath d₁ (a :: l)) ∧
    (∀ (a b : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))),
      (a : ℕ) ∈ d₁.2.flatten → (b : ℕ) ∈ d₁.2.flatten →
      (f₁ a :: v).IsChain (FlatStep (listFace dY) (IsCrossed V y)) →
      (f₁ a :: v).getLast? = some (f₁ b) →
      ∃ l, (a :: l).IsChain (fun u z => listFace d₁ u u z) ∧ (a :: l).getLast? = some b ∧
        ∃ n, MovesWithin (offFaces (listFace dY) (IsCrossed V y)) n
          (walkImage f₁ π₁ (a :: l)) (f₁ a :: v)) ∧
    ∀ z : Fin (dY.1 + 1), (z : ℕ) ∈ dY.2.flatten →
      ∃ (a : Fin (d₁.1 + 1)) (v : List (Fin (dY.1 + 1))), (a : ℕ) ∈ d₁.2.flatten ∧
        (f₁ a :: v).IsChain (FlatStep (listFace dY) (IsCrossed V y)) ∧
        (f₁ a :: v).getLast? = some z := by
  refine ⟨fun a l hc hla ⟨n, hn⟩ => ?_, hU.exists_flat_lift hY hy hmark hG hfill,
    hU.exists_flat_reach hmark hG⟩
  obtain ⟨m, hm⟩ := hU.null_of_image a l (hc.imp fun _ _ e => .inl e) hla
    ⟨f₁ a, hU.isWalkMap.head?_walkImage a l, n, hn.imp fun _ _ _ e => e.1⟩
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  let e : tetrahedraSpace d ≃ₜ X :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun u => (⟨P u.1, hp.image_eq ▸ mem_image_of_mem P u.2⟩ : X))
        ⟨fun u v h => Subtype.ext (hp.injOn u.2 v.2 (congrArg Subtype.val h)), fun z => by
          obtain ⟨u, hu, e⟩ : (z : EuclideanSpace ℝ (Fin 3)) ∈ P '' tetrahedraSpace d := by
            rw [hp.image_eq]; exact z.2
          exact ⟨⟨u, hu⟩, Subtype.ext e⟩⟩)
      ((P.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  exact hU.isNullPath_of_twinFace hp.isList (hp.isManifold.of_homeomorph e.symm) hc hla ⟨m, hm⟩

end LowDimensionalTopology.Tower
