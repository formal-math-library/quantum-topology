/-
States joined by the map of two cuts that agree off one piece.
-/
import Canon.Bridge.Proofs.LevineZemke.CutNatural

/-!
# States along maps of cuts

The map of two cuts given by a map over one piece is the identity at the crossings of the other
pieces, so it joins only labelled states that smooth these crossings in the same way.

## Main results

* `Canon.BarNatan.Cut.exists_of_formalChains_map_ne_zero`.
-/

noncomputable section

open CategoryTheory Sum Function

namespace Canon.BarNatan.Cut

open UnorientedVirtualTangleDiagram LinkHomology
open VirtualTangleDiagram (castState ofLinkDiagram)

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}
  {D D' : LinkDiagram} (c : Cut A T (ofLinkDiagram D)) (c' : Cut A T' (ofLinkDiagram D'))
  (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar) {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {i₀ : Fin d} (hsame : ∀ i, i ≠ i₀ → T i = T' i)

/-- The map of two cuts given by a map in one piece has values only between states that agree at the
crossings of the other pieces. -/
theorem crossing_mem_iff_of_entryValue_ne_zero
    (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)) {r : ℤ}
    {S : (ofLinkDiagram D).Layer r} {S' : (ofLinkDiagram D').Layer r}
    {x : D.Circle (layerState S) → KhovanovLabel} {y : D'.Circle (layerState S') → KhovanovLabel}
    (h : entryValue (hD := hD) (hD' := hD')
      (chainEntry ℤ hD hD' (c.map c' hD hD' (slotFamily i₀ E)) r S S') x y ≠ 0) {i : Fin d}
    (hi : i ≠ i₀) (a : Fin (T i).numCrossings) :
    c.crossing ⟨i, a⟩ ∈ S.1 ↔
      c'.crossing ⟨i, finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings)
        (hsame i hi)) a⟩ ∈ S'.1 := by
  obtain ⟨X, rfl⟩ := (c.layerEquiv (R := ℤ) hT r).surjective S
  obtain ⟨Y, rfl⟩ := (c'.layerEquiv (R := ℤ) hT' r).surjective S'
  refine c.crossing_mem_state.trans (Iff.trans ?_ c'.crossing_mem_state.symm)
  suffices hs : summandState (Y.1 i) = castState (hsame i hi) (summandState (X.1 i)) by
    rw [hs, castState]
    exact (Finset.mem_map' _).symm
  by_contra hne
  refine h ?_
  -- the entry at the piece vanishes, so the filled one does
  have h0 : (HomologicalComplex.homEntry (slotFamily i₀ E i) (X.1 i) (Y.1 i)).1 = 0 := by
    rw [slotFamily_of_ne hi, sameMap, dif_pos (hsame i hi)]
    exact congrArg Subtype.val
      ((VirtualTangleDiagram.homEntry_eqToHom (hsame i hi) (hT i) (hT' i) _ _ _).1 hne)
  obtain ⟨m, hm⟩ := c.exists_map_entry c' hD hD' (slotFamily i₀ E) r X Y
  refine ((congrArg (fun F => entryValue (hD := hD) (hD' := hD') F x y) hm).trans
    (entryValue_smul (hD := hD) (hD' := hD') _ _ x y)).trans (mul_eq_zero_of_right _ ?_)
  refine (labelValue_relabel (c.circleEquiv hT hD fun i => summandState (X.1 i))
    (c.matching_eq hT hD _) (c'.circleEquiv hT' hD' fun i => summandState (Y.1 i))
    (c'.matching_eq hT' hD' _) (A.fillLocal (localRelations ℤ) fun i =>
      (HomologicalComplex.homEntry (slotFamily i₀ E i) (X.1 i) (Y.1 i)).1) _ _).trans ?_
  exact (congrArg (labelValue _ _) ((A.fillLocal (localRelations ℤ)).map_coord_zero i h0)).trans
    (map_zero _)

/-- **The map of two cuts given by a map in one piece** joins only labelled states that agree at the
crossings of the other pieces. -/
theorem exists_of_formalChains_map_ne_zero {R : Type*} [CommRing R]
    (E : (T i₀).bracket ℤ (hT i₀) ⟶ (T' i₀).bracket ℤ (hT' i₀)) {v : Chains R D}
    {g' : KhovanovGenerator D'.toUnorientedDiagram}
    (h : formalChains R (hD := hD) (hD' := hD') (c.map c' hD hD' (slotFamily i₀ E)) v g' ≠ 0) :
    ∃ g, v g ≠ 0 ∧ ∀ i (hi : i ≠ i₀) (a : Fin (T i).numCrossings),
      c.crossing ⟨i, a⟩ ∈ g.state ↔
        c'.crossing ⟨i, finCongr (congrArg (fun P : VirtualTangleDiagram (k i) => P.numCrossings)
          (hsame i hi)) a⟩ ∈ g'.state := by
  set φ := c.map c' hD hD' (slotFamily i₀ E)
  obtain ⟨g, -, hg⟩ : ∃ g ∈ Finset.univ, (familyCoeff (chainFamily φ) g g' : R) * v g ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨g, right_ne_zero_of_mul hg, fun i hi a => ?_⟩
  have hc : familyCoeff (chainFamily φ) g g' ≠ 0 := fun e => left_ne_zero_of_mul hg (by
    rw [e, Int.cast_zero])
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  have hh : ((B.card : ℤ) - D.numNegative) = (B'.card : ℤ) - D'.numNegative := by
    by_contra hh
    exact hc (familyCoeff_eq_zero _ (chainFamily_of_ne φ hh))
  let i' : (ofLinkDiagram D).Layer ((B.card : ℤ) - D.numNegative) := ⟨B, rfl⟩
  let j' : (ofLinkDiagram D').Layer ((B.card : ℤ) - D.numNegative) := ⟨B', hh.symm⟩
  refine c.crossing_mem_iff_of_entryValue_ne_zero c' hT hT' (hD := hD) (hD' := hD') hsame E
    (S := i') (S' := j') (x := x) (y := y) (fun h0 => hc ?_) hi a
  refine (familyCoeff_layer _ i' j' x y).trans (mul_eq_zero_of_right _ ?_)
  rw [chainFamily_self]
  exact h0

end Canon.BarNatan.Cut

end
