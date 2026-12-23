/-
The flat maps of births and deaths with their shapes.
-/
import Canon.FoamCategories.Ball.Proofs.PowerNormal
import Canon.Lemmas.FloerLinks.MorseFlat.BirthSheet

/-!
# Caps

The flat maps of a diamond born or dead in a disc that a diagram does not meet are tangle maps
with the power of their degree, and their pieces are, fixing the rim, the caps over the diamond.

## Main results

* `FloerLinks.EventValues.exists_isFlatMap_birthCap`, `exists_isFlatMap_deathCap`: **the maps
  and the shapes of their pieces.**
-/

noncomputable section

open GlFoam FoamCat FoamCat.DrawnCurves FoamCat.RoundCircle Set FloerLinks.MorseFlat

namespace FloerLinks.EventValues

open FlatMap

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {c : ℝ × ℝ} {l R : ℝ} {D : GlFoam.DrawnDiagram} {ccw : Bool} {N : ℕ}

/-- In a disc that the diagram misses nothing lies beside a smaller one. -/
theorem discSupport_inter_rimPoints (hempty : ∀ e, Disjoint (segment ℝ (D.tail e) (D.head e))
    (roundDisc c R)) (E : GlFoam.DrawnDiagram) (U₀ : Set (ℝ × ℝ)) :
    discSupport E (roundDisc c R) ∩ rimPoints D U₀ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun q ⟨hq, hrim⟩ => ?_
  obtain ⟨x, ⟨e, he, rfl⟩, hqx⟩ := mem_iUnion₂.1 hq
  have hD : q ∈ diagramSupport D := closure_minimal sdiff_subset (isClosed_iUnion_of_finite
    fun e => by
      rw [← convexHull_pair]
      exact ((finite_singleton _).insert _).isClosed_convexHull (𝕜 := ℝ)) hrim
  obtain ⟨f, hf⟩ := mem_iUnion.1 hD
  exact disjoint_left.1 (hempty f) hf
    ((strictConvex_roundDisc c R).convex.segment_subset he.1 he.2 hqx)

/-- A piece that is a disc is one of discs. -/
theorem isDiscs_of_isDisc {U : Set (ℝ × ℝ)} {T : LocalTerm N} {E E' : GlFoam.DrawnDiagram} {d : ℤ}
    {F : GradedChainMap N E E' d} (h : IsFlatMap U T F) (hdisc : IsPreconnected T.support ∧
      Nonempty (T.support ≃ₜ Metric.closedBall (0 : ℝ × ℝ) 1)) : T.IsDiscs False := by
  obtain ⟨m, -, -, -, hcoeff, hdots, -⟩ := h
  refine ⟨hcoeff, hdots, fun x hx => ⟨?_, fun h => h.elim⟩⟩
  rw [hdisc.1.connectedComponentIn hx]
  exact hdisc.2

variable (hN : 2 ≤ N) (hl : 0 < l) (hlR : l < R) (hD : MissesDisc D (roundDisc c l))
  (hempty : ∀ e, Disjoint (segment ℝ (D.tail e) (D.head e)) (roundDisc c R))
  (hfit : FitsDisc D (roundDisc c R) D.numCrossings) (hu : D.IsUncoloured)

include hN hl hlR hempty hfit hu

/-- **The map of a birth and the shape of its piece.** -/
theorem exists_isFlatMap_birthCap :
    ∃ (s : ℝ) (T T₀ : LocalTerm N)
      (F : GradedChainMap N D (addDiamond c l D ccw hl hD) ((1 - (N : ℤ)) * 1)) (φ ψ : _),
      0 < s ∧ s < 1 / 8 ∧ IsFlatMap (roundDisc c R) T F ∧
      TangleMaps.IsTangleMap (roundDisc c R) D.numCrossings F ∧ LocalMaps.IsPowerNormal 1 F ∧
      T₀.support = birthPiece c l s ∧
      IsRelHomeomorph (pieceRim (rimPoints D (roundDisc c R))) T.support T₀.support φ ψ := by
  rw [mul_one]
  obtain ⟨r, hlr, hsub, hDr⟩ := exists_missesDisc_between hl hlR hempty hfit
  obtain ⟨s, T₀, F, hs, hs8, hF, -, hsupp, hlevel⟩ :=
    exists_isFlatMap_birth (N := N) (ccw := ccw) hl hlr hD hDr hu
  set h := isFlatStep_addDiamond (ccw := ccw) hl hlr hD hDr hu
  have hA := agreeOutside_addDiamond_of_fitsDisc (ccw := ccw) hl hlR hD hempty hfit hu
  have hd := degree_birth (N := N) fun j => edgeFlow_diamond_eq_zero hl hlr hDr ccw j
  obtain ⟨T, G, hG, hGF, φ, ψ, hφ⟩ :=
    IsFlatStep.IsLevelMap.exists_enlarge h hA hsub hlevel hd
  rw [discSupport_inter_rimPoints hempty, empty_prod, union_empty] at hφ
  obtain ⟨p, hp, hroot, -⟩ := LocalMaps.isPowerNormal_of_isFlatMap hN one_ne_zero (mul_one _).symm
    hF (isDiscs_of_isDisc hF (hsupp ▸ isDisc_birthPiece hl hs hs8))
    (.inl (isMoveShape_zero hDr.1))
  exact ⟨s, T, T₀, G, φ, ψ, hs, hs8, hG.isMap,
    (h.enlarge hA hsub).isTangleMap hd hG.isMap hG.component_eq,
    ⟨p, hp, fun hD a => by rw [hGF]; exact hroot hD a, fun h => absurd h one_ne_zero⟩, hsupp, hφ⟩

/-- **The map of a death and the shape of its piece.** -/
theorem exists_isFlatMap_deathCap :
    ∃ (s : ℝ) (T T₀ : LocalTerm N)
      (F : GradedChainMap N (addDiamond c l D ccw hl hD) D ((1 - (N : ℤ)) * 1)) (φ ψ : _),
      0 < s ∧ s < 1 / 8 ∧ IsFlatMap (roundDisc c R) T F ∧
      TangleMaps.IsTangleMap (roundDisc c R) D.numCrossings F ∧ LocalMaps.IsPowerNormal 1 F ∧
      T₀.support = deathPiece c l s ∧
      IsRelHomeomorph (pieceRim (rimPoints (addDiamond c l D ccw hl hD) (roundDisc c R))) T.support
        T₀.support φ ψ := by
  rw [mul_one]
  obtain ⟨r, hlr, hsub, hDr⟩ := exists_missesDisc_between hl hlR hempty hfit
  obtain ⟨s, T₀, F, hs, hs8, hF, -, hsupp, hlevel⟩ :=
    exists_isFlatMap_death (N := N) (ccw := ccw) hl hlr hD hDr hu
  set h := isFlatStep_removeDiamond (ccw := ccw) hl hlr hD hDr hu
  have hA := (agreeOutside_addDiamond_of_fitsDisc (ccw := ccw) hl hlR hD hempty hfit hu).symm
  have hflow : ∀ j, edgeFlow (addDiamond c l D ccw hl hD) (diamondPolygon c l (!ccw) j)
      (diamondPolygon c l (!ccw) (j + 1)) = -1 := fun j => by
    have e := h.step (diamondPolygon c l (!ccw) j) (diamondPolygon c l (!ccw) (j + 1))
    rw [polygonTurns_side hl, edgeFlow_diamond_eq_zero hl hlr hDr] at e
    linarith
  have hd := degree_death (N := N) hflow
  obtain ⟨T, G, hG, hGF, φ, ψ, hφ⟩ :=
    IsFlatStep.IsLevelMap.exists_enlarge h hA hsub hlevel hd
  rw [rimPoints_congr h.agree, discSupport_inter_rimPoints hempty, empty_prod, union_empty] at hφ
  obtain ⟨p, hp, hroot, -⟩ := LocalMaps.isPowerNormal_of_isFlatMap hN one_ne_zero (mul_one _).symm
    hF (isDiscs_of_isDisc hF (hsupp ▸ isDisc_deathPiece hl hs hs8))
    (.inr (isMoveShape_zero hDr.1))
  exact ⟨s, T, T₀, G, φ, ψ, hs, hs8, hG.isMap,
    (h.enlarge hA hsub).isTangleMap hd hG.isMap hG.component_eq,
    ⟨p, hp, fun hD a => by rw [hGF]; exact hroot hD a, fun h => absurd h one_ne_zero⟩, hsupp, hφ⟩

end FloerLinks.EventValues

end
