/-
The ordered heights of a based cobordism and the steps between them.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.OrderedHeights.Birth
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.OrderedHeights.Normalised
import Canon.Lemmas.HandleCalculus.Proofs.Ends.OrderedSteps.AlongPaths

/-!
# Ordered heights and their steps

Every based cobordism has an ordered height, and two of them are joined by paths of ordered
heights and births between ordered heights, as two ordered tame Morse functions on the interior
are joined by such steps.

## Main results

* `FloerAnalysis.Piece.exists_isOrdered`: ordered heights exist;
* `FloerAnalysis.Piece.eqvGen_isOrderedStep`: they are joined by steps.
-/

noncomputable section

open Set Filter Function Topology HandleCalculus
open scoped Manifold ContDiff

namespace FloerAnalysis

namespace Piece

variable {X X' : BasedThreeManifold} {W : BasedCobordism X X'}

/-- Ordered heights are joined by steps, as the ordered functions on the interior are. -/
theorem eqvGen_isOrderedStep_of_interior {U : Type} [TopologicalSpace U] [T2Space U]
    [SigmaCompactSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
    [Nonempty X.toClosedOrientedManifold.carrier] [Nonempty X'.toClosedOrientedManifold.carrier]
    {ι : U → W.bordism.carrier} {E : Ends 4 U} {f₀ : W.bordism.carrier → ℝ}
    (hM : BordismB.IsInteriorModel W.bordism ι E f₀)
    {g g' : W.bordism.carrier → ℝ} (hg : IsOrdered ⟨W, g⟩) (hg' : IsOrdered ⟨W, g'⟩) :
    Relation.EqvGen (IsOrderedStep W) g g' := by
  obtain ⟨k, hk, hgk⟩ := exists_isModelOf_normalised hM hg
  obtain ⟨k', hk', hgk'⟩ := exists_isModelOf_normalised hM hg'
  refine .trans _ _ _ hgk (.trans _ _ _ ?_ (.symm _ _ hgk'))
  suffices key : ∀ {h h' : U → ℝ}, Relation.EqvGen E.IsOrderedStep h h' →
      (E.IsOrdered h ↔ E.IsOrdered h') ∧
        ∀ {k k'}, IsModelOf W ι E f₀ h k → IsModelOf W ι E f₀ h' k' →
          Relation.EqvGen (IsOrderedStep W) k k' from
    (key (hk.1.eqvGen_isOrderedStep hk'.1)).2 hk hk'
  intro h h' hstep
  induction hstep with
  | rel h h' hs =>
    rcases hs with ⟨H, hH, ho, rfl, rfl⟩ | ⟨h1, h2, j, a, c, ψ, hb⟩
    · exact ⟨⟨fun _ => ho 1 (right_mem_Icc.2 zero_le_one),
        fun _ => ho 0 (left_mem_Icc.2 zero_le_one)⟩, fun hk hk' => eqvGen_of_path hM hH ho hk hk'⟩
    · exact ⟨⟨fun _ => h2, fun _ => h1⟩, fun hk hk' => eqvGen_of_birth hM h1 h2 hb hk hk'⟩
  | refl h => exact ⟨Iff.rfl, fun hk hk' => hk.isOrderedStep hM hk'⟩
  | symm h h' _ ih => exact ⟨ih.1.symm, fun hk hk' => .symm _ _ (ih.2 hk' hk)⟩
  | trans h₁ h₂ h₃ _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.trans ih₂.1, fun hk hk' => ?_⟩
    obtain ⟨k₂, hk₂⟩ := exists_isModelOf (W := W) (ι := ι) (f₀ := f₀) (ih₁.1.1 hk.1)
    exact .trans _ _ _ (ih₁.2 hk hk₂) (ih₂.2 hk₂ hk')

/-- **Ordered heights exist.** -/
theorem exists_isOrdered (W : BasedCobordism X X') : ∃ g, IsOrdered ⟨W, g⟩ := by
  have : Nonempty X.toClosedOrientedManifold.carrier := ⟨X.basepoint⟩
  have : Nonempty X'.toClosedOrientedManifold.carrier := ⟨X'.basepoint⟩
  obtain ⟨U, _, _, _, _, _, ι, E, f₀, hM⟩ := W.bordism.exists_isInteriorModel
  obtain ⟨f, δ, hf, -, -⟩ := BordismB.exists_isCollaredHeight (W := W.bordism)
  have ht := (BordismB.isEndFunction_of_isAdapted hf).isTame hM (c := 0) one_pos
  simp only [sub_zero, div_one] at ht
  obtain ⟨h, -, -, -, -, -, -, hh, -⟩ := Ends.IsMorse.exists_isRearrangement
    (⟨BordismB.isMorseFunction_endCoord_comp hM.isLocalDiffeomorph hf, ht⟩ :
      E.IsMorse fun u => endCoord (f (ι u)))
  obtain ⟨g, hg⟩ := exists_isModelOf (W := W) (ι := ι) (f₀ := f₀) hh
  exact ⟨g, hg.isOrdered hM⟩

/-- **Steps.**  Any two ordered heights of a based cobordism are joined by paths of ordered
heights and births between ordered heights. -/
theorem eqvGen_isOrderedStep {f g : W.bordism.carrier → ℝ} (hf : IsOrdered ⟨W, f⟩)
    (hg : IsOrdered ⟨W, g⟩) : Relation.EqvGen (IsOrderedStep W) f g := by
  have : Nonempty X.toClosedOrientedManifold.carrier := ⟨X.basepoint⟩
  have : Nonempty X'.toClosedOrientedManifold.carrier := ⟨X'.basepoint⟩
  obtain ⟨U, _, _, _, _, _, ι, E, f₀, hM⟩ := W.bordism.exists_isInteriorModel
  exact eqvGen_isOrderedStep_of_interior hM hf hg

end Piece

end FloerAnalysis

end
