/-
The laws of walls that are not drawn.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Extend
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Mixed
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.UndrawnChange

/-!
# The laws of walls that are not drawn

Deleting a wall that is not essential, or replacing a slab between two such walls by a third one,
does not change the map of the mixed bordism of an allowed cobordism.  An extension by zero of a
theory with these laws on the allowed labels has them on all labels.

## Main results

* `FieldTheoryResults.RTDefect.mixedMap_eq_of_isWallDeletion`,
  `FieldTheoryResults.RTDefect.mixedMap_eq_of_isSlabReplacement`: the maps agree.
* `FieldTheoryResults.RTDefect.TheoryOn.isInvisibleWall_extend`,
  `FieldTheoryResults.RTDefect.TheoryOn.isWallFusion_extend`: the laws of an extension by zero.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory TensorCat BordismB
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Labels

variable {D : DefectData.{w} 3} {Q : (Σ i, D.Label i) → Prop} {S S' : DefectSurface D}
  {M M' : DefectCobordism S S'} {x y z : D.Label 2} {r q : D.Label 3} {χ : ℤ}

/-- Bordisms with the same values of `Q` on all strata use only its labels together. -/
theorem usesOnly_iff_of_isSameUnder {W W' P P' : DefectBordism S.shape S'.shape} {b : Prop}
    (hW : W.Equivalent P) (hW' : W'.Equivalent P') (h : IsSameUnder Q b P P') :
    UsesOnly Q W.complex ↔ UsesOnly Q W'.complex := by
  obtain ⟨e, -, -⟩ := DefectBordism.equivalent_iff_isoRelEnds.1 hW
  obtain ⟨e', -, -⟩ := DefectBordism.equivalent_iff_isoRelEnds.1 hW'
  refine (usesOnly_iso_iff e).trans (Iff.trans ?_ (usesOnly_iso_iff e').symm)
  have key : ∀ s, (∀ l, P.complex.label s = some l → Q l) ↔
      ∀ l, P'.complex.label s = some l → Q l := fun s => by
    have hs := h.map_label s
    generalize P.complex.label s = a, P'.complex.label s = a' at hs ⊢
    cases a <;> cases a' <;> simp_all
  exact forall_congr' key

/-- Deleting a wall with a label in `Q` between regions with one keeps the labels in `Q`. -/
theorem usesOnly_iff_of_isWallDeletion (hx : Q ⟨2, x⟩) (hr : Q ⟨3, r⟩)
    (hd : IsWallDeletion M.shape M'.shape x r) :
    UsesOnly Q M.shape.complex ↔ UsesOnly Q M'.shape.complex := by
  obtain ⟨P, P', hP, hP', hs⟩ :=
    exists_isSameUnder_of_isWallDeletion Q (propext ⟨fun _ => hr, fun _ => hx⟩) hd
  exact usesOnly_iff_of_isSameUnder hP hP' hs

/-- Replacing a slab keeps the labels in `Q` when all the labels exchanged lie in it. -/
theorem usesOnly_iff_of_isSlabReplacement (hx : Q ⟨2, x⟩) (hy : Q ⟨2, y⟩) (hz : Q ⟨2, z⟩)
    (hr : Q ⟨3, r⟩) (hq : Q ⟨3, q⟩) (hd : IsSlabReplacement M.shape M'.shape x y z r q χ) :
    UsesOnly Q M.shape.complex ↔ UsesOnly Q M'.shape.complex := by
  obtain ⟨P, P', hP, hP', hs⟩ := exists_isSameUnder_of_isSlabReplacement Q
    (propext ⟨fun _ => hr, fun _ => hx⟩) (propext ⟨fun _ => hr, fun _ => hy⟩)
    (propext ⟨fun _ => hr, fun _ => hz⟩) (propext ⟨fun _ => hr, fun _ => hq⟩) hd
  exact usesOnly_iff_of_isSameUnder hP hP' hs

end Labels

section Extend

variable {k : Type v} [Field k] {D : DefectData.{u} 3} {Q : (Σ i, D.Label i) → Prop}
  (Z : TheoryOn k D Q)

/-- **An invisible wall of the extension**: deleting a wall with a label in `Q` does not change
the maps of the extension when it changes none on the labels in `Q`. -/
theorem TheoryOn.isInvisibleWall_extend {x : D.Label 2} {r : D.Label 3}
    (hadj : D.adjacency 2 x 1 = StratifiedComplex.Class.mk (twoPointSphere r r))
    (hx : Q ⟨2, x⟩) (hr : Q ⟨3, r⟩)
    (h : ∀ {S T : DefectSurface D} (hS : UsesOnly Q S.shape.complex)
      (hT : UsesOnly Q T.shape.complex) (M M' : DefectCobordism S T)
      (hM : UsesOnly Q M.shape.complex) (hM' : UsesOnly Q M'.shape.complex),
      IsWallDeletion M.shape M'.shape x r → M.weight = M'.weight →
        Z.map hS hT M hM = Z.map hS hT M' hM') :
    IsInvisibleWall Z.extend r x := by
  refine ⟨hadj, fun S T M M' hd hw => ?_⟩
  have hiff := usesOnly_iff_of_isWallDeletion hx hr hd
  by_cases hM : UsesOnly Q M.shape.complex
  · obtain ⟨hS, hT⟩ := usesOnly_ends M.shape.hasEnds hM
    show Z.extendMap M = Z.extendMap M'
    rw [Z.extendMap_eq hM hS hT, Z.extendMap_eq (hiff.1 hM) hS hT,
      h hS hT M M' hM (hiff.1 hM) hd hw]
  · show Z.extendMap M = Z.extendMap M'
    rw [Z.extendMap_eq_zero hM, Z.extendMap_eq_zero fun hM' => hM (hiff.2 hM')]

/-- **A fusion with factor one in the extension**: replacing a slab does not change the maps of
the extension when it changes none on the labels in `Q`. -/
theorem TheoryOn.isWallFusion_extend {x y z : D.Label 2} {r q : D.Label 3}
    (hs : LeadsBetween x r q ∧ LeadsBetween y q r ∧ LeadsBetween z r r) (hx : Q ⟨2, x⟩)
    (hy : Q ⟨2, y⟩) (hz : Q ⟨2, z⟩) (hr : Q ⟨3, r⟩) (hq : Q ⟨3, q⟩)
    (h : ∀ {S T : DefectSurface D} (hS : UsesOnly Q S.shape.complex)
      (hT : UsesOnly Q T.shape.complex) (M M' : DefectCobordism S T) (χ : ℤ)
      (hM : UsesOnly Q M.shape.complex) (hM' : UsesOnly Q M'.shape.complex),
      IsSlabReplacement M.shape M'.shape x y z r q χ → M.weight = M'.weight →
        Z.map hS hT M hM = Z.map hS hT M' hM') :
    DefectTQFT.RTDefect.IsWallFusion Z.extend r x y z q (1 : k) := by
  refine ⟨⟨hs, one_ne_zero' k⟩, fun S T M M' χ hd hw => ?_⟩
  have hiff := usesOnly_iff_of_isSlabReplacement hx hy hz hr hq hd
  rw [one_zpow, one_smul]
  show Z.extendMap M' = Z.extendMap M
  by_cases hM : UsesOnly Q M.shape.complex
  · obtain ⟨hS, hT⟩ := usesOnly_ends M.shape.hasEnds hM
    rw [Z.extendMap_eq hM hS hT, Z.extendMap_eq (hiff.1 hM) hS hT,
      h hS hT M M' χ hM (hiff.1 hM) hd hw]
  · rw [Z.extendMap_eq_zero hM, Z.extendMap_eq_zero fun hM' => hM (hiff.2 hM')]

end Extend

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S S' : DefectSurface (rtDefectData P E)}
  {D : ι → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)}

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **Allowed cobordisms that differ only in walls which are not essential have one map.** -/
theorem mixedMap_eq_of_isUndrawnChange (h : ∀ r, IsWallValue (Z r) (val r)) (κ : k)
    (u : EmptyUnits val hne) (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (hS' : UsesOnly (allowedLabels P E) S'.shape.complex) {M M' : DefectCobordism S S'}
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM' : UsesOnly (allowedLabels P E) M'.shape.complex) (hw : M.weight = M'.weight)
    {U : Set ((rtDefectData P E).Label 2)} (hU : ∀ y ∈ U, ¬ IsEssentialWall P y)
    {g g' : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier}
    (hg : IsUndrawnChange (labelClass hθ P E) U g g') :
    mixedMap κ u (defectMixedBordism hθ hS hS' M hM) =
      mixedMap κ u (defectMixedBordism hθ hS hS' M' hM') := by
  refine mixedMap_congr h κ u _ _ g hg.isOrientedRelEnds (fun x => ?_) (fun r _ => ?_) hw
  · refine (congrArg (cobordismClass hθ hM') (hg.endCollapse_eq x)).trans ?_
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1
      (mem_faces.1 ((bordismSpace M).symm (endCollapse M.toBordismB x)).2.2.2.1)
    obtain ⟨l', hl'⟩ := Option.isSome_iff_exists.1
      (mem_faces.1 ((bordismSpace M').symm (g' (endCollapse M.toBordismB x))).2.2.2.1)
    have e := hg.map_labelAt (endCollapse M.toBordismB x)
    rw [labelAt, labelAt, hl, hl', Option.map_some, Option.map_some,
      labelClass_labelAt_cobordism hθ hM' hl', labelClass_labelAt_cobordism hθ hM hl] at e
    exact Option.some_injective _ (Option.some_injective _ e)
  · exact hg.isCarried_roomPattern (hasTwoSidedWalls_rtDefectData P E)
      (hasNoLowerStrata_of_usesOnly hM) (hasNoLowerStrata_of_usesOnly hM') _
      fun y hy => classColour_eq_none hθ (hU y hy)

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **Deleting a wall that is not drawn keeps the map.** -/
theorem mixedMap_eq_of_isWallDeletion (h : ∀ r, IsWallValue (Z r) (val r)) (κ : k)
    (u : EmptyUnits val hne) (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (hS' : UsesOnly (allowedLabels P E) S'.shape.complex) {M M' : DefectCobordism S S'}
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM' : UsesOnly (allowedLabels P E) M'.shape.complex) (hw : M.weight = M'.weight) {i : ι}
    {X : SurfaceLabel (P i i)} (hX : ¬ IsEssentialWall P ⟨i, i, X⟩)
    (hd : IsWallDeletion M.shape M'.shape ⟨i, i, X⟩ (bulkLabel P E i)) :
    mixedMap κ u (defectMixedBordism hθ hS hS' M hM) =
      mixedMap κ u (defectMixedBordism hθ hS hS' M' hM') := by
  obtain ⟨g, g', hg⟩ := exists_isUndrawnChange_of_isWallDeletion
    (hasTwoSidedWalls_rtDefectData P E) (hasNoLowerStrata_of_usesOnly hM)
    (hasNoLowerStrata_of_usesOnly hM') (labelClass hθ P E) (by rfl) hd
  exact mixedMap_eq_of_isUndrawnChange hθ h κ u hS hS' hM hM' hw
    (fun y hy => Set.mem_singleton_iff.1 hy ▸ hX) hg

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **Fusing undrawn walls between equivalent regions keeps the map.** -/
theorem mixedMap_eq_of_isSlabReplacement (h : ∀ r, IsWallValue (Z r) (val r)) (κ : k)
    (u : EmptyUnits val hne) (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (hS' : UsesOnly (allowedLabels P E) S'.shape.complex) {M M' : DefectCobordism S S'}
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM' : UsesOnly (allowedLabels P E) M'.shape.complex) (hw : M.weight = M'.weight) {i j : ι}
    (hij : IsRibbonEquivalent k (θ i) (θ j)) {X : SurfaceLabel (P i j)}
    {Y : SurfaceLabel (P j i)} {W : SurfaceLabel (P i i)}
    (hX : ¬ IsEssentialWall P ⟨i, j, X⟩) (hY : ¬ IsEssentialWall P ⟨j, i, Y⟩)
    (hW : ¬ IsEssentialWall P ⟨i, i, W⟩) {χ : ℤ}
    (hd : IsSlabReplacement M.shape M'.shape ⟨i, j, X⟩ ⟨j, i, Y⟩ ⟨i, i, W⟩ (bulkLabel P E i)
      (bulkLabel P E j) χ) :
    mixedMap κ u (defectMixedBordism hθ hS hS' M hM) =
      mixedMap κ u (defectMixedBordism hθ hS hS' M' hM') := by
  obtain ⟨g, g', hg⟩ := exists_isUndrawnChange_of_isSlabReplacement
    (hasTwoSidedWalls_rtDefectData P E) (hasNoLowerStrata_of_usesOnly hM)
    (hasNoLowerStrata_of_usesOnly hM') (labelClass hθ P E) (by rfl)
    (congrArg some ((classRep_eq_iff hθ).2 hij.symm)) (by rfl)
    (congrArg some ((classRep_eq_iff hθ).2 hij.symm)) hd
  refine mixedMap_eq_of_isUndrawnChange hθ h κ u hS hS' hM hM' hw (fun y hy => ?_) hg
  obtain rfl | rfl | rfl : y = _ ∨ y = _ ∨ y = _ := hy
  exacts [hX, hY, hW]

end FieldTheoryResults.RTDefect

end
