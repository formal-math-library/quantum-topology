/-
The maps of composites of allowed defect cobordisms.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Mixed
import Canon.DefectTQFT.RTDefect.Proofs.Realisation.CompositePattern

/-!
# Composites of allowed cobordisms

The map of an allowed composite is the composite of the maps: seen on the glued manifold through
one homeomorphism, the classes and the walls of every class of the composite hold those of the two
factors.

## Main definitions and results

* `FieldTheoryResults.RTDefect.mixedMap_isGluing`: composites go to composites.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe v

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- Points of allowed cobordisms with one label have one class. -/
theorem cobordismClass_eq_of_labelAt {A A' B B' : DefectSurface (rtDefectData P E)}
    {X : DefectCobordism A A'} {M : DefectCobordism B B'}
    (hX : UsesOnly (allowedLabels P E) X.shape.complex)
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    {a : X.toExtendedBordismB.toBordismB.carrier} {b : M.toExtendedBordismB.toBordismB.carrier}
    (h : X.shape.complex.labelAt ((bordismSpace X).symm a) =
      M.shape.complex.labelAt ((bordismSpace M).symm b)) :
    cobordismClass hθ hX a = cobordismClass hθ hM b := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((bordismSpace M).symm b).2.2.2.1)
  exact Option.some_injective _ ((labelClass_labelAt_cobordism hθ hX (h.trans hl)).symm.trans
    (labelClass_labelAt_cobordism hθ hM hl))

variable {D : ι → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} {S T U : DefectSurface (rtDefectData P E)}

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **Composites of allowed cobordisms go to composites.** -/
theorem mixedMap_isGluing (h : ∀ r, IsWallValue (Z r) (val r)) {κ : k} (hκ : κ ≠ 0)
    (hw : IsWeightFactor val hne κ) (u : EmptyUnits val hne)
    (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (hT : UsesOnly (allowedLabels P E) T.shape.complex)
    (hU : UsesOnly (allowedLabels P E) U.shape.complex)
    {M : DefectCobordism S T} {M' : DefectCobordism T U} {X : DefectCobordism S U}
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM' : UsesOnly (allowedLabels P E) M'.shape.complex)
    (hX : UsesOnly (allowedLabels P E) X.shape.complex)
    (hg : DefectCobordism.IsGluing M M' X) :
    mixedMap κ u (defectMixedBordism hθ hS hU X hX) =
      mixedMap κ u (defectMixedBordism hθ hS hT M hM) ≫
        mixedMap κ u (defectMixedBordism hθ hT hU M' hM') := by
  obtain ⟨⟨j₁, j₂, hgl⟩, hi⟩ := hg
  obtain ⟨e, h₀, g, hm⟩ := exists_isCompositeModel hgl.1 hi
  have hD := hasTwoSidedWalls_rtDefectData P E
  have hXl := hasNoLowerStrata_of_usesOnly hX
  -- the composite seen on the glued manifold
  let N : MixedBordism (defectMixedSurface hθ hS) (defectMixedSurface hθ hU) :=
    { bordism := X.toExtendedBordismB
      cls := (defectMixedBordism hθ hS hU X hX).cls.comap ⟨g, g.continuous⟩
      apply_inEnd := fun x => (congrArg (defectMixedBordism hθ hS hU X hX).cls
        (hm.isOrientedRelEnds.apply_inEnd x)).trans
          ((defectMixedBordism hθ hS hU X hX).apply_inEnd x)
      apply_outEnd := fun x => (congrArg (defectMixedBordism hθ hS hU X hX).cls
        (hm.isOrientedRelEnds.apply_outEnd x)).trans
          ((defectMixedBordism hθ hS hU X hX).apply_outEnd x)
      pattern := fun r => pullPattern g (roomPattern X (classColour hθ P E r))
      isWallBordism := fun r => hm.isWallBordism_pullPattern hD hXl }
  have hN : mixedMap κ u N = mixedMap κ u (defectMixedBordism hθ hS hU X hX) :=
    mixedMap_congr h κ u N _ g hm.isOrientedRelEnds (fun _ => rfl)
      (fun r _ => isCarried_pullPattern g _) rfl
  rw [← hN]
  exact mixedMap_comp h hκ hw u (defectMixedBordism hθ hS hT M hM)
    (defectMixedBordism hθ hT hU M' hM') N hgl
    (fun x => cobordismClass_eq_of_labelAt hθ hX hM (hm.labelAt_left x))
    (fun x => cobordismClass_eq_of_labelAt hθ hX hM' (hm.labelAt_right x))
    (fun r _ => hm.isCarried_left hD (hasNoLowerStrata_of_usesOnly hM) hXl)
    (fun r _ => hm.isCarried_right hD (hasNoLowerStrata_of_usesOnly hM') hXl)

end FieldTheoryResults.RTDefect

end
