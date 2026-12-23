/-
The mixed surfaces and bordisms of allowed defect surfaces and cobordisms.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedValue
import Canon.DefectTQFT.RTDefect.Proofs.Classes.ChosenLagrangians
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Classify
import Canon.DefectTQFT.RTDefect.Proofs.Classes.RoomCongr
import Canon.Lemmas.FieldTheoryResults.RTDefect.EndCollapse
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.RealisedEquivalence

/-!
# Allowed defect cobordisms as mixed bordisms

An allowed defect surface is a surface with classes and with the essential circles of every class
on it, an allowed defect cobordism a bordism with classes and with the essential walls of every
class in it, read with external collars.  Equivalent cobordisms give homeomorphic mixed bordisms.

## Main definitions and results

* `FieldTheoryResults.RTDefect.defectMixedSurface`, `FieldTheoryResults.RTDefect.defectMixedBordism`.
* `FieldTheoryResults.RTDefect.isCarried_roomPattern_of_iso`: isomorphisms carry the walls read in
  the rooms.
* `FieldTheoryResults.RTDefect.mixedMap_eq_of_isEquivalent`: equivalent cobordisms have one map.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory TensorCat BordismB
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Iso

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : DefectData.{w} 3} {S S' : DefectSurface D}
  {M M' : DefectCobordism S S'} {col : D.Label 2 → Option (WallAlgebra θ)}
  (e : Iso M.shape.complex M'.shape.complex)

/-- The homeomorphism of an isomorphism keeps the labels of the collared complexes. -/
theorem labelAt_collaredSpace_bordismHomeomorph (x : M.toBordismB.carrier) :
    M'.shape.collaredBordism.complex.labelAt
        ((collaredSpace M').symm (bordismHomeomorph M M' e x)) =
      M.shape.collaredBordism.complex.labelAt ((collaredSpace M).symm x) := by
  rw [labelAt_collaredSpace, labelAt_collaredSpace, labelAt_bordismHomeomorph]

/-- A map that fixes both ends and is injective keeps the interior. -/
theorem mem_interior_of_fixes_ends {P Q : ClosedOrientedManifold 2} {V V' : BordismB P Q}
    {h : V.carrier → V'.carrier} (hinj : Injective h) (hi : ∀ y, h (V.inEnd y) = V'.inEnd y)
    (ho : ∀ y, h (V.outEnd y) = V'.outEnd y) {x : V.carrier}
    (hx : x ∈ (𝓡∂ (2 + 1)).interior V.carrier) : h x ∈ (𝓡∂ (2 + 1)).interior V'.carrier := by
  by_contra hn
  have hb := (ModelWithCorners.compl_interior (I := 𝓡∂ (2 + 1)) (M := V'.carrier)).subset hn
  refine Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hx ?_
  rw [V'.boundary_eq] at hb
  rw [V.boundary_eq]
  have hmk : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = Manifold.halfLineMk 0 := fun t ht => by
    rw [← ht]
    exact (Manifold.halfLineMk_coord t).symm
  rcases hb with ⟨⟨t, y⟩, ht, he⟩ | ⟨⟨t, y⟩, ht, he⟩
  · refine Or.inl ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], hinj ?_⟩
    rw [← he, hmk t ht]
    exact hi y
  · refine Or.inr ⟨(Manifold.halfLineMk 0, y), by simp [Manifold.halfLineMk], hinj ?_⟩
    rw [← he, hmk t ht]
    exact ho y

/-- The points of the walls correspond under an isomorphism. -/
theorem mem_support_bordismHomeomorph (x : M.toBordismB.carrier) :
    bordismHomeomorph M M' e x ∈ (cobordismPattern M' col).support ↔
      x ∈ (cobordismPattern M col).support :=
  exists_congr fun y => exists_congr fun A => by rw [labelAt_collaredSpace_bordismHomeomorph]

/-- Near interior points of walls an isomorphism relative to the ends carries the front sides. -/
theorem eventually_mem_front_bordismHomeomorph (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    (hi : ∀ y, bordismHomeomorph M M' e (M.toBordismB.inEnd y) = M'.toBordismB.inEnd y)
    (ho : ∀ y, bordismHomeomorph M M' e (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y)
    {x : M.toBordismB.carrier} (hx : x ∈ (cobordismPattern M col).support)
    (hxi : x ∈ (𝓡∂ (2 + 1)).interior M.toBordismB.carrier) :
    ∀ᶠ y in 𝓝 x, bordismHomeomorph M M' e y ∈ (cobordismPattern M' col).front ↔
      y ∈ (cobordismPattern M col).front := by
  have hx' : bordismHomeomorph M M' e x ∈ (cobordismPattern M' col).support :=
    (mem_support_bordismHomeomorph e x).2 hx
  have hxi' := mem_interior_of_fixes_ends (bordismHomeomorph M M' e).injective hi ho hxi
  obtain ⟨y, A, hy, hA⟩ := id hx
  set e' := ((collarIso M).trans e).trans (collarIso M').symm
  have hsp : ∀ z, (collaredSpace M').symm (bordismHomeomorph M M' e z) =
      e'.toHomeomorph ((collaredSpace M).symm z) := fun z => by
    show (collarIso M').toHomeomorph.symm ((bordismSpace M').symm (bordismSpace M'
        (e.toHomeomorph ((bordismSpace M).symm z)))) =
      (collarIso M').toHomeomorph.symm (e.toHomeomorph ((collarIso M).toHomeomorph
        ((collarIso M).toHomeomorph.symm ((bordismSpace M).symm z))))
    rw [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply]
  have hQ := exists_isWallVertex_interior hD hM' hx' hxi'
  rw [hsp] at hQ
  filter_upwards [eventually_mem_front_cobordismPattern hD hM hx hxi,
    (bordismHomeomorph M M' e).continuous.continuousAt.eventually
      (eventually_mem_front_cobordismPattern hD hM' hx' hxi'),
    (collaredSpace M).symm.continuous.continuousAt.eventually
      (eventually_mem_frontSet_iso zero_le_one e' hy
        (exists_isWallVertex_interior hD hM hx hxi) hQ)] with z h₁ h₂ h₃
  rw [h₁, h₂]
  show (collaredSpace M').symm _ ∈ frontSet _ ↔ (collaredSpace M).symm z ∈ frontSet _
  rw [hsp]
  exact h₃

/-- Corresponding points of walls have one colour. -/
theorem colour_bordismHomeomorph (x : (cobordismPattern M col).support)
    (hx : bordismHomeomorph M M' e x.1 ∈ (cobordismPattern M' col).support) :
    (cobordismPattern M' col).colour ⟨_, hx⟩ = (cobordismPattern M col).colour x := by
  obtain ⟨y, A, hy, -⟩ := x.2
  exact Option.some_inj.1 <| (colour_complexPattern (h := collaredSpace M') ⟨_, hx⟩
    ((labelAt_collaredSpace_bordismHomeomorph e x.1).trans hy)).symm.trans
      (colour_complexPattern (h := collaredSpace M) x hy)

/-- **An isomorphism relative to the ends, read in the rooms, carries the walls.** -/
theorem isCarried_roomPattern_of_iso (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    (g : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier)
    (hgi : ∀ q, q.1.1 0 ≤ 1 → g (M.toBordismB.inCollar q) = M'.toBordismB.inCollar q)
    (hgo : ∀ q, q.1.1 0 ≤ 1 → g (M.toBordismB.outCollar q) = M'.toBordismB.outCollar q)
    (hgc : ∀ x, endCollapse M'.toBordismB (g x) =
      bordismHomeomorph M M' e (endCollapse M.toBordismB x))
    (hi : ∀ y, bordismHomeomorph M M' e (M.toBordismB.inEnd y) = M'.toBordismB.inEnd y)
    (ho : ∀ y, bordismHomeomorph M M' e (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y) :
    (roomPattern M col).IsCarried g (roomPattern M' col) :=
  isCarried_roomPattern hD hM hM' g _ hgi hgo hgc (mem_support_bordismHomeomorph e)
    (fun _ hx hxi => eventually_mem_front_bordismHomeomorph e hD hM hM' hi ho hx hxi)
    (colour_bordismHomeomorph e)

end Iso

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S S' : DefectSurface (rtDefectData P E)}

/-- **An allowed defect surface as a mixed surface.** -/
def defectMixedSurface (hS : UsesOnly (allowedLabels P E) S.shape.complex) : MixedSurface θ where
  surface := S.toExtendedSurface
  cls := surfaceClass hθ hS
  pattern r := surfacePattern S (classColour hθ P E r)
  isTameOn _ := isTameOn_surfacePattern (hasTwoSidedWalls_rtDefectData P E)
    (hasNoLowerStrata_of_usesOnly hS)
  lagrangian := chosenLagrangians S.toExtendedSurface (surfaceClass hθ hS)

/-- **An allowed defect cobordism as a mixed bordism**, with classes and walls read through the
collapse of the rooms. -/
def defectMixedBordism (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (hS' : UsesOnly (allowedLabels P E) S'.shape.complex) (M : DefectCobordism S S')
    (hM : UsesOnly (allowedLabels P E) M.shape.complex) :
    MixedBordism (defectMixedSurface hθ hS) (defectMixedSurface hθ hS') where
  bordism := M.toExtendedBordismB
  cls := (cobordismClass hθ hM).comap
    ⟨endCollapse M.toBordismB, continuous_endCollapse M.toBordismB⟩
  apply_inEnd x := (congrArg (cobordismClass hθ hM) (endCollapse_inCollar M.toBordismB
    (q := (Manifold.halfLineMk 0, x)) (by simp [Manifold.halfLineMk]))).trans
      (cobordismClass_inEnd hθ hM hS x)
  apply_outEnd x := (congrArg (cobordismClass hθ hM) (endCollapse_outCollar M.toBordismB
    (q := (Manifold.halfLineMk 0, x)) (by simp [Manifold.halfLineMk]))).trans
      (cobordismClass_outEnd hθ hM hS' x)
  pattern r := roomPattern M (classColour hθ P E r)
  isWallBordism _ := isWallBordism_roomPattern (hasTwoSidedWalls_rtDefectData P E)
    (hasNoLowerStrata_of_usesOnly hM)

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- The class is kept by the homeomorphism of an isomorphism. -/
theorem cobordismClass_bordismHomeomorph {M M' : DefectCobordism S S'}
    (e : Iso M.shape.complex M'.shape.complex)
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM' : UsesOnly (allowedLabels P E) M'.shape.complex) (x : M.toBordismB.carrier) :
    cobordismClass hθ hM' (bordismHomeomorph M M' e x) = cobordismClass hθ hM x := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((bordismSpace M).symm x).2.2.2.1)
  exact Option.some_injective _
    ((labelClass_labelAt_cobordism hθ hM'
      ((labelAt_bordismHomeomorph M M' e x).trans hl)).symm.trans
      (labelClass_labelAt_cobordism hθ hM hl))

variable {D : ι → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)}

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **Equivalent allowed cobordisms have one map.** -/
theorem mixedMap_eq_of_isEquivalent (h : ∀ r, IsWallValue (Z r) (val r)) (κ : k)
    (u : EmptyUnits val hne) (hS : UsesOnly (allowedLabels P E) S.shape.complex)
    (hS' : UsesOnly (allowedLabels P E) S'.shape.complex) {M M' : DefectCobordism S S'}
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM' : UsesOnly (allowedLabels P E) M'.shape.complex) (he : M.IsEquivalent M') :
    mixedMap κ u (defectMixedBordism hθ hS hS' M hM) =
      mixedMap κ u (defectMixedBordism hθ hS hS' M' hM') := by
  obtain ⟨hw, e, hi, ho⟩ := exists_iso_of_isEquivalent he
  obtain ⟨g, hgi, hgo, hsq, hgc⟩ := exists_homeomorph_rooms (bordismHomeomorph M M' e) hi ho
  have hor : IsOrientedRelEnds (V := M.toBordismB) (V' := M'.toBordismB) g := {
    apply_inEnd := fun x => hgi (Manifold.halfLineMk 0, x) (by simp [Manifold.halfLineMk])
    apply_outEnd := fun x => hgo (Manifold.halfLineMk 0, x) (by simp [Manifold.halfLineMk])
    preservesAt := exists_preservesAt_rooms (bordismHomeomorph M M' e) g hi ho hgi hgo hsq
      (exists_preservesAt_bordismHomeomorph M M' e) }
  refine mixedMap_congr h κ u _ _ g hor (fun x => ?_) (fun r _ => ?_) hw
  · exact (congrArg (cobordismClass hθ hM') (hgc x)).trans
      (cobordismClass_bordismHomeomorph hθ e hM hM' _)
  · exact isCarried_roomPattern_of_iso e (hasTwoSidedWalls_rtDefectData P E)
      (hasNoLowerStrata_of_usesOnly hM) (hasNoLowerStrata_of_usesOnly hM') g hgi hgo hgc hi ho

end FieldTheoryResults.RTDefect

end
