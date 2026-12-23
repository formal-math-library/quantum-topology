/-
Renaming cylinders between allowed defect surfaces act as isomorphisms of mixed surfaces.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedRename
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Mixed
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RenamePattern
import Canon.Lemmas.DefectTQFT.Bord.MapLaws

/-!
# Renaming cylinders between allowed surfaces

A diffeomorphism of allowed defect surfaces which realises a renaming of the vertices is an
isomorphism of their mixed surfaces, and the map of a cobordism that renames the vertices is the
map of this isomorphism.

## Main definitions and results

* `FieldTheoryResults.RTDefect.renamingIso`: the isomorphism.
* `FieldTheoryResults.RTDefect.mixedMap_renaming`: renaming cylinders give its map.
* `FieldTheoryResults.RTDefect.mixedMap_renaming_id`: identity cylinders give the identity.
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
  {S S' : DefectSurface (rtDefectData P E)} {f : ℕ → ℕ}
  (hS : UsesOnly (allowedLabels P E) S.shape.complex)
  (hS' : UsesOnly (allowedLabels P E) S'.shape.complex)
  (hf : Set.InjOn f S.shape.complex.vertices) (hN : S'.shape.complex = S.shape.complex.map f)
  (g : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.toExtendedSurface.surface.carrier)
  (hp : S.toExtendedSurface.surface.orientation.Preserves S'.toExtendedSurface.surface.orientation
    g)
  (hg : ∀ (z : S.shape.complex.Space) (z' : S'.shape.complex.Space),
    z'.1 = markPoint f S.shape.complex.vertexFinset z.1 →
      g (surfaceSpace S z) = surfaceSpace S' z')

include hf hN hg in
omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- A diffeomorphism that realises a renaming keeps the classes. -/
theorem surfaceClass_renaming (x : S.toExtendedSurface.surface.carrier) :
    surfaceClass hθ hS' (g x) = surfaceClass hθ hS x := by
  obtain ⟨e, he⟩ : ∃ e : Iso S.shape.complex S'.shape.complex,
      ∀ z, (e.toHomeomorph z).1 = markPoint f S.shape.complex.vertexFinset z.1 := by
    rw [hN]
    exact exists_iso_map S.shape.complex hf
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((surfaceSpace S).symm x).2.2.2.1)
  have hx := hg ((surfaceSpace S).symm x) _ (he _)
  rw [Homeomorph.apply_symm_apply] at hx
  have hl' : S'.shape.complex.labelAt ((surfaceSpace S').symm (g x)) = some l := by
    rw [hx, Homeomorph.symm_apply_apply, e.labelAt_eq]
    exact hl
  exact Option.some_injective _
    ((labelClass_labelAt hθ hS' hl').symm.trans (labelClass_labelAt hθ hS hl))

/-- **The isomorphism of mixed surfaces of a diffeomorphism that realises a renaming.** -/
def renamingIso
    (hl : S.toExtendedSurface.lagrangian.comap
        (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
      S'.toExtendedSurface.lagrangian) :
    MixedIso (defectMixedSurface hθ hS) (defectMixedSurface hθ hS') where
  toDiffeomorph := g
  preserves := hp
  comap_lagrangian := hl
  cls_apply := surfaceClass_renaming hθ hS hS' hf hN g hg
  isCarried _ := isCarried_surfacePattern (hasTwoSidedWalls_rtDefectData P E)
    (hasNoLowerStrata_of_usesOnly hS) hf hN g.toHomeomorph hg

variable {D : ι → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)}

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **A renaming cylinder has the map of its isomorphism.** -/
theorem mixedMap_renaming (h : ∀ r, IsWallValue (Z r) (val r)) (κ : k) (u : EmptyUnits val hne)
    (hl : S.toExtendedSurface.lagrangian.comap
        (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 ⟨g, g.continuous⟩) =
      S'.toExtendedSurface.lagrangian)
    {X : DefectCobordism S S'} (hX : UsesOnly (allowedLabels P E) X.shape.complex)
    (hr : X.IsRenaming f) :
    mixedMap κ u (defectMixedBordism hθ hS hS' X hX) =
      mixedRename κ u (renamingIso hθ hS hS' hf hN g hp hg hl) := by
  obtain ⟨e, he, hei, heo, hlab⟩ := exists_renameHomeomorph hf hN hr g hp hg
  refine mixedMap_congr h κ u _ _ e he (fun x => ?_) (fun r _ => ?_) hr.1
  · obtain ⟨l, hl'⟩ := Option.isSome_iff_exists.1
      (mem_faces.1 ((bordismSpace X).symm (endCollapse X.toBordismB x)).2.2.2.1)
    have hp' := (hlab x).symm.trans hl'
    show surfaceClass hθ hS' (cylinderProjection S'.toExtendedSurface.surface (e x)) =
      cobordismClass hθ hX (endCollapse X.toBordismB x)
    rw [← g.apply_symm_apply (cylinderProjection S'.toExtendedSurface.surface (e x)),
      surfaceClass_renaming hθ hS hS' hf hN g hg]
    exact Option.some_injective _
      ((labelClass_labelAt hθ hS hp').symm.trans (labelClass_labelAt_cobordism hθ hX hl'))
  · exact isCarried_renamePattern (hasTwoSidedWalls_rtDefectData P E)
      (hasNoLowerStrata_of_usesOnly hX)
      ((renamingIso hθ hS hS' hf hN g hp hg hl).circles r) e hei heo hlab

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **An identity cylinder has the identity map.** -/
theorem mixedMap_renaming_id (h : ∀ r, IsWallValue (Z r) (val r)) (κ : k) (u : EmptyUnits val hne)
    {I : DefectCobordism S S} (hI : UsesOnly (allowedLabels P E) I.shape.complex)
    (hr : I.IsRenaming id) : mixedMap κ u (defectMixedBordism hθ hS hS I hI) = 𝟙 _ := by
  have hg₀ : ∀ z z' : S.shape.complex.Space,
      z'.1 = markPoint id S.shape.complex.vertexFinset z.1 →
        Diffeomorph.refl (𝓡 2) S.toExtendedSurface.surface.carrier ∞ (surfaceSpace S z) =
          surfaceSpace S z' := fun z z' hz => by
    refine congrArg (surfaceSpace S) (Subtype.ext (funext fun v => ?_))
    rw [hz, markPoint_id]
    dsimp only
    split_ifs with hv
    · rfl
    · exact z.2.2.1 v hv
  exact (mixedMap_renaming hθ hS hS injective_id.injOn StratifiedComplex.map_id.symm _
    (MixedIso.refl (defectMixedSurface hθ hS)).preserves hg₀ h κ u
    (MixedIso.refl (defectMixedSurface hθ hS)).comap_lagrangian hI hr).trans
    (mixedRename_refl h u _)

end FieldTheoryResults.RTDefect

end
