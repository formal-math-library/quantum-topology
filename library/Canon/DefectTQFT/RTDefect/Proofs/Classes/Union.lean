/-
Disjoint unions of allowed defect surfaces and cobordisms as unions of mixed ones.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedCanonical
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Mixed
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.UnionPattern

/-!
# Disjoint unions of allowed surfaces and cobordisms

A disjoint union of allowed defect surfaces is, as a mixed surface, the union of the two mixed
surfaces by the identification of their vertices with the even and the odd ones.  So its space is
the tensor product of their spaces, naturally for unions of cobordisms.

## Main definitions and results

* `FieldTheoryResults.RTDefect.MixedIso.symm`, `FieldTheoryResults.RTDefect.mixedRenameIso`: inverses.
* `FieldTheoryResults.RTDefect.unionIso`: the isomorphism of mixed surfaces of a union.
* `FieldTheoryResults.RTDefect.defectSumIso`: the isomorphism of spaces.
* `FieldTheoryResults.RTDefect.defectSumIso_natural`: it is natural.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB AlgebraicTopology
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open DefectTQFT.RTDefect.DefectSurface
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Symm

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)} {X Y : MixedSurface θ}

/-- The inverse of an isomorphism of mixed surfaces. -/
def MixedIso.symm (g : MixedIso X Y) : MixedIso Y X where
  toDiffeomorph := g.toDiffeomorph.symm
  preserves := preserves_symm g.toDiffeomorph g.preserves
  comap_lagrangian := by
    rw [← g.comap_lagrangian, ← Submodule.comap_comp, ← singularCohomologyB.map_comp,
      show (⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ : C(_, _)).comp
        (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ :
          C(X.surface.surface.carrier, Y.surface.surface.carrier)) = ContinuousMap.id _ from
        ContinuousMap.ext g.toDiffeomorph.symm_apply_apply,
      singularCohomologyB.map_id, Submodule.comap_id]
  cls_apply y := (g.cls_apply _).symm.trans (congrArg Y.cls (g.toDiffeomorph.apply_symm_apply y))
  isCarried r := (g.isCarried r).symm (h := g.toDiffeomorph.toHomeomorph)

variable {D : K → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (h : ∀ r, IsWallValue (Z r) (val r)) {κ : k} (hκ : κ ≠ 0)
  (hw : IsWeightFactor val hne κ) (u : EmptyUnits val hne)

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- Isomorphisms with one diffeomorphism have one map. -/
theorem mixedRename_congr (κ : k) (u : EmptyUnits val hne)
    {g g' : MixedIso X Y} (hd : g.toDiffeomorph = g'.toDiffeomorph) :
    mixedRename κ u g = mixedRename κ u g' := by
  obtain ⟨d, hp, hl, hc, hW⟩ := g
  obtain ⟨d', hp', hl', hc', hW'⟩ := g'
  subst hd
  rfl

include h hκ hw in
/-- **The map of an isomorphism of mixed surfaces as an isomorphism.** -/
def mixedRenameIso (g : MixedIso X Y) : mixedSpace val hne X ≅ mixedSpace val hne Y where
  hom := mixedRename κ u g
  inv := mixedRename κ u g.symm
  hom_inv_id := (mixedRename_trans h hκ hw u g g.symm).trans
    ((mixedRename_congr κ u (g' := MixedIso.refl X)
      (Diffeomorph.self_trans_symm g.toDiffeomorph)).trans (mixedRename_refl h u X))
  inv_hom_id := (mixedRename_trans h hκ hw u g.symm g).trans
    ((mixedRename_congr κ u (g' := MixedIso.refl Y)
      (Diffeomorph.symm_trans_self g.toDiffeomorph)).trans (mixedRename_refl h u Y))

end Symm

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

section Sum

variable {S T : DefectSurface (rtDefectData P E)}
  {T₁ : TriangulationB (S.toExtendedSurface.sum T.toExtendedSurface).surface.carrier}
  {v₁ : Fin T₁.numVertices → ℕ}
  {h₁ : IsRealisation (S.shape.tensor T.shape).complex T₁ v₁
    (S.toExtendedSurface.sum T.toExtendedSurface).surface.orientation 2}
  (hS : UsesOnly (allowedLabels P E) S.shape.complex)
  (hT : UsesOnly (allowedLabels P E) T.shape.complex)
  (hU : UsesOnly (allowedLabels P E) (sumSurface S T T₁ v₁ h₁).shape.complex)
  (hl : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
    (evenPoint S.shape.complex T.shape.complex a) = Sum.inl (surfaceSpace S a))
  (hr : ∀ a, surfaceSpace (sumSurface S T T₁ v₁ h₁)
    (oddPoint S.shape.complex T.shape.complex a) = Sum.inr (surfaceSpace T a))

include hl in
omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- On the first summand the classes of a union are those of the first surface. -/
theorem surfaceClass_sum_inl (p : S.toExtendedSurface.surface.carrier) :
    surfaceClass hθ hU (Sum.inl p) = surfaceClass hθ hS p := by
  obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective p
  obtain ⟨l, hla⟩ := Option.isSome_iff_exists.1 (mem_faces.1 a.2.2.2.1)
  have hl' : (sumSurface S T T₁ v₁ h₁).shape.complex.labelAt
      ((surfaceSpace (sumSurface S T T₁ v₁ h₁)).symm (Sum.inl (surfaceSpace S a))) = some l := by
    rw [(Homeomorph.symm_apply_eq _).2 (hl a).symm]
    exact (labelAt_evenPoint _ _ a).trans hla
  exact Option.some_injective _ ((labelClass_labelAt hθ hU hl').symm.trans
    (labelClass_labelAt hθ hS ((congrArg S.shape.complex.labelAt
      ((surfaceSpace S).symm_apply_apply a)).trans hla)))

include hr in
omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- On the second summand the classes of a union are those of the second surface. -/
theorem surfaceClass_sum_inr (p : T.toExtendedSurface.surface.carrier) :
    surfaceClass hθ hU (Sum.inr p) = surfaceClass hθ hT p := by
  obtain ⟨a, rfl⟩ := (surfaceSpace T).surjective p
  obtain ⟨l, hla⟩ := Option.isSome_iff_exists.1 (mem_faces.1 a.2.2.2.1)
  have hl' : (sumSurface S T T₁ v₁ h₁).shape.complex.labelAt
      ((surfaceSpace (sumSurface S T T₁ v₁ h₁)).symm (Sum.inr (surfaceSpace T a))) = some l := by
    rw [(Homeomorph.symm_apply_eq _).2 (hr a).symm]
    exact (labelAt_oddPoint _ _ a).trans hla
  exact Option.some_injective _ ((labelClass_labelAt hθ hU hl').symm.trans
    (labelClass_labelAt hθ hT ((congrArg T.shape.complex.labelAt
      ((surfaceSpace T).symm_apply_apply a)).trans hla)))

end Sum

variable {S T U : DefectSurface (rtDefectData P E)} (h : IsSum S T U)
  (hS : UsesOnly (allowedLabels P E) S.shape.complex)
  (hT : UsesOnly (allowedLabels P E) T.shape.complex)
  (hU : UsesOnly (allowedLabels P E) U.shape.complex)

include h in
omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- The mixed surface of a union is the union of the mixed surfaces, vertex to vertex. -/
theorem exists_unionIso :
    ∃ g : MixedIso ((defectMixedSurface hθ hS).sum (defectMixedSurface hθ hT))
        (defectMixedSurface hθ hU),
      (∀ (a : S.shape.complex.Space) (z : U.shape.complex.Space),
        z.1 = markPoint (2 * ·) S.shape.complex.vertexFinset a.1 →
          g.toDiffeomorph (Sum.inl (surfaceSpace S a)) = surfaceSpace U z) ∧
      ∀ (a : T.shape.complex.Space) (z : U.shape.complex.Space),
        z.1 = markPoint (2 * · + 1) T.shape.complex.vertexFinset a.1 →
          g.toDiffeomorph (Sum.inr (surfaceSpace T a)) = surfaceSpace U z := by
  obtain ⟨T₁, v, h₁, rfl, hcl, hcr⟩ := h
  have hl := surfaceSpace_evenPoint (h₁ := h₁) hcl
  have hr := surfaceSpace_oddPoint (h₁ := h₁) hcr
  refine ⟨{
    toDiffeomorph := Diffeomorph.refl _ _ _
    preserves := Manifold.Orientation.Preserves.id _
    comap_lagrangian := (MixedIso.refl
      ((defectMixedSurface hθ hS).sum (defectMixedSurface hθ hT))).comap_lagrangian
    cls_apply := ?_
    isCarried := fun r => isCarried_surfacePattern_sum (hasTwoSidedWalls_rtDefectData P E)
      (hasNoLowerStrata_of_usesOnly hS) (hasNoLowerStrata_of_usesOnly hT) hl hr },
    fun a z hz => ?_, fun a z hz => ?_⟩
  · rintro (p | p)
    exacts [surfaceClass_sum_inl hθ hS hU hl p, surfaceClass_sum_inr hθ hT hU hr p]
  · exact (hl a).symm.trans (congrArg _ (Subtype.ext hz.symm))
  · exact (hr a).symm.trans (congrArg _ (Subtype.ext hz.symm))

/-- **The isomorphism of mixed surfaces of a union.** -/
def unionIso : MixedIso ((defectMixedSurface hθ hS).sum (defectMixedSurface hθ hT))
    (defectMixedSurface hθ hU) :=
  (exists_unionIso hθ h hS hT hU).choose

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- The first summand of a union goes to the even vertices. -/
theorem unionIso_inl (a : S.shape.complex.Space) (z : U.shape.complex.Space)
    (hz : z.1 = markPoint (2 * ·) S.shape.complex.vertexFinset a.1) :
    (unionIso hθ h hS hT hU).toDiffeomorph (Sum.inl (surfaceSpace S a)) = surfaceSpace U z :=
  (exists_unionIso hθ h hS hT hU).choose_spec.1 a z hz

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- The second summand of a union goes to the odd vertices. -/
theorem unionIso_inr (a : T.shape.complex.Space) (z : U.shape.complex.Space)
    (hz : z.1 = markPoint (2 * · + 1) T.shape.complex.vertexFinset a.1) :
    (unionIso hθ h hS hT hU).toDiffeomorph (Sum.inr (surfaceSpace T a)) = surfaceSpace U z :=
  (exists_unionIso hθ h hS hT hU).choose_spec.2 a z hz

section Natural

variable {D : ι → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (hv : ∀ r, IsWallValue (Z r) (val r)) {κ : k} (hκ : κ ≠ 0)
  (hw : IsWeightFactor val hne κ) (u : EmptyUnits val hne)

/-- **The space of a disjoint union of allowed surfaces** is the tensor product of their spaces. -/
def defectSumIso : mixedSpace val hne (defectMixedSurface hθ hS) ⊗
      mixedSpace val hne (defectMixedSurface hθ hT) ≅
    mixedSpace val hne (defectMixedSurface hθ hU) :=
  mixedSumIso _ _ hv u ≪≫ mixedRenameIso hv hκ hw u (unionIso hθ h hS hT hU)

omit [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- **The isomorphism of unions is natural** for unions of allowed cobordisms. -/
theorem defectSumIso_natural (hu : u.IsMultiplicative hv)
    {S' T' U' : DefectSurface (rtDefectData P E)} (h' : IsSum S' T' U')
    (hS' : UsesOnly (allowedLabels P E) S'.shape.complex)
    (hT' : UsesOnly (allowedLabels P E) T'.shape.complex)
    (hU' : UsesOnly (allowedLabels P E) U'.shape.complex)
    (M : DefectCobordism S S') (M' : DefectCobordism T T') (X : DefectCobordism U U')
    (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM' : UsesOnly (allowedLabels P E) M'.shape.complex)
    (hX : UsesOnly (allowedLabels P E) X.shape.complex)
    (hMX : DefectCobordism.IsUnion M M' X) :
    (mixedMap κ u (defectMixedBordism hθ hS hS' M hM) ⊗ₘ
        mixedMap κ u (defectMixedBordism hθ hT hT' M' hM')) ≫
          (defectSumIso hθ h' hS' hT' hU' hv hκ hw u).hom =
      (defectSumIso hθ h hS hT hU hv hκ hw u).hom ≫
        mixedMap κ u (defectMixedBordism hθ hU hU' X hX) := by
  have hg₁ := unionIso_inl hθ h hS hT hU
  have hg₂ := unionIso_inr hθ h hS hT hU
  have hg₁' := unionIso_inl hθ h' hS' hT' hU'
  have hg₂' := unionIso_inr hθ h' hS' hT' hU'
  simp only [defectSumIso, Iso.trans_hom, mixedRenameIso]
  rw [← Category.assoc, mixedSumIso_natural hv u hκ hu, Category.assoc, Category.assoc]
  refine congrArg ((mixedSumIso _ _ hv u).hom ≫ ·) ?_
  generalize unionIso hθ h hS hT hU = g at hg₁ hg₂ ⊢
  generalize unionIso hθ h' hS' hT' hU' = g' at hg₁' hg₂' ⊢
  obtain ⟨T₁, v, h₁, rfl, hcl, hcr⟩ := h
  obtain ⟨T₁', v', h₁', rfl, hcl', hcr'⟩ := h'
  have hl := surfaceSpace_evenPoint (h₁ := h₁) hcl
  have hr := surfaceSpace_oddPoint (h₁ := h₁) hcr
  have hl' := surfaceSpace_evenPoint (h₁ := h₁') hcl'
  have hr' := surfaceSpace_oddPoint (h₁ := h₁') hcr'
  have hid : ∀ x, g.toDiffeomorph x = x := by
    rintro (x | x)
    · obtain ⟨a, rfl⟩ := (surfaceSpace S).surjective x
      exact (hg₁ a _ rfl).trans (hl a)
    · obtain ⟨a, rfl⟩ := (surfaceSpace T).surjective x
      exact (hg₂ a _ rfl).trans (hr a)
  have hid' : ∀ x, g'.toDiffeomorph x = x := by
    rintro (x | x)
    · obtain ⟨a, rfl⟩ := (surfaceSpace S').surjective x
      exact (hg₁' a _ rfl).trans (hl' a)
    · obtain ⟨a, rfl⟩ := (surfaceSpace T').surjective x
      exact (hg₂' a _ rfl).trans (hr' a)
  obtain ⟨e, k', g₀, hhl, hhr, hhi, hho, hgi, hgo, hgc, hor, hlabl, hlabr⟩ :=
    exists_unionRooms hMX hl hr hl' hr'
  refine mixedRename_square hv hκ hw u g g' _ _ g₀ (fun x => ?_) (fun x => ?_) hor.preservesAt
    (fun x => ?_) (fun r _ => ?_) hMX.1.symm
  · rw [hid]
    exact hor.apply_inEnd x
  · rw [hid']
    exact hor.apply_outEnd x
  · have hk := hgc x
    rcases x with p | p
    · obtain ⟨l, hl''⟩ := Option.isSome_iff_exists.1
        (mem_faces.1 ((bordismSpace M).symm (endCollapse M.toBordismB p)).2.2.2.1)
      have hp := (congrArg (fun z => X.shape.complex.labelAt ((bordismSpace X).symm z))
        (hk.trans (congrArg k' (endCollapse_sum_inl p)))).trans
          ((hlabl (endCollapse M.toBordismB p)).trans hl'')
      exact Option.some_injective _ ((labelClass_labelAt_cobordism hθ hX hp).symm.trans
        (labelClass_labelAt_cobordism hθ hM hl''))
    · obtain ⟨l, hl''⟩ := Option.isSome_iff_exists.1
        (mem_faces.1 ((bordismSpace M').symm (endCollapse M'.toBordismB p)).2.2.2.1)
      have hp := (congrArg (fun z => X.shape.complex.labelAt ((bordismSpace X).symm z))
        (hk.trans (congrArg k' (endCollapse_sum_inr p)))).trans
          ((hlabr (endCollapse M'.toBordismB p)).trans hl'')
      exact Option.some_injective _ ((labelClass_labelAt_cobordism hθ hX hp).symm.trans
        (labelClass_labelAt_cobordism hθ hM' hl''))
  · exact isCarried_sumPattern_roomPattern (hasTwoSidedWalls_rtDefectData P E)
      (hasNoLowerStrata_of_usesOnly hM) (hasNoLowerStrata_of_usesOnly hM')
      (hasNoLowerStrata_of_usesOnly hX) hl hr hl' hr' hhl hhr hhi hho hgi hgo hgc

end Natural

end FieldTheoryResults.RTDefect

end
