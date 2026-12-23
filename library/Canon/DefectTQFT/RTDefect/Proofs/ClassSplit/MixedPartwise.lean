/-
Isomorphisms of mixed surfaces that respect the subspaces of the parts.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedRename

/-!
# Partwise isomorphisms

An isomorphism of mixed surfaces which carries the chosen subspaces of the parts to each other
acts class by class: its map is the product of the maps of its restrictions to the parts.

## Main definitions and results

* `FieldTheoryResults.RTDefect.MixedIso.IsPartwise`, `FieldTheoryResults.RTDefect.MixedIso.part`.
* `FieldTheoryResults.RTDefect.mixedRename_hom`: the map of a partwise isomorphism.
-/

open Set Function CategoryTheory BordismB AlgebraicTopology
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)} {X Y : MixedSurface θ}

/-- The restriction of an isomorphism to the parts of a class. -/
abbrev MixedIso.partDiffeomorph (g : MixedIso X Y) (r : K) :
    (X.part r).surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Y.part r).surface.surface.carrier :=
  fiberDiffeomorph g.toDiffeomorph g.cls_apply r

/-- An isomorphism carries the subspaces of the parts to each other. -/
def MixedIso.IsPartwise (g : MixedIso X Y) : Prop :=
  ∀ r, (X.lagrangian.space r).comap (singularCohomologyB.map ℝ ℝ 1
    ⟨g.partDiffeomorph r, (g.partDiffeomorph r).continuous⟩) = Y.lagrangian.space r

/-- The isomorphism of the parts of a class. -/
def MixedIso.part (g : MixedIso X Y) (hg : g.IsPartwise) (r : K) :
    CircleIso (X.part r) (Y.part r) where
  toDiffeomorph := g.partDiffeomorph r
  preserves := preserves_fiberDiffeomorph g.toDiffeomorph g.preserves g.cls_apply r
  comap_lagrangian := hg r
  isCarried := isCarried_patternPart (g.isCarried r) r fun _ => rfl

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- An isomorphism of surfaces with circles which restricts the diffeomorphism makes it
partwise. -/
theorem MixedIso.isPartwise_of_eq (g : MixedIso X Y) (e : ∀ r, CircleIso (X.part r) (Y.part r))
    (he : ∀ r z, ((e r).toDiffeomorph z).1 = g.toDiffeomorph z.1) :
    g.IsPartwise := fun r => by
  have h : (e r).toDiffeomorph = g.partDiffeomorph r :=
    Diffeomorph.ext fun z => Subtype.ext (he r z)
  exact (congrArg (fun d : (X.part r).surface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (Y.part r).surface.surface.carrier => (X.lagrangian.space r).comap
    (singularCohomologyB.map ℝ ℝ 1 ⟨d, d.continuous⟩)) h).symm.trans (e r).comap_lagrangian

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- A partwise isomorphism carries the sum of the subspaces to the sum. -/
theorem MixedIso.comap_total (g : MixedIso X Y) (hg : g.IsPartwise) :
    X.lagrangian.total.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩) = Y.lagrangian.total := by
  simp only [PartLagrangians.total, splitLagrangian, Submodule.comap_iInf]
  refine iInf_congr fun r => ?_
  rw [← hg r]
  have e : (manifoldPartIncl Y.surface.surface Y.cls r).comp
      (⟨g.partDiffeomorph r, (g.partDiffeomorph r).continuous⟩ :
        C((manifoldPart X.surface.surface X.cls r).carrier,
          (manifoldPart Y.surface.surface Y.cls r).carrier)) =
      (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ : C(_, _)).comp
        (manifoldPartIncl X.surface.surface X.cls r) := ContinuousMap.ext fun z => rfl
  ext x
  simp only [Submodule.mem_comap, partRestrict, ← LinearMap.comp_apply,
    ← singularCohomologyB.map_comp]
  rw [← e]
  exact Iff.of_eq (congrArg (· ∈ X.lagrangian.space r)
    (LinearMap.congr_fun (singularCohomologyB.map_comp ℝ ℝ 1 _ _) x))

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The cylinder of a partwise isomorphism has exponent zero. -/
theorem MixedIso.splitWeight_cylinder (g : MixedIso X Y) (hg : g.IsPartwise) :
    g.cylinder.splitWeight = 0 := by
  have hsurj := CGP.surjective_map_of_leftInverse
    (⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩ :
      C(X.surface.surface.carrier, Y.surface.surface.carrier))
    ⟨g.toDiffeomorph.symm, g.toDiffeomorph.symm.continuous⟩ g.toDiffeomorph.symm_apply_apply
  have hpull : g.cylinder.bordism.toBordismB.pullLagrangian Y.surface.lagrangian =
      X.surface.lagrangian := by
    show (Y.surface.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      (BordismB.cylinder Y.surface.surface).outEnd)).map (singularCohomologyB.map ℝ ℝ 1
        ((BordismB.cylinder Y.surface.surface).inEnd.comp
          ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩)) = _
    rw [singularCohomologyB.map_comp, Submodule.map_comp, map_comap_map_outEnd_cylinder,
      ← g.comap_lagrangian, Submodule.map_comap_eq_of_surjective hsurj]
  have hpush : g.cylinder.bordism.toBordismB.pushLagrangian X.lagrangian.total =
      Y.lagrangian.total := by
    show (X.lagrangian.total.comap (singularCohomologyB.map ℝ ℝ 1
      ((BordismB.cylinder Y.surface.surface).inEnd.comp
        ⟨g.toDiffeomorph, g.toDiffeomorph.continuous⟩))).map
          (singularCohomologyB.map ℝ ℝ 1 (BordismB.cylinder Y.surface.surface).outEnd) = _
    rw [singularCohomologyB.map_comp, Submodule.comap_comp, g.comap_total hg,
      map_comap_map_inEnd_cylinder]
  have hL := isLagrangianB_surfaceIntersectionForm X.surface.isLagrangian
  have hL' := isLagrangianB_surfaceIntersectionForm Y.surface.isLagrangian
  have hA' := isLagrangianB_surfaceIntersectionForm (isLagrangianB_splitLagrangian
    (J := Y.classes) (fun x => MixedSurface.mem_classes.2 ⟨x, rfl⟩) Y.lagrangian.isLagrangian)
  have : FiniteDimensional ℝ (singularCohomologyB ℝ X.surface.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  have : FiniteDimensional ℝ (singularCohomologyB ℝ Y.surface.surface.carrier ℝ 1) :=
    singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
  show (0 : ℤ) - _ - _ = _
  rw [hpull, hpush, LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hL.1,
    maslovIndexB_self_outer (isCupPairing_surfaceIntersectionForm _).isAlt hA' hL']
  rfl

variable {D : K → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)}

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **A partwise isomorphism acts class by class.** -/
theorem mixedRename_hom (h : ∀ r, IsWallValue (Z r) (val r)) (κ : k) (u : EmptyUnits val hne)
    (g : MixedIso X Y) (hg : g.IsPartwise) :
    (mixedRename κ u g).hom = classTransfer g.cylinder.classes_subset_left
      g.cylinder.classes_subset_right (u.units X) (u.units Y)
      fun r => (renameMap (val r) (hne r) (g.part hg r)).hom := by
  show classValue κ g.cylinder.splitWeight g.cylinder.classes_subset_left
      g.cylinder.classes_subset_right (u.units X) (u.units Y)
      (fun r => (wallMap (val r) (hne r) (g.cylinder.part r 0) (g.cylinder.partPattern r 0)).hom) =
    _
  rw [classValue, g.splitWeight_cylinder hg, zpow_zero, one_smul]
  refine classTransfer_congr _ _ _ _ fun r _ => congrArg ModuleCat.Hom.hom ?_
  let e := cylinderPartDiffeomorph (mixedProduct Y).apply_inEnd (mixedProduct Y).apply_outEnd r
  have he := isBordismEquiv_cylinderPartDiffeomorph (mixedProduct Y).apply_inEnd
    (mixedProduct Y).apply_outEnd r
  refine (h r).wallMap_congr (hne r) (g.cylinder.part r 0) (g.part hg r).cylinder _
    (g.part hg r).pattern e.toHomeomorph (g.cylinder.isWallBordism_part r 0)
    (g.part hg r).isWallBordism_pattern
    (isOrientedRelEnds_diffeomorph (V := (g.cylinder.part r 0).toBordismB)
      (V' := (g.part hg r).cylinder.toBordismB) e he.1
      (fun x => he.apply_inEnd (g.partDiffeomorph r x)) he.apply_outEnd) ?_ rfl
  exact ((isCarried_patternPart (c' := (mixedProduct Y).cls) (g.circles r).isCarried_pattern r
      (g := id) fun _ => rfl).trans
    (isCarried_productPattern_part _ _ (Y.pattern r) r) continuous_id).trans
      ((g.part hg r).isCarried_pattern.symm (h := Homeomorph.refl _))
    e.toHomeomorph.continuous

end FieldTheoryResults.RTDefect

end
