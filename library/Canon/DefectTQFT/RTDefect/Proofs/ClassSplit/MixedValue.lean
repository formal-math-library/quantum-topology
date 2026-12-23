/-
The maps of walls in bordisms with several classes.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.ClassValue
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.PatternParts
import Canon.DefectTQFT.RTDefect.Proofs.Value.Sum
import Canon.Lemmas.CGP.CylinderPoint

/-!
# Surfaces and bordisms with several classes

A mixed surface carries a class at each point, circles in each class and Lagrangian subspaces on
the parts.  Its space is the product over the classes present of the spaces of the parts, and a
bordism gives the product of the maps of its parts at weight zero times a power of the common
factor, whose exponent is the weight at the subspaces of the parts.

The laws of values are assumed for each class, together with coordinates on the spaces of empty
parts and the factor of a change of weight.

## Main definitions and results

* `FieldTheoryResults.RTDefect.MixedSurface`, `FieldTheoryResults.RTDefect.MixedBordism`.
* `FieldTheoryResults.RTDefect.mixedSpace`, `FieldTheoryResults.RTDefect.mixedMap`.
* `FieldTheoryResults.RTDefect.mixedMap_comp`, `FieldTheoryResults.RTDefect.mixedMap_congr`,
  `FieldTheoryResults.RTDefect.mixedMap_product`: functoriality.
-/

open Set Function Filter Topology TopologicalSpace CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

section Homeomorph

variable {P Q : ClosedOrientedManifold 2} {V V' : BordismB P Q}

/-- A homeomorphism relative to the ends keeps the subspaces carried forwards. -/
theorem IsOrientedRelEnds.pushLagrangian_eq {e : V.carrier ≃ₜ V'.carrier}
    (he : IsOrientedRelEnds e)
    (L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ P.carrier ℝ 1)) :
    V.pushLagrangian L = V'.pushLagrangian L := by
  have hin : V'.inEnd = (e : C(V.carrier, V'.carrier)).comp V.inEnd :=
    ContinuousMap.ext fun x => (he.apply_inEnd x).symm
  have hout : V'.outEnd = (e : C(V.carrier, V'.carrier)).comp V.outEnd :=
    ContinuousMap.ext fun y => (he.apply_outEnd y).symm
  unfold BordismB.pushLagrangian
  rw [hin, hout, AlgebraicTopology.singularCohomologyB.map_comp,
    AlgebraicTopology.singularCohomologyB.map_comp, Submodule.comap_comp, Submodule.map_comp,
    Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse
      (e : C(V.carrier, V'.carrier)) (e.symm : C(V'.carrier, V.carrier)) e.symm_apply_apply)]

/-- A homeomorphism relative to the ends keeps the subspaces carried backwards. -/
theorem IsOrientedRelEnds.pullLagrangian_eq {e : V.carrier ≃ₜ V'.carrier}
    (he : IsOrientedRelEnds e)
    (L : Submodule ℝ (AlgebraicTopology.singularCohomologyB ℝ Q.carrier ℝ 1)) :
    V.pullLagrangian L = V'.pullLagrangian L := by
  have hin : V'.inEnd = (e : C(V.carrier, V'.carrier)).comp V.inEnd :=
    ContinuousMap.ext fun x => (he.apply_inEnd x).symm
  have hout : V'.outEnd = (e : C(V.carrier, V'.carrier)).comp V.outEnd :=
    ContinuousMap.ext fun y => (he.apply_outEnd y).symm
  unfold BordismB.pullLagrangian
  rw [hin, hout, AlgebraicTopology.singularCohomologyB.map_comp,
    AlgebraicTopology.singularCohomologyB.map_comp, Submodule.comap_comp, Submodule.map_comp,
    Submodule.map_comap_eq_of_surjective (CGP.surjective_map_of_leftInverse
      (e : C(V.carrier, V'.carrier)) (e.symm : C(V'.carrier, V.carrier)) e.symm_apply_apply)]

end Homeomorph

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)}

variable (θ) in
/-- An extended surface with a class at each point, tame circles in each class and Lagrangian
subspaces on the parts of the classes. -/
structure MixedSurface where
  /-- The surface. -/
  surface : BordismB.ExtendedSurface
  /-- The class of a point. -/
  cls : LocallyConstant surface.surface.carrier K
  /-- The circles of a class. -/
  pattern : ∀ r, WallPattern (θ r) surface.surface.carrier
  /-- The circles are tame. -/
  isTameOn : ∀ r, (pattern r).IsTameOn 2 univ
  /-- The subspaces on the parts. -/
  lagrangian : PartLagrangians surface.surface cls

namespace MixedSurface

/-- The classes present on a mixed surface. -/
def classes (X : MixedSurface θ) : Finset K :=
  X.cls.range_finite.toFinset

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- A class is present exactly when some point has it. -/
theorem mem_classes {X : MixedSurface θ} {r : K} : r ∈ X.classes ↔ ∃ x, X.cls x = r :=
  X.cls.range_finite.mem_toFinset

/-- The part of a class as a surface with circles. -/
def part (X : MixedSurface θ) (r : K) : CircleSurface (θ r) :=
  circleSurfacePart ⟨X.surface, X.pattern r, X.isTameOn r⟩ X.lagrangian r

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The part of an absent class has no point. -/
theorem isEmpty_part (X : MixedSurface θ) {r : K} (h : r ∉ X.classes) :
    IsEmpty (X.part r).surface.surface.carrier :=
  ⟨fun x => h (mem_classes.2 ⟨x.1, x.2⟩)⟩

end MixedSurface

variable {X Y U : MixedSurface θ}

/-- A weighted bordism between mixed surfaces with classes and walls in each class. -/
structure MixedBordism (X Y : MixedSurface θ) where
  /-- The bordism. -/
  bordism : ExtendedBordismB X.surface Y.surface
  /-- The class of a point. -/
  cls : LocallyConstant bordism.toBordismB.carrier K
  apply_inEnd : ∀ x, cls (bordism.toBordismB.inEnd x) = X.cls x
  apply_outEnd : ∀ y, cls (bordism.toBordismB.outEnd y) = Y.cls y
  /-- The walls of a class. -/
  pattern : ∀ r, WallPattern (θ r) bordism.toBordismB.carrier
  isWallBordism : ∀ r, IsWallBordism bordism.toBordismB (pattern r) (X.pattern r) (Y.pattern r)

namespace MixedBordism

/-- The classes present in a mixed bordism. -/
def classes (M : MixedBordism X Y) : Finset K :=
  M.cls.range_finite.toFinset

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- A class is present exactly when some point has it. -/
theorem mem_classes {M : MixedBordism X Y} {r : K} : r ∈ M.classes ↔ ∃ x, M.cls x = r :=
  M.cls.range_finite.mem_toFinset

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The classes of the incoming end are present. -/
theorem classes_subset_left (M : MixedBordism X Y) : X.classes ⊆ M.classes := fun r hr => by
  obtain ⟨x, rfl⟩ := MixedSurface.mem_classes.1 hr
  exact mem_classes.2 ⟨_, M.apply_inEnd x⟩

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The classes of the outgoing end are present. -/
theorem classes_subset_right (M : MixedBordism X Y) : Y.classes ⊆ M.classes := fun r hr => by
  obtain ⟨y, rfl⟩ := MixedSurface.mem_classes.1 hr
  exact mem_classes.2 ⟨_, M.apply_outEnd y⟩

/-- The part of a class, at a given weight. -/
abbrev part (M : MixedBordism X Y) (r : K) (n : ℤ) :
    ExtendedBordismB (X.part r).surface (Y.part r).surface :=
  extendedBordismPart M.bordism M.cls M.apply_inEnd M.apply_outEnd X.lagrangian Y.lagrangian r n

/-- The walls of the part of a class. -/
abbrev partPattern (M : MixedBordism X Y) (r : K) (n : ℤ) :
    WallPattern (θ r) (M.part r n).toBordismB.carrier :=
  patternPart (M.pattern r) M.cls r

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The part of a class is a wall bordism. -/
theorem isWallBordism_part (M : MixedBordism X Y) (r : K) (n : ℤ) :
    IsWallBordism (M.part r n).toBordismB (M.partPattern r n) (X.part r).pattern
      (Y.part r).pattern :=
  isWallBordism_bordismPart M.apply_inEnd M.apply_outEnd (M.isWallBordism r) X.lagrangian
    Y.lagrangian r

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The part of an absent class has no point. -/
theorem isEmpty_part (M : MixedBordism X Y) {r : K} (h : r ∉ M.classes) (n : ℤ) :
    IsEmpty (M.part r n).toBordismB.carrier :=
  ⟨fun x => h (mem_classes.2 ⟨x.1, x.2⟩)⟩

/-- The weight at the subspaces of the parts. -/
def splitWeight (M : MixedBordism X Y) : ℤ :=
  conjugatedWeight M.bordism X.lagrangian.total Y.lagrangian.total

end MixedBordism

variable {D : K → k} {Z : ∀ r, RTTheory k (θ r) (D r)} (val : ∀ r, WallValues (Z r))
  (hne : ∀ r, HasStates (θ r))

/-- Coordinates on the spaces of surfaces without points, kept by bordisms without points. -/
structure EmptyUnits (val : ∀ r, WallValues (Z r)) (hne : ∀ r, HasStates (θ r)) where
  /-- The coordinate. -/
  unit : ∀ (r : K) (X : CircleSurface (θ r)), IsEmpty X.surface.surface.carrier →
    circleSpace (val r) (hne r) X ≃ₗ[k] k
  wallMap_unit : ∀ (r : K) (X Y : CircleSurface (θ r)) (hX : IsEmpty X.surface.surface.carrier)
    (hY : IsEmpty Y.surface.surface.carrier) (V : ExtendedBordismB X.surface Y.surface)
    (W : WallPattern (θ r) V.toBordismB.carrier), IsEmpty V.toBordismB.carrier → V.weight = 0 →
      ∀ a, unit r Y hY ((wallMap (val r) (hne r) V W).hom a) = unit r X hX a

/-- The spaces of the parts of a mixed surface. -/
abbrev partSpace (X : MixedSurface θ) (r : K) : Type v :=
  circleSpace (val r) (hne r) (X.part r)

/-- The space of a mixed surface: the product over its classes. -/
def mixedSpace (X : MixedSurface θ) : ModuleCat.{v} k :=
  ModuleCat.of k (classProduct k X.classes (partSpace val hne X))

variable {val hne}

/-- The coordinates on the absent classes. -/
def EmptyUnits.units (u : EmptyUnits val hne) (X : MixedSurface θ) :
    ClassUnits k X.classes (partSpace val hne X) :=
  fun r h => u.unit r (X.part r) (X.isEmpty_part h)

/-- The map of a mixed bordism: the product of the maps of the parts at weight zero times the
power of the factor at the weight of the parts. -/
def mixedMap (κ : k) (u : EmptyUnits val hne) (M : MixedBordism X Y) :
    mixedSpace val hne X ⟶ mixedSpace val hne Y :=
  ModuleCat.ofHom (classValue κ M.splitWeight M.classes_subset_left M.classes_subset_right
    (u.units X) (u.units Y) fun r =>
      (wallMap (val r) (hne r) (M.part r 0) (M.partPattern r 0)).hom)

/-- The factor by which a change of weight changes the maps of walls of every class. -/
def IsWeightFactor (val : ∀ r, WallValues (Z r)) (hne : ∀ r, HasStates (θ r)) (κ : k) : Prop :=
  ∀ (r : K) (X Y : CircleSurface (θ r)) (V : BordismB X.surface.surface Y.surface.surface)
    (W : WallPattern (θ r) V.carrier) (n : ℤ), IsWallBordism V W X.pattern Y.pattern →
      wallMap (val r) (hne r) ⟨V, n⟩ W = κ ^ n • wallMap (val r) (hne r) ⟨V, 0⟩ W

variable (h : ∀ r, IsWallValue (Z r) (val r))

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The maps of two larger sets of classes agree. -/
theorem mixedMap_enlarge (κ : k) (u : EmptyUnits val hne) (M : MixedBordism X Y) {J : Finset K}
    (hJ : M.classes ⊆ J) :
    classValue κ M.splitWeight (M.classes_subset_left.trans hJ) (M.classes_subset_right.trans hJ)
        (u.units X) (u.units Y)
        (fun r => (wallMap (val r) (hne r) (M.part r 0) (M.partPattern r 0)).hom) =
      (mixedMap κ u M).hom :=
  classValue_enlarge κ _ M.classes_subset_left M.classes_subset_right hJ _ _ _ fun r _ hr a =>
    u.wallMap_unit r (X.part r) (Y.part r) (X.isEmpty_part fun h' => hr (M.classes_subset_left h'))
      (Y.isEmpty_part fun h' => hr (M.classes_subset_right h')) (M.part r 0) _
      (M.isEmpty_part hr 0) rfl a

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
include h in
/-- **Maps of mixed bordisms compose along gluings.** -/
theorem mixedMap_comp {κ : k} (hκ : κ ≠ 0) (hw : IsWeightFactor val hne κ)
    (u : EmptyUnits val hne) (M : MixedBordism X Y) (M' : MixedBordism Y U)
    (N : MixedBordism X U) {j₁ : M.bordism.toBordismB.carrier → N.bordism.toBordismB.carrier}
    {j₂ : M'.bordism.toBordismB.carrier → N.bordism.toBordismB.carrier}
    (hg : M.bordism.IsGluing M'.bordism N.bordism j₁ j₂) (hc₁ : ∀ x, N.cls (j₁ x) = M.cls x)
    (hc₂ : ∀ x, N.cls (j₂ x) = M'.cls x)
    (hW₁ : ∀ r ∈ N.classes, (M.pattern r).IsCarried j₁ (N.pattern r))
    (hW₂ : ∀ r ∈ N.classes, (M'.pattern r).IsCarried j₂ (N.pattern r)) :
    mixedMap κ u N = mixedMap κ u M ≫ mixedMap κ u M' := by
  have hJ₁ : M.classes ⊆ N.classes := fun r hr => by
    obtain ⟨x, rfl⟩ := MixedBordism.mem_classes.1 hr
    exact MixedBordism.mem_classes.2 ⟨_, hc₁ x⟩
  have hJ₂ : M'.classes ⊆ N.classes := fun r hr => by
    obtain ⟨x, rfl⟩ := MixedBordism.mem_classes.1 hr
    exact MixedBordism.mem_classes.2 ⟨_, hc₂ x⟩
  refine ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_comp, ← mixedMap_enlarge κ u M hJ₁, ← mixedMap_enlarge κ u M' hJ₂]
  refine (classValue_comp hκ _ _ _ _ _ _
    (partCorrection M.apply_inEnd M.apply_outEnd M'.apply_inEnd M'.apply_outEnd X.lagrangian
      Y.lagrangian U.lagrangian) ?_ fun r hr => ?_).symm
  · exact conjugatedWeight_eq_sub_sum_partCorrection M.apply_inEnd M.apply_outEnd M'.apply_inEnd
      M'.apply_outEnd X.lagrangian Y.lagrangian U.lagrangian
      (fun x => hJ₁ (MixedBordism.mem_classes.2 ⟨x, rfl⟩))
      (fun x => hJ₂ (MixedBordism.mem_classes.2 ⟨x, rfl⟩)) hg
  · have hg' := isGluing_extendedBordismPart M.apply_inEnd M.apply_outEnd M'.apply_inEnd
      M'.apply_outEnd N.apply_inEnd N.apply_outEnd X.lagrangian Y.lagrangian U.lagrangian hg hc₁
      hc₂ r 0 0
    rw [← ModuleCat.hom_comp, ← (h r).wallMap_comp (hne r) (M.part r 0) (M'.part r 0) _
      (M.partPattern r 0) (M'.partPattern r 0) (patternPart (N.pattern r) N.cls r)
      (M.isWallBordism_part r 0) (M'.isWallBordism_part r 0) (N.isWallBordism_part r 0) hg'
      (isCarried_patternPart (hW₁ r hr) r fun _ => rfl)
      (isCarried_patternPart (hW₂ r hr) r fun _ => rfl)]
    refine (congrArg ModuleCat.Hom.hom
      (hw r (X.part r) (U.part r) _ _ _ (N.isWallBordism_part r 0))).trans ?_
    rw [ModuleCat.hom_smul, zero_add, zero_sub]
    rfl

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
include h in
/-- **Homeomorphic mixed bordisms of one weight have one map.** -/
theorem mixedMap_congr (κ : k) (u : EmptyUnits val hne) (M M' : MixedBordism X Y)
    (e : M.bordism.toBordismB.carrier ≃ₜ M'.bordism.toBordismB.carrier) (he : IsOrientedRelEnds e)
    (hc : ∀ x, M'.cls (e x) = M.cls x)
    (hW : ∀ r ∈ M.classes, (M.pattern r).IsCarried e (M'.pattern r))
    (hn : M.bordism.weight = M'.bordism.weight) : mixedMap κ u M = mixedMap κ u M' := by
  have hJ : M.classes = M'.classes := Finset.ext fun r => by
    rw [MixedBordism.mem_classes, MixedBordism.mem_classes, e.exists_congr_left]
    refine exists_congr fun y => ?_
    rw [← hc]
    exact iff_of_eq (congrArg (M'.cls · = r) (e.apply_symm_apply y))
  refine ModuleCat.hom_ext ?_
  rw [← mixedMap_enlarge κ u M' hJ.ge]
  refine classValue_congr κ ?_ _ _ _ _ fun r hr => congrArg ModuleCat.Hom.hom ?_
  · simp only [MixedBordism.splitWeight, conjugatedWeight, hn, he.pushLagrangian_eq,
      he.pullLagrangian_eq]
  · exact (h r).wallMap_congr (hne r) (M.part r 0) (M'.part r 0) _ _ (fiberHomeomorph e hc r)
      (M.isWallBordism_part r 0) (M'.isWallBordism_part r 0)
      (isOrientedRelEnds_part he hc M.apply_inEnd M.apply_outEnd M'.apply_inEnd M'.apply_outEnd r)
      (isCarried_patternPart (hW r hr) r fun _ => rfl) rfl

/-- The product of a mixed surface with the interval. -/
def mixedProduct (X : MixedSurface θ) : MixedBordism X X where
  bordism := idCylinder X.surface
  cls := X.cls.comap ⟨cylinderProjection X.surface.surface,
    continuous_snd.comp (cylinderDiffeomorph X.surface.surface).continuous⟩
  apply_inEnd x := congrArg X.cls (congrArg Prod.snd
    (cylinderDiffeomorph_inCollar X.surface.surface (Manifold.halfLineMk 0, x)))
  apply_outEnd x := congrArg X.cls (congrArg Prod.snd
    (cylinderDiffeomorph_outCollar X.surface.surface (Manifold.halfLineMk 0, x)))
  pattern r := productPattern (X.pattern r)
  isWallBordism r := isWallBordism_productPattern (X.isTameOn r)

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
include h in
/-- **The product gives the identity.** -/
theorem mixedMap_product (κ : k) (u : EmptyUnits val hne) (X : MixedSurface θ) :
    mixedMap κ u (mixedProduct X) = 𝟙 _ := by
  have hJ : (mixedProduct X).classes = X.classes := Finset.ext fun r => by
    rw [MixedBordism.mem_classes, MixedSurface.mem_classes]
    exact ⟨fun ⟨w, hw⟩ => ⟨_, hw⟩, fun ⟨x, hx⟩ =>
      ⟨_, ((mixedProduct X).apply_inEnd x).trans hx⟩⟩
  have hn : (mixedProduct X).splitWeight = 0 := by
    have hL := isLagrangianB_surfaceIntersectionForm X.surface.isLagrangian
    have hA := isLagrangianB_surfaceIntersectionForm (isLagrangianB_splitLagrangian
      (J := X.classes) (fun x => MixedSurface.mem_classes.2 ⟨x, rfl⟩) X.lagrangian.isLagrangian)
    have : FiniteDimensional ℝ
        (AlgebraicTopology.singularCohomologyB ℝ X.surface.surface.carrier ℝ 1) :=
      AlgebraicTopology.singularCohomologyB.finite_one_of_compactSpace ℝ ℝ (𝓡 2) _
    show conjugatedWeight (ExtendedBordismB.cylinder X.surface.surface X.surface.isLagrangian
      X.surface.isLagrangian) X.lagrangian.total X.lagrangian.total = 0
    rw [conjugatedWeight_cylinder,
      LinearMap.BilinForm.maslovIndexB_self_right_of_isotropic _ _ hL.1,
      maslovIndexB_self_outer (isCupPairing_surfaceIntersectionForm _).isAlt hA hL]
    rfl
  refine ModuleCat.hom_ext ?_
  rw [← mixedMap_enlarge κ u (mixedProduct X) hJ.le]
  rw [classValue, hn, zpow_zero, one_smul,
    classTransfer_congr (g := fun r => LinearMap.id) _ _ _ _ fun r _ => ?_, classTransfer_id]
  · rfl
  · refine (congrArg ModuleCat.Hom.hom (((h r).wallMap_congr (hne r) ((mixedProduct X).part r 0)
      (idCylinder (X.part r).surface) _ (productPattern (X.part r).pattern)
      (cylinderPartDiffeomorph (mixedProduct X).apply_inEnd (mixedProduct X).apply_outEnd
        r).toHomeomorph
      ((mixedProduct X).isWallBordism_part r 0) (isWallBordism_productPattern (X.part r).isTameOn)
      (isOrientedRelEnds_diffeomorph _
        (isBordismEquiv_cylinderPartDiffeomorph _ _ r).1
        (isBordismEquiv_cylinderPartDiffeomorph _ _ r).apply_inEnd
        (isBordismEquiv_cylinderPartDiffeomorph _ _ r).apply_outEnd)
      (isCarried_productPattern_part _ _ (X.pattern r) r) rfl).trans
        ((h r).wallMap_product (hne r) (X.part r)))).trans ?_
    rfl

end FieldTheoryResults.RTDefect

end
