/-
The spaces of surfaces with several classes are coherent for disjoint unions.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedCanonical

/-!
# Coherence at the mixed level

The isomorphisms of the spaces of unions of mixed surfaces are associative, symmetric and unital,
the canonical isomorphisms acting by their maps.  Class by class this is the coherence of the
spaces of surfaces with circles.

## Main definitions and results

* `FieldTheoryResults.RTDefect.mixedEmptyIso`: the space of a mixed surface without points is the line.
* `FieldTheoryResults.RTDefect.mixedSumIso_assoc`, `FieldTheoryResults.RTDefect.mixedSumIso_comm`,
  `FieldTheoryResults.RTDefect.mixedSumIso_emptyUnion`, `FieldTheoryResults.RTDefect.mixedSumIso_unionEmpty`:
  coherence.
-/

open Set Function CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)} {D : K → k}
  {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (h : ∀ r, IsWallValue (Z r) (val r))
  (X Y U E : MixedSurface θ) (r : K)

section Empty

variable (hE : IsEmpty E.surface.surface.carrier)

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
include hE in
/-- A mixed surface without points has no class. -/
theorem MixedSurface.not_mem_classes_of_isEmpty : r ∉ E.classes := fun hr => by
  obtain ⟨x, -⟩ := MixedSurface.mem_classes.1 hr
  exact hE.false x

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
include hE in
/-- A mixed surface without points has no numbered class. -/
theorem MixedSurface.isEmpty_fin_classes : IsEmpty (Fin E.classes.card) :=
  ⟨fun i => E.not_mem_classes_of_isEmpty _ hE (classIndex_mem E.classes i)⟩

variable (val hne) in
/-- The space of a mixed surface without points is the line. -/
def mixedEmptyIso : 𝟙_ (ModuleCat.{v} k) ≅ mixedSpace val hne E :=
  have := E.isEmpty_fin_classes hE
  (PiTensorProduct.isEmptyEquiv (Fin E.classes.card)).symm.toModuleIso

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The distinguished vector is the empty product. -/
theorem mixedEmptyIso_one :
    (mixedEmptyIso val hne E hE).hom.hom (1 : k) =
      classTprod k E.classes (0 : ∀ r, partSpace val hne E r) := by
  have := E.isEmpty_fin_classes hE
  refine (PiTensorProduct.isEmptyEquiv (Fin E.classes.card)).injective ?_
  show PiTensorProduct.isEmptyEquiv _ ((PiTensorProduct.isEmptyEquiv _).symm (1 : k)) = _
  rw [LinearEquiv.apply_symm_apply, classTprod, PiTensorProduct.isEmptyEquiv_apply_tprod]

end Empty

include h

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The parts of the associativity are coherent. -/
theorem partSum_assoc :
    ((partSum (val := val) (hne := hne) X Y h r).hom ▷ circleSpace (val r) (hne r) (U.part r)) ≫
        (partSum (val := val) (hne := hne) (X.sum Y) U h r).hom ≫
          renameMap (val r) (hne r) ((MixedIso.sumAssoc X Y U).part (isPartwise_sumAssoc X Y U) r) =
      (α_ _ _ _).hom ≫
        (circleSpace (val r) (hne r) (X.part r) ◁ (partSum (val := val) (hne := hne) Y U h r).hom) ≫
          (partSum (val := val) (hne := hne) X (Y.sum U) h r).hom := by
  simp only [partSum, Iso.trans_hom, IsWallValue.renameIso, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have hl := (h r).circleSpaceSum_renameMap (hne r) (X.sumPartIso Y r) (CircleIso.refl (U.part r))
  rw [(h r).renameMap_refl, tensorHom_id] at hl
  have hr := (h r).circleSpaceSum_renameMap (hne r) (CircleIso.refl (X.part r)) (Y.sumPartIso U r)
  rw [(h r).renameMap_refl, id_tensorHom] at hr
  rw [reassoc_of% hl, reassoc_of% hr, ← reassoc_of% ((h r).circleSpaceSum_assoc (hne r) (X.part r)
    (Y.part r) (U.part r))]
  simp only [(h r).renameMap_trans]
  refine congrArg (fun g => _ ≫ _ ≫ renameMap (val r) (hne r) g) (CircleIso.ext ?_)
  refine Diffeomorph.ext fun z => Subtype.ext ?_
  rcases z with (x | y) | z <;> rfl

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The parts of the symmetry are coherent. -/
theorem partSum_comm :
    (partSum (val := val) (hne := hne) X Y h r).hom ≫
        renameMap (val r) (hne r) ((MixedIso.sumComm X Y).part (isPartwise_sumComm X Y) r) =
      (β_ _ _).hom ≫ (partSum (val := val) (hne := hne) Y X h r).hom := by
  simp only [partSum, Iso.trans_hom, IsWallValue.renameIso, Category.assoc]
  rw [← reassoc_of% ((h r).circleSpaceSum_comm (hne r) (X.part r) (Y.part r))]
  simp only [(h r).renameMap_trans]
  refine congrArg (fun g => _ ≫ renameMap (val r) (hne r) g) (CircleIso.ext ?_)
  refine Diffeomorph.ext fun z => Subtype.ext ?_
  rcases z with x | y <;> rfl

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The parts of the left unit are coherent. -/
theorem partSum_emptyUnion (hE : IsEmpty E.surface.surface.carrier) :
    (partSum (val := val) (hne := hne) E Y h r).hom ≫
        renameMap (val r) (hne r)
          ((MixedIso.emptyUnion Y E hE).part (isPartwise_emptyUnion Y E hE) r) =
      (((h r).emptyCoordinate (Z r) (hne r) (E.part r) (E.isEmpty_part_of_isEmpty r hE)).hom ▷
          circleSpace (val r) (hne r) (Y.part r)) ≫ (λ_ _).hom := by
  simp only [partSum, Iso.trans_hom, IsWallValue.renameIso, Category.assoc]
  rw [← (h r).circleSpaceSum_emptyUnion, (h r).renameMap_trans]
  refine congrArg (fun g => _ ≫ renameMap (val r) (hne r) g) (CircleIso.ext ?_)
  refine Diffeomorph.ext fun z => ?_
  rcases z with x | y
  exacts [hE.elim x.1, rfl]

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The parts of the right unit are coherent. -/
theorem partSum_unionEmpty (hE : IsEmpty E.surface.surface.carrier) :
    (partSum (val := val) (hne := hne) X E h r).hom ≫
        renameMap (val r) (hne r)
          ((MixedIso.unionEmpty X E hE).part (isPartwise_unionEmpty X E hE) r) =
      (circleSpace (val r) (hne r) (X.part r) ◁
          ((h r).emptyCoordinate (Z r) (hne r) (E.part r) (E.isEmpty_part_of_isEmpty r hE)).hom) ≫
        (ρ_ _).hom := by
  simp only [partSum, Iso.trans_hom, IsWallValue.renameIso, Category.assoc]
  rw [← (h r).circleSpaceSum_unionEmpty, (h r).renameMap_trans]
  refine congrArg (fun g => _ ≫ renameMap (val r) (hne r) g) (CircleIso.ext ?_)
  refine Diffeomorph.ext fun z => ?_
  rcases z with x | y
  exacts [rfl, hE.elim y.1]

variable {κ : k} (u : EmptyUnits val hne) (hu : u.IsMultiplicative h)

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
include hu in
/-- **The unions are associative.** -/
theorem mixedSumIso_assoc :
    ((mixedSumIso X Y h u).hom ▷ mixedSpace val hne U) ≫ (mixedSumIso (X.sum Y) U h u).hom ≫
        mixedRename κ u (MixedIso.sumAssoc X Y U) =
      (α_ _ _ _).hom ≫ (mixedSpace val hne X ◁ (mixedSumIso Y U h u).hom) ≫
        (mixedSumIso X (Y.sum U) h u).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext_threefold fun a b c => ?_)
  let g := MixedIso.sumAssoc X Y U
  show (mixedRename κ u g).hom
      (classSum ((X.sum Y).classes_subset_sum_left U) ((X.sum Y).classes_subset_sum_right U)
        (u.units (X.sum Y)) (u.units U) (partSumEquiv (X.sum Y) U h)
        (classSum (X.classes_subset_sum_left Y) (X.classes_subset_sum_right Y) (u.units X)
          (u.units Y) (partSumEquiv X Y h) (a ⊗ₜ b) ⊗ₜ c)) =
    classSum (X.classes_subset_sum_left (Y.sum U)) (X.classes_subset_sum_right (Y.sum U))
      (u.units X) (u.units (Y.sum U)) (partSumEquiv X (Y.sum U) h)
      (a ⊗ₜ classSum (Y.classes_subset_sum_left U) (Y.classes_subset_sum_right U) (u.units Y)
        (u.units U) (partSumEquiv Y U h) (b ⊗ₜ c))
  rw [mixedRename_hom h κ u g (isPartwise_sumAssoc X Y U)]
  exact classSum_assoc (isSumUnits_partSum X Y h u hu) (isSumUnits_partSum (X.sum Y) U h u hu)
    (isSumUnits_partSum Y U h u hu) (isSumUnits_partSum X (Y.sum U) h u hu)
    g.cylinder.classes_subset_left g.cylinder.classes_subset_right
    (fun r _ a b c => congrArg (fun f => f.hom ((a ⊗ₜ b) ⊗ₜ c)) (partSum_assoc h X Y U r)) a b c

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
include hu in
/-- **The unions are symmetric.** -/
theorem mixedSumIso_comm :
    (mixedSumIso X Y h u).hom ≫ mixedRename κ u (MixedIso.sumComm X Y) =
      (β_ _ _).hom ≫ (mixedSumIso Y X h u).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
  let g := MixedIso.sumComm X Y
  show (mixedRename κ u g).hom
      (classSum (X.classes_subset_sum_left Y) (X.classes_subset_sum_right Y) (u.units X)
        (u.units Y) (partSumEquiv X Y h) (a ⊗ₜ b)) =
    classSum (Y.classes_subset_sum_left X) (Y.classes_subset_sum_right X) (u.units Y)
      (u.units X) (partSumEquiv Y X h) (b ⊗ₜ a)
  rw [mixedRename_hom h κ u g (isPartwise_sumComm X Y)]
  exact classSum_comm (isSumUnits_partSum X Y h u hu) (isSumUnits_partSum Y X h u hu)
    g.cylinder.classes_subset_left g.cylinder.classes_subset_right
    (fun r _ a b => congrArg (fun f => f.hom (a ⊗ₜ b)) (partSum_comm h X Y r)) a b

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **A mixed surface without points is a unit on the left.** -/
theorem mixedSumIso_emptyUnion (hE : IsEmpty E.surface.surface.carrier) :
    ((mixedEmptyIso val hne E hE).hom ▷ mixedSpace val hne Y) ≫
        (mixedSumIso E Y h (emptyUnits h hne)).hom ≫
          mixedRename κ (emptyUnits h hne) (MixedIso.emptyUnion Y E hE) =
      (λ_ _).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext_ring (LinearMap.ext fun b => ?_)))
  let g := MixedIso.emptyUnion Y E hE
  let u := emptyUnits h hne
  show (mixedRename κ u g).hom
      (classSum (E.classes_subset_sum_left Y) (E.classes_subset_sum_right Y) (u.units E)
        (u.units Y) (partSumEquiv E Y h) ((mixedEmptyIso val hne E hE).hom.hom (1 : k) ⊗ₜ b)) =
    (1 : k) • b
  rw [mixedEmptyIso_one E hE, mixedRename_hom h κ u g (isPartwise_emptyUnion Y E hE), one_smul]
  refine classSum_left_unit (fun r => E.not_mem_classes_of_isEmpty r hE)
    (isSumUnits_partSum E Y h u (isMultiplicative_emptyUnits h)) g.cylinder.classes_subset_left
    g.cylinder.classes_subset_right (fun r _ b => ?_) _ b
  refine (congrArg (fun f => f.hom
    ((u.units E r (E.not_mem_classes_of_isEmpty r hE)).symm 1 ⊗ₜ b))
    (partSum_emptyUnion h Y E r hE)).trans ?_
  show (u.units E r (E.not_mem_classes_of_isEmpty r hE))
    ((u.units E r (E.not_mem_classes_of_isEmpty r hE)).symm 1) • b = b
  rw [LinearEquiv.apply_symm_apply, one_smul]

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **A mixed surface without points is a unit on the right.** -/
theorem mixedSumIso_unionEmpty (hE : IsEmpty E.surface.surface.carrier) :
    (mixedSpace val hne X ◁ (mixedEmptyIso val hne E hE).hom) ≫
        (mixedSumIso X E h (emptyUnits h hne)).hom ≫
          mixedRename κ (emptyUnits h hne) (MixedIso.unionEmpty X E hE) =
      (ρ_ _).hom := by
  refine ModuleCat.hom_ext (TensorProduct.ext (LinearMap.ext fun a => LinearMap.ext_ring ?_))
  let g := MixedIso.unionEmpty X E hE
  let u := emptyUnits h hne
  show (mixedRename κ u g).hom
      (classSum (X.classes_subset_sum_left E) (X.classes_subset_sum_right E) (u.units X)
        (u.units E) (partSumEquiv X E h) (a ⊗ₜ (mixedEmptyIso val hne E hE).hom.hom (1 : k))) =
    (1 : k) • a
  rw [mixedEmptyIso_one E hE, mixedRename_hom h κ u g (isPartwise_unionEmpty X E hE), one_smul]
  refine classSum_right_unit (fun r => E.not_mem_classes_of_isEmpty r hE)
    (isSumUnits_partSum X E h u (isMultiplicative_emptyUnits h)) g.cylinder.classes_subset_left
    g.cylinder.classes_subset_right (fun r _ a => ?_) _ a
  refine (congrArg (fun f => f.hom
    (a ⊗ₜ (u.units E r (E.not_mem_classes_of_isEmpty r hE)).symm 1))
    (partSum_unionEmpty h X E r hE)).trans ?_
  show (u.units E r (E.not_mem_classes_of_isEmpty r hE))
    ((u.units E r (E.not_mem_classes_of_isEmpty r hE)).symm 1) • a = a
  rw [LinearEquiv.apply_symm_apply, one_smul]

end FieldTheoryResults.RTDefect

end
