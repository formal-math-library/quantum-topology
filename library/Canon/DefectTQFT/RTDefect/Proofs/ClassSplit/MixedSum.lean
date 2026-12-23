/-
Disjoint unions of surfaces and bordisms with several classes.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.EmptySum
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedRename
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.ProductSum
import Canon.Lemmas.FieldTheoryResults.RTDefect.ClassSplit.SumParts

/-!
# Unions of mixed surfaces

The union of two mixed surfaces carries on the part of each class the union of the two parts, with
the direct sum of the chosen subspaces.  Its space is the tensor product of their spaces, naturally
for the maps of unions of mixed bordisms.

## Main definitions and results

* `FieldTheoryResults.RTDefect.MixedSurface.sum`, `FieldTheoryResults.RTDefect.MixedBordism.sum`: the unions.
* `FieldTheoryResults.RTDefect.EmptyUnits.IsMultiplicative`: coordinates multiply over unions.
* `FieldTheoryResults.RTDefect.mixedSumIso`, `FieldTheoryResults.RTDefect.mixedSumIso_natural`: the isomorphism and
  its naturality.
-/

open Set Function Filter Topology TopologicalSpace CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

/-- Two locally constant functions make one on the disjoint union. -/
def sumClass {X Y K : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : LocallyConstant X K)
    (g : LocallyConstant Y K) : LocallyConstant (X ⊕ Y) K :=
  ⟨Sum.elim f g, fun s => isOpen_sum_iff.2 ⟨f.isLocallyConstant s, g.isLocallyConstant s⟩⟩

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)}

variable (X Y : MixedSurface θ)

/-- The disjoint union of two mixed surfaces. -/
def MixedSurface.sum : MixedSurface θ where
  surface := X.surface.sum Y.surface
  cls := sumClass X.cls Y.cls
  pattern r := sumPattern (X.pattern r) (Y.pattern r)
  isTameOn r :=
    isTameOn_sumPattern (X.isTameOn r) (Y.isTameOn r) (fun _ _ => trivial) fun _ _ => trivial
  lagrangian := (exists_partLagrangians_sum (c := sumClass X.cls Y.cls) (fun _ => rfl)
    (fun _ => rfl) X.lagrangian Y.lagrangian).choose

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The classes of the first summand are classes of the union. -/
theorem MixedSurface.classes_subset_sum_left : X.classes ⊆ (X.sum Y).classes := fun r hr => by
  obtain ⟨x, rfl⟩ := MixedSurface.mem_classes.1 hr
  exact MixedSurface.mem_classes.2 ⟨Sum.inl x, rfl⟩

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The classes of the second summand are classes of the union. -/
theorem MixedSurface.classes_subset_sum_right : Y.classes ⊆ (X.sum Y).classes := fun r hr => by
  obtain ⟨y, rfl⟩ := MixedSurface.mem_classes.1 hr
  exact MixedSurface.mem_classes.2 ⟨Sum.inr y, rfl⟩

/-- The union of the parts of a class is the part of the union. -/
def MixedSurface.sumPartIso (r : K) : CircleIso ((X.part r).sum (Y.part r)) ((X.sum Y).part r) where
  toDiffeomorph := fiberSumDiffeomorph (I := 𝓡 2) (fun _ => rfl) (fun _ => rfl) r
  preserves := preserves_fiberSumDiffeomorph _ _ r X.surface.surface.orientation
    Y.surface.surface.orientation
  comap_lagrangian := ((exists_partLagrangians_sum (c := sumClass X.cls Y.cls) (fun _ => rfl)
    (fun _ => rfl) X.lagrangian Y.lagrangian).choose_spec.2 r).symm
  isCarried := isCarried_sumPattern_part (fun _ => rfl) (fun _ => rfl) (X.pattern r) (Y.pattern r) r

variable {X Y} {X' Y' : MixedSurface θ}

/-- The disjoint union of two mixed bordisms. -/
def MixedBordism.sum (M : MixedBordism X X') (M' : MixedBordism Y Y') :
    MixedBordism (X.sum Y) (X'.sum Y') where
  bordism := M.bordism.sum M'.bordism
  cls := sumClass M.cls M'.cls
  apply_inEnd x := by
    rcases x with x | y
    exacts [M.apply_inEnd x, M'.apply_inEnd y]
  apply_outEnd x := by
    rcases x with x | y
    exacts [M.apply_outEnd x, M'.apply_outEnd y]
  pattern r := sumPattern (M.pattern r) (M'.pattern r)
  isWallBordism r := (M.isWallBordism r).sum (M'.isWallBordism r)

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The classes of the first bordism are classes of the union. -/
theorem MixedBordism.classes_subset_sum_left (M : MixedBordism X X') (M' : MixedBordism Y Y') :
    M.classes ⊆ (M.sum M').classes := fun r hr => by
  obtain ⟨x, rfl⟩ := MixedBordism.mem_classes.1 hr
  exact MixedBordism.mem_classes.2 ⟨Sum.inl x, rfl⟩

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The classes of the second bordism are classes of the union. -/
theorem MixedBordism.classes_subset_sum_right (M : MixedBordism X X') (M' : MixedBordism Y Y') :
    M'.classes ⊆ (M.sum M').classes := fun r hr => by
  obtain ⟨x, rfl⟩ := MixedBordism.mem_classes.1 hr
  exact MixedBordism.mem_classes.2 ⟨Sum.inr x, rfl⟩

variable {D : K → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (h : ∀ r, IsWallValue (Z r) (val r))

/-- The coordinates of unions of surfaces without points are the products of the coordinates. -/
def EmptyUnits.IsMultiplicative (u : EmptyUnits val hne) : Prop :=
  ∀ (r : K) (X Y : CircleSurface (θ r)) (hX : IsEmpty X.surface.surface.carrier)
    (hY : IsEmpty Y.surface.surface.carrier) (hXY : IsEmpty (X.sum Y).surface.surface.carrier) a b,
      u.unit r (X.sum Y) hXY (((h r).circleSpaceSum (val r) (hne r) X Y
        ((h r).stateProj_join X Y)).hom (a ⊗ₜ b)) = u.unit r X hX a * u.unit r Y hY b

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The coordinates of a theory multiply over unions. -/
theorem isMultiplicative_emptyUnits : (emptyUnits h hne).IsMultiplicative h := by
  intro r X Y hX hY hXY a b
  have e := congrArg (fun f => f.hom (a ⊗ₜ b))
    ((h r).circleSpaceSum_emptyCoordinate (Z r) (hne r) X Y hX hY hXY)
  exact e

variable (u : EmptyUnits val hne) (X Y)

/-- The space of the part of a union, as a tensor product. -/
def partSum (r : K) :
    circleSpace (val r) (hne r) (X.part r) ⊗ circleSpace (val r) (hne r) (Y.part r) ≅
      circleSpace (val r) (hne r) ((X.sum Y).part r) :=
  (h r).circleSpaceSum (val r) (hne r) (X.part r) (Y.part r) ((h r).stateProj_join _ _) ≪≫
    (h r).renameIso (hne r) (X.sumPartIso Y r)

/-- The identification of the part of a union with a tensor product, as linear maps. -/
def partSumEquiv (r : K) :
    partSpace val hne X r ⊗[k] partSpace val hne Y r ≃ₗ[k] partSpace val hne (X.sum Y) r :=
  (partSum X Y h r).toLinearEquiv

/-- The space of a union is the tensor product of the spaces. -/
def mixedSumIso : mixedSpace val hne X ⊗ mixedSpace val hne Y ≅ mixedSpace val hne (X.sum Y) :=
  (classSum (X.classes_subset_sum_left Y) (X.classes_subset_sum_right Y) (u.units X) (u.units Y)
    (partSumEquiv X Y h)).toModuleIso

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- The identifications of the parts multiply the coordinates. -/
theorem isSumUnits_partSum (hu : u.IsMultiplicative h) :
    IsSumUnits (partSumEquiv X Y h) (u.units X) (u.units Y) (u.units (X.sum Y)) := by
  intro r hs ht hr a b
  have hXY : IsEmpty ((X.part r).sum (Y.part r)).surface.surface.carrier :=
    have := X.isEmpty_part hs
    have := Y.isEmpty_part ht
    inferInstanceAs (IsEmpty ((X.part r).surface.surface.carrier ⊕
      (Y.part r).surface.surface.carrier))
  refine Eq.trans ?_ (hu r (X.part r) (Y.part r) (X.isEmpty_part hs) (Y.isEmpty_part ht) hXY a b)
  exact u.wallMap_unit r ((X.part r).sum (Y.part r)) ((X.sum Y).part r) hXY
    ((X.sum Y).isEmpty_part hr) (X.sumPartIso Y r).cylinder (X.sumPartIso Y r).pattern
    ⟨fun x => ((X.sum Y).isEmpty_part hr).false
      (cylinderDiffeomorph ((X.sum Y).part r).surface.surface x).2⟩ rfl _

variable {X Y}

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The exponent of a union is the sum of the exponents. -/
theorem splitWeight_sum (M : MixedBordism X X') (M' : MixedBordism Y Y') :
    (M.sum M').splitWeight = M.splitWeight + M'.splitWeight := by
  have e : ∀ (X Y : MixedSurface θ), (X.sum Y).lagrangian.total =
      sumLagrangian X.lagrangian.total Y.lagrangian.total := fun X Y =>
    (exists_partLagrangians_sum (c := sumClass X.cls Y.cls) (fun _ => rfl)
      (fun _ => rfl) X.lagrangian Y.lagrangian).choose_spec.1
  simp only [MixedBordism.splitWeight, e]
  exact conjugatedWeight_sum M.bordism M'.bordism _ _ _ _

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **The isomorphism of unions is natural.** -/
theorem mixedSumIso_natural {κ : k} (hκ : κ ≠ 0) (hu : u.IsMultiplicative h)
    (M : MixedBordism X X') (M' : MixedBordism Y Y') :
    (mixedMap κ u M ⊗ₘ mixedMap κ u M') ≫ (mixedSumIso X' Y' h u).hom =
      (mixedSumIso X Y h u).hom ≫ mixedMap κ u (M.sum M') := by
  refine ModuleCat.hom_ext ?_
  have hM := mixedMap_enlarge κ u M (M.classes_subset_sum_left M')
  have hM' := mixedMap_enlarge κ u M' (M.classes_subset_sum_right M')
  have hs : ∀ X Y : MixedSurface θ, (mixedSumIso (val := val) (hne := hne) X Y h u).hom.hom =
      (classSum (X.classes_subset_sum_left Y) (X.classes_subset_sum_right Y) (u.units X) (u.units Y)
        (partSumEquiv X Y h)).toLinearMap := fun X Y => rfl
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, hs, hs, ModuleCat.hom_tensorHom, ← hM, ← hM',
    show (mixedMap κ u (M.sum M')).hom = classValue κ (M.sum M').splitWeight
      (M.sum M').classes_subset_left (M.sum M').classes_subset_right (u.units (X.sum Y))
      (u.units (X'.sum Y')) (fun r => (wallMap (val r) (hne r) ((M.sum M').part r 0)
        ((M.sum M').partPattern r 0)).hom) from rfl, splitWeight_sum]
  refine (classSum_classValue hκ M.splitWeight M'.splitWeight
    (M.sum M').classes_subset_left (M.sum M').classes_subset_right
    (isSumUnits_partSum X Y h u hu) (isSumUnits_partSum X' Y' h u hu) fun r _ a b => ?_).symm
  let d := fiberSumDiffeomorph (I := 𝓡∂ (2 + 1)) (cX := M.cls) (cY := M'.cls)
    (c := sumClass M.cls M'.cls) (fun _ => rfl) (fun _ => rfl) r
  have he : IsOrientedRelEnds
      (V := ((M.part r 0).sum (M'.part r 0)).toBordismB.relabelOut
        (X'.sumPartIso Y' r).toDiffeomorph (X'.sumPartIso Y' r).preserves)
      (V' := ((M.sum M').part r 0).toBordismB.relabelIn
        (X.sumPartIso Y r).toDiffeomorph (X.sumPartIso Y r).preserves) d.toHomeomorph := by
    refine isOrientedRelEnds_diffeomorph
      (V := ((M.part r 0).sum (M'.part r 0)).toBordismB.relabelOut
        (X'.sumPartIso Y' r).toDiffeomorph (X'.sumPartIso Y' r).preserves)
      (V' := ((M.sum M').part r 0).toBordismB.relabelIn
        (X.sumPartIso Y r).toDiffeomorph (X.sumPartIso Y r).preserves) d
        (preserves_fiberSumDiffeomorph (I := 𝓡∂ (2 + 1)) _ _ r
      M.bordism.toBordismB.orientation M'.bordism.toBordismB.orientation)
      (fun x => Subtype.ext (by rcases x with x | x <;> rfl)) fun y => ?_
    obtain ⟨x, rfl⟩ := (X'.sumPartIso Y' r).toDiffeomorph.surjective y
    refine Eq.trans (congrArg (fun z => d (((M.part r 0).sum (M'.part r 0)).toBordismB.outEnd z))
      ((X'.sumPartIso Y' r).toDiffeomorph.symm_apply_apply x)) ?_
    exact Subtype.ext (by rcases x with x | x <;> rfl)
  have hsq := (h r).renameMap_square (hne r) (X.sumPartIso Y r) (X'.sumPartIso Y' r)
    ((M.part r 0).sum (M'.part r 0)) ((M.sum M').part r 0)
    (sumPattern (M.partPattern r 0) (M'.partPattern r 0)) ((M.sum M').partPattern r 0)
    ((M.isWallBordism_part r 0).sum (M'.isWallBordism_part r 0))
    ((M.sum M').isWallBordism_part r 0) d.toHomeomorph he
    (isCarried_sumPattern_part (I := 𝓡∂ (2 + 1)) (fun _ => rfl) (fun _ => rfl) (M.pattern r)
      (M'.pattern r) r)
    (add_zero 0)
  have hn := (h r).circleSpaceSum_natural (hne := hne r) (M.part r 0) (M'.part r 0)
    (M.partPattern r 0) (M'.partPattern r 0) (M.isWallBordism_part r 0)
    (M'.isWallBordism_part r 0)
  have key : (partSum (val := val) (hne := hne) X Y h r).hom ≫
      wallMap (val r) (hne r) ((M.sum M').part r 0) ((M.sum M').partPattern r 0) =
      (wallMap (val r) (hne r) (M.part r 0) (M.partPattern r 0) ⊗ₘ
        wallMap (val r) (hne r) (M'.part r 0) (M'.partPattern r 0)) ≫
          (partSum X' Y' h r).hom := by
    simp only [partSum, Iso.trans_hom, IsWallValue.renameIso, Category.assoc]
    erw [← hsq, reassoc_of% hn]
  exact congrArg (fun f => f.hom (a ⊗ₜ b)) key

end FieldTheoryResults.RTDefect

end
