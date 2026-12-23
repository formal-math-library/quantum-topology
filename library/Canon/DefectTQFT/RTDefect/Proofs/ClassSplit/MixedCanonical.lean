/-
The canonical isomorphisms of disjoint unions of surfaces with several classes.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedPartwise
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedSum
import Canon.DefectTQFT.RTDefect.Proofs.Value.Coherence
import Canon.DefectTQFT.RTDefect.Proofs.Value.RenameSum

/-!
# Canonical isomorphisms of unions of mixed surfaces

Unions of mixed surfaces are associative and symmetric and a mixed surface without points is a
unit, by diffeomorphisms that respect the subspaces chosen on the parts, and unions of
isomorphisms act as tensor products.

## Main definitions and results

* `FieldTheoryResults.RTDefect.MixedIso.sumCongr`, `FieldTheoryResults.RTDefect.MixedIso.sumAssoc`,
  `FieldTheoryResults.RTDefect.MixedIso.sumComm`, `FieldTheoryResults.RTDefect.MixedIso.emptyUnion`,
  `FieldTheoryResults.RTDefect.MixedIso.unionEmpty`: the isomorphisms.
* `FieldTheoryResults.RTDefect.mixedSumIso_rename`: a union of isomorphisms acts as the tensor product.
* `FieldTheoryResults.RTDefect.isPartwise_sumAssoc`, `FieldTheoryResults.RTDefect.isPartwise_sumComm`,
  `FieldTheoryResults.RTDefect.isPartwise_emptyUnion`, `FieldTheoryResults.RTDefect.isPartwise_unionEmpty`: they
  respect the parts.
-/

open Set Function CategoryTheory MonoidalCategory BordismB DGGPR
open DefectTQFT DefectTQFT.RTDefect
open FurtherNotions.RTDefect (cylinderSum preserves_cylinderSum)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w} {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)}
  {X Y U X' Y' : MixedSurface θ}

namespace MixedIso

/-- The union of two isomorphisms of mixed surfaces. -/
def sumCongr (g : MixedIso X X') (g' : MixedIso Y Y') : MixedIso (X.sum Y) (X'.sum Y') where
  toDiffeomorph := ClosedOrientedManifold.sumCongr g.toDiffeomorph g'.toDiffeomorph
  preserves := ClosedOrientedManifold.preserves_sumCongr g.preserves g'.preserves
  comap_lagrangian := (SurfaceIso.sumCongr
    (S := DecoratedSurface.ofExtended (C := PUnit.{1}) X.surface)
    (T := DecoratedSurface.ofExtended X'.surface)
    (S' := DecoratedSurface.ofExtended Y.surface) (T' := DecoratedSurface.ofExtended Y'.surface)
    ⟨g.toDiffeomorph, g.preserves, image_empty _, g.comap_lagrangian⟩
    ⟨g'.toDiffeomorph, g'.preserves, image_empty _, g'.comap_lagrangian⟩).comap_lagrangian
  cls_apply x := by
    rcases x with x | y
    exacts [g.cls_apply x, g'.cls_apply y]
  isCarried r := isCarried_sumMap (g.isCarried r) (g'.isCarried r)

variable (X Y U)

/-- The associativity of unions of mixed surfaces. -/
def sumAssoc : MixedIso ((X.sum Y).sum U) (X.sum (Y.sum U)) where
  toDiffeomorph :=
    ClosedOrientedManifold.sumAssoc X.surface.surface Y.surface.surface U.surface.surface
  preserves := ClosedOrientedManifold.preserves_sumAssoc _ _ _
  comap_lagrangian := sumLagrangian_comap_sumAssoc _ _ _
  cls_apply x := by rcases x with (x | y) | z <;> rfl
  isCarried r := (CircleIso.sumAssoc (X.circles r) (Y.circles r) (U.circles r)).isCarried

/-- The symmetry of unions of mixed surfaces. -/
def sumComm : MixedIso (X.sum Y) (Y.sum X) where
  toDiffeomorph := ClosedOrientedManifold.sumComm X.surface.surface Y.surface.surface
  preserves := ClosedOrientedManifold.preserves_sumComm _ _
  comap_lagrangian := sumLagrangian_comap_sumComm _ _
  cls_apply x := by rcases x with x | y <;> rfl
  isCarried r := (CircleIso.sumComm (X.circles r) (Y.circles r)).isCarried

/-- A mixed surface without points is a unit on the left. -/
def emptyUnion (E : MixedSurface θ) (hE : IsEmpty E.surface.surface.carrier) :
    MixedIso (E.sum Y) Y :=
  let g := @FieldTheoryResults.RTDefect.emptyUnionIso PUnit.{1} (DecoratedSurface.ofExtended E.surface)
    (DecoratedSurface.ofExtended Y.surface) hE
  { toDiffeomorph := g.toDiffeomorph
    preserves := g.preserves
    comap_lagrangian := g.comap_lagrangian
    cls_apply := by
      rintro (x | y)
      exacts [hE.elim x, rfl]
    isCarried := fun r => (CircleIso.emptyUnion (Y.circles r) (E.circles r) hE).isCarried }

/-- A mixed surface without points is a unit on the right. -/
def unionEmpty (E : MixedSurface θ) (hE : IsEmpty E.surface.surface.carrier) :
    MixedIso (X.sum E) X :=
  let g := @FieldTheoryResults.RTDefect.unionEmptyIso PUnit.{1} (DecoratedSurface.ofExtended X.surface)
    (DecoratedSurface.ofExtended E.surface) hE
  { toDiffeomorph := g.toDiffeomorph
    preserves := g.preserves
    comap_lagrangian := g.comap_lagrangian
    cls_apply := by
      rintro (x | y)
      exacts [rfl, hE.elim y]
    isCarried := fun r => (CircleIso.unionEmpty (X.circles r) (E.circles r) hE).isCarried }

end MixedIso

section Parts

variable (X Y U) (r : K)

/-- The part of the associativity, through the unions of the parts. -/
def assocPart : CircleIso (((X.sum Y).sum U).part r) ((X.sum (Y.sum U)).part r) :=
  (((X.sumPartIso Y r).sumCongr (CircleIso.refl (U.part r))).trans
      ((X.sum Y).sumPartIso U r)).symm.trans
    ((CircleIso.sumAssoc (X.part r) (Y.part r) (U.part r)).trans
      (((CircleIso.refl (X.part r)).sumCongr (Y.sumPartIso U r)).trans
        (X.sumPartIso (Y.sum U) r)))

/-- The part of the symmetry, through the unions of the parts. -/
def commPart : CircleIso ((X.sum Y).part r) ((Y.sum X).part r) :=
  (X.sumPartIso Y r).symm.trans
    ((CircleIso.sumComm (X.part r) (Y.part r)).trans (Y.sumPartIso X r))

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The associativity respects the subspaces of the parts. -/
theorem isPartwise_sumAssoc : (MixedIso.sumAssoc X Y U).IsPartwise :=
  MixedIso.isPartwise_of_eq _ (assocPart X Y U) fun r z => by
    obtain ⟨y, rfl⟩ := (((X.sumPartIso Y r).sumCongr (CircleIso.refl (U.part r))).trans
      ((X.sum Y).sumPartIso U r)).toDiffeomorph.surjective z
    refine (congrArg (fun w => (((CircleIso.sumAssoc (X.part r) (Y.part r) (U.part r)).trans
      (((CircleIso.refl (X.part r)).sumCongr (Y.sumPartIso U r)).trans
        (X.sumPartIso (Y.sum U) r))).toDiffeomorph w).1)
      (Diffeomorph.symm_apply_apply _ y)).trans ?_
    rcases y with (x | y) | z <;> rfl

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The symmetry respects the subspaces of the parts. -/
theorem isPartwise_sumComm : (MixedIso.sumComm X Y).IsPartwise :=
  MixedIso.isPartwise_of_eq _ (commPart X Y) fun r z => by
    obtain ⟨y, rfl⟩ := (X.sumPartIso Y r).toDiffeomorph.surjective z
    refine (congrArg (fun w => (((CircleIso.sumComm (X.part r) (Y.part r)).trans
      (Y.sumPartIso X r)).toDiffeomorph w).1) (Diffeomorph.symm_apply_apply _ y)).trans ?_
    rcases y with x | y <;> rfl

variable (E : MixedSurface θ) (hE : IsEmpty E.surface.surface.carrier)

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
include hE in
/-- The part of a mixed surface without points has no point. -/
theorem MixedSurface.isEmpty_part_of_isEmpty : IsEmpty (E.part r).surface.surface.carrier :=
  ⟨fun x => hE.false x.1⟩

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The left unit respects the subspaces of the parts. -/
theorem isPartwise_emptyUnion : (MixedIso.emptyUnion Y E hE).IsPartwise :=
  MixedIso.isPartwise_of_eq _ (fun r => (E.sumPartIso Y r).symm.trans
    (CircleIso.emptyUnion (Y.part r) (E.part r) (E.isEmpty_part_of_isEmpty r hE))) fun r z => by
    obtain ⟨y, rfl⟩ := (E.sumPartIso Y r).toDiffeomorph.surjective z
    refine (congrArg (fun w => ((CircleIso.emptyUnion (Y.part r) (E.part r)
      (E.isEmpty_part_of_isEmpty r hE)).toDiffeomorph w).1)
      (Diffeomorph.symm_apply_apply _ y)).trans ?_
    rcases y with x | y
    exacts [hE.elim x.1, rfl]

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The right unit respects the subspaces of the parts. -/
theorem isPartwise_unionEmpty : (MixedIso.unionEmpty X E hE).IsPartwise :=
  MixedIso.isPartwise_of_eq _ (fun r => (X.sumPartIso E r).symm.trans
    (CircleIso.unionEmpty (X.part r) (E.part r) (E.isEmpty_part_of_isEmpty r hE))) fun r z => by
    obtain ⟨y, rfl⟩ := (X.sumPartIso E r).toDiffeomorph.surjective z
    refine (congrArg (fun w => ((CircleIso.unionEmpty (X.part r) (E.part r)
      (E.isEmpty_part_of_isEmpty r hE)).toDiffeomorph w).1)
      (Diffeomorph.symm_apply_apply _ y)).trans ?_
    rcases y with x | y
    exacts [rfl, hE.elim y.1]

end Parts

variable {D : K → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)}

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **A union of isomorphisms acts as the tensor product.** -/
theorem mixedSumIso_rename (h : ∀ r, IsWallValue (Z r) (val r)) {κ : k} (hκ : κ ≠ 0)
    (u : EmptyUnits val hne) (hu : u.IsMultiplicative h) (g : MixedIso X X')
    (g' : MixedIso Y Y') :
    (mixedRename κ u g ⊗ₘ mixedRename κ u g') ≫ (mixedSumIso X' Y' h u).hom =
      (mixedSumIso X Y h u).hom ≫ mixedRename κ u (g.sumCongr g') := by
  rw [mixedRename, mixedRename, mixedSumIso_natural h u hκ hu]
  refine congrArg ((mixedSumIso X Y h u).hom ≫ ·) ?_
  let p := cylinderSum X'.surface.surface Y'.surface.surface
  refine mixedMap_congr h κ u (g.cylinder.sum g'.cylinder) (g.sumCongr g').cylinder
    p.toHomeomorph
    (isOrientedRelEnds_diffeomorph (V := (g.cylinder.sum g'.cylinder).bordism.toBordismB)
      (V' := (g.sumCongr g').cylinder.bordism.toBordismB) p (preserves_cylinderSum _ _)
      (fun z => by rcases z with z | z <;> rfl) fun z => by rcases z with z | z <;> rfl)
    (fun z => by rcases z with z | z <;> rfl) (fun r _ => ?_) (add_zero 0)
  have h₁ := isCarried_sumMap (g.circles r).isCarried_pattern (g'.circles r).isCarried_pattern
  rw [Sum.map_id_id] at h₁
  exact (h₁.trans (isCarried_cylinderSum (X'.pattern r) (Y'.pattern r)) continuous_id).trans
    (((g.sumCongr g').circles r).isCarried_pattern.symm (h := Homeomorph.refl _))
    p.toHomeomorph.continuous

end FieldTheoryResults.RTDefect

end
