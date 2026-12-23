/-
Mixed surfaces and bordisms with a single class.
-/
import Canon.DefectTQFT.RTDefect.Proofs.ClassSplit.MixedValue
import Canon.DefectTQFT.RTDefect.Proofs.Value.RenameComp

/-!
# Mixed surfaces and bordisms with a single class

When one class occurs and the subspaces on the parts sum to that of the surface, the space of a
mixed surface is that of the whole surface with the circles of the class, and the map of a mixed
bordism is the map of its walls at its own weight.

## Main definitions and results

* `FieldTheoryResults.RTDefect.MixedSurface.whole`, `FieldTheoryResults.RTDefect.MixedSurface.partWholeIso`.
* `FieldTheoryResults.RTDefect.singleClassIso`: the isomorphism of spaces.
* `FieldTheoryResults.RTDefect.mixedMap_singleClassIso`: it is natural.
-/

open Set Function Filter Topology TopologicalSpace CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.RTDefect AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {K : Type w}

section Product

variable {V W : K → Type v} [∀ r, AddCommGroup (V r)] [∀ r, Module k (V r)]
  [∀ r, AddCommGroup (W r)] [∀ r, Module k (W r)]

/-- The product over one class is the space of that class. -/
theorem exists_classSingle (r : K) :
    ∃ e : classProduct k {r} V ≃ₗ[k] V r, ∀ x, e (classTprod k {r} x) = x r := by
  classical
  have hr : r ∈ ({r} : Finset K) := Finset.mem_singleton_self r
  obtain ⟨F, hF⟩ := exists_classLift (k := k) ({r} : Finset K) (fun x : ∀ s, V s => x r)
    (fun x y h => h r hr) (fun x s hs a b => by
      obtain rfl := Finset.mem_singleton.1 hs
      simp only [update_self])
    (fun x s hs c a => by
      obtain rfl := Finset.mem_singleton.1 hs
      simp only [update_self])
  let G : V r →ₗ[k] classProduct k {r} V :=
    { toFun := fun a => classTprod k {r} (update 0 r a)
      map_add' := fun a b => classTprod_update_add 0 hr a b
      map_smul' := fun c a => classTprod_update_smul 0 hr c a }
  refine ⟨LinearEquiv.ofLinearMap F G ?_ (classProduct_ext fun x => ?_), hF⟩
  · refine LinearMap.ext fun a => ?_
    exact (hF _).trans (update_self r a 0)
  · show G (F (classTprod k {r} x)) = classTprod k {r} x
    rw [hF]
    exact classTprod_congr fun s hs => by
      obtain rfl := Finset.mem_singleton.1 hs
      exact update_self s (x s) 0

/-- The identification of the product over one class with the space of the class. -/
def classSingle (r : K) : classProduct k {r} V ≃ₗ[k] V r :=
  (exists_classSingle r).choose

/-- The identification of a pure tensor. -/
theorem classSingle_classTprod (r : K) (x : ∀ s, V s) :
    classSingle r (classTprod k {r} x) = x r :=
  (exists_classSingle r).choose_spec x

/-- The identification commutes with maps. -/
theorem classSingle_classMap (r : K) (f : ∀ s, V s →ₗ[k] W s) :
    (classSingle r).toLinearMap.comp (classMap {r} f) =
      (f r).comp (classSingle r).toLinearMap :=
  classProduct_ext fun x => by
    simp [classSingle_classTprod]

variable {Jₛ Jₜ : Finset K}

/-- A transfer inside one class is the map of that class. -/
theorem classTransfer_single (r : K) (hs : Jₛ ⊆ {r}) (ht : Jₜ ⊆ {r}) (u : ClassUnits k Jₛ V)
    (u' : ClassUnits k Jₜ W) (f : ∀ s, V s →ₗ[k] W s) :
    ((classExtend ht u').trans (classSingle r)).toLinearMap.comp
        (classTransfer hs ht u u' f) =
      (f r).comp ((classExtend hs u).trans (classSingle r)).toLinearMap := by
  refine LinearMap.ext fun x => ?_
  simp only [classTransfer, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun (classSingle_classMap r f) (classExtend hs u x)

end Product

variable {C : K → Type u} [∀ r, Category.{v} (C r)]
  [∀ r, Preadditive (C r)] [∀ r, Linear k (C r)] [∀ r, MonoidalCategory (C r)]
  [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] [∀ r, BraidedCategory (C r)]
  [∀ r, RightRigidCategory (C r)] {θ : ∀ r, 𝟭 (C r) ≅ 𝟭 (C r)}

namespace MixedSurface

variable (X : MixedSurface θ) (r : K)

/-- The whole surface with the circles of one class. -/
abbrev whole : CircleSurface (θ r) where
  surface := X.surface
  pattern := X.pattern r
  isTameOn := X.isTameOn r

variable {X r}

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- With one class the classes present are at most that one. -/
theorem classes_subset_singleton (hc : ∀ x, X.cls x = r) : X.classes ⊆ {r} := fun s hs => by
  obtain ⟨x, rfl⟩ := mem_classes.1 hs
  exact Finset.mem_singleton.2 (hc x)

/-- The part of the only class as a diffeomorph of the whole surface. -/
def partDiffeomorph (hc : ∀ x, X.cls x = r) :
    (manifoldPart X.surface.surface X.cls r).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      X.surface.surface.carrier where
  toFun x := x.1
  invFun x := ⟨x, hc x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id

/-- **The part of the only class is the whole surface.** -/
def partWholeIso (hc : ∀ x, X.cls x = r) (hL : X.lagrangian.total = X.surface.lagrangian) :
    CircleIso (X.part r) (X.whole r) where
  toDiffeomorph := partDiffeomorph hc
  preserves := preserves_manifoldPartIncl X.surface.surface X.cls r
  comap_lagrangian := by
    refine Eq.trans (Submodule.ext fun x => ?_) hL
    refine Iff.trans ?_ (mem_splitLagrangian_iff (J := {r})
      fun y => Finset.mem_singleton.2 (hc y)).symm
    refine ⟨fun h s => ?_, fun h => h ⟨r, Finset.mem_singleton_self r⟩⟩
    obtain ⟨s, hs⟩ := s
    obtain rfl := Finset.mem_singleton.1 hs
    exact h
  isCarried := isCarried_patternComap Subtype.val (X.pattern r)

end MixedSurface

variable {X Y : MixedSurface θ} {r : K}

namespace MixedBordism

variable (M : MixedBordism X Y)

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- With one class the classes present are at most that one. -/
theorem classes_subset_singleton (hc : ∀ x, M.cls x = r) : M.classes ⊆ {r} := fun s hs => by
  obtain ⟨x, rfl⟩ := mem_classes.1 hs
  exact Finset.mem_singleton.2 (hc x)

omit [∀ r, Preadditive (C r)] [∀ r, MonoidalPreadditive (C r)] in
/-- The ends of a bordism with one class have that class. -/
theorem cls_ends (hc : ∀ x, M.cls x = r) : (∀ x, X.cls x = r) ∧ ∀ y, Y.cls y = r :=
  ⟨fun x => (M.apply_inEnd x).symm.trans (hc _), fun y => (M.apply_outEnd y).symm.trans (hc _)⟩

/-- The part of the only class as a diffeomorph of the whole bordism. -/
def partDiffeomorph (hc : ∀ x, M.cls x = r) (n : ℤ) :
    (M.part r n).toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      M.bordism.toBordismB.carrier where
  toFun x := x.1
  invFun x := ⟨x, hc x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  contMDiff_toFun := contMDiff_subtype_val
  contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id

end MixedBordism

variable {D : K → k} {Z : ∀ r, RTTheory k (θ r) (D r)} {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (h : ∀ r, IsWallValue (Z r) (val r)) (u : EmptyUnits val hne)

/-- **The space of a mixed surface with one class** is that of the whole surface. -/
def singleClassIso (hc : ∀ x, X.cls x = r) (hL : X.lagrangian.total = X.surface.lagrangian) :
    mixedSpace val hne X ≅ circleSpace (val r) (hne r) (X.whole r) :=
  ((classExtend (MixedSurface.classes_subset_singleton hc) (u.units X)).trans
      (classSingle r)).toModuleIso ≪≫
    (h r).renameIso (hne r) (MixedSurface.partWholeIso hc hL)

omit [∀ r, MonoidalPreadditive (C r)] [∀ r, MonoidalLinear k (C r)] in
/-- **The map of a mixed bordism with one class** is that of its walls at its weight. -/
theorem mixedMap_singleClassIso {κ : k} (hw : IsWeightFactor val hne κ) (M : MixedBordism X Y)
    (hc : ∀ x, M.cls x = r) (hX : X.lagrangian.total = X.surface.lagrangian)
    (hY : Y.lagrangian.total = Y.surface.lagrangian) :
    mixedMap κ u M ≫ (singleClassIso h u (M.cls_ends hc).2 hY).hom =
      (singleClassIso h u (M.cls_ends hc).1 hX).hom ≫
        wallMap (val r) (hne r) (X := X.whole r) (Y := Y.whole r) M.bordism (M.pattern r) := by
  set gX := MixedSurface.partWholeIso (M.cls_ends hc).1 hX
  set gY := MixedSurface.partWholeIso (M.cls_ends hc).2 hY
  -- the walls of the whole read from the part of the incoming end
  have hW : IsWallBordism M.bordism.toBordismB (M.pattern r) (X.whole r).pattern
      (Y.whole r).pattern := M.isWallBordism r
  have hWin : IsWallBordism (S := (X.part r).surface) (S' := (Y.whole r).surface)
      (M.bordism.toBordismB.relabelIn gX.toDiffeomorph gX.preserves) (M.pattern r)
      (X.part r).pattern (Y.whole r).pattern := by
    refine ⟨hW.isTameOn, ?_, hW.outEnd⟩
    obtain ⟨ε, hε, hp⟩ := hW.inEnd.exists_depth
    exact ⟨ε, hε, fun t ht y => hp t ht y.1⟩
  have hWout : IsWallBordism (S := (X.part r).surface) (S' := (Y.whole r).surface)
      ((M.part r 0).toBordismB.relabelOut gY.toDiffeomorph gY.preserves) (M.partPattern r 0)
      (X.part r).pattern (Y.whole r).pattern := by
    have hP := M.isWallBordism_part r 0
    refine ⟨hP.isTameOn, hP.inEnd, ?_⟩
    obtain ⟨ε, hε, hp⟩ := hW.outEnd.exists_depth
    exact ⟨ε, hε, fun t ht y => hp t ht y⟩
  have key : wallMap (val r) (hne r) (M.part r 0) (M.partPattern r 0) ≫
      renameMap (val r) (hne r) gY =
      renameMap (val r) (hne r) gX ≫ wallMap (val r) (hne r) (X := X.whole r) (Y := Y.whole r)
        (⟨M.bordism.toBordismB, 0⟩ : ExtendedBordismB X.surface Y.surface) (M.pattern r) := by
    refine ((h r).wallMap_comp_renameMap (hne r) gY (M.part r 0) (M.partPattern r 0)
      (M.partPattern r 0) (M.isWallBordism_part r 0) hWout (WallPattern.isCarried_refl _)).trans
      (Eq.trans ?_ ((h r).renameMap_comp_wallMap (hne r) gX (U := Y.whole r)
        (⟨M.bordism.toBordismB, 0⟩ : ExtendedBordismB X.surface Y.surface) (M.pattern r)
        (M.pattern r) hW hWin (WallPattern.isCarried_refl _)).symm)
    refine (h r).wallMap_congr (hne r)
      (⟨(M.part r 0).toBordismB.relabelOut gY.toDiffeomorph gY.preserves, 0⟩ :
        ExtendedBordismB (X.part r).surface (Y.whole r).surface)
      (⟨M.bordism.toBordismB.relabelIn gX.toDiffeomorph gX.preserves, 0⟩ :
        ExtendedBordismB (X.part r).surface (Y.whole r).surface)
      (M.partPattern r 0) (M.pattern r) (M.partDiffeomorph hc 0).toHomeomorph hWout hWin
      (isOrientedRelEnds_diffeomorph (V := (M.part r 0).toBordismB.relabelOut gY.toDiffeomorph
          gY.preserves)
        (V' := M.bordism.toBordismB.relabelIn gX.toDiffeomorph gX.preserves)
        (M.partDiffeomorph hc 0) (M.bordism.toBordismB.orientation.restrictOpens_preserves _)
        (fun _ => rfl) fun _ => rfl)
      (isCarried_patternComap Subtype.val (M.pattern r)) rfl
  have hsub := M.classes_subset_singleton hc
  have hn : M.splitWeight = M.bordism.weight := by
    rw [MixedBordism.splitWeight, hX, hY, conjugatedWeight_self]
  refine ModuleCat.hom_ext ?_
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ← mixedMap_enlarge κ u M hsub]
  refine LinearMap.ext fun a => ?_
  have h1 := LinearMap.congr_fun (classTransfer_single r
    (MixedSurface.classes_subset_singleton (M.cls_ends hc).1)
    (MixedSurface.classes_subset_singleton (M.cls_ends hc).2) (u.units X) (u.units Y)
    fun s => (wallMap (val s) (hne s) (M.part s 0) (M.partPattern s 0)).hom) a
  have h2 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom key)
    (classSingle r (classExtend (MixedSurface.classes_subset_singleton (M.cls_ends hc).1)
      (u.units X) a))
  have h3 : wallMap (val r) (hne r) (X := X.whole r) (Y := Y.whole r) M.bordism (M.pattern r) =
      κ ^ M.bordism.weight • wallMap (val r) (hne r) (X := X.whole r) (Y := Y.whole r)
        (⟨M.bordism.toBordismB, 0⟩ : ExtendedBordismB X.surface Y.surface) (M.pattern r) :=
    hw r (X.whole r) (Y.whole r) M.bordism.toBordismB (M.pattern r) M.bordism.weight hW
  rw [h3]
  show (renameMap (val r) (hne r) gY).hom (classSingle r (classExtend
      (MixedSurface.classes_subset_singleton (M.cls_ends hc).2) (u.units Y)
        (κ ^ M.splitWeight • classTransfer _ _ (u.units X) (u.units Y) _ a))) =
    κ ^ M.bordism.weight • (wallMap (val r) (hne r) (X := X.whole r) (Y := Y.whole r)
      (⟨M.bordism.toBordismB, 0⟩ : ExtendedBordismB X.surface Y.surface) (M.pattern r)).hom
        ((renameMap (val r) (hne r) gX).hom (classSingle r (classExtend
          (MixedSurface.classes_subset_singleton (M.cls_ends hc).1) (u.units X) a)))
  rw [map_smul, map_smul, map_smul, hn]
  exact congrArg (κ ^ M.bordism.weight • ·) ((congrArg _ h1).trans h2)

end FieldTheoryResults.RTDefect

end
