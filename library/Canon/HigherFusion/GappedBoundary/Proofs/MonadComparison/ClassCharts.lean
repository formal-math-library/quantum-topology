import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.ClassesAt
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.FillerClasses
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.PathArrows

/-!
# Charts of the classes over an element

The objects of a complete Segal space, as a union of components of the fillers at an element with
two objects over the two values, turn the classes of paths over the element into the isomorphisms
between these objects in the homotopy category, naturally in maps of spaces.

## Main definitions

* `HigherFusion.ClassChart ρ μ μ' h w`: such a space.
* `HigherFusion.ClassChart.classIso`: the isomorphism of a class over the element.

## Main results

* `HigherFusion.ClassChart.classIso_injective`, `exists_classIso_eq`
* `HigherFusion.ClassChart.classIso_map`: naturality.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink

noncomputable section

namespace HigherFusion

variable {D : Type} [SmallCategory D] {W R : D ⥤ SSet.{0}} (ρ : W ⟶ R) {S : D ⥤ Type}
  (μ μ' : S ⋙ discrete ⟶ W) (h : μ ≫ ρ = μ' ≫ ρ) {k k' : D}

/-- A space of objects in the fillers at an element, with objects over the two values. -/
structure ClassChart (w : S.obj k) where
  /-- The space. -/
  space : NUpleSimplicialSpace.{0} 1
  /-- Its objects, in the fillers. -/
  toFillers : space.core ⟶ (fillers ρ μ).obj k
  /-- They form a union of components. -/
  incl : IsComponentInclusion toFillers
  /-- The object over the first value. -/
  self : space.Obj
  /-- The object over the second value. -/
  other : space.Obj
  /-- The first object goes to the first value. -/
  self_eq : toFillers.app (op ⦋0⦌) self =
    ((fillerLift ρ μ μ rfl).app k).app (op ⦋0⦌) w
  /-- The second object goes to the second value. -/
  other_eq : toFillers.app (op ⦋0⦌) other =
    ((fillerLift ρ μ μ' h).app k).app (op ⦋0⦌) w

namespace ClassChart

variable {ρ μ μ' h} {w : S.obj k} {w' : S.obj k'} (C : ClassChart ρ μ μ' h w)
  (C' : ClassChart ρ μ μ' h w')

/-- The paths between the two objects, as paths over the element. -/
abbrev toPaths : objPaths C.self C.other ⟶
    hoPullback ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k) :=
  pathsAt C.toFillers ((fillerLift ρ μ μ rfl).app k) ((fillerLift ρ μ μ' h).app k) w C.self_eq
    C.other_eq

/-- The class of a component of paths. -/
def toClass (c : SSet.π₀ (objPaths C.self C.other)) : (fillerClasses ρ μ μ' h).obj k :=
  SSet.mapπ₀ C.toPaths c

/-- The element of such a class. -/
theorem fillerClassesπ_toClass (c : SSet.π₀ (objPaths C.self C.other)) :
    (fillerClassesπ ρ μ μ' h).app k (C.toClass c) = w := by
  refine ((π₀DiscreteEquiv (S.obj k)).symm.injective ?_)
  refine (mapπ₀_fst_eq _ _ _ _ _).symm.trans ?_
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective c
  refine ((SSet.mapπ₀_comp_apply _ _ _).symm.trans ?_)
  rw [hoPullback.map_fst]
  refine (SSet.mapπ₀_mk _ _).trans (congrArg SSet.π₀.mk ?_)
  let w₀ : (discrete.obj (S.obj k)) _⦋0⦌ := w
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.comp_const _ w₀) (op ⦋0⦌)) v).trans
    (const_app_vertex w₀ _)

/-- The paths between the objects are a union of components. -/
theorem isComponentInclusion_toPaths : IsComponentInclusion C.toPaths :=
  isComponentInclusion_pathsAt _ _ _ _ _ _ C.incl

/-- Classes are determined by their components. -/
theorem toClass_injective (hK : SSet.KanComplex ((fillers ρ μ).obj k)) :
    Function.Injective C.toClass :=
  injective_mapπ₀_pathsAt _ _ _ _ _ _ C.incl

/-- **Every class over the element comes from a path between the objects.** -/
theorem exists_toClass_eq (c : (fillerClasses ρ μ μ' h).obj k)
    (hc : (fillerClassesπ ρ μ μ' h).app k c = w) : ∃ d, C.toClass d = c := by
  have h₀ := (mapπ₀_fst_eq _ _ _ _ c).trans (congrArg (π₀DiscreteEquiv _).symm hc)
  exact exists_mapπ₀_pathsAt_eq _ _ _ _ _ _ C.incl h₀
    ((mapπ₀_snd_eq_fst _ _ _ _ c).trans h₀)

variable (hV : IsCompleteNFoldSegal C.space)

/-- **The isomorphism of a class over the element.** -/
def classIso (c : (fillerClasses ρ μ μ' h).obj k)
    (hc : (fillerClassesπ ρ μ μ' h).app k c = w) : hoCat.mk C.self ≅ hoCat.mk C.other :=
  have := isIso_pathHom hV (C.exists_toClass_eq c hc).choose
  asIso (pathHom (C.exists_toClass_eq c hc).choose)

/-- The isomorphism of the class of a path is that of the path. -/
theorem classIso_toClass (hK : SSet.KanComplex ((fillers ρ μ).obj k))
    (d : SSet.π₀ (objPaths C.self C.other)) {c : (fillerClasses ρ μ μ' h).obj k}
    (hd : C.toClass d = c) (hc : (fillerClassesπ ρ μ μ' h).app k c = w) :
    (C.classIso hV c hc).hom = pathHom d := by
  have e : (C.exists_toClass_eq c hc).choose = d :=
    C.toClass_injective hK ((C.exists_toClass_eq c hc).choose_spec.trans hd.symm)
  exact congrArg pathHom e

/-- **A class is determined by its isomorphism.** -/
theorem classIso_injective {c c' : (fillerClasses ρ μ μ' h).obj k}
    {hc : (fillerClassesπ ρ μ μ' h).app k c = w} {hc' : (fillerClassesπ ρ μ μ' h).app k c' = w}
    (e : C.classIso hV c hc = C.classIso hV c' hc') : c = c' := by
  have e' : (C.exists_toClass_eq c hc).choose = (C.exists_toClass_eq c' hc').choose :=
    pathHom_injective hV (congrArg Iso.hom e)
  exact (C.exists_toClass_eq c hc).choose_spec.symm.trans
    ((congrArg C.toClass e').trans (C.exists_toClass_eq c' hc').choose_spec)

/-- **Every isomorphism is that of a class.** -/
theorem exists_classIso_eq (hK : SSet.KanComplex ((fillers ρ μ).obj k))
    (i : hoCat.mk C.self ≅ hoCat.mk C.other) : ∃ c hc, C.classIso hV c hc = i := by
  obtain ⟨d, hd⟩ := exists_pathHom_eq hV i.hom
  exact ⟨C.toClass d, C.fillerClassesπ_toClass d,
    Iso.ext ((C.classIso_toClass hV hK d rfl _).trans hd)⟩

variable {C C'} {u : k ⟶ k'} (hw : S.map u w = w') (f : C.space ⟶ C'.space)
  (hf : C.toFillers ≫ (fillers ρ μ).map u = f.app (op (zeroIndex 1)) ≫ C'.toFillers)

include hw hf

/-- A compatible map of spaces sends values to values. -/
theorem map_value (ν : S ⋙ discrete ⟶ W) (hν : μ ≫ ρ = ν ≫ ρ) {a : C.space.Obj}
    (ha : C.toFillers.app (op ⦋0⦌) a = ((fillerLift ρ μ ν hν).app k).app (op ⦋0⦌) w) :
    C'.toFillers.app (op ⦋0⦌) (objMap f a) =
      ((fillerLift ρ μ ν hν).app k').app (op ⦋0⦌) w' := by
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hf (op ⦋0⦌)) a).symm.trans ?_
  subst hw
  exact (congrArg (((fillers ρ μ).map u).app (op ⦋0⦌)) ha).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((fillerLift ρ μ ν hν).naturality u)
      (op ⦋0⦌)) w).symm

/-- A compatible map of spaces sends the first object to the first object. -/
theorem objMap_self : objMap f C.self = C'.self :=
  C'.incl.injective _ ((map_value hw f hf μ rfl C.self_eq).trans C'.self_eq.symm)

/-- A compatible map of spaces sends the second object to the second object. -/
theorem objMap_other : objMap f C.other = C'.other :=
  C'.incl.injective _ ((map_value hw f hf μ' h C.other_eq).trans C'.other_eq.symm)

/-- **The isomorphisms of classes are natural in maps of spaces.** -/
theorem classIso_map (hV : IsCompleteNFoldSegal C.space) (hV' : IsCompleteNFoldSegal C'.space)
    (hK : SSet.KanComplex ((fillers ρ μ).obj k'))
    {c : (fillerClasses ρ μ μ' h).obj k} (hc : (fillerClassesπ ρ μ μ' h).app k c = w)
    (hc' : (fillerClassesπ ρ μ μ' h).app k' ((fillerClasses ρ μ μ' h).map u c) = w') :
    (C'.classIso hV' _ hc').hom = eqToHom (congrArg hoCat.mk (objMap_self hw f hf).symm) ≫
      (hoCat.map f).map (C.classIso hV c hc).hom ≫
        eqToHom (congrArg hoCat.mk (objMap_other hw f hf)) := by
  obtain ⟨V', e', hi', self', other', hs', ho'⟩ := C'
  dsimp only at f hf hV'
  obtain rfl : objMap f C.self = self' :=
    objMap_self (C' := ⟨V', e', hi', self', other', hs', ho'⟩) hw f hf
  obtain rfl : objMap f C.other = other' :=
    objMap_other (C' := ⟨V', e', hi', objMap f C.self, other', hs', ho'⟩) hw f hf
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have hh : (C.classIso hV c hc).hom = pathHom (C.exists_toClass_eq c hc).choose := rfl
  let d := (C.exists_toClass_eq c hc).choose
  let C' : ClassChart ρ μ μ' h w' := ⟨V', e', hi', objMap f C.self, objMap f C.other, hs', ho'⟩
  rw [hh, pathHom_map]
  refine C'.classIso_toClass hV' hK (SSet.mapπ₀ (objPathsMap f C.self C.other) d) ?_ hc'
  refine Eq.trans ?_ (congrArg _ (C.exists_toClass_eq c hc).choose_spec)
  refine (SSet.mapπ₀_comp_apply _ _ _).symm.trans (Eq.trans ?_ (SSet.mapπ₀_comp_apply _ _ _))
  refine congrArg (fun t => SSet.mapπ₀ t d) ?_
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ ((fillerLift ρ μ μ rfl).naturality u).symm
      ((fillerLift ρ μ μ' h).naturality u).symm).symm)
  subst hw
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [hoPullback.map_fst]
    refine congrArg (hoPullback.fst _ _ ≫ ·) ?_
    exact (Category.id_comp _).trans
      (SSet.const_comp (X := Δ[0]) (Y := (S ⋙ discrete).obj k) w
        ((S ⋙ discrete).map u)).symm
  · simp only [hoPullback.map_snd]
    refine congrArg (hoPullback.snd _ _ ≫ ·) ?_
    exact (Category.id_comp _).trans
      (SSet.const_comp (X := Δ[0]) (Y := (S ⋙ discrete).obj k) w
        ((S ⋙ discrete).map u)).symm
  · simp only [hoPullback.map_path]
    exact congrArg (fun t => hoPullback.path _ _ ≫ (ihom Δ[1]).map t) hf.symm

end ClassChart

end HigherFusion
