import Canon.DerivedGeometry.DG.Homology
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Existence

/-!
# A functorial semifree replacement for multilinear maps

Over a field the tuples of dg modules over commutative dg algebras, with semilinear multilinear
maps, have a functorial replacement by semifree modules with a natural quasi-isomorphism to the
identity.  Functoriality in the operator category says that the replacement is lax symmetric
monoidal.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.semifreeReplacement k`: the functor, with
  `replacementModule` its semifree modules;
* `DerivedGeometry.ModuleTuple.replacementMap k`: the natural map to the identity;
* `DerivedGeometry.ModuleTuple.isQuasiIso_replacementMap`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

namespace ModuleTuple

variable {k : Type v} [Field k]

/-- A chosen contracted resolution of each member of a tuple. -/
noncomputable def memberResolution (X : ModuleTuple.{u} k) (a : Fin X.index.card) :
    ContractedResolution (X.obj a) :=
  (exists_contractedResolution (X.obj a)).some

/-- The semifree module replacing a member of a tuple. -/
noncomputable abbrev replacementModule (X : ModuleTuple.{u} k) (a : Fin X.index.card) :
    SemifreeModule X.alg.obj :=
  (memberResolution X a).Q

/-- The tuple of semifree replacements. -/
noncomputable abbrev replacementObj (X : ModuleTuple.{u} k) : ModuleTuple.{u} k where
  alg := X.alg
  index := X.index
  obj a := (replacementModule X a).toDGModule

variable {X Y Z : ModuleTuple.{u} k}

/-- The lift of a map to the replacements. -/
noncomputable def replacementHom (f : X ⟶ Y) : replacementObj X ⟶ replacementObj Y where
  algHom := f.algHom
  indexHom := f.indexHom
  maps j := (ContractedResolution.exists_isLift (R := memberResolution X)
    (R' := memberResolution Y j) (f.maps j)).choose

/-- The replacement of a map is its lift. -/
theorem isLift_replacementHom (f : X ⟶ Y) (j : Fin Y.index.card) :
    ContractedResolution.IsLift (memberResolution X) (memberResolution Y j) (f.maps j)
      ((replacementHom f).maps j) :=
  (ContractedResolution.exists_isLift (R := memberResolution X)
    (R' := memberResolution Y j) (f.maps j)).choose_spec

variable (k) in
/-- The functorial semifree replacement. -/
noncomputable def semifreeReplacement : ModuleTuple.{u} k ⥤ ModuleTuple.{u} k where
  obj := replacementObj
  map := replacementHom
  map_id X := Hom.ext rfl rfl fun j x =>
    congrArg (fun g : MultilinearMap (𝟙 X.alg : X.alg ⟶ X.alg).hom (replacementObj X).obj
        (fibre (𝟙 X.index : X.index ⟶ X.index) j) (replacementModule X j).toDGModule => g.toFun x)
      ((isLift_replacementHom (𝟙 X) j).eq
        (ContractedResolution.isLift_proj (R := memberResolution X) j (fibre_id j)))
  map_comp {X _ Z} f g := Hom.ext rfl rfl fun l x =>
    congrArg (fun h : MultilinearMap (f.algHom ≫ g.algHom).hom (replacementObj X).obj
        (fibre (f.indexHom ≫ g.indexHom) l) (replacementModule Z l).toDGModule => h.toFun x)
      ((isLift_replacementHom (f ≫ g) l).eq
        (ContractedResolution.IsLift.comp (isLift_replacementHom f) (isLift_replacementHom g l)
          (isPreimage_fibre f.indexHom g.indexHom l)))

/-- The resolution maps of a tuple. -/
noncomputable def replacementApp (X : ModuleTuple.{u} k) : replacementObj X ⟶ X where
  algHom := 𝟙 X.alg
  indexHom := 𝟙 X.index
  maps a := MultilinearMap.ofSemilinear _ (replacementObj X).obj a (fibre_id a) (X.obj a)
    (memberResolution X a).map.toLinearMap.toAddMonoidHom
    (memberResolution X a).map.map_mem
    (fun r u => (memberResolution X a).map.toLinearMap.map_smul r u)
    (memberResolution X a).map.map_d

variable (k) in
/-- The natural map from the replacement to the identity. -/
noncomputable def replacementMap : semifreeReplacement.{u} k ⟶ 𝟭 (ModuleTuple.{u} k) where
  app X := replacementApp X
  naturality X Y f := by
    change replacementHom f ≫ replacementApp Y = replacementApp X ≫ f
    refine Hom.ext ((Category.comp_id f.algHom).trans (Category.id_comp f.algHom).symm)
      ((Category.comp_id f.indexHom).trans (Category.id_comp f.indexHom).symm) fun j x => ?_
    change ((crossing f.indexHom _ _).negOnePow : ℤ) •
        (memberResolution Y j).map.toLinearMap (((replacementHom f).maps j).toFun x) =
      ((crossing (𝟙 X.index : X.index ⟶ X.index) _ _).negOnePow : ℤ) •
        (f.maps j).toFun (MultilinearMap.values (replacementApp X).maps x)
    rw [crossing_eq_zero, crossing_eq_zero]
    · rw [(isLift_replacementHom f j).map_apply]
      refine congrArg₂ (fun (s : ℤ) (v : (Y.obj j).carrier) => s • v) rfl
        (congrArg (f.maps j).toFun (funext fun a => DGModule.Homog.ext ?_ rfl))
      change (x a).degree = ∑ b ∈ fibre (𝟙 X.index : X.index ⟶ X.index) a, (x b).degree
      rw [fibre_id, Finset.sum_singleton]
    · rintro a - b - ⟨hab, i, i', hi, hi', h⟩
      obtain rfl : a = i := Option.some_injective _ hi
      obtain rfl : b = i' := Option.some_injective _ hi'
      exact lt_asymm hab h
    · rintro a ha b hb ⟨-, i, i', hi, hi', h⟩
      have key : ∀ c, c ∈ fibre (f.indexHom ≫ 𝟙 Y.index : X.index ⟶ Y.index) j →
          f.indexHom c = some j := fun c hc => by
        rw [Category.comp_id] at hc
        exact mem_fibre.1 hc
      obtain rfl := Option.some_injective _ (hi.symm.trans (key a ha))
      obtain rfl := Option.some_injective _ (hi'.symm.trans (key b hb))
      exact lt_irrefl _ h

/-- The natural map is a quasi-isomorphism at every tuple. -/
theorem isQuasiIso_replacementMap (X : ModuleTuple.{u} k) :
    IsQuasiIso ((replacementMap k).app X) := by
  change IsQuasiIso (replacementApp X)
  refine ⟨inferInstanceAs (IsIso (𝟙 X.index)), fun a j haj n => ?_⟩
  obtain rfl : a = j := Option.some_injective _ haj
  let R := memberResolution X a
  have hs : ∀ (u : R.Q.toDGModule.carrier) (hu : u ∈ R.Q.toDGModule.deg n),
      ((replacementApp X).maps a).single a n u hu = R.map.toLinearMap u := fun u hu =>
    congrArg R.map.toLinearMap (congrArg DGModule.Homog.val (Function.update_self a
      (⟨n, u, hu⟩ : R.Q.toDGModule.Homog) fun b => ((replacementObj X).obj b).zeroHomog))
  refine ⟨fun y hy => ?_, fun u hu hb => ?_⟩
  · obtain ⟨u, hu, hdu, huy⟩ := R.exists_cycle_preimage hy.1 hy.2
    refine ⟨u, ⟨hu, hdu⟩, ?_⟩
    rw [hs u hu, huy]
    exact (sub_self y).symm ▸ zero_mem _
  · rw [hs u hu.1] at hb
    obtain ⟨w, hw, hdw⟩ := hb
    obtain ⟨z, hz, hdz⟩ := R.exists_primitive hu.1 hu.2 hw hdw
    exact ⟨z, hz, hdz⟩

end ModuleTuple

end DerivedGeometry
