import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Functor

/-!
# Semifree replacement along a functorial replacement of the algebras

A functor of commutative dg algebras with a natural map to the identity, for example a functorial
semifree resolution, restricts tuples of modules and their semilinear multilinear maps.  Followed
by the semifree replacement of modules it gives a functorial replacement by semifree modules over
the new algebras with a natural quasi-isomorphism to the modules.

## Main definitions and results

* `DerivedGeometry.ModuleTuple.restrictAlong π`, `restrictAlongMap π`: restriction of scalars;
* `DerivedGeometry.ModuleTuple.replacementAlong π`, `replacementAlongMap π`: the composite with
  the semifree replacement, and `isQuasiIso_replacementAlongMap`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

namespace ModuleTuple

section Restrict

variable {k : Type v} [CommRing k] {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k}
  (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k))

/-- The tuple with the scalars restricted along the natural map. -/
noncomputable abbrev restrictObj (X : ModuleTuple.{u} k) : ModuleTuple.{u} k where
  alg := F.obj X.alg
  index := X.index
  obj a := (X.obj a).restrictScalars (π.app X.alg).hom

/-- A map of tuples, semilinear over the map of the new algebras. -/
noncomputable def restrictHom {X Y : ModuleTuple.{u} k} (f : X ⟶ Y) :
    restrictObj π X ⟶ restrictObj π Y where
  algHom := F.map f.algHom
  indexHom := f.indexHom
  maps j :=
    { toFun := fun x => (f.maps j).toFun fun a => ⟨(x a).degree, (x a).val, (x a).mem⟩
      mem' := fun x => (f.maps j).mem' fun a => ⟨(x a).degree, (x a).val, (x a).mem⟩
      congr' := fun h => (f.maps j).congr' fun a ha =>
        DGModule.Homog.ext (congrArg DGModule.Homog.degree (h a ha) :)
          (congrArg DGModule.Homog.val (h a ha) :)
      map_add' := fun {a} ha x n u v hu hv => by
        have e : ∀ z : ((restrictObj π X).obj a).Homog,
            (fun b => (⟨(DGModule.slot x a z b).degree, (DGModule.slot x a z b).val,
              (DGModule.slot x a z b).mem⟩ : (X.obj b).Homog)) =
            DGModule.slot (fun b => (⟨(x b).degree, (x b).val, (x b).mem⟩ : (X.obj b).Homog)) a
              ⟨z.degree, z.val, z.mem⟩ := fun z => funext fun b => by
          rcases eq_or_ne b a with rfl | h <;> simp [*]
        rw [e, e, e]
        exact (f.maps j).map_add' ha _ u v hu hv
      map_smul' := fun {a} ha x e r hr => by
        have hn : f.algHom.hom.toAlgHom ((π.app X.alg).hom.toAlgHom r) =
            (π.app Y.alg).hom.toAlgHom ((F.map f.algHom).hom.toAlgHom r) :=
          (congrArg (fun g : F.obj X.alg ⟶ Y.alg => g.hom.toAlgHom r)
            (π.naturality f.algHom)).symm
        refine Eq.trans ?_ ((f.maps j).map_smul' ha
          (fun b => ⟨(x b).degree, (x b).val, (x b).mem⟩) ((π.app X.alg).hom.toAlgHom r)
          ((π.app X.alg).hom.map_mem hr) |>.trans ?_)
        · refine congrArg (f.maps j).toFun (funext fun b => ?_)
          rcases eq_or_ne b a with rfl | h
          · simp only [DGModule.slot, Function.update_self]
            exact DGModule.Homog.ext rfl rfl
          · simp only [DGModule.slot, Function.update_of_ne h]
        · rw [hn]
          rfl
      d_apply' := fun x => by
        refine ((f.maps j).d_apply' fun b => ⟨(x b).degree, (x b).val, (x b).mem⟩).trans
          (Finset.sum_congr rfl fun a _ => congrArg _ (congrArg (f.maps j).toFun (funext fun b => ?_)))
        rcases eq_or_ne b a with rfl | h
        · simp only [DGModule.slot, Function.update_self]
          exact DGModule.Homog.ext rfl rfl
        · simp only [DGModule.slot, Function.update_of_ne h] }

/-- Restriction of scalars of tuples along the natural map. -/
noncomputable def restrictAlong : ModuleTuple.{u} k ⥤ ModuleTuple.{u} k where
  obj := restrictObj π
  map := restrictHom π
  map_id X := Hom.ext (F.map_id X.alg) rfl fun _ _ => rfl
  map_comp f g := Hom.ext (F.map_comp f.algHom g.algHom) rfl fun _ _ => rfl

/-- The identity of the modules, over the natural map of algebras. -/
noncomputable def restrictApp (X : ModuleTuple.{u} k) : restrictObj π X ⟶ X where
  algHom := π.app X.alg
  indexHom := 𝟙 X.index
  maps a := MultilinearMap.ofSemilinear _ (restrictObj π X).obj a (fibre_id a) (X.obj a)
    (AddMonoidHom.id _) (fun hu => hu) (fun _ _ => rfl) fun _ => rfl

/-- The natural map from the restriction to the identity. -/
noncomputable def restrictAlongMap : restrictAlong π ⟶ 𝟭 (ModuleTuple.{u} k) where
  app X := restrictApp π X
  naturality X Y f := by
    change restrictHom π f ≫ restrictApp π Y = restrictApp π X ≫ f
    refine Hom.ext (π.naturality f.algHom)
      ((Category.comp_id f.indexHom).trans (Category.id_comp f.indexHom).symm) fun j x => ?_
    change ((crossing f.indexHom _ _).negOnePow : ℤ) •
        ((restrictHom π f).maps j).toFun x =
      ((crossing (𝟙 X.index : X.index ⟶ X.index) _ _).negOnePow : ℤ) •
        (f.maps j).toFun (MultilinearMap.values (restrictApp π X).maps x)
    rw [crossing_eq_zero, crossing_eq_zero]
    · refine congrArg₂ (fun (s : ℤ) (v : (Y.obj j).carrier) => s • v) rfl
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

end Restrict

variable {k : Type v} [Field k] {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k}
  (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k))

/-- The semifree replacement over the new algebras; its modules are
`replacementModule (restrictObj π X) a`. -/
noncomputable def replacementAlong : ModuleTuple.{u} k ⥤ ModuleTuple.{u} k :=
  restrictAlong π ⋙ semifreeReplacement k

/-- The natural map from the replacement to the modules. -/
noncomputable def replacementAlongMap : replacementAlong π ⟶ 𝟭 (ModuleTuple.{u} k) :=
  Functor.whiskerLeft (restrictAlong π) (replacementMap k) ≫
    (restrictAlong π).rightUnitor.hom ≫ restrictAlongMap π

/-- The natural map is the composite of the resolution map and the identity of the modules. -/
theorem replacementAlongMap_app (X : ModuleTuple.{u} k) :
    (replacementAlongMap π).app X = replacementApp (restrictObj π X) ≫ restrictApp π X :=
  congrArg (replacementApp (restrictObj π X) ≫ ·) (Category.id_comp (restrictApp π X))

/-- The natural map is a quasi-isomorphism at every tuple. -/
theorem isQuasiIso_replacementAlongMap (X : ModuleTuple.{u} k) :
    IsQuasiIso ((replacementAlongMap π).app X) := by
  rw [replacementAlongMap_app]
  change IsQuasiIso (X := replacementObj (restrictObj π X)) (Y := X)
    (replacementApp (restrictObj π X) ≫ restrictApp π X)
  refine ⟨inferInstanceAs (IsIso (𝟙 X.index ≫ 𝟙 X.index)), fun a j haj n => ?_⟩
  obtain rfl : a = j := Option.some_injective _ haj
  let R := memberResolution (restrictObj π X) a
  have hs : ∀ (u : R.Q.toDGModule.carrier) (hu : u ∈ R.Q.toDGModule.deg n),
      ((replacementApp (restrictObj π X) ≫ restrictApp π X).maps a).single a n u hu =
        R.map.toLinearMap u := fun u hu => by
    change ((crossing (𝟙 X.index : X.index ⟶ X.index)
        (fibre (𝟙 X.index ≫ 𝟙 X.index : X.index ⟶ X.index) a) _).negOnePow : ℤ) •
      R.map.toLinearMap (Function.update (fun b => ((replacementObj (restrictObj π X)).obj b).zeroHomog)
        a (⟨n, u, hu⟩ : R.Q.toDGModule.Homog) a).val = _
    rw [crossing_eq_zero]
    · rw [Int.negOnePow_zero, Units.val_one]
      refine (one_zsmul _).trans (congrArg R.map.toLinearMap ?_)
      rw [Function.update_self]
    · rintro c - b - ⟨hcb, i, i', hi, hi', h⟩
      obtain rfl : c = i := Option.some_injective _ hi
      obtain rfl : b = i' := Option.some_injective _ hi'
      exact lt_asymm hcb h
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
