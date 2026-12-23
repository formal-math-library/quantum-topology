import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Tuples
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationUnary
import Canon.Lemmas.DerivedGeometry.DGModule.QuasiIso

/-!
# The replacement at one position

A multilinear map with one input is a semilinear map, and at one position the map from the
replacement along a change of algebras is a quasi-isomorphism that commutes with the replaced
maps.

## Main results

* `DerivedGeometry.MultilinearMap.exists_semilinear`;
* `DerivedGeometry.ModuleTuple.quasiIsomorphisms_replacementComponent`,
  `DerivedGeometry.ModuleTuple.replacementComponent_map`.
-/

universe u v

open CategoryTheory InfinityCat DerivedGeometry.Koszul

namespace DerivedGeometry

namespace MultilinearMap

variable {k : Type v} [CommRing k] {A B : DGAlgCat.{u} k} {φ : A ⟶ B} {p : ℕ}
  {M : Fin p → DGModule A} {N : DGModule B} {S : Finset (Fin p)}

/-- A map with one input is a semilinear map. -/
theorem exists_semilinear (f : MultilinearMap φ M S N) {a : Fin p} (hS : S = {a}) :
    ∃ g : M a ⟶ DGModule.restrictScalars φ N, ∀ x, f.toFun x = g.toLinearMap (x a).val :=
  exists_hom_eq (N := DGModule.restrictScalars φ N)
    { toFun := f.toFun
      mem' := f.mem'
      congr' := f.congr'
      map_add' := f.map_add'
      map_smul' := f.map_smul'
      d_apply' := f.d_apply' } hS

end MultilinearMap

namespace ModuleTuple

variable {k : Type v} [Field k] {F : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k}
  (π : F ⟶ 𝟭 (CommDGAlgCat.{u} k))

/-- The map from the replacement along the algebras, at one position. -/
noncomputable abbrev replacementComponent (X : ModuleTuple.{u} k) (a : Fin X.index.card) :
    (replacementModule (restrictObj π X) a).toDGModule ⟶
      DGModule.restrictScalars (π.app X.alg).hom (X.obj a) :=
  (memberResolution (restrictObj π X) a).map

/-- It is a quasi-isomorphism. -/
theorem quasiIsomorphisms_replacementComponent (X : ModuleTuple.{u} k) (a : Fin X.index.card) :
    DGModule.quasiIsomorphisms (F.obj X.alg).obj (replacementComponent π X a) := by
  refine fun n => ⟨fun y hy => ?_, fun u hu hb => ?_⟩
  · obtain ⟨u, hu, hdu, huy⟩ :=
      (memberResolution (restrictObj π X) a).exists_cycle_preimage hy.1 hy.2
    refine ⟨u, ⟨hu, hdu⟩, ?_⟩
    rw [show (replacementComponent π X a).toLinearMap u = y from huy]
    exact (sub_self y).symm ▸ zero_mem _
  · obtain ⟨w, hw, hdw⟩ := hb
    obtain ⟨z, hz, hdz⟩ :=
      (memberResolution (restrictObj π X) a).exists_primitive hu.1 hu.2 hw hdw
    exact ⟨z, hz, hdz⟩

/-- The replaced map followed by the map at a position is the map on the images. -/
theorem replacementComponent_map {X Y : ModuleTuple.{u} k} (f : X ⟶ Y) (j : Fin Y.index.card)
    (x : ∀ a, (replacementModule (restrictObj π X) a).toDGModule.Homog) :
    (replacementComponent π Y j).toLinearMap ((((replacementAlong π).map f).maps j).toFun x) =
      (f.maps j).toFun fun a => ⟨(x a).degree, (replacementComponent π X a).toLinearMap (x a).val,
        (replacementComponent π X a).map_mem (x a).mem⟩ :=
  (isLift_replacementHom (restrictHom π f) j).map_apply x

end ModuleTuple

end DerivedGeometry
