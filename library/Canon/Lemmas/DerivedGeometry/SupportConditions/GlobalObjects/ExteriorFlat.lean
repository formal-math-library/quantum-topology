import Canon.Lemmas.DerivedGeometry.FlatDescent.ComplexBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyFlatness
import Canon.Lemmas.DerivedGeometry.SupportConditions.GlobalObjects.FunctorialKoszulBaseChange

/-!
# Flat maps of exterior algebras

The exterior algebra on generators of degree one with zero differential has the scalars as homology
in degree zero, and along a flat map of scalars a base change of modules gives a flat map of these
dg algebras.

## Main definitions and results

* `CommDGAlgCat.isFlatMap_of_selfHom`: flatness read on the algebras as modules over themselves;
* `DerivedGeometry.SupportConditions.exteriorZeroHomology`: the scalars are the homology;
* `DerivedGeometry.SupportConditions.isFlatMap_exteriorMap`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

set_option synthInstance.maxHeartbeats 100000 in
/-- A map flat on homology in degree zero whose maps on the homology of the algebras as dg modules
are base changes is flat. -/
theorem isFlatMap_of_selfHom {f : A ⟶ B} (h₀ : (zeroHomologyMap f).toRingHom.Flat)
    (h : ∀ n, (DGModule.homologyMapAlong f (DGModule.selfHom f.hom) n).IsSemilinearBaseChange) :
    IsFlatMap f := by
  refine ⟨?_, fun n => ?_⟩
  · have e : homologyZeroMap f =
        ((zeroClassEquiv B).toRingHom.comp (zeroHomologyMap f).toRingHom).comp
          (zeroClassEquiv A).symm.toRingHom :=
      RingHom.ext fun r => (congrArg (homologyZeroMap f)
        ((zeroClassEquiv A).apply_symm_apply r).symm).trans
          (zeroClassEquiv_zeroHomologyMap f _).symm
    rw [e]
    exact RingHom.Flat.respectsIso.2 _ (zeroClassEquiv A).symm
      (RingHom.Flat.respectsIso.1 _ (zeroClassEquiv B) h₀)
  · refine (h n).of_equiv _ (zeroClassEquiv A).toRingHom (zeroClassEquiv B).toRingHom
      (selfClassEquiv A n).toAddMonoidHom (selfClassEquiv B n).toAddMonoidHom
      (zeroClassEquiv B).surjective (selfClassEquiv A n).surjective (selfClassEquiv B n).bijective
      (zeroClassEquiv_zeroHomologyMap f) (selfClass_smul n) (selfClass_smul n) fun c => ?_
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    rfl

end CommDGAlgCat

namespace DerivedGeometry.SupportConditions

variable (k : Type u) [CommRing k] (C : Type u) [CommRing C] [Algebra k C]
  (W : Type u) [AddCommGroup W] [Module C W] [Module k W] [IsScalarTower k C W]

/-- The scalars, as cycles of degree zero of the exterior algebra. -/
noncomputable def exteriorScalars : C →ₐ[k] (exteriorDG k C W).zeroCycles :=
  (IsScalarTower.toAlgHom k C (ExteriorAlgebra C W)).codRestrict _ fun c =>
    ⟨show algebraMap C (ExteriorAlgebra C W) c ∈ exteriorDeg k C W ((0 : ℕ) : ℤ) from
      mem_exteriorDeg.2 (SetLike.algebraMap_mem_graded _ c), rfl⟩

theorem bijective_exteriorScalars_class :
    Function.Bijective ((CommDGAlgCat.toZeroHomology (exteriorDG k C W)).comp
      (exteriorScalars k C W)) := by
  have key : ∀ {A : CommDGAlgCat.{u} k} (a b : CommDGAlgCat.zeroCycles A),
      CommDGAlgCat.toZeroHomology A a = CommDGAlgCat.toZeroHomology A b →
        a - b ∈ CommDGAlgCat.zeroBoundaries A := fun a b h => Ideal.Quotient.eq.1 h
  have hsurj : ∀ {A : CommDGAlgCat.{u} k}, Function.Surjective (CommDGAlgCat.toZeroHomology A) :=
    fun {A} => Ideal.Quotient.mk_surjective (I := CommDGAlgCat.zeroBoundaries A)
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · obtain ⟨y, -, hy⟩ := key _ _ hab
    have h : algebraMap C (ExteriorAlgebra C W) a - algebraMap C (ExteriorAlgebra C W) b = 0 :=
      hy.symm
    rw [← map_sub] at h
    exact sub_eq_zero.1 ((ExteriorAlgebra.algebraMap_eq_zero_iff _ _).1 h)
  · obtain ⟨⟨a, ha, hda⟩, rfl⟩ := hsurj x
    have ha' : a ∈ ⋀[C]^0 W := mem_exteriorDeg.1 (show a ∈ exteriorDeg k C W ((0 : ℕ) : ℤ) from ha)
    rw [show ⋀[C]^0 W = 1 from pow_zero _, Submodule.mem_one] at ha'
    obtain ⟨c, rfl⟩ := ha'
    exact ⟨c, rfl⟩

/-- **The scalars are the homology in degree zero of the exterior algebra.** -/
noncomputable def exteriorZeroHomology : C ≃ₐ[k] (exteriorDG k C W).zeroHomology :=
  AlgEquiv.ofBijective _ (bijective_exteriorScalars_class k C W)

theorem exteriorZeroHomology_apply (c : C) : exteriorZeroHomology k C W c =
    CommDGAlgCat.toZeroHomology (exteriorDG k C W) (exteriorScalars k C W c) :=
  rfl

variable {k C W} {C' : Type u} [CommRing C'] [Algebra k C'] {W' : Type u} [AddCommGroup W']
  [Module C' W'] [Module k W'] [IsScalarTower k C' W'] (f : C →ₐ[k] C') (w : W →+ W')
  (hw : ∀ c x, w (c • x) = f c • w x)

/-- The map of exterior algebras is the map of scalars on homology in degree zero. -/
theorem zeroHomologyMap_exteriorMap (c : C) :
    CommDGAlgCat.zeroHomologyMap (exteriorMap f w hw) (exteriorZeroHomology k C W c) =
      exteriorZeroHomology k C' W' (f c) := by
  rw [exteriorZeroHomology_apply, CommDGAlgCat.zeroHomologyMap_toZeroHomology]
  exact congrArg _ (Subtype.ext (exteriorAlgHom_algebraMap f w hw c))

set_option synthInstance.maxHeartbeats 100000 in
/-- **Along a flat map of scalars a base change gives a flat map of exterior algebras.** -/
theorem isFlatMap_exteriorMap (hf : f.toRingHom.Flat) (hbase : f.toRingHom.IsBaseChangeMap w) :
    CommDGAlgCat.IsFlatMap (exteriorMap f w hw) := by
  let e := (exteriorZeroHomology k C W).toRingEquiv
  let e' := (exteriorZeroHomology k C' W').toRingEquiv
  have hee' : ∀ c, CommDGAlgCat.zeroHomologyMap (exteriorMap f w hw) (e c) = e' (f c) :=
    zeroHomologyMap_exteriorMap f w hw
  refine CommDGAlgCat.isFlatMap_of_selfHom ?_ fun n => ?_
  · rw [show (CommDGAlgCat.zeroHomologyMap (exteriorMap f w hw)).toRingHom =
        (e'.toRingHom.comp f.toRingHom).comp e.symm.toRingHom from RingHom.ext fun r =>
      (congrArg (CommDGAlgCat.zeroHomologyMap (exteriorMap f w hw))
        (e.apply_symm_apply r).symm).trans (hee' _)]
    exact RingHom.Flat.respectsIso.2 _ e.symm (RingHom.Flat.respectsIso.1 _ e' hf)
  let : Module C (DGModule.self (exteriorDG k C W).obj).carrier :=
    inferInstanceAs (Module C (ExteriorAlgebra C W))
  let : Module C' (DGModule.self (exteriorDG k C' W').obj).carrier :=
    inferInstanceAs (Module C' (ExteriorAlgebra C' W'))
  let v : W →ₛₗ[f.toRingHom] W' := { toFun := w, map_add' := map_add w, map_smul' := hw }
  refine DGModule.isSemilinearBaseChange_homologyMapAlong_of_flat (exteriorMap f w hw)
    (DGModule.selfHom (exteriorMap f w hw).hom) hf e e'
    (fun c => ⟨exteriorScalars k C W c, rfl,
      fun (x : ExteriorAlgebra C W) => (Algebra.smul_def c x).symm⟩)
    (fun c => ⟨exteriorScalars k C' W' c, rfl,
      fun (x : ExteriorAlgebra C' W') => (Algebra.smul_def c x).symm⟩)
    hee' (exteriorSemilinearMap f.toRingHom v) (fun _ => rfl) ?_ n
  exact isBaseChangeMap_exterior (e := v) hbase

end DerivedGeometry.SupportConditions
