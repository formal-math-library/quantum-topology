import Canon.Lemmas.DerivedGeometry.FlatDescent.CellModule
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TensorHomology
import Mathlib.Algebra.Category.Ring.Constructions

/-!
# Homology of the cobase change of a cell extension along a flat map

Along a flat map `f : B → B'` of connective algebras the homology of the cobase change of a cell
extension is the base change of that of the extension.  So the map of extended algebras is flat,
faithfully flat on `H₀` when `f` is, and the square on `H₀` is a pushout; when the extension is
flat, so is its cobase change.

## Main results

* `DerivedGeometry.CellExtension.isFlatMap_pushHom`,
  `DerivedGeometry.CellExtension.isFaithfullyFlatMap_pushHom`.
* `DerivedGeometry.CellExtension.isPushout_homologyZero_push`.
* `DerivedGeometry.CellExtension.isFlatMap_incl_push`.
-/

universe u

open CategoryTheory CommDGAlgCat

/-- A base change followed by a map is a base change only if the map is one. -/
theorem LinearMap.IsSemilinearBaseChange.of_comp {R S T M N O : Type*} [CommRing R] [CommRing S]
    [CommRing T] {φ : R →+* S} {ψ : S →+* T} {χ : R →+* T} [RingHomCompTriple φ ψ χ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] [AddCommGroup O] [Module T O]
    {f : M →ₛₗ[φ] N} {g : N →ₛₗ[ψ] O} (hf : f.IsSemilinearBaseChange)
    (hgf : (g.comp f : M →ₛₗ[χ] O).IsSemilinearBaseChange) : g.IsSemilinearBaseChange := by
  obtain rfl : ψ.comp φ = χ := RingHomCompTriple.comp_eq
  unfold LinearMap.IsSemilinearBaseChange at hf hgf ⊢
  let _ := φ.toAlgebra
  let _ := ψ.toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Module R N := Module.compHom N φ
  let _ : Module S O := Module.compHom O ψ
  let _ : Module R O := Module.compHom O (ψ.comp φ)
  have : IsScalarTower R S N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower S T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R T O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower R S O := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let f' : M →ₗ[R] N :=
    { toFun := f, map_add' := map_add f, map_smul' := fun a x => f.map_smulₛₗ a x }
  let g' : N →ₗ[S] O :=
    { toFun := g, map_add' := map_add g, map_smul' := fun a x => g.map_smulₛₗ a x }
  exact IsBaseChange.of_comp (S := S) (T := T) (f := f') hf (h := g') hgf

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B C : CommDGAlgCat.{u} k}

/-- A map is a base change on homology when it follows one and the composite is one. -/
theorem IsHomologyBaseChange.of_comp {f : A ⟶ B} {g : B ⟶ C} (hf : IsHomologyBaseChange f)
    (hgf : IsHomologyBaseChange (f ≫ g)) : IsHomologyBaseChange g := fun q => by
  have : RingHomCompTriple (homologyZeroMap f) (homologyZeroMap g) (homologyZeroMap (f ≫ g)) :=
    ⟨(homologyZeroMap_comp f g).symm⟩
  have h := hgf q
  rw [show homologyModuleMap (f ≫ g) q = (homologyModuleMap g q).comp (homologyModuleMap f q) from
    LinearMap.ext fun x => by obtain ⟨x, rfl⟩ := toHomologyModule_surjective q x; rfl] at h
  exact (hf q).of_comp h

/-- The ring `H₀`. -/
noncomputable def zeroRing (A : CommDGAlgCat.{u} k) : CommRingCat.{u} :=
  CommRingCat.of A.homologyZero

/-- The map of rings `H₀` induced by a morphism. -/
noncomputable def zeroRingMap (f : A ⟶ B) : zeroRing A ⟶ zeroRing B :=
  CommRingCat.ofHom (R := A.homologyZero) (S := B.homologyZero) (homologyZeroMap f)

end CommDGAlgCat

namespace DerivedGeometry.CellExtension

variable {k : Type u} [CommRing k] [Algebra ℚ k] {B B' : CommDGAlgCat.{u} k}
  (E : CellExtension B) (hB : ∀ m : ℤ, m < 0 → ∀ a ∈ B.obj.deg m, a = 0) (f : B ⟶ B')

attribute [local instance] CellExtension.order

/-- The coordinates of the extension, as an additive equivalence. -/
noncomputable def totalCoords : (E.totalModule hB).toDGModule.carrier ≃+ E.total.obj.carrier :=
  AddEquiv.refl (FreeExtension B E.degree)

/-- The coordinates of the cobase change, as an additive equivalence. -/
noncomputable def pushCoords :
    ((E.totalModule hB).baseChange f.hom).toDGModule.carrier ≃+ (E.push f).total.obj.carrier :=
  AddEquiv.refl (FreeExtension B' E.degree)

theorem totalCoords_mem (n : ℤ) (x : (E.totalModule hB).toDGModule.carrier) :
    E.totalCoords hB x ∈ E.total.obj.deg n ↔ x ∈ (E.totalModule hB).toDGModule.deg n :=
  Iff.rfl

theorem pushCoords_mem (n : ℤ) (x : ((E.totalModule hB).baseChange f.hom).toDGModule.carrier) :
    E.pushCoords hB f x ∈ (E.push f).total.obj.deg n ↔
      x ∈ ((E.totalModule hB).baseChange f.hom).toDGModule.deg n :=
  Iff.rfl

theorem totalCoords_d (x : (E.totalModule hB).toDGModule.carrier) :
    E.totalCoords hB ((E.totalModule hB).toDGModule.d x) = E.total.obj.d (E.totalCoords hB x) :=
  (E.deriv_eq_extendD x).symm

theorem pushCoords_d (x : ((E.totalModule hB).baseChange f.hom).toDGModule.carrier) :
    E.pushCoords hB f (((E.totalModule hB).baseChange f.hom).toDGModule.d x) =
      (E.push f).total.obj.d (E.pushCoords hB f x) :=
  (congrArg (fun δ => SemifreeModule.extendD B'.obj δ x)
    (E.totalModule_baseChange_differential hB f)).trans ((E.push f).deriv_eq_extendD x).symm

theorem totalCoords_smul (a : B.obj.carrier) (x : (E.totalModule hB).toDGModule.carrier) :
    E.totalCoords hB (a • x) = E.incl.hom.toAlgHom a * E.totalCoords hB x :=
  FreeExtension.ext fun e => (E.coeff_coeff_mul a _ e).symm

theorem pushCoords_smul (a : B'.obj.carrier)
    (x : ((E.totalModule hB).baseChange f.hom).toDGModule.carrier) :
    E.pushCoords hB f (a • x) = (E.push f).incl.hom.toAlgHom a * E.pushCoords hB f x :=
  FreeExtension.ext fun e => ((E.push f).coeff_coeff_mul a _ e).symm

/-- The classes of the extension from those of the semifree module. -/
noncomputable def totalClass (n : ℤ) :
    (E.totalModule hB).toDGModule.homology n →+ E.total.homologyModule n :=
  moduleClass (E.totalCoords hB) (E.totalCoords_mem hB) (E.totalCoords_d hB) n

/-- The classes of the cobase change from those of the base change. -/
noncomputable def pushClass (n : ℤ) :
    ((E.totalModule hB).baseChange f.hom).toDGModule.homology n →+
      (E.push f).total.homologyModule n :=
  moduleClass (E.pushCoords hB f) (E.pushCoords_mem hB f) (E.pushCoords_d hB f) n

/-- The structure map on homology in degree zero, on classes of cycles. -/
noncomputable def structureZeroMap : B.zeroHomology →+* E.total.homologyZero :=
  (homologyZeroMap E.incl).comp (zeroClassEquiv B).toRingHom

set_option synthInstance.maxHeartbeats 100000 in
theorem totalClass_smul (n : ℤ) (r : B.zeroHomology)
    (c : (E.totalModule hB).toDGModule.homology n) :
    E.totalClass hB n (r • c) = E.structureZeroMap r • E.totalClass hB n c :=
  moduleClass_smul (T := E.total) _ _ _ E.incl (E.totalCoords_smul hB) n r c

set_option synthInstance.maxHeartbeats 100000 in
theorem pushClass_smul (n : ℤ) (r : B'.zeroHomology)
    (c : ((E.totalModule hB).baseChange f.hom).toDGModule.homology n) :
    E.pushClass hB f n (r • c) = (E.push f).structureZeroMap r • E.pushClass hB f n c :=
  moduleClass_smul (T := (E.push f).total) _ _ _ (E.push f).incl (E.pushCoords_smul hB f) n r c

theorem pushClass_baseChangeHomology (n : ℤ) (c : (E.totalModule hB).toDGModule.homology n) :
    E.pushClass hB f n (SemifreeModule.baseChangeHomology f (E.totalModule hB) n c) =
      homologyModuleMap (E.pushHom f) n (E.totalClass hB n c) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  unfold pushClass totalClass SemifreeModule.baseChangeHomology
  erw [DGModule.homologyMapAlong_mk,
    moduleClass_mk (E.pushCoords hB f) (E.pushCoords_mem hB f) (E.pushCoords_d hB f),
    moduleClass_mk (E.totalCoords hB) (E.totalCoords_mem hB) (E.totalCoords_d hB),
    homologyModuleMap_toHomologyModule]
  exact congrArg (toHomologyModule (E.push f).total n)
    (Subtype.ext (FreeExtension.ext fun e => (E.coeff_pushHom f _ e).symm))

theorem structureZeroMap_zeroHomologyMap (r : B.zeroHomology) :
    (E.push f).structureZeroMap (zeroHomologyMap f r) =
      homologyZeroMap (E.pushHom f) (E.structureZeroMap r) := by
  show homologyZeroMap (E.push f).incl (zeroClassEquiv B' (zeroHomologyMap f r)) =
    homologyZeroMap (E.pushHom f) (homologyZeroMap E.incl (zeroClassEquiv B r))
  rw [zeroClassEquiv_zeroHomologyMap, ← RingHom.comp_apply, ← homologyZeroMap_comp,
    ← RingHom.comp_apply (homologyZeroMap (E.pushHom f)), ← homologyZeroMap_comp, incl_pushHom]

variable {f}

/-- The classes of degree zero as elements of the ring, from the semifree module. -/
noncomputable def totalZeroClass :
    (E.totalModule hB).toDGModule.homology 0 →+ E.total.homologyZero :=
  (zeroDegreeClass E.total).comp (E.totalClass hB 0)

variable (f) in
/-- The classes of degree zero of the cobase change as elements of the ring. -/
noncomputable def pushZeroClass :
    ((E.totalModule hB).baseChange f.hom).toDGModule.homology 0 →+ (E.push f).total.homologyZero :=
  (zeroDegreeClass (E.push f).total).comp (E.pushClass hB f 0)

include hB in
/-- A property stable under base change passes from `H₀(f)` to the map of extended algebras. -/
theorem homologyZeroMap_pushHom_of_stableUnderBaseChange
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) (hP' : RingHom.RespectsIso P) (hf : IsFlatMap f)
    (h : P (R := B.homologyZero) (S := B'.homologyZero) (homologyZeroMap f)) :
    P (R := E.total.homologyZero) (S := (E.push f).total.homologyZero)
      (homologyZeroMap (E.pushHom f)) := by
  have hf' : P (R := B.zeroHomology) (S := B'.zeroHomology) (zeroHomologyMap f).toRingHom := by
    rw [show (zeroHomologyMap f).toRingHom =
        ((zeroClassEquiv B').symm.toRingHom.comp (homologyZeroMap f)).comp
          (zeroClassEquiv B).toRingHom from
      RingHom.ext fun r => ((zeroClassEquiv B').symm_apply_apply _).symm.trans
        (congrArg (zeroClassEquiv B').symm (zeroClassEquiv_zeroHomologyMap f r))]
    exact hP'.2 _ (zeroClassEquiv B) (hP'.1 _ (zeroClassEquiv B').symm h)
  refine RingHom.IsStableUnderBaseChange.of_isSemilinearBaseChange (P := @P)
    (R' := E.total.homologyZero) (S' := (E.push f).total.homologyZero) hP
    (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (E.totalModule hB) 0)
    (φ' := homologyZeroMap (E.pushHom f)) E.structureZeroMap (E.push f).structureZeroMap
    (E.totalZeroClass hB) (E.pushZeroClass hB f) ?_ ?_ ?_ ?_ ?_ ?_ hf'
  · exact zeroDegreeClass_bijective.comp (moduleClass_bijective _ _ _ 0)
  · exact zeroDegreeClass_bijective.comp (moduleClass_bijective _ _ _ 0)
  · exact E.structureZeroMap_zeroHomologyMap f
  · exact fun r m => congrArg (⇑(zeroDegreeClass E.total)) (E.totalClass_smul hB 0 r m)
  · exact fun s x => congrArg (⇑(zeroDegreeClass (E.push f).total)) (E.pushClass_smul hB f 0 s x)
  · exact fun m => congrArg (⇑(zeroDegreeClass (E.push f).total))
      (E.pushClass_baseChangeHomology hB f 0 m)

include hB in
/-- **The map of extended algebras along a flat map is flat.** -/
theorem isFlatMap_pushHom (hf : IsFlatMap f) : IsFlatMap (E.pushHom f) := by
  refine ⟨E.homologyZeroMap_pushHom_of_stableUnderBaseChange hB
    RingHom.Flat.isStableUnderBaseChange RingHom.Flat.respectsIso hf hf.1, fun n => ?_⟩
  refine (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (E.totalModule hB) n).of_square
    (homologyModuleMap (E.pushHom f) n) E.structureZeroMap (E.push f).structureZeroMap
    (E.totalClass hB n) (E.pushClass hB f n) (fun y => ?_)
    (moduleClass_bijective _ _ _ n).2 (moduleClass_bijective _ _ _ n)
    (E.structureZeroMap_zeroHomologyMap f) (E.totalClass_smul hB n) (E.pushClass_smul hB f n)
    (E.pushClass_baseChangeHomology hB f n)
  refine AddSubgroup.closure_mono ?_
    ((SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (E.totalModule hB) 0).mem_closure
      (E.pushZeroClass hB f) (zeroDegreeClass_bijective.2.comp (moduleClass_bijective _ _ _ 0).2)
      (E.push f).structureZeroMap (fun s x => congrArg (⇑(zeroDegreeClass (E.push f).total))
        (E.pushClass_smul hB f 0 s x)) y)
  rintro _ ⟨s, m, rfl⟩
  exact ⟨s, E.totalZeroClass hB m, congrArg (_ * ·)
    (congrArg (⇑(zeroDegreeClass (E.push f).total))
      (E.pushClass_baseChangeHomology hB f 0 m).symm)⟩

include hB in
/-- The map of extended algebras along a faithfully flat map is faithfully flat. -/
theorem isFaithfullyFlatMap_pushHom (hf : IsFlatMap f) (h : (homologyZeroMap f).FaithfullyFlat) :
    IsFaithfullyFlatMap (E.pushHom f) :=
  ⟨E.homologyZeroMap_pushHom_of_stableUnderBaseChange hB
    RingHom.FaithfullyFlat.isStableUnderBaseChange RingHom.FaithfullyFlat.respectsIso hf h,
    (E.isFlatMap_pushHom hB hf).2⟩

include hB in
/-- **The square on `H₀` of the cobase change along a flat map is a pushout.** -/
theorem isPushout_homologyZero_push (hf : IsFlatMap f) :
    IsPushout (zeroRingMap f) (zeroRingMap E.incl) (zeroRingMap (E.push f).incl)
      (zeroRingMap (E.pushHom f)) := by
  let _ := E.structureZeroMap.toAlgebra
  let _ := (E.push f).structureZeroMap.toAlgebra
  let _ := (homologyZeroMap (E.pushHom f)).toAlgebra
  let _ := ((homologyZeroMap (E.pushHom f)).comp E.structureZeroMap).toAlgebra
  have : IsScalarTower B.zeroHomology E.total.homologyZero (E.push f).total.homologyZero :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ := (zeroHomologyMap f).toRingHom.toAlgebra
  have : IsScalarTower B.zeroHomology B'.zeroHomology (E.push f).total.homologyZero :=
    IsScalarTower.of_algebraMap_eq fun r => (E.structureZeroMap_zeroHomologyMap f r).symm
  have h : Algebra.IsPushout B.zeroHomology B'.zeroHomology E.total.homologyZero
      (E.push f).total.homologyZero :=
    Algebra.IsPushout.of_isSemilinearBaseChange (φ := (zeroHomologyMap f).toRingHom)
      (fun r => (E.structureZeroMap_zeroHomologyMap f r).symm)
      (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (E.totalModule hB) 0)
      (E.totalZeroClass hB) (E.pushZeroClass hB f)
      (zeroDegreeClass_bijective.comp (moduleClass_bijective _ _ _ 0))
      (zeroDegreeClass_bijective.comp (moduleClass_bijective _ _ _ 0))
      (fun r m => congrArg (⇑(zeroDegreeClass E.total)) (E.totalClass_smul hB 0 r m))
      (fun s x => congrArg (⇑(zeroDegreeClass (E.push f).total)) (E.pushClass_smul hB f 0 s x))
      (fun m => congrArg (⇑(zeroDegreeClass (E.push f).total))
        (E.pushClass_baseChangeHomology hB f 0 m))
  refine (CommRingCat.isPushout_of_isPushout B.zeroHomology B'.zeroHomology E.total.homologyZero
    (E.push f).total.homologyZero).of_iso (zeroClassEquiv B).toCommRingCatIso
    (zeroClassEquiv B').toCommRingCatIso (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · ext r
    exact zeroClassEquiv_zeroHomologyMap f r
  · rfl
  · rfl
  · rfl

include hB in
/-- **The cobase change of a flat extension along a flat map is flat.** -/
theorem isFlatMap_incl_push (hE : IsFlatMap E.incl) (hf : IsFlatMap f) :
    IsFlatMap (E.push f).incl := by
  refine ⟨?_, ?_⟩
  · have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
      RingHom.Flat.isStableUnderBaseChange
    exact MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty RingHom.Flat)
      (E.isPushout_homologyZero_push hB hf) hE.1
  · refine hf.2.of_comp ?_
    rw [← incl_pushHom]
    exact (hE.comp (E.isFlatMap_pushHom hB hf)).2

end DerivedGeometry.CellExtension
