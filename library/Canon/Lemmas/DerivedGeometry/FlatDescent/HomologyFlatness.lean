import Canon.Lemmas.DerivedGeometry.DGModule.HomologyMap
import Canon.Lemmas.DerivedGeometry.EtaleLift.HomologyClass
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange

/-!
# Flatness read on the homology of the algebra as a module over itself

The homology ring in degree zero and the modules `Hₙ(A)` used to define flat maps are the homology
of `A` as a dg module over itself.  So a flat map is flat on homology in degree zero and induces
base changes on the homology of the algebras as dg modules.

## Main definitions and results

* `CommDGAlgCat.zeroClassEquiv A`, `CommDGAlgCat.selfClass A n`: the comparisons.
* `CommDGAlgCat.IsFlatMap.flat_zeroHomologyMap`.
* `CommDGAlgCat.IsFlatMap.isSemilinearBaseChange_selfHom`.
-/

universe u

open CategoryTheory DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A B : CommDGAlgCat.{u} k}

/-- The class of a cycle of degree zero vanishes exactly when it is a boundary. -/
theorem zeroCycleClass_eq_zero_iff_mem (c : zeroCycles A) :
    zeroCycleClass A c = 0 ↔ c ∈ zeroBoundaries A :=
  (Subtype.ext_iff.trans (homologyClass_eq_zero_iff (homogeneousOfZero c))).trans
    ⟨fun ⟨y, hy, e⟩ => ⟨y, by simpa using hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, by simpa using hy, e⟩⟩

variable (A) in
/-- The two forms of homology in degree zero are the same ring. -/
noncomputable def zeroClassEquiv : A.zeroHomology ≃+* A.homologyZero :=
  (Ideal.quotEquivOfEq (Ideal.ext fun c => by
      rw [RingHom.mem_ker, zeroCycleClass_eq_zero_iff_mem])).trans
    (RingHom.quotientKerEquivOfSurjective zeroCycleClass_surjective)

/-- The comparison on the class of a cycle. -/
theorem zeroClassEquiv_toZeroHomology (c : zeroCycles A) :
    zeroClassEquiv A (toZeroHomology A c) = zeroCycleClass A c :=
  rfl

variable (A) in
/-- The comparison of the homology of `A` as a module over itself with `Hₙ(A)`. -/
noncomputable def selfClass (n : ℤ) : (DGModule.self A.obj).homology n →+ A.homologyModule n :=
  QuotientAddGroup.lift _
    (AddMonoidHom.mk' (fun z => toHomologyModule A n ⟨z.1, z.2.1, z.2.2⟩)
      fun x y => map_add (toHomologyModule A n) ⟨x.1, x.2.1, x.2.2⟩ ⟨y.1, y.2.1, y.2.2⟩)
    fun z hz => by
      obtain ⟨y, hy, e⟩ := AddSubgroup.mem_map.1 hz
      exact (toHomologyModule_eq_zero_iff _).2 ⟨y, hy, e⟩

/-- The comparison is bijective. -/
theorem selfClass_bijective (n : ℤ) : Function.Bijective (selfClass A n) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨y, hy, e⟩ := (toHomologyModule_eq_zero_iff _).1 hc
    exact (DGModule.mk_eq_zero_iff z).2 ⟨y, hy, e⟩
  · obtain ⟨z, rfl⟩ := toHomologyModule_surjective (A := A) n c
    exact ⟨QuotientAddGroup.mk ⟨z.1, z.2.1, z.2.2⟩, rfl⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- The comparison is linear over the comparison in degree zero. -/
theorem selfClass_smul (n : ℤ) (r : A.zeroHomology) (c : (DGModule.self A.obj).homology n) :
    selfClass A n (r • c) = zeroClassEquiv A r • selfClass A n c := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  refine Eq.trans ?_ (toHomologyModule_mul n ⟨z.1, z.2.1, z.2.2⟩ a)
  refine congrArg (toHomologyModule A n) (Subtype.ext ?_)
  show (a.1 : A.obj.carrier) * (show A.obj.carrier from z.1) = (show A.obj.carrier from z.1) * a.1
  have h := A.property a.2.1 z.2.1
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h
  exact h

variable (A) in
/-- The comparison as an equivalence. -/
noncomputable def selfClassEquiv (n : ℤ) :
    (DGModule.self A.obj).homology n ≃+ A.homologyModule n :=
  AddEquiv.ofBijective (selfClass A n) (selfClass_bijective n)

set_option synthInstance.maxHeartbeats 100000 in
/-- The inverse comparison is linear over that in degree zero. -/
theorem selfClassEquiv_symm_smul (n : ℤ) (r : A.homologyZero) (m : A.homologyModule n) :
    (selfClassEquiv A n).symm (r • m) =
      (zeroClassEquiv A).symm r • (selfClassEquiv A n).symm m := by
  obtain ⟨r, rfl⟩ := (zeroClassEquiv A).surjective r
  obtain ⟨c, rfl⟩ := (selfClassEquiv A n).surjective m
  rw [RingEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, AddEquiv.symm_apply_eq]
  exact (selfClass_smul n r c).symm

/-- The comparisons in degree zero commute with the maps induced by a map of algebras. -/
theorem zeroClassEquiv_zeroHomologyMap (f : A ⟶ B) (r : A.zeroHomology) :
    zeroClassEquiv B (zeroHomologyMap f r) = homologyZeroMap f (zeroClassEquiv A r) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
  rfl

/-- A flat map is flat on homology in degree zero. -/
theorem IsFlatMap.flat_zeroHomologyMap {f : A ⟶ B} (hf : IsFlatMap f) :
    (zeroHomologyMap f).toRingHom.Flat := by
  have h : (zeroHomologyMap f).toRingHom =
      ((zeroClassEquiv B).symm.toRingHom.comp (homologyZeroMap f)).comp
        (zeroClassEquiv A).toRingHom :=
    RingHom.ext fun r => ((zeroClassEquiv B).symm_apply_apply _).symm.trans
      (congrArg (zeroClassEquiv B).symm (zeroClassEquiv_zeroHomologyMap f r))
  rw [h]
  exact RingHom.Flat.respectsIso.2 _ (zeroClassEquiv A)
    (RingHom.Flat.respectsIso.1 _ (zeroClassEquiv B).symm hf.1)

set_option synthInstance.maxHeartbeats 100000 in
/-- A flat map induces base changes on the homology of the algebras as dg modules. -/
theorem IsFlatMap.isSemilinearBaseChange_selfHom {f : A ⟶ B} (hf : IsFlatMap f) (n : ℤ) :
    (DGModule.homologyMapAlong f (DGModule.selfHom f.hom) n).IsSemilinearBaseChange := by
  refine (hf.2 n).of_equiv _ (zeroClassEquiv A).symm.toRingHom (zeroClassEquiv B).symm.toRingHom
    (selfClassEquiv A n).symm.toAddMonoidHom (selfClassEquiv B n).symm.toAddMonoidHom
    (zeroClassEquiv B).symm.surjective (selfClassEquiv A n).symm.surjective
    (selfClassEquiv B n).symm.bijective (fun r => ?_) (selfClassEquiv_symm_smul n)
    (selfClassEquiv_symm_smul n) fun m => ?_
  · obtain ⟨r, rfl⟩ := (zeroClassEquiv A).surjective r
    refine (congrArg (zeroClassEquiv B).symm (zeroClassEquiv_zeroHomologyMap f r).symm).trans
      (((zeroClassEquiv B).symm_apply_apply _).trans ?_)
    exact congrArg (zeroHomologyMap f) ((zeroClassEquiv A).symm_apply_apply r).symm
  · obtain ⟨c, rfl⟩ := (selfClassEquiv A n).surjective m
    refine (selfClassEquiv B n).symm_apply_eq.2 ?_
    show _ = selfClassEquiv B n (DGModule.homologyMapAlong f (DGModule.selfHom f.hom) n
      ((selfClassEquiv A n).symm (selfClassEquiv A n c)))
    rw [AddEquiv.symm_apply_apply]
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
    rfl

end CommDGAlgCat
