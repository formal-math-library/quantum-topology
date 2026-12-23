import Canon.DerivedGeometry.DG.ZeroHomologyMap
import Canon.Lemmas.DerivedGeometry.DG.GradedEndomorphisms
import Canon.Lemmas.DerivedGeometry.DG.HochschildCentre

/-!
# The functions on the singularities act through Hochschild cohomology

Let `Z` be the affine dg scheme of a semifree commutative dg algebra `R`.  Arinkin and Gaitsgory let
the functions on the singularities of `Z` act on the graded maps between coherent sheaves through a
homomorphism to the even Hochschild cohomology of `Z`, which acts on all sheaves.  The library
defines the action directly, by contraction of the Atiyah class.  The two agree.

## Main definitions

* `DerivedGeometry.DG.DiagonalResolution.HochschildRing P`: the Hochschild cohomology ring.
* `DerivedGeometry.DG.DiagonalResolution.act P F`: its action on a semifree module `F`.
* `DerivedGeometry.DG.DiagonalResolution.toHochschild P`: the homomorphism from the functions on the
  singularities.

## Main results

* `DerivedGeometry.DG.DiagonalResolution.singularityAction_apply`: the comparison.
-/

universe u

open CategoryTheory DirectSum DerivedGeometry.DGModule

namespace DerivedGeometry.DG.DiagonalResolution

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} (P : DiagonalResolution R)

/-- The *Hochschild cohomology ring* of the affine dg scheme of `R`: the graded ring of derived
endomorphisms of the structure sheaf of the diagonal, an algebra over the functions on the classical
scheme, which act by multiplication.

See more: arinkin-gaitsgory-singular-support p.33
Convention: all degrees, not only the even ones; homological degree n is the cohomological degree -n. -/
def HochschildRing : Type u := GradedEnd P.module

noncomputable instance : Ring P.HochschildRing := inferInstanceAs (Ring (GradedEnd P.module))

noncomputable instance : Algebra R.zeroHomology P.HochschildRing :=
  Algebra.compHom (GradedEnd P.module)
    (CommDGAlgCat.zeroHomologyMap (CommDGAlgCat.tensorLeft R R)).toRingHom

section Action

variable (F : SemifreeModule R.obj)

/-- The inverse of the quasi-isomorphism `P ⊗_R F → F`, as a class of maps. -/
noncomputable def transformInverse :
    homHomology F.toDGModule (kernelTransform F P.module.toDGModule) 0 :=
  (AddEquiv.ofBijective _ (SemifreeModule.homComp_bijective
    (P.isQuasiIsoMap_transform F) 0)).symm (homId F.toDGModule)

theorem transform_comp_transformInverse :
    homComp (add_zero 0) (homClass (P.transform F)) (P.transformInverse F) = homId F.toDGModule :=
  (AddEquiv.ofBijective _ (SemifreeModule.homComp_bijective
    (P.isQuasiIsoMap_transform F) 0)).apply_symm_apply _

/-- The action of a Hochschild class `b` of one degree on `F`: the class `b ⊗ F`, read along the
quasi-isomorphism `P ⊗_R F → F`. -/
noncomputable def actDegree (n : ℤ) : P.Hochschild n →+ homHomology F.toDGModule F.toDGModule n :=
  ((homComp (zero_add n)).flip (P.transformInverse F)).comp
    ((homComp (add_zero n) (homClass (P.transform F))).comp (kernelClass F))

variable {F}

/-- A class that agrees with `b ⊗ F` along `P ⊗_R F → F` is the action of `b`. -/
theorem actDegree_eq {n : ℤ} {b : P.Hochschild n} {a : homHomology F.toDGModule F.toDGModule n}
    (h : homComp (zero_add n) a (homClass (P.transform F)) =
      homComp (add_zero n) (homClass (P.transform F)) (kernelClass F b)) :
    P.actDegree F n b = a := by
  change homComp (zero_add n) (homComp (add_zero n) (homClass (P.transform F)) (kernelClass F b))
    (P.transformInverse F) = a
  rw [← h, ← homComp_assoc (add_zero 0) (zero_add n) (zero_add n) (zero_add n),
    transform_comp_transformInverse]
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
  rfl

theorem actDegree_homComp {m n l : ℤ} (h : n + m = l) (b : P.Hochschild m) (c : P.Hochschild n) :
    P.actDegree F l (homComp h b c) = homComp h (P.actDegree F m b) (P.actDegree F n c) := by
  have key : homComp (zero_add n) (kernelClass F c) (P.transformInverse F) =
      homComp (add_zero n) (P.transformInverse F) (P.actDegree F n c) := by
    refine (SemifreeModule.homComp_bijective (P.isQuasiIsoMap_transform F) n).1 ?_
    rw [homComp_assoc (zero_add n) (add_zero n) (add_zero n) (zero_add n),
      homComp_assoc (add_zero n) (add_zero 0) (add_zero n) (add_zero n),
      transform_comp_transformInverse]
    change P.actDegree F n c = _
    generalize P.actDegree F n c = a
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    rfl
  change homComp (zero_add l) (homComp (add_zero l) (homClass (P.transform F)) (kernelClass F _))
      (P.transformInverse F) = homComp h (homComp (zero_add m) (homComp (add_zero m)
        (homClass (P.transform F)) (kernelClass F b)) (P.transformInverse F)) (P.actDegree F n c)
  rw [kernelClass_homComp, ← homComp_assoc (add_zero n) (zero_add m) h h, ← key,
    ← homComp_assoc h (add_zero m) (add_zero l) h,
    ← homComp_assoc (zero_add l) (add_zero l) (add_zero l) (zero_add l)]
  exact congrArg _ (homComp_assoc (zero_add n) h h (zero_add l) _ _ _).symm

variable (F)

/-- The *action of Hochschild cohomology* on a semifree module `F`: the derived endomorphisms of the
structure sheaf of the diagonal act on the functor of which it is the kernel, the identity.

See more: arinkin-gaitsgory-singular-support p.33; arinkin-gaitsgory-singular-support p.144
Convention: on coherent sheaves; there quasi-coherent and ind-coherent sheaves have the same maps. -/
noncomputable def act : P.HochschildRing →ₐ[R.zeroHomology] GradedEnd F where
  toFun := DirectSum.map (P.actDegree F)
  map_zero' := map_zero (DirectSum.map (P.actDegree F))
  map_add' := map_add (DirectSum.map (P.actDegree F))
  map_one' := by
    refine (DirectSum.map_of (P.actDegree F) 0 (homId P.module.toDGModule)).trans
      (congrArg (DirectSum.of _ 0) (P.actDegree_eq ?_))
    exact congrArg homClass (Subtype.ext (AddMonoidHom.ext fun _ => Finsupp.ext fun _ => rfl))
  map_mul' := by
    have h (b c : TotalHom P.module P.module) : DirectSum.map (P.actDegree F) (TotalHom.comp b c) =
        TotalHom.comp (DirectSum.map (P.actDegree F) b) (DirectSum.map (P.actDegree F) c) := by
      induction b using DirectSum.induction_on with
      | zero => simp
      | add b b' hb hb' => simp only [map_add, AddMonoidHom.add_apply, hb, hb']
      | of m b =>
        induction c using DirectSum.induction_on with
        | zero => simp
        | add c c' hc hc' => simp only [map_add, hc, hc']
        | of n c =>
          rw [TotalHom.comp_of rfl, DirectSum.map_of, DirectSum.map_of, DirectSum.map_of,
            TotalHom.comp_of rfl, actDegree_homComp]
    exact h
  commutes' a := by
    obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
    let c := CommDGAlgCat.zeroCyclesMap (CommDGAlgCat.tensorLeft R R) a
    have h₁ : algebraMap R.zeroHomology P.HochschildRing (CommDGAlgCat.toZeroHomology R a) =
        DirectSum.of (fun n => P.Hochschild n) 0 (homClass (scalarCycle P.module.toDGModule c)) :=
      GradedEnd.algebraMap_toZeroHomology c
    rw [h₁, GradedEnd.algebraMap_toZeroHomology]
    refine (DirectSum.map_of (P.actDegree F) 0 _).trans
      (congrArg (DirectSum.of _ 0) (P.actDegree_eq ?_))
    refine congrArg homClass (Subtype.ext (AddMonoidHom.ext
      fun (x : F.basis →₀ P.module.toDGModule.carrier) => Finsupp.ext fun i => ?_))
    have h₂ := P.map.2.1.2 c.2.1 (x i)
    rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul] at h₂
    exact (congrArg (· * (show R.obj.carrier from P.map.1 (x i)))
      (mul_one (a : R.obj.carrier)).symm).trans h₂.symm

end Action

theorem tangentClass_smul {n l : ℤ} (h : -1 + n = l) (a : R.zeroHomology)
    (ξ : homHomology (differentials R) (DGModule.self R.obj) n) : P.tangentClass h (a • ξ) =
      CommDGAlgCat.zeroHomologyMap (CommDGAlgCat.tensorLeft R R) a • P.tangentClass h ξ := by
  obtain ⟨a, rfl⟩ := toZeroHomology_surjective a
  obtain ⟨ξ, rfl⟩ := QuotientAddGroup.mk_surjective ξ
  let c := CommDGAlgCat.zeroCyclesMap (CommDGAlgCat.tensorLeft R R) a
  refine (SemifreeModule.homComp_bijective P.isQuasiIsoMap l).1 ?_
  have h₁ : homComp h (restrictClass (multiplication R)
      (CommDGAlgCat.toZeroHomology R a • homClass ξ)) P.conormalClass =
      homComp (add_zero l) (homClass (scalarCycle (diagonalModule R) c))
        (homComp h (restrictClass (multiplication R) (homClass ξ)) P.conormalClass) :=
    congrArg homClass (Subtype.ext (AddMonoidHom.ext fun x =>
      congrArg (· * (show R.obj.carrier from ξ.1 (P.conormalBoundary x)))
        (mul_one (a : R.obj.carrier)).symm))
  refine (P.homComp_tangentClass h _).trans (h₁.trans ?_)
  rw [← homComp_tangentClass]
  refine (homComp_assoc (add_zero l) (add_zero 0) (add_zero l) (add_zero l) _ _ _).trans ?_
  rw [← scalarCycle_comm]
  exact (homComp_assoc (add_zero l) (zero_add 0) (add_zero l) (add_zero l) _ _ _).symm

variable [Fact (IsSemifree R)]

/-- The map from the first cohomology of the tangent complex to Hochschild cohomology, of degree
two.

See more: arinkin-gaitsgory-singular-support p.33 -/
noncomputable def tangentMap : DegreeTwoClass R →ₗ[R.zeroHomology] P.HochschildRing where
  toFun ξ := DirectSum.of (fun n => P.Hochschild n) (-2)
    (P.tangentClass (show (-1 : ℤ) + -1 = -2 by norm_num) ξ)
  map_add' ξ η := by rw [map_add, map_add]; rfl
  map_smul' a ξ := by
    rw [tangentClass_smul, DirectSum.of_smul]
    rfl

theorem tangentMap_comm (ξ η : DegreeTwoClass R) :
    P.tangentMap ξ * P.tangentMap η = P.tangentMap η * P.tangentMap ξ := by
  change TotalHom.comp (DirectSum.of _ (-2) _) (DirectSum.of _ (-2) _) =
    TotalHom.comp (DirectSum.of _ (-2) _) (DirectSum.of _ (-2) _)
  have h : (-2 : ℤ) + -2 = -4 := by norm_num
  rw [TotalHom.comp_of h, P.tangentClass_comm h h, TotalHom.comp_of h]

/-- The subalgebra of Hochschild cohomology generated by the classes of the tangent complex. -/
noncomputable abbrev tangentAlgebra : Subalgebra R.zeroHomology P.HochschildRing :=
  Algebra.adjoin _ (Set.range P.tangentMap)

noncomputable instance : CommRing P.tangentAlgebra :=
  haveI : IsMulCommutative P.tangentAlgebra :=
    Algebra.isMulCommutative_adjoin _ (by
      rintro _ ⟨ξ, rfl⟩ _ ⟨η, rfl⟩
      exact P.tangentMap_comm ξ η)
  open scoped IsMulCommutative in inferInstance

/-- The homomorphism (4.2) from the functions on the singularities to Hochschild cohomology, induced
by the map on the first cohomology of the tangent complex.

See more: arinkin-gaitsgory-singular-support p.33 -/
noncomputable def toHochschild : SingularityRing R →ₐ[R.zeroHomology] P.HochschildRing :=
  P.tangentAlgebra.val.comp (SymmetricAlgebra.lift (P.tangentMap.codRestrict
    (Subalgebra.toSubmodule P.tangentAlgebra) fun ξ => Algebra.subset_adjoin ⟨ξ, rfl⟩))

theorem toHochschild_ι (ξ : DegreeTwoClass R) :
    P.toHochschild (SymmetricAlgebra.ι _ _ ξ) = P.tangentMap ξ := by
  rw [toHochschild, AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply]
  rfl

/-- **The functions on the singularities act through Hochschild cohomology**: a function `s` acts on
the graded maps from `F` to `G` as its image in Hochschild cohomology, which acts on `F`. -/
theorem singularityAction_apply (F G : SemifreeModule R.obj) (s : SingularityRing R)
    (y : TotalHom F G) :
    singularityAction F G s y = TotalHom.comp y (P.act F (P.toHochschild s)) := by
  induction s using SymmetricAlgebra.induction generalizing y with
  | algebraMap a =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    exact ((TotalHom.comp_homology_smul a y _).trans
      (congrArg (a • ·) (TotalHom.comp_homId y))).symm
  | ι ξ =>
    rw [toHochschild_ι, show P.act F (P.tangentMap ξ) = (DirectSum.of
      (fun n => homHomology F.toDGModule F.toDGModule n) (-2) (contractAtiyah F ξ) :
        TotalHom F F) from (DirectSum.map_of (P.actDegree F) (-2) _).trans
      (congrArg (DirectSum.of _ (-2)) (P.actDegree_eq
        (P.contractAtiyah_comp_transform F (q := 1) rfl ξ)))]
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => rw [map_add, map_add, AddMonoidHom.add_apply, hy, hz]
    | of n y => exact (ι_smul_of F G ξ n y).trans (TotalHom.comp_of _ _ _).symm
  | mul s t hs ht =>
    rw [map_mul, Module.End.mul_apply, hs, ht, mul_comm s t, map_mul, map_mul]
    exact TotalHom.comp_assoc _ _ _
  | add s t hs ht =>
    rw [map_add, LinearMap.add_apply, hs, ht, map_add, map_add]
    exact (map_add (TotalHom.comp y) _ _).symm

end DerivedGeometry.DG.DiagonalResolution
