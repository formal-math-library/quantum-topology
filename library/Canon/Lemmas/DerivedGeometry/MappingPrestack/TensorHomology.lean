import Canon.Lemmas.DerivedGeometry.DG.TensorCells
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.FlatDescent.HomologyBaseChange
import Canon.Lemmas.DerivedGeometry.FlatDescent.ModuleClass
import Canon.Lemmas.DerivedGeometry.FlatDescent.ProductFactors
import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearSquare
import Mathlib.RingTheory.RingHom.Etale

/-!
# Tensor product with a semifree algebra and flat maps

Along a flat map `f : A → B` the homology of `B ⊗ Q`, for a semifree `Q`, is the base change of
that of `A ⊗ Q` over `H₀(A) → H₀(B)`.  So `f ⊗ Q` is flat, it is étale or faithfully flat on
homology in degree zero when `f` is, and tensoring with `Q` keeps finite products of homology.

## Main results

* `DerivedGeometry.isFlatMap_tensor`.
* `DerivedGeometry.etale_homologyZeroMap_tensor`,
  `DerivedGeometry.faithfullyFlat_homologyZeroMap_tensor`.
* `DerivedGeometry.bijective_homologyModuleMap_tensor`.
-/

universe u v

open CategoryTheory CommDGAlgCat

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A : CommDGAlgCat.{u} k}

/-- The classes of degree zero as elements of the ring `H₀`. -/
def zeroDegreeClass (A : CommDGAlgCat.{u} k) : A.homologyModule 0 →+ A.homologyZero where
  toFun x := ⟨x.1, x.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The classes of degree zero are the ring `H₀`. -/
theorem zeroDegreeClass_bijective : Function.Bijective (zeroDegreeClass A) :=
  ⟨fun _ _ h => Subtype.ext (congrArg (fun z : A.homologyZero => z.1) h),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- The module action in degree zero is the product. -/
theorem zeroDegreeClass_smul (r : A.homologyZero) (x : A.homologyModule 0) :
    zeroDegreeClass A (r • x) = r * zeroDegreeClass A x :=
  rfl

end CommDGAlgCat

namespace CommDGAlgCat

/-- The map `H₀(A) → H₀(A ⊗ Q)` of the first factor. -/
noncomputable def leftZeroMap {k : Type u} [CommRing k] (A Q : CommDGAlgCat.{u} k) :
    A.zeroHomology →+* (tensor A Q).homologyZero :=
  (homologyZeroMap (tensorLeft A Q)).comp (zeroClassEquiv A).toRingHom

end CommDGAlgCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {A B Q : CommDGAlgCat.{u} k}

namespace FreeGenerators

attribute [local instance] FreeGenerators.order

variable (G : FreeGenerators Q) (f : A ⟶ B)

/-- The elements of degree `n` in coordinates. -/
theorem tensorCoords_symm_mem_iff {A : CommDGAlgCat.{u} k} {n : ℤ}
    (x : G.Monomial →₀ A.obj.carrier) :
    (G.tensorCoords A).symm x ∈ tensorDeg A Q n ↔ x ∈ (G.tensorModule A).degSubgroup n :=
  G.tensorCoords_mem_iff.symm.trans
    (Iff.of_eq (congrArg (fun y : (G.tensorModule A).basis →₀ A.obj.carrier =>
      y ∈ (G.tensorModule A).degSubgroup n) ((G.tensorCoords A).apply_symm_apply x)))

/-- The degrees of the semifree module are those of `A ⊗ Q`. -/
theorem symm_mem_deg_iff (A : CommDGAlgCat.{u} k) (n : ℤ)
    (x : (G.tensorModule A).toDGModule.carrier) :
    (G.tensorCoords A).symm.toAddEquiv x ∈ (tensor A Q).obj.deg n ↔
      x ∈ (G.tensorModule A).toDGModule.deg n :=
  G.tensorCoords_symm_mem_iff x

/-- The degrees of the base change of the semifree module are those of `B ⊗ Q`. -/
theorem symm_mem_deg_baseChange_iff (n : ℤ)
    (x : ((G.tensorModule A).baseChange f.hom).toDGModule.carrier) :
    (G.tensorCoords B).symm.toAddEquiv x ∈ (tensor B Q).obj.deg n ↔
      x ∈ ((G.tensorModule A).baseChange f.hom).toDGModule.deg n :=
  G.tensorCoords_symm_mem_iff x

/-- The class in the homology of `A ⊗ Q` of a class of the semifree module. -/
noncomputable def tensorClass (A : CommDGAlgCat.{u} k) (n : ℤ) :
    (G.tensorModule A).toDGModule.homology n →+ (tensor A Q).homologyModule n :=
  moduleClass (T := tensor A Q) (N := (G.tensorModule A).toDGModule)
    (G.tensorCoords A).symm.toAddEquiv
    (G.symm_mem_deg_iff A)
    (fun _ => (G.tensorCoords A).injective ((LinearEquiv.apply_symm_apply _ _).trans
      ((congrArg (SemifreeModule.extendD A.obj (G.tensorDifferential A))
        (LinearEquiv.apply_symm_apply _ _).symm).trans (G.tensorCoords_tensorD A _).symm))) n

/-- The class in the homology of `B ⊗ Q` of a class of the base change of the semifree module. -/
noncomputable def baseChangeClass (n : ℤ) :
    ((G.tensorModule A).baseChange f.hom).toDGModule.homology n →+
      (tensor B Q).homologyModule n :=
  moduleClass (T := tensor B Q) (N := ((G.tensorModule A).baseChange f.hom).toDGModule)
    (G.tensorCoords B).symm.toAddEquiv
    (G.symm_mem_deg_baseChange_iff f)
    (fun x => (G.tensorCoords B).injective ((LinearEquiv.apply_symm_apply _ _).trans
      (((congrFun (congrArg (fun δ => ⇑(SemifreeModule.extendD B.obj δ))
        (G.tensorModule_baseChange_differential f)) x).trans
          (congrArg (SemifreeModule.extendD B.obj (G.tensorDifferential B))
            (LinearEquiv.apply_symm_apply _ _).symm)).trans (G.tensorCoords_tensorD B _).symm))) n

/-- The homology of the semifree module is that of `A ⊗ Q`. -/
theorem tensorClass_bijective (A : CommDGAlgCat.{u} k) (n : ℤ) :
    Function.Bijective (G.tensorClass A n) :=
  moduleClass_bijective _ _ _ n

/-- The homology of the base change of the semifree module is that of `B ⊗ Q`. -/
theorem baseChangeClass_bijective (n : ℤ) : Function.Bijective (G.baseChangeClass f n) :=
  moduleClass_bijective _ _ _ n

/-- The coordinates turn scalars into products. -/
theorem tensorCoords_symm_smul (A : CommDGAlgCat.{u} k) (a : A.obj.carrier)
    (x : G.Monomial →₀ A.obj.carrier) :
    (G.tensorCoords A).symm (a • x) = tm a 1 * (G.tensorCoords A).symm x :=
  (G.tensorCoords A).injective (by
    rw [tensorCoords_tm_one_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply])

set_option synthInstance.maxHeartbeats 100000 in
/-- The comparison is semilinear along `H₀(A) → H₀(A ⊗ Q)`. -/
theorem tensorClass_smul (n : ℤ) (r : A.zeroHomology)
    (c : (G.tensorModule A).toDGModule.homology n) :
    G.tensorClass A n (r • c) =
      leftZeroMap A Q r •
        G.tensorClass A n c :=
  moduleClass_smul (T := tensor A Q) _ _ _ (tensorLeft A Q) (G.tensorCoords_symm_smul A) n r c

set_option synthInstance.maxHeartbeats 100000 in
/-- The comparison is semilinear along `H₀(B) → H₀(B ⊗ Q)`. -/
theorem baseChangeClass_smul (n : ℤ) (r : B.zeroHomology)
    (c : ((G.tensorModule A).baseChange f.hom).toDGModule.homology n) :
    G.baseChangeClass f n (r • c) =
      leftZeroMap B Q r •
        G.baseChangeClass f n c :=
  moduleClass_smul (T := tensor B Q) _ _ _ (tensorLeft B Q) (G.tensorCoords_symm_smul B) n r c

/-- The comparisons commute with the maps induced by `f`. -/
theorem baseChangeClass_baseChangeHomology (n : ℤ)
    (c : (G.tensorModule A).toDGModule.homology n) :
    G.baseChangeClass f n (SemifreeModule.baseChangeHomology f (G.tensorModule A) n c) =
      homologyModuleMap (tensorMap f (𝟙 Q)) n (G.tensorClass A n c) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  unfold baseChangeClass tensorClass SemifreeModule.baseChangeHomology
  erw [DGModule.homologyMapAlong_mk, moduleClass_mk, moduleClass_mk,
    homologyModuleMap_toHomologyModule]
  refine congrArg (toHomologyModule (tensor B Q) n) (Subtype.ext ?_)
  refine (G.tensorCoords B).injective ?_
  exact ((G.tensorCoords B).apply_symm_apply _).trans
    ((congrArg ((G.tensorModule A).toBaseChange f.hom)
      ((G.tensorCoords A).apply_symm_apply _).symm).trans (G.tensorCoords_tensorMap f _).symm)

end FreeGenerators

/-- The square of homology in degree zero of `f` and `f ⊗ Q` commutes. -/
theorem homologyZeroMap_tensorMap_tensorLeft (f : A ⟶ B) (r : A.zeroHomology) :
    leftZeroMap B Q
        (zeroHomologyMap f r) =
      homologyZeroMap (tensorMap f (𝟙 Q))
        (leftZeroMap A Q r) := by
  show homologyZeroMap (tensorLeft B Q) (zeroClassEquiv B (zeroHomologyMap f r)) =
    homologyZeroMap (tensorMap f (𝟙 Q)) (homologyZeroMap (tensorLeft A Q) (zeroClassEquiv A r))
  rw [zeroClassEquiv_zeroHomologyMap, ← RingHom.comp_apply, ← homologyZeroMap_comp,
    ← RingHom.comp_apply (homologyZeroMap (tensorMap f (𝟙 Q))), ← homologyZeroMap_comp,
    tensorLeft_tensorMap]

/-- In degree zero the homology of `B ⊗ Q` is spanned by products from `B` and `A ⊗ Q`. -/
theorem mem_closure_homologyZero_tensor (f : A ⟶ B) (hQ : IsSemifree Q) (hf : IsFlatMap f)
    (y : (tensor B Q).homologyZero) :
    y ∈ AddSubgroup.closure {z | ∃ (s : B.zeroHomology) (r : (tensor A Q).homologyZero),
      leftZeroMap B Q s *
        homologyZeroMap (tensorMap f (𝟙 Q)) r = z} := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hQ
  refine AddSubgroup.closure_mono ?_
    ((SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (G.tensorModule A) 0).mem_closure
      ((zeroDegreeClass (tensor B Q)).comp (G.baseChangeClass f 0))
      (zeroDegreeClass_bijective.2.comp (G.baseChangeClass_bijective f 0).2)
      (leftZeroMap B Q)
      (fun s x => (congrArg (⇑(zeroDegreeClass (tensor B Q)))
        (G.baseChangeClass_smul f 0 s x)).trans (zeroDegreeClass_smul _ _)) y)
  rintro _ ⟨s, m, rfl⟩
  exact ⟨s, zeroDegreeClass (tensor A Q) (G.tensorClass A 0 m), congrArg (_ * ·)
    (congrArg (⇑(zeroDegreeClass (tensor B Q)))
      (G.baseChangeClass_baseChangeHomology f 0 m).symm)⟩

/-- A property stable under base change passes from `H₀(f)` to `H₀(f ⊗ Q)`. -/
theorem homologyZeroMap_tensor_of_stableUnderBaseChange
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.IsStableUnderBaseChange P) (hP' : RingHom.RespectsIso P) (f : A ⟶ B)
    (hQ : IsSemifree Q) (hf : IsFlatMap f)
    (h : P (R := A.homologyZero) (S := B.homologyZero) (homologyZeroMap f)) :
    P (R := (tensor A Q).homologyZero) (S := (tensor B Q).homologyZero)
      (homologyZeroMap (tensorMap f (𝟙 Q))) := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hQ
  have hf' : P (R := A.zeroHomology) (S := B.zeroHomology) (zeroHomologyMap f).toRingHom := by
    rw [show (zeroHomologyMap f).toRingHom =
        ((zeroClassEquiv B).symm.toRingHom.comp (homologyZeroMap f)).comp
          (zeroClassEquiv A).toRingHom from
      RingHom.ext fun r => ((zeroClassEquiv B).symm_apply_apply _).symm.trans
        (congrArg (zeroClassEquiv B).symm (zeroClassEquiv_zeroHomologyMap f r))]
    exact hP'.2 _ (zeroClassEquiv A) (hP'.1 _ (zeroClassEquiv B).symm h)
  have hc := SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (G.tensorModule A) 0
  refine RingHom.IsStableUnderBaseChange.of_isSemilinearBaseChange (P := @P)
    (R' := (tensor A Q).homologyZero) (S' := (tensor B Q).homologyZero) hP hc
    (φ' := homologyZeroMap (tensorMap f (𝟙 Q))) (leftZeroMap A Q) (leftZeroMap B Q)
    ((zeroDegreeClass (tensor A Q)).comp (G.tensorClass A 0))
    ((zeroDegreeClass (tensor B Q)).comp (G.baseChangeClass f 0)) ?_ ?_ ?_ ?_ ?_ ?_ hf'
  · exact zeroDegreeClass_bijective.comp (G.tensorClass_bijective A 0)
  · exact zeroDegreeClass_bijective.comp (G.baseChangeClass_bijective f 0)
  · exact homologyZeroMap_tensorMap_tensorLeft f
  · exact fun r m => congrArg (⇑(zeroDegreeClass (tensor A Q))) (G.tensorClass_smul 0 r m)
  · exact fun s x => congrArg (⇑(zeroDegreeClass (tensor B Q))) (G.baseChangeClass_smul f 0 s x)
  · exact fun m => congrArg (⇑(zeroDegreeClass (tensor B Q)))
      (G.baseChangeClass_baseChangeHomology f 0 m)

/-- Tensor product with a semifree algebra keeps flat maps flat. -/
theorem isFlatMap_tensor (f : A ⟶ B) (hQ : IsSemifree Q) (hf : IsFlatMap f) :
    IsFlatMap (tensorMap f (𝟙 Q)) := by
  refine ⟨homologyZeroMap_tensor_of_stableUnderBaseChange RingHom.Flat.isStableUnderBaseChange
    RingHom.Flat.respectsIso f hQ hf hf.1, fun n => ?_⟩
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hQ
  exact (SemifreeModule.isSemilinearBaseChange_baseChangeHomology hf (G.tensorModule A) n).of_square
    (homologyModuleMap (tensorMap f (𝟙 Q)) n)
    (leftZeroMap A Q)
    (leftZeroMap B Q)
    (G.tensorClass A n) (G.baseChangeClass f n) (mem_closure_homologyZero_tensor f hQ hf)
    (G.tensorClass_bijective A n).2 (G.baseChangeClass_bijective f n)
    (homologyZeroMap_tensorMap_tensorLeft f) (G.tensorClass_smul n) (G.baseChangeClass_smul f n)
    (G.baseChangeClass_baseChangeHomology f n)

/-- Tensor product with a semifree algebra keeps maps étale on homology in degree zero. -/
theorem etale_homologyZeroMap_tensor (f : A ⟶ B) (hQ : IsSemifree Q) (hf : IsFlatMap f)
    (h : (homologyZeroMap f).Etale) : (homologyZeroMap (tensorMap f (𝟙 Q))).Etale :=
  homologyZeroMap_tensor_of_stableUnderBaseChange RingHom.Etale.isStableUnderBaseChange
    RingHom.Etale.respectsIso f hQ hf h

/-- Tensor product with a semifree algebra keeps maps faithfully flat on homology in degree
zero. -/
theorem faithfullyFlat_homologyZeroMap_tensor (f : A ⟶ B) (hQ : IsSemifree Q) (hf : IsFlatMap f)
    (h : (homologyZeroMap f).FaithfullyFlat) :
    (homologyZeroMap (tensorMap f (𝟙 Q))).FaithfullyFlat :=
  homologyZeroMap_tensor_of_stableUnderBaseChange RingHom.FaithfullyFlat.isStableUnderBaseChange
    RingHom.FaithfullyFlat.respectsIso f hQ hf h

/-- Tensor product with a semifree algebra keeps finite products of homology. -/
theorem bijective_homologyModuleMap_tensor {ι : Type v} [Finite ι] {B : ι → CommDGAlgCat.{u} k}
    (f : ∀ i, A ⟶ B i) (hQ : IsSemifree Q)
    (h : ∀ n, Function.Bijective fun x i => homologyModuleMap (f i) n x) (n : ℤ) :
    Function.Bijective fun x i => homologyModuleMap (tensorMap (f i) (𝟙 Q)) n x := by
  classical
  have hR : Function.Bijective fun r i => homologyZeroMap (f i) r := by
    refine ⟨fun r s hrs => ?_, fun y => ?_⟩
    · obtain ⟨r, rfl⟩ := zeroDegreeClass_bijective.2 r
      obtain ⟨s, rfl⟩ := zeroDegreeClass_bijective.2 s
      exact congrArg (zeroDegreeClass A) ((h 0).1 (funext fun i =>
        zeroDegreeClass_bijective.1 (congrFun hrs i)))
    · choose z hz using fun i => zeroDegreeClass_bijective.2 (y i)
      obtain ⟨x, hx⟩ := (h 0).2 z
      exact ⟨zeroDegreeClass A x, funext fun i =>
        (congrArg (zeroDegreeClass (B i)) (congrFun hx i)).trans (hz i)⟩
  have hflat : ∀ i, IsFlatMap (f i) := fun i => by
    refine ⟨?_, fun m => ?_⟩
    · exact @RingHom.flat_of_bijective_pi ι A.homologyZero inferInstance
        (fun i => ↥((B i).homologyZero)) (fun i => inferInstance)
        (fun i => homologyZeroMap (f i)) hR i
    · exact LinearMap.isSemilinearBaseChange_of_bijective_pi hR
        (fun j => homologyModuleMap (f j) m) (h m) i
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hQ
  have hR₀ : Function.Bijective fun r i => (zeroHomologyMap (f i)).toRingHom r := by
    have h1 : (fun r i => (zeroHomologyMap (f i)).toRingHom r) =
        Pi.map (fun i => (zeroClassEquiv (B i)).symm) ∘
          (fun r i => homologyZeroMap (f i) r) ∘ zeroClassEquiv A :=
      funext fun r => funext fun i => ((zeroClassEquiv (B i)).symm_apply_apply _).symm.trans
        (congrArg (zeroClassEquiv (B i)).symm (zeroClassEquiv_zeroHomologyMap (f i) r))
    rw [h1]
    exact (Function.Bijective.piMap fun i => (zeroClassEquiv (B i)).symm.bijective).comp
      (hR.comp (zeroClassEquiv A).bijective)
  have hbij := LinearMap.bijective_pi_of_isBaseChange
    (fun i => SemifreeModule.baseChangeHomology (f i) (G.tensorModule A) n) hR₀
    fun i => SemifreeModule.isSemilinearBaseChange_baseChangeHomology (hflat i) _ n
  have h2 : (fun x i => homologyModuleMap (tensorMap (f i) (𝟙 Q)) n x) ∘ G.tensorClass A n =
      Pi.map (fun i => G.baseChangeClass (f i) n) ∘
        fun c i => SemifreeModule.baseChangeHomology (f i) (G.tensorModule A) n c :=
    funext fun c => funext fun i => (G.baseChangeClass_baseChangeHomology (f i) n c).symm
  refine (Function.Bijective.of_comp_iff _ (G.tensorClass_bijective A n)).1 ?_
  rw [h2]
  exact (Function.Bijective.piMap fun i => G.baseChangeClass_bijective (f i) n).comp hbij

end DerivedGeometry
