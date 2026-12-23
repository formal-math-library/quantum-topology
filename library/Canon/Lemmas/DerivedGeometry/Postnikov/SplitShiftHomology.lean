import Canon.Lemmas.DerivedGeometry.FlatDescent.DegreeZeroFlat
import Canon.Lemmas.DerivedGeometry.Postnikov.SplitFunctorial
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Homology of split extensions

For `j ≠ 0` the homology of `T ⊕ N[j]` is `T` in degree zero and `N` in degree `j`; for `j = 0` it
is the ring `T ⊕ N` in degree zero.  So along a flat map of algebras and a base change of modules
split extensions are flat, and their rings `H₀` form pushouts.

## Main definitions and results

* `DerivedGeometry.shiftZeroClass`, `DerivedGeometry.shiftModuleClass`: the comparisons.
* `DerivedGeometry.isPushout_shiftZeroClass`: the pushout of rings.
* `DerivedGeometry.isFlatMap_shiftNat`: flatness.
-/

universe u

open CategoryTheory TrivSqZeroExt

noncomputable section

namespace DerivedGeometry

open CommDGAlgCat

variable {k : Type u} [CommRing k] {T : Type u} [CommRing T] [Algebra k T] {N : Type u}
  [AddCommGroup N] [Module k N] [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N]
  [IsScalarTower k T N] {j : ℤ}

/-- An element of degree `q` of a split extension is a cycle. -/
def shiftCycle {q : ℤ} (x : TrivSqZeroExt T N) (hx : x ∈ shiftDeg k T N j q) :
    homogeneousCycles (squareZeroShift k T N j) q :=
  ⟨x, hx, rfl⟩

/-- Split extensions have no boundaries but zero. -/
theorem toHomologyModule_shiftCycle_eq_zero_iff {q : ℤ} (x : TrivSqZeroExt T N)
    (hx : x ∈ shiftDeg k T N j q) :
    toHomologyModule (squareZeroShift k T N j) q (shiftCycle x hx) = 0 ↔ x = 0 := by
  rw [toHomologyModule_eq_zero_iff]
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h => h ▸ zero_mem _⟩

variable (k T N j)

/-- An element of the algebra, as a cycle of degree zero. -/
def shiftBaseCycle : T →+* zeroCycles (squareZeroShift k T N j) where
  toFun t := ⟨(inl t : TrivSqZeroExt T N), ⟨fun h => absurd rfl h, fun _ => snd_inl N t⟩, rfl⟩
  map_one' := Subtype.ext (inl_one N)
  map_mul' t t' := Subtype.ext (inl_mul N t t')
  map_zero' := Subtype.ext (inl_zero N)
  map_add' t t' := Subtype.ext (inl_add N t t')

/-- The algebra in `H₀` of a split extension. -/
def shiftZeroClass : T →+* (squareZeroShift k T N j).homologyZero :=
  (zeroCycleClass _).comp (shiftBaseCycle k T N j)

/-- The module in the homology of degree `j` of a split extension. -/
def shiftModuleClass : N →+ (squareZeroShift k T N j).homologyModule j :=
  (toHomologyModule _ j).comp
    { toFun := fun n => shiftCycle (inr n) ⟨fun _ => fst_inr T n, fun h => absurd rfl h⟩
      map_zero' := Subtype.ext (inr_zero T)
      map_add' := fun n n' => Subtype.ext (inr_add T n n') }

variable {k T N j}

/-- For `j ≠ 0` the algebra is all of `H₀`. -/
theorem bijective_shiftZeroClass (hj : j ≠ 0) :
    Function.Bijective (shiftZeroClass k T N j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun t ht => ?_, fun y => ?_⟩
  · have h := (toHomologyModule_shiftCycle_eq_zero_iff (k := k) (j := j) (q := 0)
      (inl t : TrivSqZeroExt T N) ⟨fun h => absurd rfl h, fun _ => snd_inl N t⟩).1
      (Subtype.ext (congrArg Subtype.val ht))
    exact (fst_inl N t).symm.trans (congrArg TrivSqZeroExt.fst h)
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective y
    refine ⟨TrivSqZeroExt.fst (c.1 : TrivSqZeroExt T N), ?_⟩
    refine congrArg (zeroCycleClass (squareZeroShift k T N j)) (Subtype.ext ?_)
    exact TrivSqZeroExt.ext (fst_inl N _) ((snd_inl N _).trans (c.2.1.2 hj.symm).symm)

/-- For `j ≠ 0` the module is all of the homology of degree `j`. -/
theorem bijective_shiftModuleClass (hj : j ≠ 0) :
    Function.Bijective (shiftModuleClass k T N j) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun n hn => ?_, fun y => ?_⟩
  · have h := (toHomologyModule_shiftCycle_eq_zero_iff (k := k) (j := j) (q := j)
      (inr n : TrivSqZeroExt T N) ⟨fun _ => fst_inr T n, fun h => absurd rfl h⟩).1 hn
    exact (snd_inr T n).symm.trans (congrArg TrivSqZeroExt.snd h)
  · obtain ⟨c, rfl⟩ := toHomologyModule_surjective j y
    refine ⟨TrivSqZeroExt.snd (c.1 : TrivSqZeroExt T N), ?_⟩
    refine congrArg (toHomologyModule (squareZeroShift k T N j) j) (Subtype.ext ?_)
    exact TrivSqZeroExt.ext ((fst_inr T _).trans (c.2.1.1 hj).symm) (snd_inr T _)

set_option synthInstance.maxHeartbeats 100000 in
/-- The module class is semilinear. -/
theorem shiftModuleClass_smul (t : T) (n : N) :
    shiftModuleClass k T N j (t • n) =
      shiftZeroClass k T N j t • shiftModuleClass k T N j n := by
  let z : homogeneousCycles (squareZeroShift k T N j) j :=
    shiftCycle (inr n) ⟨fun _ => fst_inr T n, fun h => absurd rfl h⟩
  refine Eq.trans ?_ (toHomologyModule_mul j z (shiftBaseCycle k T N j t))
  refine congrArg (toHomologyModule (squareZeroShift k T N j) j) (Subtype.ext ?_)
  show (inr (t • n) : TrivSqZeroExt T N) = inr n * inl t
  exact ((inr_mul_inl t n).trans (congrArg inr (op_smul_eq_smul t n))).symm

/-- The homology of a split extension away from degrees `0` and `j`. -/
theorem subsingleton_homologyModule_squareZeroShift {q : ℤ} (h₀ : q ≠ 0) (hj : q ≠ j) :
    Subsingleton ((squareZeroShift k T N j).homologyModule q) :=
  subsingleton_homologyModule fun _ hx => TrivSqZeroExt.ext (hx.1 h₀) (hx.2 hj)

/-- For `j = 0` every element is a cycle of degree zero. -/
def shiftAllCycle (hj : j = 0) : TrivSqZeroExt T N →+* zeroCycles (squareZeroShift k T N j) where
  toFun x := ⟨x, ⟨fun h => absurd rfl h, fun h => absurd hj.symm h⟩, rfl⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

/-- For `j = 0` the extension is all of `H₀`. -/
theorem bijective_zeroCycleClass_shiftAllCycle (hj : j = 0) :
    Function.Bijective ((zeroCycleClass (squareZeroShift k T N j)).comp (shiftAllCycle hj)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · exact (toHomologyModule_shiftCycle_eq_zero_iff (k := k) (j := j) (q := 0) x
      ⟨fun h => absurd rfl h, fun h => absurd hj.symm h⟩).1
      (Subtype.ext (congrArg Subtype.val hx))
  · obtain ⟨c, rfl⟩ := zeroCycleClass_surjective y
    exact ⟨c.1, rfl⟩

variable {T' : Type u} [CommRing T'] [Algebra k T'] {N' : Type u} [AddCommGroup N'] [Module k N']
  [Module T' N'] [Module T'ᵐᵒᵖ N'] [IsCentralScalar T' N'] [IsScalarTower k T' N']
  (φ : T →ₐ[k] T') (ψ : N →+ N') (hψ : ∀ t n, ψ (t • n) = φ t • ψ n)

/-- A semilinear map, as such. -/
abbrev semilinearOf : N →ₛₗ[φ.toRingHom] N' :=
  { toFun := ψ, map_add' := map_add ψ, map_smul' := hψ }

variable (j)

/-- The algebra classes are natural. -/
theorem shiftZeroClass_natural (t : T) :
    homologyZeroMap (shiftNat φ ψ hψ j) (shiftZeroClass k T N j t) =
      shiftZeroClass k T' N' j (φ t) := by
  refine (homologyZeroMap_zeroCycleClass _ _).trans ?_
  refine congrArg (zeroCycleClass (squareZeroShift k T' N' j)) (Subtype.ext ?_)
  exact TrivSqZeroExt.ext ((fst_extensionMap φ ψ hψ _).trans
      ((congrArg φ (fst_inl N t)).trans (fst_inl N' _).symm))
    ((snd_extensionMap φ ψ hψ _).trans
      ((congrArg ψ (snd_inl N t)).trans ((map_zero ψ).trans (snd_inl N' _).symm)))

/-- The module classes are natural. -/
theorem shiftModuleClass_natural (n : N) :
    homologyModuleMap (shiftNat φ ψ hψ j) j (shiftModuleClass k T N j n) =
      shiftModuleClass k T' N' j (ψ n) := by
  refine (homologyModuleMap_toHomologyModule _ _ _).trans ?_
  refine congrArg (toHomologyModule (squareZeroShift k T' N' j) j) (Subtype.ext ?_)
  exact TrivSqZeroExt.ext ((fst_extensionMap φ ψ hψ _).trans
      ((congrArg φ (fst_inr T n)).trans ((map_zero φ).trans (fst_inr T' _).symm)))
    ((snd_extensionMap φ ψ hψ _).trans
      ((congrArg ψ (snd_inr T n)).trans (snd_inr T' _).symm))

variable {j}

/-- For `j = 0` the classes are natural. -/
theorem shiftAllCycle_natural (hj : j = 0) (x : TrivSqZeroExt T N) :
    homologyZeroMap (shiftNat φ ψ hψ j)
        (zeroCycleClass (squareZeroShift k T N j) (shiftAllCycle hj x)) =
      zeroCycleClass (squareZeroShift k T' N' j) (shiftAllCycle hj (extensionMap φ ψ hψ x)) :=
  (homologyZeroMap_zeroCycleClass _ _).trans rfl

/-- The trivial extension of a base change of modules is the base change of the extension. -/
theorem isPushout_extensionMap (hbc : (semilinearOf φ ψ hψ).IsSemilinearBaseChange) :
    IsPushout (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom (inlHom T N))
      (CommRingCat.ofHom (inlHom T' N')) (CommRingCat.ofHom (extensionMap φ ψ hψ).toRingHom) := by
  unfold LinearMap.IsSemilinearBaseChange at hbc
  let _ := φ.toRingHom.toAlgebra
  let _ : Module T N' := Module.compHom N' φ.toRingHom
  have : IsScalarTower T T' N' := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower T T'ᵐᵒᵖ N' :=
    IsScalarTower.of_algebraMap_smul fun t n => op_smul_eq_smul (φ t) n
  let _ := (extensionMap φ ψ hψ).toRingHom.toAlgebra
  have : IsScalarTower T T' (TrivSqZeroExt T' N') := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower T (TrivSqZeroExt T N) (TrivSqZeroExt T' N') :=
    IsScalarTower.of_algebraMap_eq fun t => TrivSqZeroExt.ext
      (((fst_extensionMap φ ψ hψ _).trans (congrArg φ (fst_inl N t))).trans
        (fst_inl N' _).symm).symm
      (((snd_extensionMap φ ψ hψ _).trans ((congrArg ψ (snd_inl N t)).trans (map_zero ψ))).trans
        (snd_inl N' _).symm).symm
  have hp := IsBaseChange.prodMap (Algebra.linearMap T T') _ (IsBaseChange.linearMap T T') hbc
  have : Algebra.IsPushout T T' (TrivSqZeroExt T N) (TrivSqZeroExt T' N') := by
    constructor
    let e : (T × N) ≃ₗ[T] TrivSqZeroExt T N :=
      { toFun := fun p => inl p.1 + inr p.2
        invFun := fun x => (x.fst, x.snd)
        map_add' := fun p q => TrivSqZeroExt.ext (by simp) (by simp)
        map_smul' := fun t p => by
          rw [Algebra.smul_def]
          exact TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
            (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
        left_inv := fun p => Prod.ext (by simp) (by simp)
        right_inv := fun x => inl_fst_add_inr_snd_eq x }
    let e' : (T' × N') ≃ₗ[T'] TrivSqZeroExt T' N' :=
      { toFun := fun p => inl p.1 + inr p.2
        invFun := fun x => (x.fst, x.snd)
        map_add' := fun p q => TrivSqZeroExt.ext (by simp) (by simp)
        map_smul' := fun t p => by
          rw [Algebra.smul_def]
          exact TrivSqZeroExt.ext (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
            (by simp [TrivSqZeroExt.algebraMap_eq_inl'])
        left_inv := fun p => Prod.ext (by simp) (by simp)
        right_inv := fun x => inl_fst_add_inr_snd_eq x }
    refine IsBaseChange.of_equiv
      (((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl T' T') e.symm).trans
        hp.equiv).trans e') fun x => ?_
    refine (congrArg e' (hp.equiv_tmul _ _)).trans ?_
    refine (congrArg e' (one_smul T' _)).trans ?_
    show inl (algebraMap T T' x.fst) + inr (ψ x.snd) = extensionMap φ ψ hψ x
    exact TrivSqZeroExt.ext (by simp [RingHom.algebraMap_toAlgebra]) (by simp)
  exact CommRingCat.isPushout_of_isPushout T T' (TrivSqZeroExt T N) (TrivSqZeroExt T' N')

/-- The rings `H₀` of split extensions of degree zero form pushouts. -/
theorem isPushout_shiftZeroClass (hbc : (semilinearOf φ ψ hψ).IsSemilinearBaseChange)
    (hj : j = 0) :
    IsPushout (CommRingCat.ofHom (shiftZeroClass k T N j)) (CommRingCat.ofHom φ.toRingHom)
      (zeroRingMap (shiftNat φ ψ hψ j))
      (CommRingCat.ofHom (shiftZeroClass k T' N' j)) := by
  let i : CommRingCat.of (TrivSqZeroExt T N) ≅ zeroRing (squareZeroShift k T N j) :=
    (RingEquiv.ofBijective ((zeroCycleClass (squareZeroShift k T N j)).comp (shiftAllCycle hj))
      (bijective_zeroCycleClass_shiftAllCycle hj)).toCommRingCatIso
  let i' : CommRingCat.of (TrivSqZeroExt T' N') ≅ zeroRing (squareZeroShift k T' N' j) :=
    (RingEquiv.ofBijective ((zeroCycleClass (squareZeroShift k T' N' j)).comp (shiftAllCycle hj))
      (bijective_zeroCycleClass_shiftAllCycle hj)).toCommRingCatIso
  refine (isPushout_extensionMap φ ψ hψ hbc).flip.of_iso (Iso.refl _) i (Iso.refl _) i'
    ?_ ?_ ?_ ?_
  · exact CommRingCat.hom_ext (RingHom.ext fun t =>
      congrArg (zeroCycleClass (squareZeroShift k T N j)) (Subtype.ext rfl))
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact CommRingCat.hom_ext (RingHom.ext fun x => (shiftAllCycle_natural φ ψ hψ hj x).symm)
  · exact CommRingCat.hom_ext (RingHom.ext fun t =>
      congrArg (zeroCycleClass (squareZeroShift k T' N' j)) (Subtype.ext rfl))

set_option synthInstance.maxHeartbeats 100000 in
/-- **Split extensions are flat along flat maps of algebras and base changes of modules.** -/
theorem isFlatMap_shiftNat (hφ : φ.toRingHom.Flat)
    (hbc : (semilinearOf φ ψ hψ).IsSemilinearBaseChange) :
    IsFlatMap (shiftNat φ ψ hψ j) := by
  by_cases hj : j = 0
  · refine isFlatMap_of_subsingleton _ ?_
      (fun q hq => subsingleton_homologyModule_squareZeroShift hq (hj ▸ hq))
      fun q hq => subsingleton_homologyModule_squareZeroShift hq (hj ▸ hq)
    have h := isPushout_shiftZeroClass φ ψ hψ hbc hj
    let _ := φ.toRingHom.toAlgebra
    let _ := (shiftZeroClass k T N j).toAlgebra
    let _ := (shiftZeroClass k T' N' j).toAlgebra
    let _ := (homologyZeroMap (shiftNat φ ψ hψ j)).toAlgebra
    let _ := ((shiftZeroClass k T' N' j).comp φ.toRingHom).toAlgebra
    have : IsScalarTower T T' (squareZeroShift k T' N' j).homologyZero :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower T (squareZeroShift k T N j).homologyZero
        (squareZeroShift k T' N' j).homologyZero :=
      IsScalarTower.of_algebraMap_eq fun t => (shiftZeroClass_natural j φ ψ hψ t).symm
    have := CommRingCat.isPushout_iff_isPushout.1 h.flip
    have := Algebra.IsPushout.symm this
    exact RingHom.Flat.isStableUnderBaseChange T T' (squareZeroShift k T N j).homologyZero
      (squareZeroShift k T' N' j).homologyZero hφ
  · let eR := RingEquiv.ofBijective _ (bijective_shiftZeroClass (k := k) (T := T) (N := N) hj)
    let eS := RingEquiv.ofBijective _ (bijective_shiftZeroClass (k := k) (T := T') (N := N') hj)
    have hw : ∀ t, eS (φ.toRingHom t) = homologyZeroMap (shiftNat φ ψ hψ j) (eR t) :=
      fun t => (shiftZeroClass_natural j φ ψ hψ t).symm
    have hflat : (homologyZeroMap (shiftNat φ ψ hψ j)).Flat := by
      rw [show homologyZeroMap (shiftNat φ ψ hψ j) =
          eS.toRingHom.comp (φ.toRingHom.comp eR.symm.toRingHom) from RingHom.ext fun r =>
        ((hw (eR.symm r)).trans (congrArg _ (eR.apply_symm_apply r))).symm]
      exact RingHom.Flat.respectsIso.1 _ eS (RingHom.Flat.respectsIso.2 _ eR.symm hφ)
    refine ⟨hflat, fun q => ?_⟩
    by_cases hqj : q = j
    · subst hqj
      exact (LinearMap.isSemilinearBaseChange_iff_of_equiv eR eS
        (AddEquiv.ofBijective (shiftModuleClass k T N q) (bijective_shiftModuleClass hj))
        (AddEquiv.ofBijective (shiftModuleClass k T' N' q) (bijective_shiftModuleClass hj)) hw
        shiftModuleClass_smul shiftModuleClass_smul
        fun n => (shiftModuleClass_natural q φ ψ hψ n).symm).1 hbc
    by_cases hq : q = 0
    · subst hq
      exact isSemilinearBaseChange_homologyModuleMap_zero _
    · have := subsingleton_homologyModule_squareZeroShift (k := k) (T := T) (N := N) hq hqj
      have := subsingleton_homologyModule_squareZeroShift (k := k) (T := T') (N := N') hq hqj
      exact LinearMap.isSemilinearBaseChange_of_subsingleton _

end DerivedGeometry

end
