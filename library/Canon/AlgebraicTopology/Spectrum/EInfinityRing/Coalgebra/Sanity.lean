import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Coalgebra
import Canon.Lemmas.ComplementaryLemmas.DividedPowerCoalgebra
import Canon.Lemmas.ComplementaryLemmas.EilenbergMacLaneModule.FlatCoalgebra
import Canon.Lemmas.ComplementaryLemmas.HomotopyProduct.Tensor
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.RingTheory.Coalgebra.GroupLike

noncomputable section

universe u

open CategoryTheory MonoidalCategory ComonObj TensorProduct EInfinityRingSpace
open scoped Topology Topology.Homotopy

namespace CoalgebraSanity

section Comonoids

variable {R : Type u} [CommRing R]

/-- A cocommutative `R`-coalgebra is a commutative comonoid in `R`-modules. -/
instance isCommComonObj_of (X : CoalgCat.{u} R) [Coalgebra.IsCocomm R X] :
    IsCommComonObj (ModuleCat.of R X) where
  comul_comm := ModuleCat.hom_ext <| LinearMap.ext fun x => by
    have h := LinearMap.congr_fun (Coalgebra.comm_comp_comul R X) x
    have hβ : (β_ (ModuleCat.of R X) (ModuleCat.of R X)).hom.hom =
        (TensorProduct.comm R X X).toLinearMap := TensorProduct.ext' fun _ _ => rfl
    change (β_ (ModuleCat.of R X) (ModuleCat.of R X)).hom.hom (Coalgebra.comul x) = _
    rw [hβ]
    exact h

/-- A cocommutative `R`-coalgebra as an object of `cCAlg(Mod_R)`. -/
abbrev commComonOf (X : CoalgCat.{u} R) [Coalgebra.IsCocomm R X] : CommComon (ModuleCat.{u} R) :=
  ⟨ModuleCat.of R X⟩

variable (R) in
/-- The zero coalgebra structure on `0` (`Δ = 0`, `ε = 0`). -/
@[instance_reducible]
def zeroCoalgebra : Coalgebra R PUnit.{u + 1} where
  comul := 0
  counit := 0
  coassoc := LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]
  rTensor_counit_comp_comul := LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]
  lTensor_counit_comp_comul := LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]

variable (R) in
/-- The zero coalgebra. -/
def zeroCoalg : CoalgCat.{u} R where
  toModuleCat := ModuleCat.of R PUnit.{u + 1}
  instCoalgebra := zeroCoalgebra R

instance (R : Type u) [CommRing R] : Subsingleton (zeroCoalg R) :=
  inferInstanceAs (Subsingleton PUnit)

instance (R : Type u) [CommRing R] : Coalgebra.IsCocomm R (zeroCoalg R) :=
  ⟨LinearMap.ext fun x => by simp only [Subsingleton.elim x 0, map_zero]⟩

variable (R) in
/-- The zero coalgebra as an object of `cCAlg^♭_R`. -/
abbrev zeroFlatCoalg : FlatCocommCoalgCat.{u, u} R :=
  ⟨zeroCoalg R, inferInstance, inferInstance⟩

end Comonoids

theorem subsingleton_pi_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X] (n : ℕ)
    (x : X) : Subsingleton (π_ n X x) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- The positive homotopy groups of a discrete space vanish (loops are constant). -/
theorem subsingleton_pi_succ_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (n : ℕ) (x : X) : Subsingleton (π_ (n + 1) X x) := by
  have key : ∀ γ : Ω^ (Fin (n + 1)) X x, ∀ y, γ.1 y = x := fun γ y =>
    (PreconnectedSpace.constant inferInstance γ.1.continuous).trans
      (γ.2 (fun _ => 0) ⟨0, Or.inl rfl⟩)
  exact ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    exact congrArg (Quot.mk _)
      (Subtype.ext (ContinuousMap.ext fun y => (key a y).trans (key b y).symm))⟩

theorem subsingleton_tensor_left {S M N : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [Subsingleton M] : Subsingleton (M ⊗[S] N) := by
  have h : ∀ z : M ⊗[S] N, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul m n => rw [Subsingleton.elim m 0, zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => by rw [h x, h y]⟩

section Discrete

variable {P : Operad.EInfinityPair.{u}}

/-- The ring structure of `R` on the carrier of `R` as an `E∞` ring space. -/
instance ofCommRing_commRing (R : Type u) [CommRing R] : CommRing (ofCommRing P R).carrier :=
  inferInstanceAs (CommRing R)

/-- An ordinary ring is discrete as an `E∞` ring space. -/
instance ofCommRing_discrete (R : Type u) [CommRing R] :
    DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩

instance (R : Type u) [CommRing R] (n : ℕ) :
    Subsingleton (π_ (n + 1) (ofCommRing P R).carrier (ofCommRing P R).zero) :=
  subsingleton_pi_succ_of_discrete n _

theorem eq_of_joined {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

variable (P) in
/-- `π₀` of a discrete ring is the ring. -/
def pi0Equiv (R : Type u) [CommRing R] : ZerothHomotopy (ofCommRing P R).carrier ≃ R where
  toFun := ZerothHomotopy.lift (fun x => (show R from x)) fun _ _ h =>
    eq_of_joined (X := (ofCommRing P R).carrier) ⟨h⟩
  invFun x := ZerothHomotopy.mk (show (ofCommRing P R).carrier from x)
  left_inv x := by induction x; rfl
  right_inv _ := rfl

variable (P) in
/-- The commutative ring `π₀R = R` of a discrete ring `R`. -/
def pi0 (R : Type u) [CommRing R] : (ofCommRing P R).Pi0Ring where
  ring := CommRingCat.of R
  equiv := (pi0Equiv P R).symm
  map_add x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.sum_univ_two] : (x + y : R) = ∑ i, ![x, y] i)
  map_mul x y := congrArg (ZerothHomotopy.mk (X := (ofCommRing P R).carrier))
    (by simp [Fin.prod_univ_two] : (x * y : R) = ∏ i, ![x, y] i)

theorem homotopic_of_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f = g) : f.Homotopic g := by
  subst h; exact .refl f

/-- The one-point infinite loop sequence. -/
abbrev zeroSeq : InfiniteLoopSequence.{u} where
  space _ := PUnit.{u + 1}
  base _ := PUnit.unit
  toLoop _ := @Homeomorph.homeomorphOfUnique _ _ _ _ _
    ⟨⟨⟨⟨fun _ => PUnit.unit, continuous_const⟩, rfl, rfl⟩⟩, fun _ => Path.ext rfl⟩
  toLoop_base _ := Path.ext rfl

/-- The zero `A`-module. -/
abbrev zeroModule (A : EInfinityRingSpace P) : A.RingSpaceHomotopyModule where
  seq := zeroSeq
  act _ := ContinuousMap.const _ PUnit.unit
  act_base _ _ := rfl
  toLoop_act _ _ _ _ := rfl
  act_one _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_zero _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_mul _ _ := homotopic_of_eq (ContinuousMap.ext fun _ => rfl)
  act_add _ _ := homotopic_of_eq (ContinuousMap.ext fun _ => Path.ext (funext fun _ => rfl))

theorem subsingleton_pi_zeroModule (A : EInfinityRingSpace P) (k i : ℕ) :
    Subsingleton (π_ k ((zeroModule A).seq.space i) ((zeroModule A).seq.base i)) :=
  subsingleton_pi_of_subsingleton (X := PUnit.{u + 1}) k PUnit.unit

variable (P) in
/-- `πₙ₊₁R = 0` for a discrete ring `R`, as a `π₀R`-module. -/
def higherZero (R : Type u) [CommRing R] (n : ℕ) : (ofCommRing P R).HomotopyModule (pi0 P R) n where
  mod := ModuleCat.of (pi0 P R).ring PUnit.{u + 1}
  equiv := { toFun := fun _ => 1, invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
             right_inv := fun _ => Subsingleton.elim _ _ }
  map_add _ _ := Subsingleton.elim _ _
  map_smul _ _ _ _ _ := Subsingleton.elim _ _

variable (P) in
/-- The zero flat coalgebra over a discrete ring `R`: the zero module with `π₀C = 0`. -/
def zeroFlat (R : Type u) [CommRing R] : (ofCommRing P R).FlatCoalgebra where
  pi0Ring := pi0 P R
  toModule := zeroModule _
  coalg := zeroFlatCoalg (pi0 P R).ring
  pi0Equiv :=
    haveI := subsingleton_pi_zeroModule (ofCommRing P R) 2 2
    { toFun := fun _ => 1, invFun := fun _ => 0,
      left_inv := fun _ => rfl,
      right_inv := fun _ => Subsingleton.elim _ _ }
  pi0Equiv_add _ _ := (subsingleton_pi_zeroModule (ofCommRing P R) 2 2).elim _ _
  pi0Equiv_smul _ _ _ _ := (subsingleton_pi_zeroModule (ofCommRing P R) 2 2).elim _ _
  higher := higherZero P R
  homotopyModule _ := ModuleCat.of (pi0 P R).ring PUnit.{u + 1}
  homotopyEquiv n :=
    haveI := subsingleton_pi_zeroModule (ofCommRing P R) (n + 3) 2
    { toFun := fun _ => 1, invFun := fun _ => PUnit.unit, left_inv := fun _ => rfl,
      right_inv := fun _ => Subsingleton.elim _ _ }
  homotopyEquiv_add n _ _ := (subsingleton_pi_zeroModule (ofCommRing P R) (n + 3) 2).elim _ _
  homotopyEquiv_smul n _ _ _ _ :=
    (subsingleton_pi_zeroModule (ofCommRing P R) (n + 3) 2).elim _ _
  tensorEquiv _ :=
    haveI : Subsingleton (ModuleCat.of (pi0 P R).ring PUnit.{u + 1}) :=
      inferInstanceAs (Subsingleton PUnit)
    haveI := subsingleton_tensor_left (S := (pi0 P R).ring)
      (M := ModuleCat.of (pi0 P R).ring PUnit.{u + 1}) (N := zeroCoalg (pi0 P R).ring)
    LinearEquiv.ofSubsingleton _ _
  tensorEquiv_tmul n _ _ _ _ := (subsingleton_pi_zeroModule (ofCommRing P R) (n + 3) 2).elim _ _
  connective _ := subsingleton_pi_zeroModule (ofCommRing P R) _ _

end Discrete

section FlatCoalgebra

variable {P : Operad.EInfinityPair.{u}}

/-- Characterisation: over a discrete `E∞`-ring (an ordinary commutative ring `R`) the underlying
module of a flat coalgebra is discrete, `πₙC = 0` for `n ≠ 0` (flat modules over `R` are ordinary
flat `R`-modules; Remark 1.2.3).
Catalogue: ht-def-commutative-coalgebra-object-of-a-symmetric-monoidal-categor. -/
theorem FlatCoalgebra.isDiscrete_toModule_ofCommRing (R : Type u) [CommRing R]
    (C : (ofCommRing P R).FlatCoalgebra) : C.toModule.IsDiscrete := by
  intro n hn
  match n, hn with
  | .ofNat 0, hn => exact absurd rfl hn
  | .ofNat (k + 1), _ =>
    have : Subsingleton (C.higher k).mod := (C.higher k).equiv.subsingleton
    have : Subsingleton ((C.higher k).mod ⊗[C.pi0Ring.ring] C.coalg.obj) :=
      subsingleton_tensor_left
    have : Subsingleton (C.homotopyModule k) := (C.tensorEquiv k).symm.toEquiv.subsingleton
    exact (C.homotopyEquiv k).symm.subsingleton
  | .negSucc k, _ => exact C.connective k

/-- Degenerate case: every discrete `E∞`-ring `R` has a flat coalgebra, the zero module with
`π₀C = 0` the zero coalgebra (the laws of the carrier are consistent and do not force `π₀C ≠ 0`).
Catalogue: ht-def-commutative-coalgebra-object-of-a-symmetric-monoidal-categor. -/
theorem FlatCoalgebra.nonempty_ofCommRing (R : Type u) [CommRing R] :
    Nonempty (ofCommRing P R).FlatCoalgebra :=
  ⟨zeroFlat P R⟩

/-- Over every `E∞`-ring `A`, a sphere of `A` and a sphere of an `A`-module `C` have a product, and
only one up to homotopy.
Catalogue: ht-def-commutative-coalgebra-object-of-a-symmetric-monoidal-categor. -/
theorem FlatCoalgebra.exists_product {A : EInfinityRingSpace P} (C : A.FlatCoalgebra) {n : ℕ}
    (α : Ω^ (Fin (n + 1)) A.carrier A.zero)
    (γ : Ω^ (Fin 2) (C.toModule.seq.space 2) (C.toModule.seq.base 2)) :
    ∃ δ, ComplementaryLemmas.IsHomotopyProduct C.toModule α γ δ ∧ ∀ δ',
      ComplementaryLemmas.IsHomotopyProduct C.toModule α γ δ' → GenLoop.Homotopic δ δ' :=
  (ComplementaryLemmas.exists_isHomotopyProduct C.toModule α γ).imp
    fun _ h => ⟨h, fun _ h' => h.homotopic h'⟩

/-- The isomorphism `πₙ₊₁A ⊗ π₀C ≅ πₙ₊₁C` of a flat coalgebra `C` over an `E∞`-ring `A` is the only
linear map that takes the classes of two spheres to the class of their product.
Catalogue: ht-def-commutative-coalgebra-object-of-a-symmetric-monoidal-categor. -/
theorem FlatCoalgebra.existsUnique_tensorMap {A : EInfinityRingSpace P} (C : A.FlatCoalgebra)
    (n : ℕ) : ∃! μ : (C.higher n).mod ⊗[C.pi0Ring.ring] C.coalg.obj →ₗ[C.pi0Ring.ring]
        C.homotopyModule n,
      ∀ α γ δ, ComplementaryLemmas.IsHomotopyProduct C.toModule α γ δ → C.homotopyEquiv n
        (μ ((C.higher n).equiv.symm ⟦α⟧ ⊗ₜ C.pi0Equiv.symm ⟦γ⟧)) = ⟦δ⟧ :=
  ⟨(C.tensorEquiv n).toLinearMap, C.tensorEquiv_tmul n,
    ComplementaryLemmas.HomotopyProduct.tensorEquiv_eq C n⟩

end FlatCoalgebra

section DividedPower

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]

/-- `Γ⁰_R(M)` is all of `M^{⊗0} ≅ R`. -/
theorem mem_symmetricTensors_zero (x : ⨂[R]^0 M) : x ∈ TensorPower.symmetricTensors R 0 M := by
  rw [TensorPower.symmetricTensors, Submodule.mem_iInf]
  intro σ
  rw [show σ = Equiv.refl _ from Equiv.ext fun i => Fin.elim0 i, LinearMap.mem_eqLocus]
  simp [PiTensorProduct.reindex_refl]

/-- `Γ¹_R(M)` contains every `m ∈ M^{⊗1}`. -/
theorem tprod_mem_symmetricTensors_one (m : M) :
    PiTensorProduct.tprod R (fun _ : Fin 1 => m) ∈ TensorPower.symmetricTensors R 1 M := by
  rw [TensorPower.symmetricTensors, Submodule.mem_iInf]
  intro σ
  rw [LinearMap.mem_eqLocus]
  simp

/-- `Γⁿ_R(0) = 0` for `n ≠ 0`. -/
theorem subsingleton_symmetricTensors [Subsingleton M] {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (TensorPower.symmetricTensors R n M) := by
  have hz : ∀ z : ⨂[R]^n M, z = 0 := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [(PiTensorProduct.tprod R).map_coord_zero ⟨0, Nat.pos_of_ne_zero hn⟩
        (Subsingleton.elim _ _), smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => Subtype.ext ((hz x).trans (hz y).symm)⟩

/-- A coalgebra isomorphic to `Γ*_R(0) = R` has bijective counit. -/
theorem bijective_counit_of_isCoalgEquiv [Subsingleton M] {X : Type u} [AddCommGroup X]
    [Module R X] [Coalgebra R X] (e : X ≃ₗ[R] DividedPowerCoalgebra R M)
    (he : DividedPowerCoalgebra.IsCoalgEquiv R M e) :
    Function.Bijective (Coalgebra.counit : X →ₗ[R] R) := by
  have hx : ∀ x : DividedPowerCoalgebra R M, x = DirectSum.lof R ℕ _ 0 (x 0) := fun x => by
    ext n
    by_cases hn : n = 0
    · subst hn; rw [DirectSum.lof_apply]
    · exact congrArg Subtype.val
        ((subsingleton_symmetricTensors (R := R) (M := M) hn).elim _ _)
  have hε : ∀ x : X, Coalgebra.counit (R := R) x =
      PiTensorProduct.isEmptyEquiv (Fin 0) ((e x 0 : ⨂[R]^0 M)) := fun x => by
    have h := he.counit_lof_zero (e x 0)
    rw [← hx] at h
    simpa using h
  refine ⟨fun x y hxy => e.injective ?_, fun r => ?_⟩
  · rw [hε, hε] at hxy
    rw [hx (e x), hx (e y), Subtype.ext ((PiTensorProduct.isEmptyEquiv (Fin 0)).injective hxy)]
  · refine ⟨e.symm (DirectSum.lof R ℕ _ 0 ⟨(PiTensorProduct.isEmptyEquiv (Fin 0)).symm r,
      mem_symmetricTensors_zero _⟩), ?_⟩
    rw [hε]
    simp [DirectSum.lof_apply]

/-- If a coalgebra isomorphic to `Γ*_R(M)` has injective counit, then `M = 0` (the counit
vanishes on `Γ¹_R(M) = M`). -/
theorem subsingleton_of_isCoalgEquiv {X : Type u} [AddCommGroup X] [Module R X] [Coalgebra R X]
    (e : X ≃ₗ[R] DividedPowerCoalgebra R M) (he : DividedPowerCoalgebra.IsCoalgEquiv R M e)
    (hε : Function.Injective (Coalgebra.counit : X →ₗ[R] R)) : Subsingleton M := by
  refine ⟨fun m m' => ?_⟩
  suffices h : ∀ m : M, m = 0 by rw [h m, h m']
  intro m
  let t : DividedPowerCoalgebra R M := DirectSum.lof R ℕ _ 1
    ⟨PiTensorProduct.tprod R (fun _ : Fin 1 => m), tprod_mem_symmetricTensors_one m⟩
  have h0 : e.symm t = 0 := hε <| by
    rw [map_zero]
    exact he.counit_lof_of_ne 1 one_ne_zero _
  have h1 := congrArg (fun x : DividedPowerCoalgebra R M =>
    PiTensorProduct.subsingletonEquiv (R := R) (s := fun _ : Fin 1 => M) 0 (x 1 : ⨂[R]^1 M))
    ((LinearEquiv.map_eq_zero_iff e.symm).1 h0)
  simpa [t, DirectSum.lof_apply] using h1

end DividedPower

section Smooth

variable {P : Operad.EInfinityPair.{u}}

/-- Non-instance: the zero flat coalgebra over `ℤ` is not smooth: a smooth `π₀C ≅ Γ*(M)` contains
`Γ⁰(M) ≅ ℤ`, on which the counit is the identity, while the counit of `0` vanishes.
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
theorem FlatCoalgebra.not_isSmooth_zeroFlat_int (P : Operad.EInfinityPair.{0}) :
    ¬ (zeroFlat P ℤ).IsSmooth := by
  rintro ⟨M, _, _, _, _, e, he⟩
  have hmem : ∀ x : ⨂[(zeroFlat P ℤ).pi0Ring.ring]^0 M,
      x ∈ TensorPower.symmetricTensors (zeroFlat P ℤ).pi0Ring.ring 0 M := fun x => by
    rw [TensorPower.symmetricTensors, Submodule.mem_iInf]
    intro σ
    rw [show σ = Equiv.refl _ from Equiv.ext fun i => Fin.elim0 i, LinearMap.mem_eqLocus]
    simp [PiTensorProduct.reindex_refl]
  have h := he.counit_lof_zero ⟨(PiTensorProduct.isEmptyEquiv (Fin 0)).symm 1, hmem _⟩
  change (0 : ℤ) = _ at h
  simp only [LinearEquiv.apply_symm_apply] at h
  exact zero_ne_one (α := ℤ) h

/-- Non-instance: the zero flat coalgebra over `ℤ` is not smooth of dimension `0` (dimension is
not the rank of `π₀C`, which is `0` here; smoothness is required).
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
theorem FlatCoalgebra.not_isSmoothOfDim_zeroFlat_int (P : Operad.EInfinityPair.{0}) :
    ¬ (zeroFlat P ℤ).IsSmoothOfDim 0 := fun ⟨M, i₁, i₂, i₃, i₄, _, e, he⟩ =>
  FlatCoalgebra.not_isSmooth_zeroFlat_int P ⟨M, i₁, i₂, i₃, i₄, e, he⟩

/-- Degenerate case (the zero ring): over the discrete `E∞`-ring `0` rank is measured at primes and
there are none, so the zero flat coalgebra is smooth of dimension `1` (of every dimension).
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
theorem FlatCoalgebra.isSmoothOfDim_zeroFlat_punit :
    (zeroFlat P PUnit.{u + 1}).IsSmoothOfDim 1 := by
  let S := (zeroFlat P PUnit.{u + 1}).pi0Ring.ring
  have : Subsingleton S := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton (DividedPowerCoalgebra S (Fin 0 → S)) := Module.subsingleton S _
  have : Subsingleton (zeroFlat P PUnit.{u + 1}).coalg.obj := Module.subsingleton S _
  refine ⟨Fin 0 → S, inferInstance, inferInstance, inferInstance, inferInstance,
    funext fun p => isEmptyElim p, LinearEquiv.ofSubsingleton _ _, ?_⟩
  exact ⟨fun _ _ _ => (Module.subsingleton S _).elim _ _,
    fun _ _ _ _ _ => (Module.subsingleton S _).elim _ _,
    fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Characterisation (dimension `0`): a flat coalgebra smooth of dimension `0` has `π₀C ≅ Γ*(0)`,
so its counit `π₀C → π₀A` is an isomorphism.
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
theorem FlatCoalgebra.bijective_counit_of_isSmoothOfDim_zero {A : EInfinityRingSpace P}
    (C : A.FlatCoalgebra) (h : C.IsSmoothOfDim 0) :
    Function.Bijective (Coalgebra.counit : C.coalg.obj →ₗ[C.pi0Ring.ring] C.pi0Ring.ring) := by
  obtain ⟨M, _, _, _, _, hr, e, he⟩ := h
  have : Subsingleton M := Module.rankAtStalk_eq_zero_iff_subsingleton.1 hr
  exact bijective_counit_of_isCoalgEquiv e he

/-- Characterisation (the dimension is determined at `0`): over an `E∞`-ring with `π₀A ≠ 0`, a
flat coalgebra smooth of dimension `0` has no other dimension (`Γ*(M) ≅ Γ*(0)` forces `M = 0`,
because the counit of `Γ*(M)` vanishes on `Γ¹(M) = M`).
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
theorem FlatCoalgebra.eq_zero_of_isSmoothOfDim_zero {A : EInfinityRingSpace P}
    (C : A.FlatCoalgebra) {r : ℕ} (h₀ : C.IsSmoothOfDim 0) (hr : C.IsSmoothOfDim r)
    (hR : Nontrivial C.pi0Ring.ring) : r = 0 := by
  obtain ⟨M, _, _, _, _, hrk, e, he⟩ := hr
  have : Subsingleton M :=
    subsingleton_of_isCoalgEquiv e he (FlatCoalgebra.bijective_counit_of_isSmoothOfDim_zero C h₀).1
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C.pi0Ring.ring
  have h := congrFun hrk ⟨m, hm.isPrime⟩
  rw [Module.rankAtStalk_eq_zero_of_subsingleton] at h
  exact h.symm

end Smooth

section EilenbergMacLane

open ComplementaryLemmas ComplementaryLemmas.EilenbergMacLane

variable (P : Operad.EInfinityPair.{u}) {R : Type u} [CommRing R]

/-- Example: a flat cocommutative coalgebra `C` over a commutative ring `R` is a flat coalgebra over
the discrete `E∞`-ring `R`, with `π₀ = C`; the underlying module is the Eilenberg–MacLane module.
Catalogue: ht-def-commutative-coalgebra-object-of-a-symmetric-monoidal-categor. -/
theorem FlatCoalgebra.coalg_flatCoalgebra (C : FlatCocommCoalgCat.{u, u} R) :
    (flatCoalgebra P C).coalg = C :=
  rfl

/-- Example: over the discrete `E∞`-ring of a commutative ring `R`, the coalgebra of the divided
powers `γₙ`, with `Δ γₙ = ∑ γᵢ ⊗ γₙ₋ᵢ`, is smooth of dimension `1`.
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
theorem FlatCoalgebra.isSmoothOfDim_dividedPower :
    (flatCoalgebra P (dividedPowerCoalg R)).IsSmoothOfDim 1 :=
  isSmoothOfDim_dividedPowerCoalg R

/-- The coalgebra of the divided powers is not smooth of dimension `0`, unless `R = 0`.
Catalogue: ht-def-smooth-coalgebra-over-an-e-ring-and-its-dimension. -/
theorem FlatCoalgebra.not_isSmoothOfDim_dividedPower [Nontrivial R] :
    ¬ (flatCoalgebra P (dividedPowerCoalg R)).IsSmoothOfDim 0 := fun h =>
  one_ne_zero (FlatCoalgebra.eq_zero_of_isSmoothOfDim_zero _ h
    (FlatCoalgebra.isSmoothOfDim_dividedPower P) ‹_›)

end EilenbergMacLane

section GroupLike

variable {R : Type u} [CommRing R]

/-- Test (Lurie, Example 1.5.2): for a flat (indeed any) cocommutative coalgebra `X` over a ring
`R`, the grouplike elements `Map_{cCAlg(Mod_R)}(R, X)` are the elements `x` with `Δ x = x ⊗ x` and
`ε x = 1`, through `f ↦ f(1)`: `x` is the value at `1` of exactly one grouplike element iff it is
grouplike in the classical sense.
Catalogue: ht-def-grouplike-element-3. -/
theorem CommComon.existsUnique_groupLike_iff (X : CoalgCat.{u} R) [Coalgebra.IsCocomm R X] (x : X) :
    (∃! f : CommComon.GroupLike (commComonOf X), f.hom.hom.hom (1 : R) = x) ↔
      IsGroupLikeElem R x := by
  constructor
  · rintro ⟨f, rfl, -⟩
    have hc := congrArg (fun g => g.hom (1 : R)) (IsComonHom.hom_counit f.hom.hom)
    have hd := congrArg (fun g => g.hom (1 : R)) (IsComonHom.hom_comul f.hom.hom)
    exact ⟨hc, hd⟩
  · intro hx
    let g : (CommComon.trivial (ModuleCat.{u} R)).X ⟶ (commComonOf X).X :=
      ModuleCat.ofHom (LinearMap.toSpanSingleton R X x)
    have hg₁ : g ≫ ε[(commComonOf X).X] = ε[(CommComon.trivial (ModuleCat.{u} R)).X] :=
      ModuleCat.hom_ext <| LinearMap.ext_ring <| by
        change Coalgebra.counit ((1 : R) • x) = (1 : R)
        rw [one_smul, hx.counit_eq_one]
    have hg₂ : g ≫ Δ[(commComonOf X).X] = Δ[(CommComon.trivial (ModuleCat.{u} R)).X] ≫ (g ⊗ₘ g) :=
      ModuleCat.hom_ext <| LinearMap.ext_ring <| by
        change Coalgebra.comul ((1 : R) • x) = g.hom (1 : R) ⊗ₜ[R] g.hom (1 : R)
        change _ = ((1 : R) • x) ⊗ₜ[R] ((1 : R) • x)
        rw [one_smul, hx.comul_eq_tmul_self]
    refine ⟨⟨Comon.Hom.mk' g hg₁ hg₂⟩, (one_smul R x : (1 : R) • x = x), ?_⟩
    intro f hf
    refine CommComon.hom_ext _ _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    exact hf.trans (one_smul R x).symm

/-- Non-instance: the zero coalgebra over `ℚ` (counit `0`) has no grouplike elements, although
there are maps of comonoids from it to the unit and maps of modules from the unit to it.
Catalogue: ht-def-grouplike-element-3. -/
theorem CommComon.isEmpty_groupLike_zero :
    IsEmpty (CommComon.GroupLike (commComonOf (zeroCoalg ℚ))) :=
  ⟨fun f => by
    have h := congrArg (fun g => g.hom (1 : ℚ)) (IsComonHom.hom_counit f.hom.hom)
    change (0 : ℚ) = 1 at h
    exact zero_ne_one h⟩

end GroupLike

end CoalgebraSanity
