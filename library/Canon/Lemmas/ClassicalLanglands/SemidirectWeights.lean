/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.BorelTorus
import Canon.Lemmas.Hopf.BorelTwo
import Canon.Lemmas.Hopf.SubgroupPoints
import Canon.Lemmas.Hopf.UnipotentPoints
import Canon.Lemmas.RingTheory.LaurentSmooth
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The torus of rank one acting on a vector group with given weights

For weights `w : Fin n → ℤ` let `𝔾ₘ` act on `𝔾ₐⁿ` through `t • x = (t ^ wᵢ xᵢ)`.  The semidirect
product is its own Borel subgroup.  Its roots, all positive, are the weights: examples for the
simple roots of a Borel subgroup.

## Main definitions

* `HopfAlgebra.SemidirectWeights.CoordRing k w`: the functions `k[t, t⁻¹][x₁, …, xₙ]` on the
  group.
* `HopfAlgebra.SemidirectWeights.borelTorus`: the group as its own Borel subgroup, with its torus
  and unipotent radical, for non-zero weights.
-/

open scoped TensorProduct

open WithConv

noncomputable section

namespace HopfAlgebra.SemidirectWeights

variable (k : Type) {n : ℕ} (w : Fin n → ℤ)

section Ring

variable [CommRing k]

/-- The functions on `𝔾ₘ ⋉ 𝔾ₐⁿ` with weights `w`. -/
def CoordRing (_w : Fin n → ℤ) := MvPolynomial (Fin n) (AddMonoidAlgebra k ℤ)

/-- The functions form a commutative ring. -/
instance : CommRing (CoordRing k w) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin n) (AddMonoidAlgebra k ℤ)))

/-- The functions form an algebra over `k`. -/
instance : Algebra k (CoordRing k w) :=
  inferInstanceAs (Algebra k (MvPolynomial (Fin n) (AddMonoidAlgebra k ℤ)))

variable {k w}

/-- The functions on the torus, pulled back to the group. -/
def torusFunctions : AddMonoidAlgebra k ℤ →ₐ[k] CoordRing k w :=
  IsScalarTower.toAlgHom k (AddMonoidAlgebra k ℤ) (MvPolynomial (Fin n) (AddMonoidAlgebra k ℤ))

/-- The characters of the torus, as functions on the group. -/
def u : Multiplicative ℤ →* CoordRing k w :=
  (torusFunctions : AddMonoidAlgebra k ℤ →ₐ[k] CoordRing k w).toRingHom.toMonoidHom.comp
    (AddMonoidAlgebra.of k ℤ)

/-- The function `t ^ m`. -/
def tpow (m : ℤ) : CoordRing k w := u (Multiplicative.ofAdd m)

/-- The coordinates of the vector group. -/
def x (i : Fin n) : CoordRing k w := MvPolynomial.X i

theorem torusFunctions_single (m : ℤ) (r : k) :
    torusFunctions (AddMonoidAlgebra.single m r) = r • (tpow m : CoordRing k w) := by
  show _ = r • torusFunctions (AddMonoidAlgebra.single m (1 : k))
  rw [← map_smul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

theorem tpow_add (a b : ℤ) : (tpow (a + b) : CoordRing k w) = tpow a * tpow b :=
  map_mul u _ _

theorem tpow_zero : (tpow 0 : CoordRing k w) = 1 := map_one u

/-- The algebra map with given values on `t` and on the coordinates. -/
def lift {A : Type*} [CommRing A] [Algebra k A] (t : Aˣ) (v : Fin n → A) :
    CoordRing k w →ₐ[k] A :=
  MvPolynomial.aevalTower (AddMonoidAlgebra.lift k A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ t))) v

@[simp]
theorem lift_tpow {A : Type*} [CommRing A] [Algebra k A] (t : Aˣ) (v : Fin n → A) (m : ℤ) :
    lift t v (tpow m : CoordRing k w) = ((t ^ m : Aˣ) : A) := by
  refine (MvPolynomial.aevalTower_C _ _ _).trans ?_
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)

@[simp]
theorem lift_x {A : Type*} [CommRing A] [Algebra k A] (t : Aˣ) (v : Fin n → A) (i : Fin n) :
    lift t v (x i : CoordRing k w) = v i :=
  MvPolynomial.aevalTower_X _ _ i

/-- Algebra maps that agree on `t` and on the coordinates are equal. -/
theorem algHom_ext {A : Type*} [CommRing A] [Algebra k A] {f g : CoordRing k w →ₐ[k] A}
    (h1 : f (tpow 1) = g (tpow 1)) (h : ∀ i, f (x i) = g (x i)) : f = g := by
  have hm : (f : CoordRing k w →* A).comp u = (g : CoordRing k w →* A).comp u :=
    MonoidHom.ext_mint h1
  have hc : ∀ c, f (torusFunctions c) = g (torusFunctions c) := fun c => by
    induction c using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | single m r =>
      rw [torusFunctions_single, map_smul, map_smul]
      exact congrArg (r • ·) (DFunLike.congr_fun hm (Multiplicative.ofAdd m))
  refine AlgHom.ext fun z => ?_
  induction z using MvPolynomial.induction_on with
  | C c => exact hc c
  | add p q hp hq => exact (map_add f p q).trans ((congrArg₂ (· + ·) hp hq).trans (map_add g p q).symm)
  | mul_X p i hp =>
    exact (map_mul f p (x i)).trans ((congrArg₂ (· * ·) hp (h i)).trans (map_mul g p (x i)).symm)

/-- `t` as a unit. -/
def tUnit : (CoordRing k w)ˣ where
  val := tpow 1
  inv := tpow (-1)
  val_inv := by rw [← tpow_add, add_neg_cancel, tpow_zero]
  inv_val := by rw [← tpow_add, neg_add_cancel, tpow_zero]

/-- The value of an algebra map at `t ^ m` is the power of its value at `t`. -/
theorem apply_tpow {A : Type*} [CommRing A] [Algebra k A] (f : CoordRing k w →ₐ[k] A) (m : ℤ) :
    f (tpow m) = ((Units.map (f : CoordRing k w →* A) tUnit ^ m : Aˣ) : A) := by
  have e : (f : CoordRing k w →* A).comp u = (Units.coeHom A).comp
      (zpowersHom Aˣ (Units.map (f : CoordRing k w →* A) tUnit)) :=
    MonoidHom.ext_mint (by simp [tUnit, tpow])
  exact DFunLike.congr_fun e (Multiplicative.ofAdd m)

variable (k w)

/-- The group law on functions. -/
def comulAlgHom : CoordRing k w →ₐ[k] CoordRing k w ⊗[k] CoordRing k w :=
  lift (Units.mk (tpow 1 ⊗ₜ tpow 1) (tpow (-1) ⊗ₜ tpow (-1))
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, ← tpow_add, add_neg_cancel, tpow_zero]; rfl)
      (by rw [Algebra.TensorProduct.tmul_mul_tmul, ← tpow_add, neg_add_cancel, tpow_zero]; rfl))
    fun i => x i ⊗ₜ 1 + tpow (w i) ⊗ₜ x i

/-- The unit on functions. -/
def counitAlgHom : CoordRing k w →ₐ[k] k := lift 1 0

variable {k w}

theorem comulAlgHom_tpow (m : ℤ) :
    comulAlgHom k w (tpow m) = tpow m ⊗ₜ tpow m := by
  rw [comulAlgHom, lift_tpow]
  induction m using Int.induction_on with
  | zero => rw [zpow_zero, tpow_zero]; rfl
  | succ i ih =>
    rw [zpow_add_one, Units.val_mul, ih, tpow_add, ← Algebra.TensorProduct.tmul_mul_tmul]
  | pred i ih =>
    rw [zpow_sub_one, Units.val_mul, ih, Int.sub_eq_add_neg, tpow_add,
      ← Algebra.TensorProduct.tmul_mul_tmul]
    rfl

theorem comulAlgHom_x (i : Fin n) :
    comulAlgHom k w (x i) = x i ⊗ₜ 1 + tpow (w i) ⊗ₜ x i := lift_x _ _ _

theorem counitAlgHom_tpow (m : ℤ) : counitAlgHom k w (tpow m) = 1 := by simp [counitAlgHom]

theorem counitAlgHom_x (i : Fin n) : counitAlgHom k w (x i) = 0 := lift_x _ _ _

/-- The functions form a bialgebra. -/
instance : Bialgebra k (CoordRing k w) := Bialgebra.ofAlgHom (comulAlgHom k w) (counitAlgHom k w)
  (algHom_ext (by simp [comulAlgHom_tpow]) fun i => by
    simp [comulAlgHom_x, comulAlgHom_tpow, TensorProduct.tmul_add, TensorProduct.add_tmul,
      add_assoc, Algebra.TensorProduct.one_def])
  (algHom_ext (by simp [comulAlgHom_tpow, counitAlgHom_tpow]) fun i => by
    simp [comulAlgHom_x, counitAlgHom_x, counitAlgHom_tpow])
  (algHom_ext (by simp [comulAlgHom_tpow, counitAlgHom_tpow]) fun i => by
    simp [comulAlgHom_x, counitAlgHom_x])

/-- The comultiplication on the powers of `t`. -/
theorem comul_tpow (m : ℤ) :
    Coalgebra.comul (R := k) (tpow m : CoordRing k w) = tpow m ⊗ₜ tpow m :=
  comulAlgHom_tpow m

/-- The comultiplication on the coordinates. -/
theorem comul_x (i : Fin n) :
    Coalgebra.comul (R := k) (x i : CoordRing k w) = x i ⊗ₜ 1 + tpow (w i) ⊗ₜ x i :=
  comulAlgHom_x i

/-- The counit on the powers of `t`. -/
theorem counit_tpow (m : ℤ) : Coalgebra.counit (R := k) (tpow m : CoordRing k w) = 1 :=
  counitAlgHom_tpow m

/-- The counit on the coordinates. -/
theorem counit_x (i : Fin n) : Coalgebra.counit (R := k) (x i : CoordRing k w) = 0 :=
  counitAlgHom_x i

/-- The inverse on functions. -/
def antipodeHom : CoordRing k w →ₐ[k] CoordRing k w :=
  lift tUnit⁻¹ fun i => -x i * tpow (-w i)

theorem antipodeHom_x (i : Fin n) :
    antipodeHom (x i : CoordRing k w) = -x i * tpow (-w i) := lift_x _ _ _

theorem antipodeHom_tpow (m : ℤ) : antipodeHom (tpow m : CoordRing k w) = tpow (-m) := by
  have e : (antipodeHom : CoordRing k w →ₐ[k] _).toRingHom.toMonoidHom.comp u =
      (u : Multiplicative ℤ →* CoordRing k w).comp (zpowGroupHom (-1)) :=
    MonoidHom.ext_mint ((lift_tpow _ _ 1).trans (by simp [tUnit, tpow]))
  refine (DFunLike.congr_fun e (Multiplicative.ofAdd m)).trans (congrArg u ?_)
  simp

/-- The functions form a Hopf algebra. -/
instance : HopfAlgebra k (CoordRing k w) := HopfAlgebra.ofAlgHom antipodeHom
  (by
    have hl (a b : CoordRing k w) : Algebra.TensorProduct.lift antipodeHom
        (AlgHom.id k (CoordRing k w)) (fun _ => Commute.all _) (a ⊗ₜ b) = antipodeHom a * b := rfl
    refine algHom_ext ?_ fun i => ?_
    · simp [comul_tpow, counit_tpow, antipodeHom_tpow, hl, ← tpow_add, tpow_zero]
    · simp [comul_x, counit_x, antipodeHom_x, antipodeHom_tpow, hl]
      ring)
  (by
    have hl (a b : CoordRing k w) : Algebra.TensorProduct.lift (AlgHom.id k (CoordRing k w))
        antipodeHom (fun _ _ => Commute.all _ _) (a ⊗ₜ b) = a * antipodeHom b := rfl
    refine algHom_ext ?_ fun i => ?_
    · simp [comul_tpow, counit_tpow, antipodeHom_tpow, hl, ← tpow_add, tpow_zero]
    · simp [comul_x, counit_x, antipodeHom_x, hl]
      rw [mul_comm (tpow (w i)), mul_assoc, ← tpow_add, neg_add_cancel, tpow_zero, mul_one]
      ring)

/-- The antipode on the powers of `t`. -/
theorem antipode_tpow (m : ℤ) :
    HopfAlgebra.antipode k (tpow m : CoordRing k w) = tpow (-m) := antipodeHom_tpow m

/-- The antipode on the coordinates. -/
theorem antipode_x (i : Fin n) :
    HopfAlgebra.antipode k (x i : CoordRing k w) = -x i * tpow (-w i) := antipodeHom_x i

/-- The powers of `t` and the coordinates generate the functions. -/
theorem adjoin_eq_top :
    Algebra.adjoin k (Set.range (tpow : ℤ → CoordRing k w) ∪ Set.range x) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  set S := Algebra.adjoin k (Set.range (tpow : ℤ → CoordRing k w) ∪ Set.range x)
  induction z using MvPolynomial.induction_on with
  | C c =>
    show torusFunctions c ∈ S
    induction c using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem S
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | single m r =>
      rw [torusFunctions_single]
      exact S.smul_mem (Algebra.subset_adjoin (Or.inl ⟨m, rfl⟩)) r
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact S.mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

end Ring

section Points

variable [CommRing k] {R : Type} [CommRing R] [Algebra k R]

variable {k w}

/-- The value of `t` at a product of points. -/
theorem mul_apply_tpow (f g : WithConv (CoordRing k w →ₐ[k] R)) (m : ℤ) :
    (f * g).ofConv (tpow m) = f.ofConv (tpow m) * g.ofConv (tpow m) := by
  simp [AlgHom.convMul_apply, comul_tpow]

/-- The coordinates of a product of points. -/
theorem mul_apply_x (f g : WithConv (CoordRing k w →ₐ[k] R)) (i : Fin n) :
    (f * g).ofConv (x i) = f.ofConv (x i) + f.ofConv (tpow (w i)) * g.ofConv (x i) := by
  simp [AlgHom.convMul_apply, comul_x]

/-- A point with `t = 1` has every power of `t` equal to `1`. -/
theorem apply_tpow_eq_one {f : CoordRing k w →ₐ[k] R} (hf : f (tpow 1) = 1) (m : ℤ) :
    f (tpow m) = 1 := by
  rw [apply_tpow, show Units.map (f : CoordRing k w →* R) tUnit = 1 from Units.ext hf, one_zpow,
    Units.val_one]

/-- The value at `t` as a character of the group of points. -/
def tHom : (WithConv (CoordRing k w →ₐ[k] R))ˣ →* R where
  toFun f := f.val.ofConv (tpow 1)
  map_one' := by
    rw [HopfPoint.one_apply, counit_tpow]
    simp
  map_mul' f g := mul_apply_tpow f.val g.val 1

/-- All points form a solvable group. -/
theorem isSolvable_points : Group.IsSolvable (WithConv (CoordRing k w →ₐ[k] R))ˣ := by
  let f := (tHom (k := k) (w := w) (R := R)).toHomUnits
  have : Group.IsSolvable Rˣ := Group.isSolvable_of_comm mul_comm
  have : Group.IsSolvable f.ker := Group.isSolvable_of_comm fun a b => by
    have hz : ∀ c : f.ker, c.1.val.ofConv (tpow 1) = 1 := fun c => congrArg Units.val c.2
    refine Subtype.ext (Units.ext (WithConv.ofConv_injective (algHom_ext ?_ fun i => ?_)))
    · simp [mul_apply_tpow, hz]
    · simp [mul_apply_x, apply_tpow_eq_one (hz _), add_comm]
  exact Group.isSolvable_of_ker_le_range f.ker.subtype f (le_of_eq (Subgroup.range_subtype _).symm)

end Points

variable [Field k]

/-- The group is smooth. -/
instance smooth : Algebra.Smooth k (CoordRing k w) :=
  haveI : Algebra.Smooth k (AddMonoidAlgebra k ℤ) :=
    haveI : Algebra.Smooth k (AddMonoidAlgebra k (Fin 1 →₀ ℤ)) :=
      Algebra.smooth_addMonoidAlgebra_finsupp k _
    Algebra.Smooth.of_equiv
      (AddMonoidAlgebra.domCongr k k (Finsupp.uniqueLinearEquiv ℤ ℤ (0 : Fin 1)).toAddEquiv)
  haveI : Algebra.Smooth (AddMonoidAlgebra k ℤ)
      (MvPolynomial (Fin n) (AddMonoidAlgebra k ℤ)) := ⟨inferInstance, inferInstance⟩
  show Algebra.Smooth k (MvPolynomial (Fin n) (AddMonoidAlgebra k ℤ)) from
    Algebra.Smooth.comp k (AddMonoidAlgebra k ℤ) _

/-- The group is connected. -/
instance isDomain : IsDomain (CoordRing k w) :=
  haveI : IsDomain (AddMonoidAlgebra k ℤ) := NoZeroDivisors.to_isDomain _
  inferInstanceAs (IsDomain (MvPolynomial (Fin n) (AddMonoidAlgebra k ℤ)))

/-- The torus `x = 0`, on functions. -/
def torusAlgHom : CoordRing k w →ₐ[k] AddMonoidAlgebra k ℤ :=
  MvPolynomial.aevalTower (AlgHom.id k _) 0

theorem torusAlgHom_tpow (m : ℤ) : torusAlgHom k w (tpow m) = AddMonoidAlgebra.single m 1 :=
  MvPolynomial.aevalTower_C _ _ _

theorem torusAlgHom_x (i : Fin n) : torusAlgHom k w (x i) = 0 :=
  MvPolynomial.aevalTower_X _ _ i

/-- The torus `x = 0`. -/
def torus : CoordRing k w →ₐc[k] AddMonoidAlgebra k ℤ :=
  BialgHom.ofAlgHom (torusAlgHom k w)
    (algHom_ext (by simp [torusAlgHom_tpow, counit_tpow]) fun i => by
      simp [torusAlgHom_x, counit_x])
    (algHom_ext (by simp [torusAlgHom_tpow, comul_tpow]) fun i => by
      simp [torusAlgHom_x, comul_x])

theorem torusAlgHom_torusFunctions (f : AddMonoidAlgebra k ℤ) :
    torusAlgHom k w (torusFunctions f) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | single m r =>
    rw [torusFunctions_single, map_smul, torusAlgHom_tpow, AddMonoidAlgebra.smul_single,
      smul_eq_mul, mul_one]

theorem torusAlgHom_surjective : Function.Surjective (torusAlgHom k w) := fun f =>
  ⟨torusFunctions f, torusAlgHom_torusFunctions k w f⟩

/-- The projection to the vector group `t = 1`, on functions. -/
def unipotentRes : CoordRing k w →ₐ[k] MvPolynomial (Fin n) k := lift 1 MvPolynomial.X

theorem unipotentRes_surjective : Function.Surjective (unipotentRes k w) := fun p => by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap k _ c, (unipotentRes k w).commutes c⟩
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ a b⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨a * x i, by rw [map_mul, unipotentRes, lift_x]⟩

/-- A point vanishes on the ideal of the vector group exactly if `t = 1` there. -/
theorem forall_mem_ker_unipotentRes_iff {R : Type} [CommRing R] [Algebra k R]
    (g : CoordRing k w →ₐ[k] R) :
    (∀ a ∈ RingHom.ker (unipotentRes k w), g a = 0) ↔ g (tpow 1) = 1 := by
  refine ⟨fun h => ?_, fun h a ha => ?_⟩
  · have := h (tpow 1 - 1) (by rw [RingHom.mem_ker, map_sub, map_one]; simp [unipotentRes])
    rwa [map_sub, map_one, sub_eq_zero] at this
  · have e : g = (MvPolynomial.aeval fun i => g (x i)).comp (unipotentRes k w) :=
      algHom_ext (by simp [unipotentRes, h]) fun i => by simp [unipotentRes]
    rw [e, AlgHom.comp_apply, show unipotentRes k w a = 0 from ha, map_zero]

/-- The vector group is smooth and connected. -/
theorem isSmoothConnected_unipotent :
    IsOppositeBorelPair.IsSmoothConnected k (RingHom.ker (unipotentRes k w)) := by
  let e := Ideal.quotientKerAlgEquivOfSurjective (unipotentRes_surjective k w)
  refine ⟨BorelTwo.isHopfIdeal_ker k (unipotentRes k w)
    (MvPolynomial.aeval fun i => MvPolynomial.X i ⊗ₜ 1 + 1 ⊗ₜ MvPolynomial.X i) ?_
    (MvPolynomial.aeval 0) ?_ (MvPolynomial.aeval fun i => -MvPolynomial.X i) ?_, ?_, ?_⟩
  · exact algHom_ext (by simp [unipotentRes, comul_tpow, Algebra.TensorProduct.one_def]) fun i => by
      simp [unipotentRes, comul_x]
  · exact algHom_ext (by simp [unipotentRes, counit_tpow]) fun i => by
      simp [unipotentRes, counit_x]
  · exact algHom_ext (by simp [unipotentRes, antipode_tpow]) fun i => by
      simp [unipotentRes, antipode_x]
  · have : Algebra.Smooth k (MvPolynomial (Fin n) k) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv e.symm
  · have : (RingHom.ker (unipotentRes k w)).IsPrime := RingHom.ker_isPrime _
    infer_instance

/-- Right translation by a point on the powers of `t`. -/
theorem rightTranslation_tpow (h : CoordRing k w →ₐ[k] k) (m : ℤ) :
    rightTranslation k h (tpow m) = h (tpow m) • tpow m := by
  rw [rightTranslation, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    comul_tpow]
  simp

/-- Right translation by a point on the coordinates. -/
theorem rightTranslation_x (h : CoordRing k w →ₐ[k] k) (i : Fin n) :
    rightTranslation k h (x i) = x i + h (x i) • tpow (w i) := by
  rw [rightTranslation, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
    comul_x]
  simp

/-- The unipotent points are those with `t = 1`. -/
theorem isUnipotentPoint_iff (h : CoordRing k w →ₐ[k] k) :
    IsUnipotentPoint k h ↔ h (tpow 1) = 1 := by
  constructor
  · intro hu
    obtain ⟨N, hN⟩ := hu (tpow 1)
    have e : ∀ N : ℕ, (((rightTranslation k h).toLinearMap - 1) ^ N) (tpow 1) =
        (h (tpow 1) - 1) ^ N • tpow 1 := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, HopfPoint.sub_one_apply,
          rightTranslation_tpow,
          show h (tpow 1) • tpow 1 - tpow 1 = (h (tpow 1) - 1) • (tpow 1 : CoordRing k w) by
            rw [sub_smul, one_smul],
          smul_smul, pow_succ]
    rw [e N] at hN
    have hz : (tpow 1 : CoordRing k w) ≠ 0 := tUnit.ne_zero
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 ((smul_eq_zero.1 hN).resolve_right hz)).1
  · intro h0
    refine HopfPoint.exists_pow_sub_one_eq_zero_of_adjoin _ (adjoin_eq_top (k := k)) ?_
    rintro _ (⟨m, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨1, ?_⟩
      rw [pow_one, HopfPoint.sub_one_apply, rightTranslation_tpow, apply_tpow_eq_one h0, one_smul,
        sub_self]
    · refine ⟨2, ?_⟩
      rw [pow_two, Module.End.mul_apply, HopfPoint.sub_one_apply, HopfPoint.sub_one_apply,
        rightTranslation_x]
      simp [rightTranslation_tpow, apply_tpow_eq_one h0]

variable [IsAlgClosed k] [CharZero k] {w}

omit [IsAlgClosed k] in
/-- Two is not a root of unity. -/
theorem two_zpow_ne_one {m : ℤ} (hm : m ≠ 0) :
    ((Units.mk0 (2 : k) two_ne_zero ^ m : kˣ) : k) ≠ 1 := by
  intro h
  rw [Units.val_zpow_eq_zpow_val, Units.val_mk0] at h
  have h2 : ((2 : ℚ) ^ m : ℚ) = 1 := by
    apply Rat.cast_injective (α := k)
    rw [Rat.cast_zpow, Rat.cast_one, Rat.cast_ofNat, h]
  exact hm ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h2)

/-- A smooth commutative subgroup that contains the torus is the torus. -/
theorem ker_torus_le (hw : ∀ i, w i ≠ 0) {J : Ideal (CoordRing k w)}
    (hJ : IsOppositeBorelPair.IsTorus k J)
    (hle : J ≤ RingHom.ker (torus k w : CoordRing k w →ₐ[k] AddMonoidAlgebra k ℤ)) :
    RingHom.ker (torus k w : CoordRing k w →ₐ[k] AddMonoidAlgebra k ℤ) ≤ J := fun a ha => by
  obtain ⟨hHopf, hspan⟩ := hJ.2
  have := hJ.1.2.1
  refine HopfPoint.mem_of_forall_algHom_eq_zero (K := k) fun h hh => ?_
  let g : CoordRing k w →ₐ[k] k := lift (Units.mk0 2 two_ne_zero) 0
  have hg : ∀ b ∈ J, g b = 0 := fun b hb => by
    have e : g = (AddMonoidAlgebra.lift k k ℤ
        ((Units.coeHom k).comp (zpowersHom kˣ (Units.mk0 2 two_ne_zero)))).comp
          (torusAlgHom k w) :=
      algHom_ext (by
        rw [AlgHom.comp_apply, torusAlgHom_tpow, show g (tpow 1) = _ from lift_tpow _ _ 1]
        exact ((AddMonoidAlgebra.lift_single _ _ _).trans (by simp)).symm)
        fun i => by simp [g, torusAlgHom_x]
    rw [e, AlgHom.comp_apply, show torusAlgHom k w b = 0 from hle hb, map_zero]
  have hc := HopfPoint.mul_comm_of_span_isGroupLikeElem J hspan (HopfPoint.ofAlgHom g)
    (HopfPoint.ofAlgHom h) (fun b hb => hg b hb) hh
  have hx : ∀ i, h (x i) = 0 := fun i => by
    have h1 := congrArg (fun p : (WithConv (CoordRing k w →ₐ[k] k))ˣ => p.val.ofConv (x i)) hc
    simp only [Units.val_mul, mul_apply_x, HopfPoint.ofAlgHom_apply] at h1
    rw [show g (x i) = 0 from lift_x _ _ i,
      show g (tpow (w i)) = _ from lift_tpow _ _ (w i)] at h1
    refine (mul_eq_zero.1 (show (_ - 1) * h (x i) = 0 by linear_combination h1)).resolve_left
      (sub_ne_zero.2 (two_zpow_ne_one k (hw i)))
  have e : h = (AddMonoidAlgebra.lift k k ℤ ((Units.coeHom k).comp
      (zpowersHom kˣ (Units.map (h : CoordRing k w →* k) tUnit)))).comp (torusAlgHom k w) :=
    algHom_ext (by
      rw [AlgHom.comp_apply, torusAlgHom_tpow]
      exact ((AddMonoidAlgebra.lift_single _ _ _).trans (by simp [tUnit])).symm)
      fun i => by simp [torusAlgHom_x, hx]
  rw [e, AlgHom.comp_apply, show torusAlgHom k w a = 0 from ha, map_zero]

omit [IsAlgClosed k] [CharZero k] in
/-- The torus is a torus. -/
theorem isTorus_ker_torus :
    IsOppositeBorelPair.IsTorus k
      (RingHom.ker (torus k w : CoordRing k w →ₐ[k] AddMonoidAlgebra k ℤ)) := by
  let e' := Ideal.quotientKerAlgEquivOfSurjective (torusAlgHom_surjective k w)
  have hH : (RingHom.ker (torusAlgHom k w)).IsHopfIdeal k :=
    BorelTwo.isHopfIdeal_ker k (torusAlgHom k w) (Bialgebra.comulAlgHom k _)
      (BialgHomClass.map_comp_comulAlgHom (torus k w)) (Bialgebra.counitAlgHom k _)
      (BialgHomClass.counitAlgHom_comp (torus k w)) (HopfAlgebra.antipodeAlgHom k _)
      (algHom_ext
        (by simp [torusAlgHom_tpow, HopfAlgebra.antipodeAlgHom, antipode_tpow])
        fun i => by simp [torusAlgHom_x, HopfAlgebra.antipodeAlgHom, antipode_x])
  refine ⟨⟨hH, ?_, ?_⟩, hH, ?_⟩
  · have : Algebra.Smooth k (AddMonoidAlgebra k (Fin 1 →₀ ℤ)) :=
      Algebra.smooth_addMonoidAlgebra_finsupp k _
    have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := Algebra.Smooth.of_equiv
      (AddMonoidAlgebra.domCongr k k (Finsupp.uniqueLinearEquiv ℤ ℤ (0 : Fin 1)).toAddEquiv)
    exact Algebra.Smooth.of_equiv e'.symm
  · have : IsDomain (AddMonoidAlgebra k ℤ) := NoZeroDivisors.to_isDomain _
    have : (RingHom.ker (torusAlgHom k w)).IsPrime := RingHom.ker_isPrime _
    show ConnectedSpace (PrimeSpectrum (CoordRing k w ⧸ RingHom.ker (torusAlgHom k w)))
    infer_instance
  · refine eq_top_iff.2 fun q _ => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    let S := Submodule.span k
      {g : CoordRing k w ⧸ RingHom.ker (torusAlgHom k w) | IsGroupLikeElem k g}
    have hg : ∀ b : CoordRing k w, IsGroupLikeElem k b →
        IsGroupLikeElem k (Ideal.Quotient.mk (RingHom.ker (torusAlgHom k w)) b) := fun b hb =>
      hb.map (Bialgebra.Quotient.mkBialgHom (R := k) (RingHom.ker (torusAlgHom k w)))
    have key : ∀ f, Ideal.Quotient.mk (RingHom.ker (torusAlgHom k w)) (torusFunctions f) ∈ S := by
      intro f
      induction f using AddMonoidAlgebra.induction_linear with
      | zero => rw [map_zero, map_zero]; exact zero_mem S
      | add f g hf hg' => rw [map_add, map_add]; exact add_mem hf hg'
      | single m r =>
        rw [torusFunctions_single, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul]
        exact S.smul_mem r (Submodule.subset_span (hg (tpow m) ⟨counit_tpow m, comul_tpow m⟩))
    have ha : Ideal.Quotient.mk (RingHom.ker (torusAlgHom k w)) a =
        Ideal.Quotient.mk (RingHom.ker (torusAlgHom k w)) (torusFunctions (torusAlgHom k w a)) :=
      (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (RingHom.mem_ker.2 (by
        rw [map_sub, torusAlgHom_torusFunctions, sub_self]))
    exact (congrArg (· ∈ S) ha).mpr (key _)

/-- The group as its own Borel subgroup, with the torus `x = 0` and the vector group as unipotent
radical. -/
def borelTorus (hw : ∀ i, w i ≠ 0) : BorelTorus k (CoordRing k w) ℤ where
  borel := ⊥
  torus := torus k w
  radical := RingHom.ker (unipotentRes k w)
  torus_surjective := torusAlgHom_surjective k w
  borel_le_ker_torus := bot_le
  isBorel := ⟨⟨⟨HopfPoint.isHopfIdeal_bot k, HopfPoint.smooth_quotient_bot k (CoordRing k w),
      HopfPoint.connectedSpace_quotient_bot (CoordRing k w)⟩,
    have := isSolvable_points (k := k) (w := w) (R := k)
    Group.isSolvable_of_isSolvable_injective (Subgroup.subtype_injective _)⟩,
    fun _ _ _ => bot_le⟩
  isMaximalTorus := ⟨isTorus_ker_torus k, fun _ hJ hle => ker_torus_le k hw hJ hle⟩
  isUnipotentRadical := by
    refine ⟨⟨bot_le, isSmoothConnected_unipotent k w, fun R _ _ g h _ hh => ?_,
      fun h hh =>
        (isUnipotentPoint_iff k w h).2 ((forall_mem_ker_unipotentRes_iff k w h).1 hh)⟩,
      fun I hI => ?_⟩
    · refine (forall_mem_ker_unipotentRes_iff k w _).2 ?_
      show tHom (g * h * g⁻¹) = 1
      rw [map_mul, map_mul, show tHom h = 1 from (forall_mem_ker_unipotentRes_iff k w _).1 hh,
        mul_one, ← map_mul, mul_inv_cancel, map_one]
    · have := hI.2.1.2.1
      intro a ha
      refine HopfPoint.mem_of_forall_algHom_eq_zero (K := k) fun h hh => ?_
      exact (forall_mem_ker_unipotentRes_iff k w h).2
        ((isUnipotentPoint_iff k w h).1 (hI.2.2.2 h hh)) a ha

variable {k} (hw : ∀ i, w i ≠ 0)

/-- Conjugation by a point of the torus fixes `t`. -/
theorem conj_tpow (s : Multiplicative ℤ →* k) :
    pointConjugation ((borelTorus k hw).torusPoint s) (tpow 1) = tpow 1 := by
  set g := (borelTorus k hw).torusPoint s
  have hg : ∀ m, g (tpow m) = s (Multiplicative.ofAdd m) := fun m => by
    show AddMonoidAlgebra.lift k k ℤ s (torusAlgHom k w (tpow m)) = _
    rw [torusAlgHom_tpow]
    exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  have hi : pointInv g (tpow 1) = s (Multiplicative.ofAdd (-1)) := by
    show g (HopfAlgebra.antipode k (tpow 1 : CoordRing k w)) = _
    rw [antipode_tpow, hg]
  rw [pointConjugation, AlgHom.comp_apply, rightShift, AlgHom.comp_apply, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, comul_tpow]
  simp only [Algebra.TensorProduct.map_tmul, hi, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.rid_tmul, AlgHom.id_apply, map_smul]
  rw [leftShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_tpow]
  have hs : s (Multiplicative.ofAdd (-1 : ℤ)) * s (Multiplicative.ofAdd 1) = 1 := by
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
  have h1 : s (Multiplicative.ofAdd (1 : ℤ)) ≠ 0 := right_ne_zero_of_mul (hs ▸ one_ne_zero)
  simp [hg, smul_smul, h1]

/-- Conjugation by a point of the torus scales the coordinates by their weights. -/
theorem conj_x (s : Multiplicative ℤ →* k) (i : Fin n) :
    pointConjugation ((borelTorus k hw).torusPoint s) (x i) =
      s (Multiplicative.ofAdd (w i)) • x i := by
  set g := (borelTorus k hw).torusPoint s
  have hg : ∀ m, g (tpow m) = s (Multiplicative.ofAdd m) := fun m => by
    show AddMonoidAlgebra.lift k k ℤ s (torusAlgHom k w (tpow m)) = _
    rw [torusAlgHom_tpow]
    exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
  have hgx : g (x i) = 0 := by
    show AddMonoidAlgebra.lift k k ℤ s (torusAlgHom k w (x i)) = _
    rw [torusAlgHom_x, map_zero]
  have hix : pointInv g (x i) = 0 := by
    show g (HopfAlgebra.antipode k (x i : CoordRing k w)) = _
    rw [antipode_x, map_mul, map_neg, hgx, neg_zero, zero_mul]
  rw [pointConjugation, AlgHom.comp_apply, rightShift, AlgHom.comp_apply, AlgHom.comp_apply,
    Bialgebra.comulAlgHom_apply, comul_x]
  simp only [map_add, Algebra.TensorProduct.map_tmul, hix, map_one, AlgEquiv.coe_toAlgHom,
    Algebra.TensorProduct.rid_tmul, AlgHom.id_apply, one_smul, zero_smul, add_zero]
  rw [leftShift, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, comul_x]
  simp [hgx, hg]

omit [IsAlgClosed k] [CharZero k] in
/-- A tangent vector at the unit is determined by its values on `t` and on the coordinates. -/
theorem derivation_ext {ξ η : PointDerivation k (CoordRing k w)}
    (h1 : PointDerivation.toForm k _ ξ (tpow 1) = PointDerivation.toForm k _ η (tpow 1))
    (h : ∀ i, PointDerivation.toForm k _ ξ (x i) = PointDerivation.toForm k _ η (x i)) :
    ξ = η := by
  let L : PointDerivation k (CoordRing k w) → (CoordRing k w →ₐ[k] DualNumber k) := fun ζ =>
    { toFun := fun a => (Coalgebra.counit (R := k) a, PointDerivation.toForm k _ ζ a)
      map_one' := Prod.ext Bialgebra.counit_one (PointDerivation.toForm_one ζ)
      map_mul' := fun a b => TrivSqZeroExt.ext (Bialgebra.counit_mul a b)
        (PointDerivation.toForm_mul ζ a b)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun a b => Prod.ext (map_add _ a b) (map_add _ a b)
      commutes' := fun r => Prod.ext (Bialgebra.counit_algebraMap r) (by
        show PointDerivation.toForm k _ ζ (algebraMap k _ r) = 0
        rw [Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one, smul_zero]) }
  have key : L ξ = L η := algHom_ext (Prod.ext rfl h1) fun i => Prod.ext rfl (h i)
  exact PointDerivation.ext fun a =>
    congrArg (fun f : CoordRing k w →ₐ[k] DualNumber k => (f a).snd) key

/-- The tangent vector along a coordinate of the vector group. -/
def unitTangent (j : Fin n) : PointDerivation k (CoordRing k w) :=
  let N : CoordRing k w →ₐ[k] DualNumber k :=
    lift 1 fun i => if i = j then DualNumber.eps else 0
  PointDerivation.mk (TrivSqZeroExt.sndHom k k ∘ₗ N.toLinearMap) fun a b => by
    have hfst : (TrivSqZeroExt.fstHom k k k).comp N =
        Bialgebra.counitAlgHom k (CoordRing k w) :=
      algHom_ext (by simp [N, counit_tpow]) fun i => by
        simp only [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply, counit_x, N, lift_x]
        split_ifs <;> simp
    have ha : ∀ c, TrivSqZeroExt.fst (N c) = Coalgebra.counit (R := k) c :=
      fun c => AlgHom.congr_fun hfst c
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      TrivSqZeroExt.sndHom_apply, TrivSqZeroExt.snd_mul, ha, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]

omit [IsAlgClosed k] [CharZero k] in
theorem unitTangent_x (j i : Fin n) :
    PointDerivation.toForm k _ (unitTangent (k := k) (w := w) j) (x i) =
      if i = j then 1 else 0 := by
  show TrivSqZeroExt.snd ((lift (w := w) (1 : (DualNumber k)ˣ) fun i =>
    if i = j then DualNumber.eps else 0) (x i)) = _
  rw [lift_x]
  split_ifs <;> simp

omit [IsAlgClosed k] [CharZero k] in
theorem unitTangent_tpow (j : Fin n) :
    PointDerivation.toForm k _ (unitTangent (k := k) (w := w) j) (tpow 1) = 0 := by
  show TrivSqZeroExt.snd ((lift (w := w) (1 : (DualNumber k)ˣ) fun i =>
    if i = j then DualNumber.eps else 0) (tpow 1)) = _
  simp

/-- The weight of a tangent vector. -/
theorem mem_weightSpace_iff {α : ℤ} {ξ : PointDerivation k (CoordRing k w)} :
    ξ ∈ (borelTorus k hw).weightSpace α ↔
      (PointDerivation.toForm k _ ξ (tpow 1) ≠ 0 → 0 = α) ∧
        ∀ i, PointDerivation.toForm k _ ξ (x i) ≠ 0 → w i = α := by
  rw [BorelTorus.mem_weightSpace]
  constructor
  · intro h
    refine ⟨fun hne => BorelTorus.eq_of_forall_character (k := k) fun s => ?_,
      fun i hne => BorelTorus.eq_of_forall_character (k := k) fun s => ?_⟩
    · have := congrArg (fun ζ => PointDerivation.toForm k _ ζ (tpow 1)) (h s)
      simp only [PointDerivation.adjoint_apply, conj_tpow, map_smul, LinearMap.smul_apply,
        smul_eq_mul] at this
      rw [ofAdd_zero, map_one]
      exact mul_right_cancel₀ hne (by rwa [one_mul])
    · have := congrArg (fun ζ => PointDerivation.toForm k _ ζ (x i)) (h s)
      simp only [PointDerivation.adjoint_apply, conj_x, map_smul, LinearMap.smul_apply,
        smul_eq_mul] at this
      exact mul_right_cancel₀ hne this
  · rintro ⟨h0, h⟩ s
    refine derivation_ext ?_ fun i => ?_
    · rw [PointDerivation.adjoint_apply, conj_tpow, map_smul, LinearMap.smul_apply, smul_eq_mul]
      by_cases hne : PointDerivation.toForm k _ ξ (tpow 1) = 0
      · simp [hne]
      · rw [← h0 hne, ofAdd_zero, map_one, one_mul]
    · rw [PointDerivation.adjoint_apply, conj_x, map_smul, map_smul, LinearMap.smul_apply,
        smul_eq_mul, smul_eq_mul]
      by_cases hne : PointDerivation.toForm k _ ξ (x i) = 0
      · simp [hne]
      · rw [h i hne]

/-- The tangent vector along a coordinate has the weight of the coordinate. -/
theorem unitTangent_mem_weightSpace (j : Fin n) :
    unitTangent j ∈ (borelTorus k hw).weightSpace (w j) := by
  refine (mem_weightSpace_iff hw).2 ⟨fun h => absurd (unitTangent_tpow j) h, fun i h => ?_⟩
  rw [unitTangent_x] at h
  split_ifs at h with he
  · rw [he]
  · exact absurd rfl h

/-- Every root is positive, and the roots are the weights. -/
theorem positiveRoots_eq : (borelTorus k hw).positiveRoots = Set.range w := by
  ext α
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨ξ, ⟨hξ, -⟩, hξ0⟩ := (Submodule.ne_bot_iff _).1 h
    by_contra hα
    refine hξ0 (derivation_ext ?_ fun i => ?_)
    · rw [map_zero, LinearMap.zero_apply]
      by_contra hi
      exact h0 (((mem_weightSpace_iff hw).1 hξ).1 hi).symm
    · rw [map_zero, LinearMap.zero_apply]
      by_contra hi
      exact hα ⟨i, ((mem_weightSpace_iff hw).1 hξ).2 i hi⟩
  · rintro ⟨j, rfl⟩
    refine ⟨hw j, (Submodule.ne_bot_iff _).2
      ⟨unitTangent j, ⟨unitTangent_mem_weightSpace hw j, ?_⟩, fun h => ?_⟩⟩
    · refine (borelTorus k hw).mem_borelLie.2 fun a ha => ?_
      rw [show a = 0 from (Submodule.mem_bot (CoordRing k w)).1 ha, map_zero]
    · have := unitTangent_x (k := k) (w := w) j j
      rw [h, map_zero] at this
      simp at this

end HopfAlgebra.SemidirectWeights

end
