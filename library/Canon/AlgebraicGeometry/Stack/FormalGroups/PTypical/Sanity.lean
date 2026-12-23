import Canon.AlgebraicGeometry.Stack.FormalGroups.PTypical
import Canon.RingTheory.FormalGroup.PTypical.Sanity
import Canon.RingTheory.FormalGroup.Lazard.Sanity
import Mathlib.Tactic.LinearCombination

noncomputable section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.PTypicalSanity

open FormalGroup

section Helpers

/-- The formal additive group `B ↦ Nil(B)`. -/
def nilFunctor (A : CommRingCat.{u}) : Under A ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (nilradical B.right)
  map f := AddCommGrpCat.ofHom
    { toFun := fun a ↦ ⟨f.right.hom a, mem_nilradical.mpr ((mem_nilradical.mp a.2).map f.right.hom)⟩
      map_zero' := by ext; simp
      map_add' := fun a b ↦ by ext; simp }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Â¹` with the identity coordinate; its law is `𝔾ₐ`. -/
def additive (A : CommRingCat.{u}) : CoordinatizedFormalGroup A where
  toFunctor := nilFunctor A
  coord _ := Equiv.refl _
  coord_zero _ := rfl
  coord_natural _ _ := rfl
  law := ⟨𝔾ₐ⟩
  coord_add B g h := by
    obtain ⟨a, ha⟩ := g
    obtain ⟨b, hb⟩ := h
    have hs : MvPowerSeries.HasSubst (fun i : Fin 2 ↦
        (MvPowerSeries.C (![a, b] i) : MvPowerSeries Unit B.right)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
        fin_cases i
        · simpa using mem_nilradical.mp ha
        · simpa using mem_nilradical.mp hb
    show a + b = MvPowerSeries.constantCoeff (MvPowerSeries.subst (fun i : Fin 2 ↦
      (MvPowerSeries.C (![a, b] i) : MvPowerSeries Unit B.right)) (MvPowerSeries.map B.hom.hom
        (MvPowerSeries.X 0 + MvPowerSeries.X 1)))
    rw [map_add, MvPowerSeries.map_X, MvPowerSeries.map_X, MvPowerSeries.subst_add hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp

/-- The subgroup `1 + Nil(R)` of `Rˣ`. -/
def oneAddNil (R : Type u) [CommRing R] : Subgroup Rˣ where
  carrier := {v | (v : R) - 1 ∈ nilradical R}
  one_mem' := by simp
  mul_mem' {v w} hv hw := by
    have hv' : (v : R) - 1 ∈ nilradical R := hv
    have hw' : (w : R) - 1 ∈ nilradical R := hw
    have e : ((v * w : Rˣ) : R) - 1 = ((v : R) - 1) * ((w : R) - 1) + ((v : R) - 1) +
        ((w : R) - 1) := by push_cast; ring
    show ((v * w : Rˣ) : R) - 1 ∈ nilradical R
    rw [e]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ hv') hv') hw'
  inv_mem' {v} hv := by
    have hv' : (v : R) - 1 ∈ nilradical R := hv
    have e : ((v⁻¹ : Rˣ) : R) - 1 = -(((v⁻¹ : Rˣ) : R) * ((v : R) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one]; ring
    show ((v⁻¹ : Rˣ) : R) - 1 ∈ nilradical R
    rw [e]
    exact neg_mem (Ideal.mul_mem_left _ _ hv')

/-- The formal multiplicative group `B ↦ 1 + Nil(B) ⊆ Bˣ`. -/
def unitsFunctor (A : CommRingCat.{u}) : Under A ⥤ AddCommGrpCat.{u} where
  obj B := AddCommGrpCat.of (Additive (oneAddNil B.right))
  map {B C} f := AddCommGrpCat.ofHom (MonoidHom.toAdditive
    (((Units.map f.right.hom.toMonoidHom).comp (oneAddNil B.right).subtype).codRestrict
      (oneAddNil C.right) fun v ↦ show f.right.hom ((v : B.rightˣ) : B.right) - 1 ∈ nilradical _
        from mem_nilradical.mpr (by
          simpa using (mem_nilradical.mp
            (show ((v : B.rightˣ) : B.right) - 1 ∈ nilradical B.right from v.2)).map
              f.right.hom)))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The coordinate `u ↦ u - 1` on `1 + Nil(R)`. -/
def unitsCoord (R : Type u) [CommRing R] : Additive (oneAddNil R) ≃ nilradical R where
  toFun v := ⟨(((Additive.toMul v : oneAddNil R) : Rˣ) : R) - 1, (Additive.toMul v).2⟩
  invFun a := Additive.ofMul ⟨(mem_nilradical.mp a.2).isUnit_one_add.unit, by
    show (_ : R) - 1 ∈ nilradical R
    rw [IsUnit.unit_spec]
    simp⟩
  left_inv v := by
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    simp
  right_inv a := by
    apply Subtype.ext
    simp

/-- `𝔾_m` with the coordinate `u - 1`; its law is `𝔾ₘ`. -/
def units (A : CommRingCat.{u}) : CoordinatizedFormalGroup A where
  toFunctor := unitsFunctor A
  coord B := unitsCoord B.right
  coord_zero B := by
    show (((Additive.toMul (0 : Additive (oneAddNil B.right)) : oneAddNil B.right) : B.rightˣ) :
      B.right) - 1 = 0
    simp
  coord_natural {B C} f g := by
    show f.right.hom (((Additive.toMul g : oneAddNil B.right) : B.rightˣ) : B.right) - 1 =
      f.right.hom ((((Additive.toMul g : oneAddNil B.right) : B.rightˣ) : B.right) - 1)
    rw [map_sub, map_one]
  law := ⟨𝔾ₘ⟩
  coord_add B g h := by
    obtain ⟨u, hu⟩ := g
    obtain ⟨v, hv⟩ := h
    have ha := mem_nilradical.mp (show (u : B.right) - 1 ∈ nilradical B.right from hu)
    have hb := mem_nilradical.mp (show (v : B.right) - 1 ∈ nilradical B.right from hv)
    have hs : MvPowerSeries.HasSubst (fun i : Fin 2 ↦
        (MvPowerSeries.C (![(u : B.right) - 1, (v : B.right) - 1] i) :
          MvPowerSeries Unit B.right)) :=
      MvPowerSeries.hasSubst_of_constantCoeff_nilpotent fun i ↦ by
        fin_cases i
        · simpa using ha
        · simpa using hb
    show (u : B.right) * v - 1 = MvPowerSeries.constantCoeff (MvPowerSeries.subst
      (fun i : Fin 2 ↦ (MvPowerSeries.C (![(u : B.right) - 1, (v : B.right) - 1] i) :
        MvPowerSeries Unit B.right)) (MvPowerSeries.map B.hom.hom
          (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)))
    rw [map_add, map_add, map_mul, MvPowerSeries.map_X, MvPowerSeries.map_X,
      MvPowerSeries.subst_add hs, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs,
      MvPowerSeries.subst_X hs, MvPowerSeries.subst_X hs]
    simp only [map_add, map_mul, MvPowerSeries.constantCoeff_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring

/-- The exponent `(1, 1)`: `a₁₁ = b₁`. -/
def a11 : LazardIndex := ⟨Finsupp.single 0 1 + Finsupp.single 1 1, by simp⟩

/-- The exponent `(2, 2)`. -/
def a22 : LazardIndex := ⟨Finsupp.single 0 2 + Finsupp.single 1 2, by simp⟩

/-- A weighted-homogeneous polynomial of nonzero degree vanishes under any evaluation killing
the generators of nonzero weight. -/
theorem eval₂_eq_zero_of_isWeightedHomogeneous {σ k S : Type*} [CommRing k] [CommRing S]
    (f : k →+* S) {c : σ → S} {w : σ → ℤ} (hc : ∀ i, w i ≠ 0 → c i = 0)
    {y : MvPolynomial σ k} {n : ℤ} (hy : y.IsWeightedHomogeneous w n) (hn : n ≠ 0) :
    MvPolynomial.eval₂ f c y = 0 := by
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hwm : Finsupp.weight w m = n := hy (MvPolynomial.mem_support_iff.mp hm)
  obtain ⟨i, hi, hwi⟩ : ∃ i ∈ m.support, w i ≠ 0 := by
    by_contra h
    push Not at h
    apply hn
    rw [← hwm, Finsupp.weight_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun i hi ↦ by rw [h i hi, smul_zero]
  rw [Finset.prod_eq_zero hi (by rw [hc i hwi, zero_pow (Finsupp.mem_support_iff.mp hi)]),
    mul_zero]

/-- The specialisation `u_i ↦ 0`, `t_0 ↦ 1`, `t_i ↦ 0` (`i ≥ 1`). -/
def isoAugmentation (k : Type*) [CommRing k] : PTypicalIsoRing k →+* k :=
  IsLocalization.Away.lift (MvPolynomial.X (.inr 0) : MvPolynomial (ℕ+ ⊕ ℕ) k)
    (g := MvPolynomial.eval₂Hom (RingHom.id k) (Sum.elim 0 fun j ↦ if j = 0 then 1 else 0))
    (by simp)

end Helpers

/-- Instance: the identity coordinate on `Â¹` is `p`-typical for every `p`. -/
theorem isPTypical_additive (A : CommRingCat.{u}) (p : ℕ) : (additive A).IsPTypical p :=
  PTypicalSanity.isPTypical_Ga p

/-- Non-instance: the coordinate `u - 1` on `𝔾_m` over `ℚ` is not `2`-typical. -/
theorem not_isPTypical_units : ¬ (units (CommRingCat.of ℚ)).IsPTypical 2 :=
  PTypicalSanity.not_isPTypical_Gm

/-- Instance: `(Spec ℚ, 𝔾ₐ)` is an object of `M_pfgl`. -/
theorem exists_pTypicalFGLPrestack_rat_Ga (p : ℕ) : ∃ X : PTypicalFGLPrestack.{0} p,
    X.obj = op ⟨CommRingCat.of ℚ, (⟨𝔾ₐ⟩ : FormalGroup.FGL ℚ)⟩ := by
  refine ⟨⟨op ⟨CommRingCat.of ℚ, (⟨𝔾ₐ⟩ : FormalGroup.FGL ℚ)⟩, fun ℓ hℓ _ ↦ ?_,
    PTypicalSanity.isPTypical_Ga p⟩, rfl⟩
  exact (show IsUnit ((ℓ : ℕ) : ℚ) from isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.ne_zero))

/-- Non-instance: `(Spec ℤ, 𝔾ₐ)` is not an object of `M_pfgl` for `p = 2` (`ℤ` is not a
`ℤ_(2)`-algebra). -/
theorem not_exists_pTypicalFGLPrestack_int_Ga : ¬ ∃ X : PTypicalFGLPrestack.{0} 2,
    X.obj = op ⟨CommRingCat.of ℤ, (⟨𝔾ₐ⟩ : FormalGroup.FGL ℤ)⟩ := by
  rintro ⟨⟨_, h, _⟩, rfl⟩
  have h3 := Int.isUnit_iff.mp (show IsUnit ((3 : ℕ) : ℤ) from h 3 Nat.prime_three (by norm_num))
  norm_num at h3

/-- Non-instance: `(Spec ℚ, 𝔾ₘ)` is not an object of `M_pfgl` for `p = 2`. -/
theorem not_exists_pTypicalFGLPrestack_rat_Gm : ¬ ∃ X : PTypicalFGLPrestack.{0} 2,
    X.obj = op ⟨CommRingCat.of ℚ, (⟨𝔾ₘ⟩ : FormalGroup.FGL ℚ)⟩ := by
  rintro ⟨⟨_, _, h⟩, rfl⟩
  exact PTypicalSanity.not_isPTypical_Gm h

/-- Instance: `(Spec ℚ, Â¹, x)` is an object of `M_pcoord`. -/
theorem exists_pTypicalCoordPrestack_rat_additive (p : ℕ) : ∃ X : PTypicalCoordPrestack.{0} p,
    X.obj = op ⟨CommRingCat.of ℚ, additive (CommRingCat.of ℚ)⟩ := by
  refine ⟨⟨op ⟨CommRingCat.of ℚ, additive (CommRingCat.of ℚ)⟩, fun ℓ hℓ _ ↦ ?_,
    isPTypical_additive _ p⟩, rfl⟩
  exact (show IsUnit ((ℓ : ℕ) : ℚ) from isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.ne_zero))

/-- Non-instance: `(Spec ℚ, 𝔾_m, u - 1)` is not an object of `M_pcoord` for `p = 2`. -/
theorem not_exists_pTypicalCoordPrestack_rat_units : ¬ ∃ X : PTypicalCoordPrestack.{0} 2,
    X.obj = op ⟨CommRingCat.of ℚ, units (CommRingCat.of ℚ)⟩ := by
  rintro ⟨⟨_, _, h⟩, rfl⟩
  exact not_isPTypical_units h

/-- `b₁ = a₁₁` has degree `1` in `L`. -/
theorem a11_mem_lazardGrading :
    Ideal.Quotient.mk lazardIdeal (MvPolynomial.X a11) ∈ lazardGrading 1 := by
  have hw : lazardWeight a11 = 1 := by norm_num [lazardWeight, a11]
  exact ⟨MvPolynomial.X a11, (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
    (hw ▸ MvPolynomial.isWeightedHomogeneous_X ℤ lazardWeight a11), rfl⟩

/-- Characterisation: `a₂₂` has degree `2 + 2 - 1 = 3` in `L`. -/
theorem a22_mem_lazardGrading :
    Ideal.Quotient.mk lazardIdeal (MvPolynomial.X a22) ∈ lazardGrading 3 := by
  have hw : lazardWeight a22 = 3 := by norm_num [lazardWeight, a22]
  exact ⟨MvPolynomial.X a22, (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr
    (hw ▸ MvPolynomial.isWeightedHomogeneous_X ℤ lazardWeight a22), rfl⟩

/-- Non-instance: `1 ∈ L` does not have degree `1` (the augmentation `L → ℤ` kills `L_1`). -/
theorem one_notMem_lazardGrading_one : (1 : LazardRing) ∉ lazardGrading 1 := by
  rintro ⟨y, hy, hπ⟩
  have h0 : MvPolynomial.eval₂ (RingHom.id ℤ) 0 y = 0 :=
    eval₂_eq_zero_of_isWeightedHomogeneous _ (fun _ _ ↦ rfl)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp hy) one_ne_zero
  have h1 := congrArg augmentation hπ
  rw [map_one] at h1
  exact one_ne_zero (h1.symm.trans h0)

/-- `λ = 2` sends `𝔾ₘ` over `ℚ` to `2⁻¹((2x) + (2y) + (2x)(2y)) = x + y + 2xy` (the opposite
convention `λF(λ⁻¹x, λ⁻¹y)` would give `x + y + xy/2`). -/
theorem rescale_two_Gm :
    (FGL.rescale (Units.mk0 (2 : ℚ) two_ne_zero) ⟨𝔾ₘ⟩).toFormalGroup.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.C (2 : ℚ) * MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  have key : ∀ (c : ℚ), c = 1 / 2 → ∀ (hf : (PowerSeries.C c * PowerSeries.X).constantCoeff = 0)
      (hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.C c * PowerSeries.X))),
      (FGL.transport { toFormalGroup := 𝔾ₘ } _ hf hu).toFormalGroup.toPowerSeries =
        MvPowerSeries.X 0 + MvPowerSeries.X 1 +
          MvPowerSeries.C (2 : ℚ) * MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
    rintro c rfl hf hu
    have hg : PowerSeries.substInvOfIsUnit (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) hu =
        PowerSeries.C (2 : ℚ) * PowerSeries.X := by
      have hg' := PowerSeries.HasSubst.substInvOfIsUnit
        (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) hu
      have h := PowerSeries.subst_substInvOfIsUnit_right _ hf hu
      rw [PowerSeries.subst_mul hg', PowerSeries.subst_C, PowerSeries.subst_X hg'] at h
      calc PowerSeries.substInvOfIsUnit _ hu
          = MvPowerSeries.C (2 : ℚ) * (MvPowerSeries.C (1 / 2) *
              PowerSeries.substInvOfIsUnit (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) hu) := by
            rw [← mul_assoc, ← map_mul]; norm_num
        _ = PowerSeries.C (2 : ℚ) * PowerSeries.X :=
            (congrArg (MvPowerSeries.C (2 : ℚ) * ·) h).trans rfl
    have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
        (MvPowerSeries.C (2 : ℚ) * MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
    have hout (P : MvPowerSeries (Fin 2) ℚ) (hP : P.constantCoeff = 0) :
        PowerSeries.subst P (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) =
          MvPowerSeries.C (1 / 2) * P := by
      rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hP),
        PowerSeries.subst_C, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hP)]
    show PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
      (MvPowerSeries.X i : MvPowerSeries (Fin 2) ℚ) (PowerSeries.substInvOfIsUnit _ hu))
        (𝔾ₘ (R := ℚ)).toPowerSeries) (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X) = _
    rw [hg]
    simp_rw [PowerSeries.subst_mul (PowerSeries.HasSubst.X _), PowerSeries.subst_C,
      PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
    rw [hout _ (MvPowerSeries.constantCoeff_subst_eq_zero hv (fun i ↦ by simp)
      (𝔾ₘ (R := ℚ)).zero_constantCoeff), 𝔾ₘ_toPowerSeries, MvPowerSeries.subst_add hv,
      MvPowerSeries.subst_add hv, MvPowerSeries.subst_mul hv, MvPowerSeries.subst_X hv,
      MvPowerSeries.subst_X hv]
    have h2 : (MvPowerSeries.C (1 / 2 : ℚ) : MvPowerSeries (Fin 2) ℚ) * MvPowerSeries.C 2 = 1 := by
      rw [← map_mul]; norm_num
    linear_combination (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
      MvPowerSeries.C (2 : ℚ) * MvPowerSeries.X 0 * MvPowerSeries.X 1) * h2
  exact key _ (by simp) _ _

/-- `u₁` has degree `p - 1` in `V`. -/
theorem u_one_mem_pTypicalGrading (p : ℕ) (k : Type*) [CommRing k] :
    (MvPolynomial.X 1 : MvPolynomial ℕ+ k) ∈ pTypicalGrading p k ((p : ℤ) - 1) := by
  refine (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mpr ?_
  simpa only [PNat.one_coe, pow_one] using MvPolynomial.isWeightedHomogeneous_X k
    (fun i : ℕ+ ↦ (p : ℤ) ^ (i : ℕ) - 1) 1

/-- Characterisation: `u₂` has degree `p² - 1` in `V`. -/
theorem u_two_mem_pTypicalGrading (p : ℕ) (k : Type*) [CommRing k] :
    (MvPolynomial.X 2 : MvPolynomial ℕ+ k) ∈ pTypicalGrading p k ((p : ℤ) ^ 2 - 1) :=
  MvPolynomial.isWeightedHomogeneous_X k (fun i : ℕ+ ↦ (p : ℤ) ^ (i : ℕ) - 1) 2

/-- Non-instance: `u₁` does not have degree `0` in `V = ℤ[u₁, u₂, …]` when `p ≥ 2`. -/
theorem X_one_notMem_pTypicalGrading_zero (p : ℕ) (hp : 2 ≤ p) :
    (MvPolynomial.X 1 : MvPolynomial ℕ+ ℤ) ∉ pTypicalGrading p ℤ 0 := fun h ↦ by
  have h1 := (MvPolynomial.isWeightedHomogeneous_X ℤ
    (fun i : ℕ+ ↦ (p : ℤ) ^ (i : ℕ) - 1) 1).inj_right (MvPolynomial.X_ne_zero 1) h
  simp only [PNat.one_coe, pow_one] at h1
  omega

/-- `t₀` (a unit, the linear coefficient) has degree `0`. -/
theorem t_zero_mem_pTypicalIsoGrading (p : ℕ) (k : Type*) [CommRing k] :
    algebraMap (MvPolynomial (ℕ+ ⊕ ℕ) k) (PTypicalIsoRing k) (MvPolynomial.X (Sum.inr 0)) ∈
      pTypicalIsoGrading p k 0 := by
  refine ⟨MvPolynomial.X (Sum.inl (Sum.inr 0)), ?_, by simp⟩
  simpa using MvPolynomial.isWeightedHomogeneous_X k (Sum.elim (Sum.elim
    (fun i : ℕ+ ↦ (p : ℤ) ^ (i : ℕ) - 1) fun i : ℕ ↦ (p : ℤ) ^ i - 1) fun _ : Unit ↦ 0)
    (Sum.inl (Sum.inr 0))

/-- Characterisation: `t₁` has degree `p - 1`. -/
theorem t_one_mem_pTypicalIsoGrading (p : ℕ) (k : Type*) [CommRing k] :
    algebraMap (MvPolynomial (ℕ+ ⊕ ℕ) k) (PTypicalIsoRing k) (MvPolynomial.X (Sum.inr 1)) ∈
      pTypicalIsoGrading p k ((p : ℤ) - 1) := by
  refine ⟨MvPolynomial.X (Sum.inl (Sum.inr 1)), ?_, by simp⟩
  simpa using MvPolynomial.isWeightedHomogeneous_X k (Sum.elim (Sum.elim
    (fun i : ℕ+ ↦ (p : ℤ) ^ (i : ℕ) - 1) fun i : ℕ ↦ (p : ℤ) ^ i - 1) fun _ : Unit ↦ 0)
    (Sum.inl (Sum.inr 1))

/-- Non-instance: `1 ∈ V[t₀^{±1}, t₁, …]` does not have degree `1` (over a nontrivial `k`; the
specialisation `uᵢ, tᵢ ↦ 0` (`i ≥ 1`), `t₀ ↦ 1` kills degree `1`). -/
theorem one_notMem_pTypicalIsoGrading_one (p : ℕ) (k : Type*) [CommRing k] [Nontrivial k] :
    (1 : PTypicalIsoRing k) ∉ pTypicalIsoGrading p k 1 := by
  rintro ⟨y, hy, hπ⟩
  have h1 := congrArg (isoAugmentation k) hπ
  change isoAugmentation k (MvPolynomial.eval₂ _ _ y) = _ at h1
  rw [MvPolynomial.eval₂_comp_left, map_one] at h1
  refine one_ne_zero (h1.symm.trans (eval₂_eq_zero_of_isWeightedHomogeneous _ ?_
    ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).mp hy) one_ne_zero))
  rintro ((i | j) | _) hw
  · simp [isoAugmentation, IsLocalization.Away.lift_eq]
  · have hj : j ≠ 0 := by rintro rfl; simp at hw
    simp [isoAugmentation, IsLocalization.Away.lift_eq, hj]
  · simp at hw

/-- `a₀` (the linear coefficient of the universal isomorphism) has degree `0` in `W`. -/
theorem a_zero_mem_lazardIsoGrading :
    algebraMap (MvPolynomial ℕ LazardRing) LazardIsoRing (MvPolynomial.X 0) ∈
      lazardIsoGrading 0 := by
  refine ⟨MvPolynomial.X (Sum.inr (Sum.inl 0)), ?_, by simp⟩
  simpa using MvPolynomial.isWeightedHomogeneous_X ℤ
    (Sum.elim lazardWeight (Sum.elim (fun i : ℕ ↦ (i : ℤ)) fun _ : Unit ↦ 0)) (Sum.inr (Sum.inl 0))

/-- Characterisation: `a₂` has degree `2` in `W`. -/
theorem a_two_mem_lazardIsoGrading :
    algebraMap (MvPolynomial ℕ LazardRing) LazardIsoRing (MvPolynomial.X 2) ∈
      lazardIsoGrading 2 := by
  refine ⟨MvPolynomial.X (Sum.inr (Sum.inl 2)), ?_, by simp⟩
  simpa using MvPolynomial.isWeightedHomogeneous_X ℤ
    (Sum.elim lazardWeight (Sum.elim (fun i : ℕ ↦ (i : ℤ)) fun _ : Unit ↦ 0)) (Sum.inr (Sum.inl 2))

/-- Characterisation: `λ ∈ Rˣ` acts on an isomorphism `φ` by `(λφ)(x) = λ⁻¹φ(λx)`. -/
theorem rescaleFunctor_map_hom {R : Type*} [CommRing R] (u : Rˣ) {F G : FGL R} (φ : F ⟶ G) :
    ((FGL.rescaleFunctor u).map φ).hom =
      PowerSeries.C (↑u⁻¹ : R) * φ.hom.subst (PowerSeries.C (u : R) * PowerSeries.X) := by
  have hcomp {X Y Z : FGL R} (e : X ⟶ Y) (e' : Y ⟶ Z) : (e ≫ e').hom = e'.hom.subst e.hom := rfl
  have hG : (FGL.rescaleIso u G).hom = PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X := rfl
  have hX : PowerSeries.HasSubst (PowerSeries.C (u : R) * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hinv : (inv (FGL.rescaleIso u F)).hom = PowerSeries.C (u : R) * PowerSeries.X := by
    rw [← Groupoid.inv_eq_inv]
    have hF : (Groupoid.inv (FGL.rescaleIso u F)).hom = PowerSeries.substInvOfIsUnit
        (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) (by simp) := rfl
    rw [hF]
    have hg' := PowerSeries.HasSubst.substInvOfIsUnit
      (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) (by simp)
    have h := PowerSeries.subst_substInvOfIsUnit_right
      (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) (by simp) (by simp)
    rw [PowerSeries.subst_mul hg', PowerSeries.subst_C, PowerSeries.subst_X hg'] at h
    calc PowerSeries.substInvOfIsUnit _ _
        = MvPowerSeries.C (u : R) * (MvPowerSeries.C (↑u⁻¹ : R) *
            PowerSeries.substInvOfIsUnit (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) _) := by
          rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
      _ = PowerSeries.C (u : R) * PowerSeries.X :=
          (congrArg (MvPowerSeries.C (u : R) * ·) h).trans rfl
  have hφ : PowerSeries.HasSubst φ.hom :=
    PowerSeries.HasSubst.of_constantCoeff_zero' φ.constantCoeff_hom
  change (inv (FGL.rescaleIso u F) ≫ φ ≫ FGL.rescaleIso u G).hom = _
  rw [hcomp, hcomp, hinv, hG, PowerSeries.subst_mul hφ, PowerSeries.subst_C,
    PowerSeries.subst_X hφ, PowerSeries.subst_mul hX]
  exact congrArg (· * _) (PowerSeries.subst_C _)

/-- Over `ℚ`, `λ = 2` sends the coordinate change `x + x² : 𝔾ₐ → (𝔾ₐ transported)` to
`2⁻¹((2x) + (2x)²) = x + 2x²`. -/
theorem rescaleFunctor_two_map_transportIso_Ga :
    ((FGL.rescaleFunctor (Units.mk0 (2 : ℚ) two_ne_zero)).map
      ((⟨𝔾ₐ⟩ : FGL ℚ).transportIso (PowerSeries.X + PowerSeries.X ^ 2) (by simp)
        (by simp))).hom =
      PowerSeries.X + PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 2 := by
  have hX : PowerSeries.HasSubst (PowerSeries.C (2 : ℚ) * PowerSeries.X) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hφ : ((⟨𝔾ₐ⟩ : FGL ℚ).transportIso (PowerSeries.X + PowerSeries.X ^ 2) (by simp)
      (by simp)).hom = PowerSeries.X + PowerSeries.X ^ 2 := rfl
  rw [rescaleFunctor_map_hom, hφ]
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [PowerSeries.subst_add hX, PowerSeries.subst_pow hX, PowerSeries.subst_X hX]
  have h2 : PowerSeries.C (2⁻¹ : ℚ) * PowerSeries.C 2 = 1 := by rw [← map_mul]; norm_num
  linear_combination (PowerSeries.X + PowerSeries.C (2 : ℚ) * PowerSeries.X ^ 2) * h2

end AlgebraicGeometry.PTypicalSanity
