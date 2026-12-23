import Canon.AlgebraicTopology.ComplexOriented.FormalGroupLaw
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

namespace FormalGroup.Sanity

open FormalGroup CategoryTheory LaurentPolynomial

variable {R : Type*} [CommRing R]

/-- The compositional inverse of `u⁻¹ x` is `u x`. -/
theorem substInv_linear (u : Rˣ)
    (hf : (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X).constantCoeff = 0)
    (hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X))) :
    PowerSeries.substInvOfIsUnit (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) hu =
      PowerSeries.C (u : R) * PowerSeries.X := by
  have hg' := PowerSeries.HasSubst.substInvOfIsUnit (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) hu
  have h := PowerSeries.subst_substInvOfIsUnit_right _ hf hu
  rw [PowerSeries.subst_mul hg', PowerSeries.subst_C, PowerSeries.subst_X hg'] at h
  calc PowerSeries.substInvOfIsUnit _ hu
      = MvPowerSeries.C (u : R) * (MvPowerSeries.C (↑u⁻¹ : R) *
          PowerSeries.substInvOfIsUnit (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) hu) := by
        rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    _ = PowerSeries.C (u : R) * PowerSeries.X :=
        (congrArg (MvPowerSeries.C (u : R) * ·) h).trans rfl

/-- The series of the twist is `u⁻¹ F(u x, u y)`. -/
theorem periodicityTwist_toPowerSeries (F : FGL R) (u : Rˣ) :
    (F.periodicityTwist u).toFormalGroup.toPowerSeries = MvPowerSeries.C (↑u⁻¹ : R) *
      MvPowerSeries.rescale (fun _ ↦ (u : R)) F.toFormalGroup.toPowerSeries := by
  have hf : (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X).constantCoeff = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X)) := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]; exact u⁻¹.isUnit
  have hv : MvPowerSeries.HasSubst fun i : Fin 2 ↦
      (MvPowerSeries.C (u : R) * MvPowerSeries.X i : MvPowerSeries (Fin 2) R) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i ↦ by simp
  have hout (P : MvPowerSeries (Fin 2) R) (hP : P.constantCoeff = 0) :
      PowerSeries.subst P (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) =
        MvPowerSeries.C (↑u⁻¹ : R) * P := by
    rw [PowerSeries.subst_mul (PowerSeries.HasSubst.of_constantCoeff_zero hP),
      PowerSeries.subst_C, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hP)]
  show PowerSeries.subst (MvPowerSeries.subst (fun i ↦ PowerSeries.subst
    (MvPowerSeries.X i : MvPowerSeries (Fin 2) R) (PowerSeries.substInvOfIsUnit _ hu))
      F.toFormalGroup.toPowerSeries) (PowerSeries.C (↑u⁻¹ : R) * PowerSeries.X) = _
  rw [substInv_linear u hf hu]
  simp_rw [PowerSeries.subst_mul (PowerSeries.HasSubst.X _), PowerSeries.subst_C,
    PowerSeries.subst_X (PowerSeries.HasSubst.X _)]
  rw [hout _ (MvPowerSeries.constantCoeff_subst_eq_zero hv (fun i ↦ by simp)
    F.toFormalGroup.zero_constantCoeff), MvPowerSeries.rescale_eq_subst,
    show (fun _ : Fin 2 ↦ (u : R)) • (MvPowerSeries.X : Fin 2 → MvPowerSeries (Fin 2) R) =
      fun i ↦ MvPowerSeries.C (u : R) * MvPowerSeries.X i from
      funext fun i ↦ by rw [Pi.smul_apply', MvPowerSeries.smul_eq_C_mul]]

/-- Characterisation (Hopkins–Miller notes §6.2): if `F = Σ a_{ij} x^i y^j` then the twist is
`Σ a_{ij} u^{i+j-1} x^i y^j`, i.e. its `x^i y^j` coefficient is `u⁻¹ u^{i+j} a_{ij}`. -/
theorem coeff_periodicityTwist (F : FGL R) (u : Rˣ) (n : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff n (F.periodicityTwist u).toFormalGroup.toPowerSeries =
      ↑u⁻¹ * (u : R) ^ (n 0 + n 1) * MvPowerSeries.coeff n F.toFormalGroup.toPowerSeries := by
  rw [periodicityTwist_toPowerSeries, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_rescale]
  simp only [Finsupp.prod_pow, Fin.prod_univ_two]
  ring

/-- Degenerate case: twisting by `u = 1` does not change the law. -/
theorem periodicityTwist_one (F : FGL R) :
    (F.periodicityTwist 1).toFormalGroup = F.toFormalGroup :=
  FormalGroup.ext (MvPowerSeries.ext fun n ↦ by rw [coeff_periodicityTwist]; simp)

/-- The twist of the multiplicative law `x + y + xy` by `u` is `x + y + u xy`. -/
theorem periodicityTwist_Gm (u : Rˣ) :
    (FGL.periodicityTwist { toFormalGroup := 𝔾ₘ } u).toFormalGroup.toPowerSeries =
      MvPowerSeries.X 0 + MvPowerSeries.X 1 +
        MvPowerSeries.C (u : R) * MvPowerSeries.X 0 * MvPowerSeries.X 1 := by
  rw [periodicityTwist_toPowerSeries, 𝔾ₘ_toPowerSeries, MvPowerSeries.rescale_eq_subst]
  have h := MvPowerSeries.HasSubst.smul_X (fun _ : Fin 2 ↦ (u : R))
  rw [MvPowerSeries.subst_add h, MvPowerSeries.subst_add h, MvPowerSeries.subst_mul h,
    MvPowerSeries.subst_X h, MvPowerSeries.subst_X h]
  simp only [Pi.smul_apply', MvPowerSeries.smul_eq_C_mul]
  have h1 :
      (MvPowerSeries.C (↑u⁻¹ : R) : MvPowerSeries (Fin 2) R) * MvPowerSeries.C (u : R) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  linear_combination (MvPowerSeries.X 0 + MvPowerSeries.X 1 +
    MvPowerSeries.C (u : R) * MvPowerSeries.X 0 * MvPowerSeries.X 1) * h1

section Graded

variable {σ : Type*} [SetLike σ R] [AddSubmonoidClass σ R] (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- Characterisation (Hopkins–Miller notes §6.2): the twist of a degree-0 law by a unit of
degree 2 is a degree `-2` law. -/
theorem isDegreeNegTwo_periodicityTwist (F : FGL R) (hF : F.IsDegreeZero 𝒜) (u : Rˣ)
    (hu : (u : R) ∈ 𝒜 2) : (F.periodicityTwist u).IsDegreeNegTwo 𝒜 := by
  intro n
  rw [coeff_periodicityTwist]
  rcases Nat.eq_zero_or_pos (n 0 + n 1) with h | h
  · have hn : n = 0 := Finsupp.ext fun i ↦ by fin_cases i <;> simp <;> omega
    have hc : MvPowerSeries.coeff n F.toFormalGroup.toPowerSeries = 0 := by
      rw [hn, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, F.toFormalGroup.zero_constantCoeff]
    rw [hc, mul_zero]
    exact zero_mem _
  · obtain ⟨m, hm⟩ : ∃ m, n 0 + n 1 = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h).symm⟩
    have hmem := SetLike.mul_mem_graded (SetLike.pow_mem_graded m hu) (hF n)
    have hidx : (m • (2 : ℤ) + 0) = 2 * (((m + 1 : ℕ) : ℤ) - 1) := by
      rw [nsmul_eq_mul, _root_.add_zero]; push_cast; ring
    rw [hidx] at hmem
    rw [hm, pow_succ, mul_comm ((u : R) ^ m) (u : R), ← mul_assoc, Units.inv_mul, one_mul]
    exact hmem

/-- Degenerate case: the additive law `x + y` is of degree `-2` for every grading (its only
nonzero coefficients are the linear ones, `1 ∈ R_0`). -/
theorem isDegreeNegTwo_Ga : FGL.IsDegreeNegTwo 𝒜 ({ toFormalGroup := 𝔾ₐ } : FGL R) := by
  intro n
  show MvPowerSeries.coeff n (𝔾ₐ (R := R)).toPowerSeries ∈ _
  rw [𝔾ₐ_toPowerSeries, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  refine add_mem ?_ ?_ <;> split_ifs with h
  · subst h; simpa using SetLike.one_mem_graded 𝒜
  · exact zero_mem _
  · subst h; simpa using SetLike.one_mem_graded 𝒜
  · exact zero_mem _

/-- Degenerate case: the additive law `x + y` is of degree `0` for every grading. -/
theorem isDegreeZero_Ga : FGL.IsDegreeZero 𝒜 ({ toFormalGroup := 𝔾ₐ } : FGL R) := by
  intro n
  show MvPowerSeries.coeff n (𝔾ₐ (R := R)).toPowerSeries ∈ _
  rw [𝔾ₐ_toPowerSeries, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X]
  refine add_mem ?_ ?_ <;> split_ifs
  · exact SetLike.one_mem_graded 𝒜
  · exact zero_mem _
  · exact SetLike.one_mem_graded 𝒜
  · exact zero_mem _

/-- Degenerate case: over the zero ring every formal group law is of degree `-2`. -/
theorem isDegreeNegTwo_of_subsingleton [Subsingleton R] (F : FGL R) : F.IsDegreeNegTwo 𝒜 :=
  fun n ↦ Subsingleton.elim (0 : R) (MvPowerSeries.coeff n F.toFormalGroup.toPowerSeries) ▸
    zero_mem _

/-- Degenerate case: over the zero ring every formal group law is of degree `0`. -/
theorem isDegreeZero_of_subsingleton [Subsingleton R] (F : FGL R) : F.IsDegreeZero 𝒜 :=
  fun n ↦ Subsingleton.elim (0 : R) (MvPowerSeries.coeff n F.toFormalGroup.toPowerSeries) ▸
    zero_mem _

end Graded

/-- `ℤ[T, T⁻¹]` graded with `T` in degree 2 (the coefficients of complex K-theory). -/
abbrev bottGrading : ℤ → Submodule ℤ (LaurentPolynomial ℤ) :=
  AddMonoidAlgebra.gradeBy ℤ (AddMonoidHom.mulLeft (2 : ℤ))

/-- The Bott unit `T ∈ ℤ[T, T⁻¹]`. -/
def bottUnit : (LaurentPolynomial ℤ)ˣ := (isUnit_T 1).unit

theorem bottUnit_coe : (bottUnit : LaurentPolynomial ℤ) = T 1 := IsUnit.unit_spec _

theorem T_one_mem : (T 1 : LaurentPolynomial ℤ) ∈ bottGrading 2 :=
  AddMonoidAlgebra.single_mem_gradeBy _ (1 : ℤ) (1 : ℤ)

theorem single_not_mem (m i : ℤ) (hi : i ≠ 2 * m) :
    (AddMonoidAlgebra.single m 1 : LaurentPolynomial ℤ) ∉ bottGrading i := by
  intro h
  have := h m (by simp)
  exact hi this.symm

theorem coeff_Gm_XY :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (𝔾ₘ (R := R)).toPowerSeries = 1 := by
  simp [MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial]

theorem XY_index :
    ((Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 +
      (Finsupp.single 0 1 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1) = 2 := by
  simp

/-- Agreement: `x + y + xy` (coefficients in `ℤ`) is a degree-0 law over `ℤ[T, T⁻¹]`. -/
theorem isDegreeZero_Gm :
    FGL.IsDegreeZero bottGrading ({ toFormalGroup := 𝔾ₘ } : FGL (LaurentPolynomial ℤ)) := by
  intro n
  have h : (𝔾ₘ (R := LaurentPolynomial ℤ)).toPowerSeries =
      MvPowerSeries.map (Int.castRingHom _) (𝔾ₘ (R := ℤ)).toPowerSeries := by simp
  show MvPowerSeries.coeff n (𝔾ₘ (R := LaurentPolynomial ℤ)).toPowerSeries ∈ _
  rw [h, MvPowerSeries.coeff_map]
  exact SetLike.intCast_mem_graded _ _

/-- Non-instance: `x + y + xy` is not of degree `-2` over `ℤ[T, T⁻¹]` (`xy` has coefficient `1`
in degree 0, not 2). -/
theorem not_isDegreeNegTwo_Gm :
    ¬ FGL.IsDegreeNegTwo bottGrading ({ toFormalGroup := 𝔾ₘ } : FGL (LaurentPolynomial ℤ)) := by
  intro h
  have := h (Finsupp.single 0 1 + Finsupp.single 1 1)
  rw [show MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (({ toFormalGroup := 𝔾ₘ } : FGL (LaurentPolynomial ℤ))).toFormalGroup.toPowerSeries = 1
    from coeff_Gm_XY] at this
  exact single_not_mem 0 _ (by rw [XY_index]; norm_num) this

/-- The `xy` coefficient of `x + y + Txy` is `T`. -/
theorem coeff_twist_Gm_XY :
    MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (FGL.periodicityTwist ({ toFormalGroup := 𝔾ₘ } : FGL (LaurentPolynomial ℤ))
        bottUnit).toFormalGroup.toPowerSeries = T 1 := by
  rw [coeff_periodicityTwist, XY_index]
  rw [show MvPowerSeries.coeff (Finsupp.single 0 1 + Finsupp.single 1 1)
      (({ toFormalGroup := 𝔾ₘ } : FGL (LaurentPolynomial ℤ))).toFormalGroup.toPowerSeries = 1
    from coeff_Gm_XY, mul_one, pow_two, ← mul_assoc, Units.inv_mul, one_mul, bottUnit_coe]

/-- Test (complex K-theory, Hopkins–Miller notes §6.2): the twist `x + y + Txy` of the
multiplicative law by the Bott unit `T ∈ ℤ[T, T⁻¹]` of degree 2 is a degree `-2` law. -/
theorem isDegreeNegTwo_twist_Gm :
    (FGL.periodicityTwist ({ toFormalGroup := 𝔾ₘ } : FGL (LaurentPolynomial ℤ))
      bottUnit).IsDegreeNegTwo bottGrading :=
  isDegreeNegTwo_periodicityTwist bottGrading _ isDegreeZero_Gm _ (bottUnit_coe ▸ T_one_mem)

/-- Non-instance: `x + y + Txy` over `ℤ[T, T⁻¹]` is not of degree 0 (`T` has degree 2). -/
theorem not_isDegreeZero_twist_Gm :
    ¬ (FGL.periodicityTwist ({ toFormalGroup := 𝔾ₘ } : FGL (LaurentPolynomial ℤ))
      bottUnit).IsDegreeZero bottGrading := by
  intro h
  have := h (Finsupp.single 0 1 + Finsupp.single 1 1)
  rw [coeff_twist_Gm_XY] at this
  exact single_not_mem 1 0 (by norm_num) this

/-- Characterisation (Hopkins–Miller notes p. 12): `ḡ(x) = u_G⁻¹ g(u_F x)` for every
homomorphism `g`, i.e. the `x^k` coefficient of `ḡ` is `u_G⁻¹ u_F^k b_k` where `b_k` is that of
`g`. -/
theorem coeff_periodicityTwistHom {F G : FGL R} (g : F.toFormalGroup.Hom G.toFormalGroup)
    (uF uG : Rˣ) (k : ℕ) :
    PowerSeries.coeff k (FGL.periodicityTwistHom g uF uG).toPowerSeries =
      ↑uG⁻¹ * (uF : R) ^ k * PowerSeries.coeff k g.toPowerSeries := by
  have hf : (PowerSeries.C (↑uF⁻¹ : R) * PowerSeries.X).constantCoeff = 0 := by
    rw [map_mul, PowerSeries.constantCoeff_X, mul_zero]
  have hu : IsUnit (PowerSeries.coeff 1 (PowerSeries.C (↑uF⁻¹ : R) * PowerSeries.X)) := by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]; exact uF⁻¹.isUnit
  have hgs := PowerSeries.HasSubst.of_constantCoeff_zero' g.constantCoeff_eq_zero
  have hin : PowerSeries.subst g.toPowerSeries (PowerSeries.C (↑uG⁻¹ : R) * PowerSeries.X) =
      PowerSeries.C (↑uG⁻¹ : R) * g.toPowerSeries := by
    rw [PowerSeries.subst_mul hgs, PowerSeries.subst_C, PowerSeries.subst_X hgs]; rfl
  show PowerSeries.coeff k (PowerSeries.subst
    (PowerSeries.substInvOfIsUnit (PowerSeries.C (↑uF⁻¹ : R) * PowerSeries.X) hu)
    (PowerSeries.subst g.toPowerSeries (PowerSeries.C (↑uG⁻¹ : R) * PowerSeries.X))) = _
  rw [substInv_linear uF hf hu, hin, ← PowerSeries.smul_eq_C_mul PowerSeries.X,
    ← PowerSeries.rescale_eq_subst, PowerSeries.coeff_rescale, PowerSeries.coeff_C_mul]
  ring

/-- Test (Hopkins–Miller notes p. 12): `ḡ'(0) = u_G⁻¹ u_F g'(0)` for every homomorphism `g`. -/
theorem coeff_one_periodicityTwistHom {F G : FGL R} (g : F.toFormalGroup.Hom G.toFormalGroup)
    (uF uG : Rˣ) :
    PowerSeries.coeff 1 (FGL.periodicityTwistHom g uF uG).toPowerSeries =
      ↑uG⁻¹ * uF * PowerSeries.coeff 1 g.toPowerSeries := by
  rw [coeff_periodicityTwistHom, pow_one]

/-- The zero homomorphism `g(x) = 0 : F → G`, not an isomorphism unless `R = 0`. -/
def zeroHom (F G : FormalGroup R) : F.Hom G where
  toPowerSeries := 0
  constantCoeff_eq_zero := map_zero _
  map_add := by
    have h0 (P : MvPowerSeries (Fin 2) R) (hP : P.constantCoeff = 0) :
        (0 : PowerSeries R).subst P = 0 := by
      rw [← PowerSeries.coe_substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero hP), map_zero]
    rw [h0 _ F.zero_constantCoeff]
    simp_rw [h0 _ (MvPowerSeries.constantCoeff_X _)]
    exact (MvPowerSeries.subst_zero_of_constantCoeff_zero G.zero_constantCoeff).symm

/-- Non-isomorphism case: the zero homomorphism `F → G` twists to the zero homomorphism
`F̄ → Ḡ`. -/
theorem periodicityTwistHom_zero (F G : FGL R) (uF uG : Rˣ) :
    FGL.periodicityTwistHom (zeroHom F.toFormalGroup G.toFormalGroup) uF uG =
      zeroHom _ _ :=
  Hom.ext (PowerSeries.ext fun k ↦ by
    rw [coeff_periodicityTwistHom]
    simp [zeroHom])

/-- Agreement: on an isomorphism `g : F ⟶ G` of `fgl(R)` the groupoid twist has the series of
the twist of `g` as a homomorphism. -/
theorem periodicityTwistMap_hom {F G : FGL R} (g : F ⟶ G) (uF uG : Rˣ) :
    Iso.hom (FGL.periodicityTwistMap g uF uG) = (FGL.periodicityTwistHom
      ⟨Iso.hom g, Iso.constantCoeff_hom g, Iso.map_hom g⟩ uF uG).toPowerSeries :=
  rfl

/-- Characterisation (Hopkins–Miller notes p. 12), groupoid case: the `x^k` coefficient of the
twist of an isomorphism `g` is `u_G⁻¹ u_F^k b_k` where `b_k` is that of `g`. -/
theorem coeff_periodicityTwistMap {F G : FGL R} (g : F ⟶ G) (uF uG : Rˣ) (k : ℕ) :
    PowerSeries.coeff k (Iso.hom (FGL.periodicityTwistMap g uF uG)) =
      ↑uG⁻¹ * (uF : R) ^ k * PowerSeries.coeff k (Iso.hom g) := by
  rw [periodicityTwistMap_hom, coeff_periodicityTwistHom]

/-- Test (Hopkins–Miller notes p. 12), groupoid case: `ḡ'(0) = u_G⁻¹ u_F g'(0)`. -/
theorem coeff_one_periodicityTwistMap {F G : FGL R} (g : F ⟶ G) (uF uG : Rˣ) :
    PowerSeries.coeff 1 (Iso.hom (FGL.periodicityTwistMap g uF uG)) =
      ↑uG⁻¹ * uF * PowerSeries.coeff 1 (Iso.hom g) := by
  rw [coeff_periodicityTwistMap, pow_one]

/-- Degenerate case: the identity of `F`, twisted by the same unit on both sides, is the
identity series `x`. -/
theorem periodicityTwistMap_id (F : FGL R) (u : Rˣ) :
    Iso.hom (FGL.periodicityTwistMap (𝟙 F) u u) = PowerSeries.X := by
  ext k
  rw [coeff_periodicityTwistMap]
  show _ * _ * PowerSeries.coeff k PowerSeries.X = _
  rw [PowerSeries.coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

end FormalGroup.Sanity
