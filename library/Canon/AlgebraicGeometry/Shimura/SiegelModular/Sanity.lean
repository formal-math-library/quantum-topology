import Canon.AlgebraicGeometry.Shimura.SiegelModular
import Canon.AlgebraicGeometry.AbelianVariety.ComplexTorus
import Canon.AlgebraicGeometry.EllipticCurve.TateModule
import Canon.Analysis.SpecialFunctions.Elliptic.Weierstrass

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct MonObj
open LinearMap (GeneralLinearGroup BilinForm)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace RiemannForm

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [FiniteDimensional ℂ V] in
lemma I_smul_id_apply (u : V) :
    ((Complex.I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ) u = Complex.I • u := by
  simp

omit [FiniteDimensional ℂ V] in
lemma I_smul_id_mul_self :
    ((Complex.I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ) *
      ((Complex.I • LinearMap.id : V →ₗ[ℂ] V).restrictScalars ℝ) = -1 :=
  LinearMap.ext fun v => by simp [Module.End.mul_apply, smul_smul]

/-- Agreement: a complex torus `X` with a full lattice is polarizable in the sense of
`ComplexTorus.IsPolarizable` (Milne AV's sign `E(iu, u) > 0`) iff it has a `RiemannForm`
(Milne's Shimura sign `E(u, iu) > 0`), through `E ↦ -E`. -/
theorem nonempty_iff_isPolarizable (X : ComplexTorus) [DiscreteTopology X.L]
    [IsZLattice ℝ X.L] : Nonempty (RiemannForm X.L) ↔ X.IsPolarizable := by
  constructor
  · rintro ⟨F⟩
    refine ⟨-F.toBilin, fun v => by simp [F.isAlt.self_eq_zero v], fun u hu v hv => ?_,
      fun u v => ?_, fun u hu => ?_⟩
    · obtain ⟨n, hn⟩ := F.exists_intCast u hu v hv
      exact ⟨-n, by simp [hn]⟩
    · have := F.mem_posComplexStructures.2.1 u v
      simp only [I_smul_id_apply] at this
      simp [this]
    · have h1 := F.mem_posComplexStructures.2.2 u hu
      have h2 := F.isAlt.neg_eq u (Complex.I • u)
      rw [I_smul_id_apply] at h1
      rw [LinearMap.neg_apply, LinearMap.neg_apply]
      linarith
  · rintro ⟨E, halt, hint, hJ, hpos⟩
    refine ⟨{ toBilin := -E
              isAlt := fun v => by simp [halt v]
              exists_intCast := fun u hu v hv => ?_
              mem_posComplexStructures := ⟨I_smul_id_mul_self, fun u v => ?_, fun u hu => ?_⟩ }⟩
    · obtain ⟨n, hn⟩ := hint u hu v hv
      exact ⟨-n, by simp [hn]⟩
    · simp [hJ]
    · rw [I_smul_id_apply, LinearMap.neg_apply, LinearMap.neg_apply,
        LinearMap.IsAlt.neg (B := E) halt]
      exact hpos u hu

/-- Characterisation: `e_N` is alternating, `e_N(x, x) = 0`. -/
theorem weilPairing_self (E : RiemannForm Λ) (N : ℕ)
    (x : (nsmulAddMonoidHom N : V ⧸ Λ.toAddSubgroup →+ V ⧸ Λ.toAddSubgroup).ker) :
    E.weilPairing N x x = 0 := by
  rw [weilPairing, E.isAlt.self_eq_zero, mul_zero, round_zero, Int.cast_zero]

/-- Degenerate case: `N = 0` (excluded by the source) gives `(V/Λ)_0 = V/Λ` and `e_0 = 0` in
`ZMod 0 = ℤ`. -/
theorem weilPairing_zero (E : RiemannForm Λ)
    (x y : (nsmulAddMonoidHom 0 : V ⧸ Λ.toAddSubgroup →+ V ⧸ Λ.toAddSubgroup).ker) :
    E.weilPairing 0 x y = 0 := by
  rw [weilPairing, Nat.cast_zero, zero_pow two_ne_zero, zero_mul, round_zero, Int.cast_zero]

/-- Degenerate case: for `V = 0` the zero form is a Riemann form and the only one. -/
theorem nonempty_and_subsingleton_of_subsingleton [Subsingleton V] :
    Nonempty (RiemannForm Λ) ∧ Subsingleton (RiemannForm Λ) := by
  refine ⟨⟨{ toBilin := 0
             isAlt := fun _ => rfl
             exists_intCast := fun _ _ _ _ => ⟨0, by simp⟩
             mem_posComplexStructures := ⟨LinearMap.ext fun _ => Subsingleton.elim _ _,
               fun _ _ => rfl, fun u hu => absurd (Subsingleton.elim u 0) hu⟩ }⟩,
    ⟨fun E F => ?_⟩⟩
  obtain ⟨E, -, -, -⟩ := E
  obtain ⟨F, -, -, -⟩ := F
  congr
  ext u v
  rw [Subsingleton.elim u 0, map_zero, map_zero]

end General

/-- The Gaussian lattice `ℤ[i] = ℤ i + ℤ · 1 ⊂ ℂ`. -/
abbrev gaussLattice : Submodule ℤ ℂ := (UpperHalfPlane.periodPair UpperHalfPlane.I).lattice

/-- The form `E(u, v) = Im(ū v) = Re u Im v - Im u Re v` on `ℂ`. -/
def gaussForm : BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (fun u v : ℂ => u.re * v.im - u.im * v.re)
    (fun u u' v => by simp only [Complex.add_re, Complex.add_im]; ring)
    (fun c u v => by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul]; ring)
    (fun u v v' => by simp only [Complex.add_re, Complex.add_im]; ring)
    (fun c u v => by
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, smul_eq_mul]; ring)

lemma gaussForm_apply (u v : ℂ) : gaussForm u v = u.re * v.im - u.im * v.re := rfl

lemma mem_gaussLattice {u : ℂ} : u ∈ gaussLattice ↔ ∃ a b : ℤ, u.re = a ∧ u.im = b := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨n, m, by simp [UpperHalfPlane.periodPair, UpperHalfPlane.coe_I],
      by simp [UpperHalfPlane.periodPair, UpperHalfPlane.coe_I]⟩
  · rintro ⟨a, b, ha, hb⟩
    exact ⟨b, a, Complex.ext (by simp [UpperHalfPlane.periodPair, UpperHalfPlane.coe_I, ha])
      (by simp [UpperHalfPlane.periodPair, UpperHalfPlane.coe_I, hb])⟩

lemma I_smul_re (u : ℂ) :
    (((Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) u).re = -u.im := by
  simp

lemma I_smul_im (u : ℂ) :
    (((Complex.I • LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrictScalars ℝ) u).im = u.re := by
  simp

/-- The Riemann form `Im(ū v)` of `ℂ/ℤ[i]`. -/
def gauss : RiemannForm gaussLattice where
  toBilin := gaussForm
  isAlt u := by rw [gaussForm_apply]; ring
  exists_intCast u hu v hv := by
    obtain ⟨a, b, ha, hb⟩ := mem_gaussLattice.mp hu
    obtain ⟨c, d, hc, hd⟩ := mem_gaussLattice.mp hv
    exact ⟨a * d - b * c, by rw [gaussForm_apply, ha, hb, hc, hd]; push_cast; ring⟩
  mem_posComplexStructures := by
    refine ⟨LinearMap.ext fun u => Complex.ext ?_ ?_, fun u v => ?_, fun u hu => ?_⟩
    · simp [Module.End.mul_apply]
    · simp [Module.End.mul_apply]
    · rw [gaussForm_apply, gaussForm_apply, I_smul_re, I_smul_im, I_smul_re, I_smul_im]; ring
    · rw [gaussForm_apply, I_smul_re, I_smul_im]
      have := Complex.normSq_pos.mpr hu
      rw [Complex.normSq_apply] at this
      linarith

/-- `E(u, v) = Im(ū v)` is a Riemann form for `ℂ/ℤ[i]` (Milne's sign `E(u, iu) > 0`). -/
theorem exists_gaussForm : ∃ E : RiemannForm gaussLattice, E.toBilin = gaussForm := ⟨gauss, rfl⟩

/-- Non-instance: `-Im(ū v)` is not a Riemann form for `ℂ/ℤ[i]` (it is negative on `(1, i)`). -/
theorem not_exists_neg_gaussForm : ¬∃ E : RiemannForm gaussLattice, E.toBilin = -gaussForm := by
  rintro ⟨E, hE⟩
  have h := E.mem_posComplexStructures.2.2 1 one_ne_zero
  rw [hE, LinearMap.neg_apply, LinearMap.neg_apply, gaussForm_apply, I_smul_re, I_smul_im] at h
  norm_num at h

/-- Non-instance: `½ Im(ū v)` is not a Riemann form for `ℂ/ℤ[i]` (`E(1, i) = ½ ∉ ℤ`). -/
theorem not_exists_half_gaussForm :
    ¬∃ E : RiemannForm gaussLattice, E.toBilin = (1 / 2 : ℝ) • gaussForm := by
  rintro ⟨E, hE⟩
  obtain ⟨n, hn⟩ := E.exists_intCast 1 (mem_gaussLattice.mpr ⟨1, 0, by simp, by simp⟩)
    Complex.I (mem_gaussLattice.mpr ⟨0, 1, by simp, by simp⟩)
  rw [hE, LinearMap.smul_apply, LinearMap.smul_apply, gaussForm_apply] at hn
  norm_num at hn
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * n : ℝ) = 1)
  omega

/-- Characterisation: `Im(ū v)` is a principal Riemann form on `ℂ/ℤ[i]` (`ℤ[i]` is self-dual). -/
theorem gauss_isPrincipal : gauss.IsPrincipal := by
  intro v hv
  obtain ⟨a, ha⟩ := hv 1 (mem_gaussLattice.mpr ⟨1, 0, by simp, by simp⟩)
  obtain ⟨b, hb⟩ := hv Complex.I (mem_gaussLattice.mpr ⟨0, 1, by simp, by simp⟩)
  change gaussForm _ _ = _ at ha hb
  rw [gaussForm_apply] at ha hb
  norm_num at ha hb
  exact mem_gaussLattice.mpr ⟨-b, a, by push_cast; linarith, by linarith⟩

/-- Non-instance: a Riemann form equal to `2 Im(ū v)` is not principal (`½` is in the dual). -/
theorem not_isPrincipal_of_eq_two_smul (E : RiemannForm gaussLattice)
    (hE : E.toBilin = (2 : ℝ) • gaussForm) : ¬E.IsPrincipal := by
  intro h
  have hmem := h (1 / 2) fun u hu => by
    obtain ⟨a, b, ha, hb⟩ := mem_gaussLattice.mp hu
    refine ⟨-b, ?_⟩
    rw [hE, LinearMap.smul_apply, LinearMap.smul_apply, gaussForm_apply, hb]
    norm_num [smul_eq_mul]
    try ring
  obtain ⟨a, b, ha, -⟩ := mem_gaussLattice.mp hmem
  norm_num at ha
  have h2 : (2 * a : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * a : ℝ) = 1)
  omega

/-- The `N`-torsion subgroup `(ℂ/ℤ[i])_N`. -/
abbrev gaussTorsion (N : ℕ) : AddSubgroup (ℂ ⧸ gaussLattice.toAddSubgroup) :=
  (nsmulAddMonoidHom N : ℂ ⧸ gaussLattice.toAddSubgroup →+ _).ker

/-- The `3`-torsion point `1/3 + ℤ[i]` of `ℂ/ℤ[i]`. -/
def third : gaussTorsion 3 :=
  ⟨((1 / 3 : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup), by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff]
    exact mem_gaussLattice.mpr ⟨1, 0, by norm_num, by norm_num⟩⟩

/-- The `3`-torsion point `i/3 + ℤ[i]` of `ℂ/ℤ[i]`. -/
def thirdI : gaussTorsion 3 :=
  ⟨((Complex.I / 3 : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup), by
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff]
    exact mem_gaussLattice.mpr ⟨0, 1, by simp, by simp⟩⟩

lemma out_sub_mem (w : ℂ) :
    -(((w : ℂ) : ℂ ⧸ gaussLattice.toAddSubgroup).out) + w ∈ gaussLattice :=
  by
    have := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (w : ℂ ⧸ gaussLattice.toAddSubgroup))
    exact this

/-- `e_3(1/3, i/3) = 9 Im(1/3 · i/3) = 1` in `ℤ/3ℤ` for `ℂ/ℤ[i]` with `Im(ū v)`. -/
theorem weilPairing_third_thirdI : gauss.weilPairing 3 third thirdI = 1 := by
  obtain ⟨a, b, ha, hb⟩ := mem_gaussLattice.mp (out_sub_mem (1 / 3))
  obtain ⟨c, d, hc, hd⟩ := mem_gaussLattice.mp (out_sub_mem (Complex.I / 3))
  simp only [Complex.add_re, Complex.neg_re, Complex.add_im, Complex.neg_im] at ha hb hc hd
  norm_num at ha hb hc hd
  have key : ((3 : ℕ) : ℝ) ^ 2 * gauss.toBilin third.1.out thirdI.1.out =
      ((1 + 3 * (3 * (a * d - b * c) - a - d) : ℤ) : ℝ) := by
    change _ * gaussForm _ _ = _
    rw [gaussForm_apply]
    have e1 : (third.1.out).re = 1 / 3 - a := by simp only [third]; linarith
    have e2 : (third.1.out).im = -b := by simp only [third]; linarith
    have e3 : (thirdI.1.out).re = -c := by simp only [thirdI]; linarith
    have e4 : (thirdI.1.out).im = 1 / 3 - d := by simp only [thirdI]; linarith
    rw [e1, e2, e3, e4]; push_cast; ring
  rw [weilPairing, key, round_intCast, Int.cast_add, Int.cast_mul,
    (ZMod.intCast_zmod_eq_zero_iff_dvd 3 3).mpr (dvd_refl _), zero_mul, add_zero, Int.cast_one]

/-- The `μ_3`-valued pairing `e_3(1/3, i/3) = exp(2πi/3)`, for `i = Complex.I`. -/
theorem weilPairingCircle_third_thirdI :
    (gauss.weilPairingCircle 3 third thirdI : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 3) := by
  rw [weilPairingCircle, weilPairing_third_thirdI, ← Int.cast_one, ZMod.toCircle_intCast]
  push_cast; ring_nf

end RiemannForm

namespace AlgebraicGeometry

section Torsion

variable (A : Over (Spec (.of ℂ))) [GrpObj A] [IsCommMonObj A] [IsAbelianVariety A]

/-- Degenerate case: `A(ℂ)_1` is trivial. -/
theorem complexTorsion_one : complexTorsion A 1 = ⊥ := by
  ext x; simp [complexTorsion]

/-- Degenerate case: `A(ℂ)_0 = A(ℂ)` (`ℕ` starts at `0`; `x⁰ = 1`). -/
theorem complexTorsion_zero : complexTorsion A 0 = ⊤ := by
  ext x; simp [complexTorsion]

/-- Agreement: `A(ℂ)_n` is `Scheme.torsionPoints`
(`Canon.AlgebraicGeometry.EllipticCurve.TateModule`) of the commutative group object `A` over
`Spec ℂ`, at `U = Spec ℂ`. -/
theorem complexTorsion_eq_torsionPoints (n : ℕ) :
    complexTorsion A n = Scheme.torsionPoints (CommGrp.mk A) n (𝟙_ _) :=
  rfl

/-- Characterisation: `A(ℂ)_n ⊆ A(ℂ)_{nm}`. -/
theorem complexTorsion_le_mul (n m : ℕ) : complexTorsion A n ≤ complexTorsion A (n * m) := by
  intro x hx
  simp only [complexTorsion, MonoidHom.mem_ker, powMonoidHom_apply] at hx ⊢
  rw [pow_mul, hx, one_pow]

end Torsion

end AlgebraicGeometry

namespace SiegelModularVariety

open Matrix

lemma toLin'_J_mem (n : ℕ) :
    toLin' (J (Fin n) ℝ) ∈ (splitSymplecticForm n ℝ).posComplexStructures := by
  have hT : ∀ (u x : Fin n ⊕ Fin n → ℝ), (J (Fin n) ℝ *ᵥ u) ⬝ᵥ x = u ⬝ᵥ ((-J (Fin n) ℝ) *ᵥ x) :=
    fun u x => by rw [← vecMul_transpose, ← dotProduct_mulVec, J_transpose]
  refine ⟨LinearMap.ext fun v => ?_, fun u v => ?_, fun u hu => ?_⟩
  · simp [Module.End.mul_apply, toLin'_apply, mulVec_mulVec, J_squared, neg_mulVec]
  · simp only [splitSymplecticForm, toBilin'_apply', toLin'_apply]
    rw [hT, mulVec_mulVec, mulVec_mulVec]
    congr 2
    simp [J_squared]
  · simp only [splitSymplecticForm, toBilin'_apply', toLin'_apply]
    rw [mulVec_mulVec, neg_mul, J_squared, neg_neg, one_mulVec]
    have h0 : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
    exact lt_of_le_of_ne h0 (Ne.symm (mt dotProduct_self_eq_zero.mp hu))

/-- `A_n` is nonempty: `J₀ = toLin' J` (the point `i·1_n` of `ℍ_n`) lies in `X⁺`. -/
theorem ofDegree_nonempty (n : ℕ) : Nonempty (ofDegree n) :=
  ⟨Quot.mk _ ⟨_, toLin'_J_mem n⟩⟩

/-- Non-instance: `-J₀` (the lower half space) is not in the `X⁺` of `A_{n+1}`. -/
theorem neg_toLin'_J_not_mem (n : ℕ) :
    toLin' (-J (Fin (n + 1)) ℝ) ∉ (splitSymplecticForm (n + 1) ℝ).posComplexStructures := by
  intro h
  have hu : (fun _ => 1 : Fin (n + 1) ⊕ Fin (n + 1) → ℝ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 (Sum.inl 0)
  have h1 := h.2.2 _ hu
  have h2 := (toLin'_J_mem (n + 1)).2.2 _ hu
  rw [map_neg, LinearMap.neg_apply, map_neg] at h1
  linarith

/-- Degenerate case: `A_0` is a point (`ℝ⁰ = 0`, so `X⁺ = {0}`). -/
theorem subsingleton_ofDegree_zero : Subsingleton (ofDegree 0) :=
  ⟨fun a b => by
    induction a using Quot.ind
    induction b using Quot.ind
    exact congrArg _ (Subtype.ext (LinearMap.ext fun _ => Subsingleton.elim _ _))⟩

/-- `γ = (1 1; 0 1) ∈ Sp_2(ℤ)`. -/
def gammaT : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℤ := fromBlocks 1 1 0 1

/-- `γJ₀γ⁻¹ = (1 -2; 1 -1)` for `γ = (1 1; 0 1)`. -/
def jConj : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fromBlocks 1 (-(1 + 1)) 1 (-1)

lemma gammaT_mem : gammaT ∈ symplecticGroup (Fin 1) ℤ := by
  rw [SymplecticGroup.mem_iff]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [gammaT, J, mul_apply, Fintype.sum_sum_type, fromBlocks]

lemma jConj_mul_gammaT :
    jConj * (Int.castRingHom ℝ).mapMatrix gammaT =
      (Int.castRingHom ℝ).mapMatrix gammaT * J (Fin 1) ℝ := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [gammaT, jConj, J, mul_apply, Fintype.sum_sum_type, fromBlocks]

lemma toLin'_jConj_mem : toLin' jConj ∈ (splitSymplecticForm 1 ℝ).posComplexStructures := by
  refine ⟨?_, fun u v => ?_, fun u hu => ?_⟩
  · have h : jConj * jConj = -1 := by
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [jConj, mul_apply, Fintype.sum_sum_type, fromBlocks]
    rw [Module.End.mul_eq_comp, ← toLin'_mul, h, map_neg, toLin'_one]
    rfl
  · simp only [splitSymplecticForm, toBilin'_apply', toLin'_apply]
    simp [jConj, J, dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks]
    norm_num
    ring
  · simp only [splitSymplecticForm, toBilin'_apply', toLin'_apply]
    simp [jConj, J, dotProduct, mulVec, Fintype.sum_sum_type, fromBlocks]
    norm_num
    by_contra h
    have hb : u (Sum.inr 0) = 0 := by nlinarith [sq_nonneg (u (Sum.inl 0) - u (Sum.inr 0))]
    have ha : u (Sum.inl 0) = 0 := by nlinarith [sq_nonneg (u (Sum.inl 0) - u (Sum.inr 0))]
    exact hu (funext fun i => by rcases i with (i | i) <;> fin_cases i <;> simp [ha, hb])

/-- Characterisation: `Sp_2(ℤ)` identifies `J₀` with `γJ₀γ⁻¹ ≠ J₀` for `γ = (1 1; 0 1)`, i.e. `i`
with `γ · i = i + 1` in `ℍ_1`: `[J₀] = [γJ₀γ⁻¹]` in `A_1`. -/
theorem mk_J_eq_mk_jConj :
    toLin' jConj ≠ toLin' (J (Fin 1) ℝ) ∧
      (Quot.mk _ ⟨_, toLin'_J_mem 1⟩ : ofDegree 1) = Quot.mk _ ⟨_, toLin'_jConj_mem⟩ := by
  refine ⟨fun h => ?_, Quot.sound ⟨gammaT, gammaT_mem, ?_⟩⟩
  · have := congrFun (congrFun (toLin'.injective h) (Sum.inl 0)) (Sum.inl 0)
    simp [jConj, J, fromBlocks] at this
  · change toLin' jConj * _ = _ * toLin' _
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← toLin'_mul, ← toLin'_mul,
      jConj_mul_gammaT]

end SiegelModularVariety

namespace ShimuraDatum

variable {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
  {G : LinearMap.GeneralLinearGroup.AlgebraicSubgroup ℚ V} {h : HodgeStructure ℚ V}

/-- Characterisation: `x` and `x · k` have the same image in `S/K` for `k ∈ K`. -/
theorem InfiniteLevel.levelQuotient_mk_hecke (K : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V)))
    (x : InfiniteLevel G h) (k : G.points 𝔸f) (hk : (k : GeneralLinearGroup 𝔸f _) ∈ K) :
    (Quot.mk _ (InfiniteLevel.hecke k x) : InfiniteLevel.levelQuotient G h K) = Quot.mk _ x :=
  (Quot.sound ⟨k, hk, rfl⟩).symm

/-- Characterisation: for `K' ⊆ K`, points identified in `S/K'` are identified in `S/K`. -/
theorem InfiniteLevel.levelQuotient_mono {K K' : Subgroup (GeneralLinearGroup 𝔸f (𝔸f ⊗[ℚ] V))}
    (hK : K' ≤ K) (x y : InfiniteLevel G h)
    (hxy : (Quot.mk _ x : InfiniteLevel.levelQuotient G h K') = Quot.mk _ y) :
    (Quot.mk _ x : InfiniteLevel.levelQuotient G h K) = Quot.mk _ y := by
  have hgen := Quot.eqvGen_exact hxy
  clear hxy
  induction hgen with
  | rel a b hab => obtain ⟨k, hk, rfl⟩ := hab; exact (Quot.sound ⟨k, hK hk, rfl⟩)
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- `x · 1 = x` for the Hecke action on `S(ℂ)`. -/
theorem InfiniteLevel.hecke_one (x : InfiniteLevel G h) : InfiniteLevel.hecke 1 x = x := by
  refine Subtype.ext (funext fun K => ?_)
  have heq : K.1.map (MulAut.conj ((1 : G.points 𝔸f) : GeneralLinearGroup 𝔸f _)).toMonoidHom =
      K.1 := by
    ext g
    simp [Subgroup.mem_map]
  have hmem : K.1.map (MulAut.conj ((1 : G.points 𝔸f) : GeneralLinearGroup 𝔸f _)).toMonoidHom ∈
      levels G := by
    rw [heq]; exact K.2
  change ShimuraPoints.hecke 1 K.1 (x.1 ⟨_, hmem⟩) = _
  rw [← x.2 K ⟨_, hmem⟩ heq.le]
  generalize x.1 ⟨_, hmem⟩ = y
  induction y using Quot.ind with
  | mk a =>
    change Quot.mk _ (a.1, a.2 * 1) = Quot.mk _ a
    rw [_root_.mul_one]

/-- Degenerate case: `S/1 = S`, the quotient map to `levelQuotient G h ⊥` is injective. -/
theorem InfiniteLevel.levelQuotient_bot_mk_injective :
    Function.Injective (Quot.mk _ : InfiniteLevel G h → InfiniteLevel.levelQuotient G h ⊥) := by
  intro x y hxy
  have hgen := Quot.eqvGen_exact hxy
  clear hxy
  induction hgen with
  | rel a b hab =>
    obtain ⟨k, hk, rfl⟩ := hab
    have hk1 : k = 1 := Subtype.ext (Subgroup.mem_bot.mp hk)
    rw [hk1, InfiniteLevel.hecke_one]
  | refl => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end ShimuraDatum

