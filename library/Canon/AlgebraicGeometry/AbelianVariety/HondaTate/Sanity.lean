import Canon.AlgebraicGeometry.AbelianVariety.HondaTate
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Bialgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open WeilNumber

local notation "ℚᵃ" => AlgebraicClosure ℚ

namespace WeilNumber.Sanity

variable {p : ℕ}

variable (p) in
/-- A chosen square root of `p` in `ℚᵃ`. -/
noncomputable def sqrtP : ℚᵃ := (IsAlgClosed.exists_pow_nat_eq (p : ℚᵃ) two_pos).choose

/-- `(√p)² = p`. -/
theorem sqrtP_sq : sqrtP p ^ 2 = p := (IsAlgClosed.exists_pow_nat_eq (p : ℚᵃ) two_pos).choose_spec

/-- `√p` as a unit. -/
noncomputable def sqrtUnit (hp : p ≠ 0) : (ℚᵃ)ˣ :=
  Units.mk0 (sqrtP p) fun h => hp (by
    have h2 := sqrtP_sq (p := p)
    rw [h, zero_pow two_ne_zero] at h2
    exact_mod_cast h2.symm)

/-- `p` as a unit. -/
noncomputable def pUnit (hp : p ≠ 0) : (ℚᵃ)ˣ := Units.mk0 (p : ℚᵃ) (Nat.cast_ne_zero.mpr hp)

/-- `(√p)² = p` as units. -/
theorem sqrtUnit_sq (hp : p ≠ 0) : sqrtUnit hp ^ ((2 : ℕ+) : ℕ) = pUnit hp :=
  Units.ext (by rw [Units.val_pow_eq_pow_val]; exact sqrtP_sq)

/-- The class of `x` at level `n` equals the class of `y` at level `m` iff
`x^{m u} = y^{n u}` for some nonzero integer `u`: the direct-limit relation. -/
theorem toAmbient_eq_iff {n m : ℕ+} {x y : (ℚᵃ)ˣ} :
    toAmbient n x = toAmbient m y ↔
      ∃ u ∈ nonZeroDivisors ℤ, x ^ (((m : ℕ) : ℤ) * u) = y ^ (((n : ℕ) : ℤ) * u) := by
  rw [toAmbient, toAmbient, LocalizedModule.mk_eq]
  constructor
  · rintro ⟨⟨u, hu⟩, h⟩
    refine ⟨u, hu, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
      smul_smul, smul_smul, ← ofMul_zpow, ← ofMul_zpow] at h
    rw [mul_comm ((m : ℕ) : ℤ) u, mul_comm ((n : ℕ) : ℤ) u]
    exact h
  · rintro ⟨u, hu, h⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def, Submonoid.smul_def,
      smul_smul, smul_smul, ← ofMul_zpow, ← ofMul_zpow]
    rw [mul_comm ((m : ℕ) : ℤ) u, mul_comm ((n : ℕ) : ℤ) u] at h
    exact congrArg Additive.ofMul h

/-- The class of `1` is `0`. -/
theorem toAmbient_one (n : ℕ+) : toAmbient n 1 = 0 := by
  rw [toAmbient, ofMul_one, LocalizedModule.zero_mk]

/-- `√p` is a Weil `p`-integer. -/
theorem isWeilInteger_sqrtP : IsWeilInteger p (sqrtP p) := by
  refine ⟨IsIntegral.of_pow two_pos (by rw [sqrtP_sq]; exact isIntegral_natCast p), fun ρ => ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, ← map_pow, sqrtP_sq, map_natCast,
    Complex.norm_natCast]

/-- `1` is not a Weil `p`-integer for a prime `p`. -/
theorem not_isWeilInteger_one (hp : p.Prime) (ι : ℚᵃ →+* ℂ) : ¬ IsWeilInteger p 1 := by
  rintro ⟨-, h⟩
  have h1 := h ι
  rw [map_one, norm_one, eq_comm, Real.sqrt_eq_one] at h1
  exact hp.one_lt.ne' (by exact_mod_cast h1)

/-- The torsion element `-1 ∈ W(pⁿ)` has class `0` in `W`. -/
theorem toAmbient_neg_one (n : ℕ+) : toAmbient n (-1) = 0 := by
  rw [← toAmbient_one n, toAmbient_eq_iff]
  refine ⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero, ?_⟩
  rw [one_zpow, zpow_mul', zpow_two, neg_one_mul, neg_neg, one_zpow]

/-- The transition map `x ↦ xᵐ : W(pⁿ) → W(pⁿᵐ)` becomes the identity in `W`. -/
theorem toAmbient_pow (n m : ℕ+) (x : (ℚᵃ)ˣ) : toAmbient (n * m) (x ^ (m : ℕ)) = toAmbient n x := by
  rw [toAmbient_eq_iff]
  refine ⟨1, one_mem _, ?_⟩
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast
  ring

/-- `p` is a Weil `p²`-integer. -/
theorem isWeilInteger_pUnit (hp : p ≠ 0) : IsWeilInteger (p ^ ((2 : ℕ+) : ℕ)) (pUnit hp : ℚᵃ) := by
  refine ⟨isIntegral_natCast p, fun ρ => ?_⟩
  change ‖ρ (p : ℚᵃ)‖ = Real.sqrt ((p ^ 2 : ℕ) : ℝ)
  rw [map_natCast, Complex.norm_natCast, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg _)]

/-- The class of `√p` at level `1` equals the class of `p` at level `2`. -/
theorem toAmbient_pUnit (hp : p ≠ 0) : toAmbient 2 (pUnit hp) = toAmbient 1 (sqrtUnit hp) := by
  rw [← sqrtUnit_sq hp, ← toAmbient_pow 1 2, one_mul]

/-- The unit `√p` is a Weil `p¹`-integer, so it lies in `W(p)`. -/
theorem isWeilInteger_sqrtUnit (hp : p ≠ 0) :
    IsWeilInteger (p ^ ((1 : ℕ+) : ℕ)) (sqrtUnit hp : ℚᵃ) := by
  change IsWeilInteger (p ^ 1) (sqrtP p)
  rw [pow_one]
  exact isWeilInteger_sqrtP

/-- The element `[√p] ∈ W` (class of `√p` at level `1`). -/
noncomputable def classSqrt (hp : p ≠ 0) : weilModule p :=
  ⟨toAmbient 1 (sqrtUnit hp),
    AddSubgroup.subset_closure ⟨1, sqrtUnit hp, isWeilInteger_sqrtUnit hp, rfl⟩⟩

/-- `[√p]` is the class of `√p` at level `1` in `(ℚᵃ)ˣ ⊗ ℚ`. -/
theorem coe_classSqrt (hp : p ≠ 0) :
    (classSqrt hp : Ambient) = toAmbient 1 (sqrtUnit hp) := rfl

/-- `p ∈ W(p²)` represents `[√p]`. -/
theorem isRep_pUnit (hp : p ≠ 0) : IsRep (classSqrt hp) 2 (pUnit hp) :=
  ⟨Subgroup.subset_closure (isWeilInteger_pUnit hp),
    (toAmbient_pUnit hp).trans (coe_classSqrt hp).symm⟩

/-- `ℚ{0} = ℚ`. -/
theorem field_zero : field (0 : weilModule p) = ⊥ := by
  have hrep : IsRep (0 : weilModule p) 1 1 :=
    ⟨one_mem _, (toAmbient_one 1).trans (AddSubgroup.coe_zero _).symm⟩
  have hbot : IntermediateField.adjoin ℚ {((1 : (ℚᵃ)ˣ) : ℚᵃ)} = ⊥ := by
    rw [Units.val_one, IntermediateField.adjoin_simple_eq_bot_iff]
    exact one_mem _
  rw [eq_bot_iff, ← hbot]
  exact iInf_le_of_le 1 (iInf_le_of_le 1 (iInf_le_of_le hrep le_rfl))

/-- `ℚ{[√p]} = ℚ`, not `ℚ(√p)`: `[√p]` is also represented by `p ∈ W(p²)`. -/
theorem field_classSqrt (hp : p ≠ 0) : field (classSqrt hp) = ⊥ := by
  have hbot : IntermediateField.adjoin ℚ {((pUnit hp : (ℚᵃ)ˣ) : ℚᵃ)} = ⊥ :=
    IntermediateField.adjoin_simple_eq_bot_iff.mpr (IntermediateField.natCast_mem _ p)
  rw [eq_bot_iff, ← hbot]
  exact iInf_le_of_le 2 (iInf_le_of_le (pUnit hp) (iInf_le_of_le (isRep_pUnit hp) le_rfl))

/-- Transport an identity of units in `ℚᵃ` into a subfield containing them. -/
theorem zpow_eq_in_field {K : IntermediateField ℚ ℚᵃ} {x y : (ℚᵃ)ˣ} {a b : ℤ}
    (hx : (x : ℚᵃ) ∈ K) (hy : (y : ℚᵃ) ∈ K) (h : x ^ a = y ^ b) :
    (⟨x, hx⟩ : K) ^ a = (⟨y, hy⟩ : K) ^ b := by
  apply (algebraMap K ℚᵃ).injective
  rw [map_zpow₀, map_zpow₀]
  have := congrArg Units.val h
  rwa [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at this

/-- The slope of `0` is `0` at every place. -/
theorem slope_zero (v : AbsoluteValue (field (0 : weilModule p)) ℝ) : slope 0 v = 0 := by
  have h : ∃ (n : ℕ+) (x : (ℚᵃ)ˣ), IsRep (0 : weilModule p) n x ∧
      (x : ℚᵃ) ∈ field (0 : weilModule p) :=
    ⟨1, 1, ⟨one_mem _, (toAmbient_one 1).trans (AddSubgroup.coe_zero _).symm⟩, one_mem _⟩
  rw [slope, dif_pos h]
  suffices H : ∀ (n : ℕ+) (x : (ℚᵃ)ˣ), IsRep (0 : weilModule p) n x →
      ∀ hx : (x : ℚᵃ) ∈ field (0 : weilModule p), Real.log (v ⟨x, hx⟩) = 0 by
    rw [H _ _ h.choose_spec.choose_spec.1, zero_div]
  intro n x ⟨_, hx⟩ hmem
  obtain ⟨u, hu, e⟩ := toAmbient_eq_iff.mp
    (hx.trans ((AddSubgroup.coe_zero _).trans (toAmbient_one 1).symm))
  have eK := zpow_eq_in_field hmem (one_mem (field (0 : weilModule p))) e
  have hlog := congrArg (fun z => Real.log (v z)) eK
  simp only [map_zpow₀, Real.log_zpow] at hlog
  have h1 : (⟨((1 : (ℚᵃ)ˣ) : ℚᵃ), one_mem (field (0 : weilModule p))⟩ : field 0) = 1 := rfl
  rw [h1, map_one, Real.log_one, mul_zero] at hlog
  have hu0 : ((((1 : ℕ+) : ℕ) : ℤ) * u : ℤ) ≠ 0 :=
    mul_ne_zero (by norm_num) (nonZeroDivisors.ne_zero hu)
  exact (mul_eq_zero.mp hlog).resolve_left (by exact_mod_cast hu0)

/-- The slope of `[√p]` is `1/2` at every place `v` with `v(p) ≠ 1`. -/
theorem slope_classSqrt (hp : p ≠ 0) (v : AbsoluteValue (field (classSqrt hp)) ℝ)
    (hv : v (p : field (classSqrt hp)) ≠ 1) : slope (classSqrt hp) v = 1 / 2 := by
  have hpK : (p : field (classSqrt hp)) ≠ 0 := fun h0 => hp (by
    have := congrArg (algebraMap (field (classSqrt hp)) ℚᵃ) h0
    rwa [map_natCast, map_zero, Nat.cast_eq_zero] at this)
  have hP := Real.log_ne_zero_of_pos_of_ne_one (v.pos_iff.mpr hpK) hv
  have hpmem : ((pUnit hp : (ℚᵃ)ˣ) : ℚᵃ) ∈ field (classSqrt hp) :=
    IntermediateField.natCast_mem _ p
  have h : ∃ (n : ℕ+) (x : (ℚᵃ)ˣ), IsRep (classSqrt hp) n x ∧ (x : ℚᵃ) ∈ field (classSqrt hp) :=
    ⟨2, pUnit hp, isRep_pUnit hp, hpmem⟩
  rw [slope, dif_pos h]
  suffices H : ∀ (n : ℕ+) (x : (ℚᵃ)ˣ), IsRep (classSqrt hp) n x →
      ∀ hx : (x : ℚᵃ) ∈ field (classSqrt hp),
      Real.log (v ⟨x, hx⟩) / Real.log (v ((p : field (classSqrt hp)) ^ (n : ℕ))) = 1 / 2 from
    H _ _ h.choose_spec.choose_spec.1 _
  intro n x ⟨_, hx⟩ hmem
  obtain ⟨u, hu, e⟩ := toAmbient_eq_iff.mp
    (hx.trans ((coe_classSqrt hp).trans (toAmbient_pUnit hp).symm))
  rw [show (((2 : ℕ+) : ℕ) : ℤ) = 2 from rfl] at e
  have eK := zpow_eq_in_field hmem hpmem e
  have hlog := congrArg (fun z => Real.log (v z)) eK
  simp only [map_zpow₀, Real.log_zpow] at hlog
  have hpK' : (⟨((pUnit hp : (ℚᵃ)ˣ) : ℚᵃ), hpmem⟩ : field (classSqrt hp)) = (p : _) := rfl
  rw [hpK'] at hlog
  have hlog' : (2 * u : ℝ) * Real.log (v ⟨x, hmem⟩) =
      ((n : ℕ) * u : ℝ) * Real.log (v (p : field (classSqrt hp))) := by
    exact_mod_cast hlog
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hu
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  rw [map_pow, Real.log_pow, div_eq_iff (mul_ne_zero hn0 hP)]
  apply mul_left_cancel₀ hu0
  linear_combination (1 / 2 : ℝ) * hlog'

/-- `[√p]` has weight `1`. -/
theorem hasWeight_classSqrt (hp : p ≠ 0) (ι : ℚᵃ →+* ℂ) : HasWeight ι (classSqrt hp) 1 := by
  refine ⟨1, sqrtUnit hp, ⟨Subgroup.subset_closure (isWeilInteger_sqrtUnit hp),
    (coe_classSqrt hp).symm⟩, ?_⟩
  change ‖ι (sqrtP p)‖ = ((p : ℝ) ^ 1) ^ (((1 : ℤ) : ℝ) / 2)
  rw [isWeilInteger_sqrtP.2 ι, pow_one, Int.cast_one, Real.sqrt_eq_rpow]

/-- `[√p]` does not have weight `2`. -/
theorem not_hasWeight_classSqrt_two (hp : p.Prime) (ι : ℚᵃ →+* ℂ) :
    ¬ HasWeight ι (classSqrt hp.ne_zero) 2 := by
  rintro ⟨n, x, ⟨_, hx⟩, hnorm⟩
  obtain ⟨u, hu, e⟩ := toAmbient_eq_iff.mp (hx.trans (coe_classSqrt hp.ne_zero))
  rw [show (((1 : ℕ+) : ℕ) : ℤ) = 1 from rfl, one_mul] at e
  have hlog := congrArg (fun z : (ℚᵃ)ˣ => Real.log ‖ι (z : ℚᵃ)‖) e
  simp only [Units.val_zpow_eq_zpow_val, map_zpow₀, norm_zpow, Real.log_zpow] at hlog
  have h1 : Real.log ‖ι x‖ = (n : ℕ) * Real.log p := by
    rw [hnorm, show ((2 : ℤ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, Real.log_pow]
  have h2 : Real.log ‖ι (sqrtUnit hp.ne_zero : ℚᵃ)‖ = Real.log p / 2 := by
    rw [show ((sqrtUnit hp.ne_zero : (ℚᵃ)ˣ) : ℚᵃ) = sqrtP p from rfl, isWeilInteger_sqrtP.2 ι,
      Real.log_sqrt (Nat.cast_nonneg _)]
  rw [h1, h2] at hlog
  have hlog' : (u : ℝ) * ((n : ℕ) * Real.log p) = ((n : ℕ) * u : ℝ) * (Real.log p / 2) := by
    exact_mod_cast hlog
  have hu0 : (u : ℝ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hu
  have hn0 : ((n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have hL : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  have h0 : ((n : ℕ) : ℝ) * u * Real.log p = 0 := by linear_combination 2 * hlog'
  exact mul_ne_zero (mul_ne_zero hn0 hu0) hL h0

/-- `-[√p]`, the class of `(√p)⁻¹ ∈ W(p)`, has weight `-1`: weights are integers, and a definition
with natural-number weights cannot state this. Catalogue: nt-def-weight-of-an-element-of-w. -/
theorem hasWeight_neg_classSqrt (hp : p ≠ 0) (ι : ℚᵃ →+* ℂ) :
    HasWeight ι (-classSqrt hp) (-1) := by
  refine ⟨1, (sqrtUnit hp)⁻¹,
    ⟨inv_mem (Subgroup.subset_closure (isWeilInteger_sqrtUnit hp)), ?_⟩, ?_⟩
  · rw [AddSubgroup.coe_neg, coe_classSqrt]
    simp only [toAmbient, ofMul_inv, LocalizedModule.mk_neg]
  · rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv]
    change ‖ι (sqrtP p)‖⁻¹ = _
    rw [isWeilInteger_sqrtP.2 ι, PNat.one_coe, pow_one, Int.cast_neg, Int.cast_one, neg_div,
      Real.rpow_neg (Nat.cast_nonneg _), Real.sqrt_eq_rpow]

end WeilNumber.Sanity

namespace AlgebraicGeometry.FrobeniusModel.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {p : ℕ} [Fact p.Prime] {A : Over (Spec (.of (AlgebraicClosure (ZMod p))))} [GrpObj A]

/-- If `ι(π)² = q` (a supersingular Frobenius) then `s_A(v) = 1/2` wherever `v(q) ≠ 1`. -/
theorem slope_of_sq (M : FrobeniusModel p A)
    (v : AbsoluteValue (IntermediateField.adjoin ℚ {(M.α : AlgebraicClosure ℚ)}) ℝ)
    (h : (M.α : AlgebraicClosure ℚ) ^ 2 = Nat.card M.k) (hv : v (Nat.card M.k) ≠ 1) :
    M.slope v = 1 / 2 := by
  have e : IntermediateField.AdjoinSimple.gen ℚ (M.α : AlgebraicClosure ℚ) ^ 2 =
      (Nat.card M.k : IntermediateField.adjoin ℚ {(M.α : AlgebraicClosure ℚ)}) := by
    apply (algebraMap (IntermediateField.adjoin ℚ {(M.α : AlgebraicClosure ℚ)})
      (AlgebraicClosure ℚ)).injective
    rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen, map_natCast, h]
  have hne : (Nat.card M.k : IntermediateField.adjoin ℚ {(M.α : AlgebraicClosure ℚ)}) ≠ 0 :=
    fun h0 => by
      have := congrArg (algebraMap (IntermediateField.adjoin ℚ {(M.α : AlgebraicClosure ℚ)})
        (AlgebraicClosure ℚ)) h0
      rw [map_natCast, map_zero, Nat.cast_eq_zero] at this
      exact Nat.card_pos.ne' this
  have hP := Real.log_ne_zero_of_pos_of_ne_one (v.pos_iff.mpr hne) hv
  have hlog := congrArg (fun z => Real.log (v z)) e
  simp only [map_pow, Real.log_pow] at hlog
  have hlog' : (2 : ℝ) * Real.log (v (IntermediateField.AdjoinSimple.gen ℚ _)) =
      Real.log (v (Nat.card M.k)) := by exact_mod_cast hlog
  rw [FrobeniusModel.slope, div_eq_iff hP]
  linear_combination (1 / 2 : ℝ) * hlog'

/-- `Γ\λ_A` is Galois-stable: applying `τ ∈ Gal(ℚᵃ/ℚ)` to the point `σ(α) / n` of the orbit gives
a point of the orbit. -/
theorem weilOrbit_galois_stable (M : FrobeniusModel p A)
    (σ τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    WeilNumber.toAmbient M.n (Units.map τ.toMonoidHom (Units.map σ.toMonoidHom M.α)) ∈
      M.weilOrbit :=
  ⟨σ.trans τ, rfl⟩

variable (p) in
/-- Degenerate case: for the zero group scheme `A = Spec 𝔽ₚᵃ` (`End(A₀) = 0`), every unit `α`
occurs in a `FrobeniusModel`, so `weilClass` and `weilOrbit` are not determined by `A` without
simplicity. -/
theorem exists_frobeniusModel_unit (α : (AlgebraicClosure ℚ)ˣ) :
    ∃ M : FrobeniusModel p (𝟙_ (Over (Spec (.of (AlgebraicClosure (ZMod p)))))),
      M.α = α ∧ M.weilClass = WeilNumber.toAmbient 1 α := by
  have : Subsingleton (EndRat (𝟙_ (Over (Spec (.of (ZMod p)))))) := by
    have : Subsingleton (EndHom (𝟙_ (Over (Spec (.of (ZMod p)))))) :=
      ⟨fun f g => EndHom.ext (toUnit_unique _ _)⟩
    refine subsingleton_of_forall_eq 0 fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul q f => rw [Subsingleton.elim f 0, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨{
    n := 1
    k := ZMod p
    card_eq := by rw [Nat.card_zmod, PNat.one_coe, pow_one]
    emb := algebraMap (ZMod p) (AlgebraicClosure (ZMod p))
    model := 𝟙_ (Over (Spec (.of (ZMod p))))
    iso := (Functor.Monoidal.εIso _).symm
    isMonHom_iso := ⟨toUnit_unique _ _, toUnit_unique _ _⟩
    frob := 𝟙 _
    frob_point := fun R _ _ x φ _ => by
      have hx : x.left = Spec.map (CommRingCat.ofHom (algebraMap (ZMod p) R)) := by
        simpa using Over.w x
      rw [Over.id_left, Category.comp_id, hx, ← Spec.map_comp]
      congr 1
      ext r
      exact (φ.commutes r).symm
    α := α
    action := {
      toFun := fun _ => 0
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ => Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ => Subsingleton.elim _ _ }
    act_gen := ⟨EndHom.mk (𝟙 _), rfl, Subsingleton.elim _ _⟩ }, rfl, rfl⟩

end AlgebraicGeometry.FrobeniusModel.Sanity

noncomputable section

namespace AlgebraicGeometry.FrobeniusModel.Sanity.Gm

open CategoryTheory MonObj WithConv

variable (p : ℕ) [Fact p.Prime]

/-- The coordinate ring `𝔽_p[ℤ] = 𝔽_p[t, t⁻¹]` of `𝔾_m`. -/
abbrev gmRing : Type := MonoidAlgebra (ZMod p) (Multiplicative ℤ)

/-- The multiplicative group `𝔾_m = Spec 𝔽_p[t, t⁻¹]` over `𝔽_p`. -/
abbrev gm : Over (Spec (.of (ZMod p))) :=
  (Spec (.of (gmRing p))).asOver (Spec (.of (ZMod p)))

/-- The embedding `𝔽_p → 𝔽ₚᵃ`. -/
abbrev gmEmb : ZMod p →+* AlgebraicClosure (ZMod p) := algebraMap _ _

/-- The `p`-power map of `𝔽_p[ℤ]`, an `𝔽_p`-algebra map. -/
abbrev gmFrobAlg : gmRing p →ₐ[ZMod p] gmRing p := FiniteField.frobeniusAlgHom (ZMod p) (gmRing p)

/-- The Frobenius `π : 𝔾_m → 𝔾_m` over `𝔽_p`, `Spec` of the `p`-power map. -/
def gmFrob : gm p ⟶ gm p := Spec.mapMulEquiv (toConv (gmFrobAlg p))

/-- `p` as a unit of `ℚᵃ`. -/
def gmPUnit : (AlgebraicClosure ℚ)ˣ :=
  Units.mk0 (p : AlgebraicClosure ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- In `End(𝔾_m)`, the integer `p` is the Frobenius: the `p`-th convolution power of `id` sends
`t^m ↦ t^{mp}`, which is the `p`-power map of `𝔽_p[ℤ]`. -/
theorem gm_natCast_hom : ((p : ℕ) : EndHom (gm p)).hom = gmFrob p := by
  have hsingle : ∀ (n : ℕ) (m : Multiplicative ℤ),
      (toConv (AlgHom.id (ZMod p) (gmRing p)) ^ n).ofConv (MonoidAlgebra.single m 1) =
        MonoidAlgebra.single m 1 ^ n := by
    intro n m
    induction n with
    | zero => simp [AlgHom.convOne_def, MonoidAlgebra.one_def]
    | succ n ih =>
      rw [pow_succ, AlgHom.convMul_apply, MonoidAlgebra.comul_single]
      simp [ih, pow_succ]
  have hpow : toConv (AlgHom.id (ZMod p) (gmRing p)) ^ p = toConv (gmFrobAlg p) := by
    apply WithConv.ofConv_injective
    refine MonoidAlgebra.algHom_ext (fun m => ?_) (AlgHom.ext fun a => ?_)
    · rw [hsingle, ofConv_toConv, FiniteField.frobeniusAlgHom_apply, ZMod.card]
    · exact (AlgHom.comp _ _).commutes a |>.trans ((AlgHom.comp _ _).commutes a).symm
  have hid : 𝟙 (gm p) = Spec.mapMulEquiv (toConv (AlgHom.id (ZMod p) (gmRing p))) := by
    ext1
    simp [Spec.mapMulEquiv]
  rw [← nsmul_one]
  change ((1 : EndHom (gm p)).hom) ^ p = _
  change (𝟙 (gm p)) ^ p = _
  rw [hid, ← map_pow, hpow]
  rfl

/-- The identification `ℚ(p) ≃ ℚ`. -/
def gmRatEquiv :
    IntermediateField.adjoin ℚ {((gmPUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)} ≃ₐ[ℚ]
      ℚ :=
  (IntermediateField.equivOfEq (IntermediateField.adjoin_simple_eq_bot_iff.mpr
    (IntermediateField.natCast_mem _ p))).trans (IntermediateField.botEquiv ℚ _)

/-- The action `ℚ(p) = ℚ → End⁰(𝔾_m) = ℚ ⊗ End(𝔾_m)`, `q ↦ q ⊗ 1`. -/
def gmAction : EndAction
    (IntermediateField.adjoin ℚ {((gmPUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)})
    (gm p) :=
  (algebraMap ℚ (EndRat (gm p))).comp (gmRatEquiv p).toRingHom

/-- The Frobenius model `(𝔽_p, 𝔾_m, π = [p], α = p)` of `𝔾_m` over `𝔽ₚᵃ`.
Catalogue: nt-def-s-a-v-and-the-element-a-attached-to-a-simple-abelian-variety. -/
def gmFrobeniusModel : FrobeniusModel p (baseChange (gmEmb p) (gm p)) where
  n := 1
  k := ZMod p
  card_eq := by rw [Nat.card_zmod, PNat.one_coe, pow_one]
  emb := gmEmb p
  model := gm p
  iso := Iso.refl _
  isMonHom_iso := by change IsMonHom (𝟙 _); infer_instance
  frob := gmFrob p
  frob_point := fun R _ _ x φ hφ => by
    obtain ⟨g, hg⟩ : ∃ g, x.left = Spec.map g := ⟨_, (Spec.map_preimage x.left).symm⟩
    rw [hg]
    change Spec.map g ≫ Spec.map (CommRingCat.ofHom (gmFrobAlg p).toRingHom) = _
    rw [← Spec.map_comp]
    refine Eq.trans (congrArg Spec.map ?_) (Spec.map_comp g (CommRingCat.ofHom φ.toRingHom))
    refine CommRingCat.hom_ext (RingHom.ext fun r => ?_)
    simp [hφ, Nat.card_eq_fintype_card]
  α := gmPUnit p
  action := gmAction p
  act_gen := ⟨((p : ℕ) : EndHom (gm p)), gm_natCast_hom p, by
    have hgen : IntermediateField.AdjoinSimple.gen ℚ
        ((gmPUnit p : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ) = (p : _) := Subtype.ext rfl
    rw [gmAction, RingHom.comp_apply, hgen, map_natCast, map_natCast,
      ← Algebra.TensorProduct.includeRight_apply, map_natCast]⟩

end AlgebraicGeometry.FrobeniusModel.Sanity.Gm

namespace AlgebraicGeometry.FrobeniusModel.Sanity

/-- The multiplicative group `𝔾_m` over `𝔽₂` as a model of `𝔾_m` over `𝔽₂ᵃ`, with Frobenius `[2]`
and `α = 2` (a Weil `2`-number of weight `2`); a non-trivial group scheme whose Frobenius is not
the identity.
Catalogue: nt-def-s-a-v-and-the-element-a-attached-to-a-simple-abelian-variety. -/
def gm_prepWitness :
    FrobeniusModel 2 (baseChange (Gm.gmEmb 2) (Gm.gm 2)) :=
  Gm.gmFrobeniusModel 2

/-- The Frobenius of the `𝔾_m` model is `α = 2`. -/
theorem gm_prepWitness_α :
    (gm_prepWitness.α : AlgebraicClosure ℚ) = 2 := by
  change ((2 : ℕ) : AlgebraicClosure ℚ) = 2
  norm_num

end AlgebraicGeometry.FrobeniusModel.Sanity

end

