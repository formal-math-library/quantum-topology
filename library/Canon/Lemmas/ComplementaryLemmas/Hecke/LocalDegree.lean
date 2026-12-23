import Canon.Lemmas.ComplementaryLemmas.Hecke.LocalLevel
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic

/-!
# The degree of the Hecke operator of `GL_2` at a finite place

Let `ϖ` be a uniformiser at a finite place `v` of a number field, and `K = GL_2(𝒪_v)`. The double
coset of `diag(ϖ, 1)` consists of `q + 1` cosets of `K`, where `q` is the number of elements of the
residue field: those of the matrices `(ϖ, b; 0, 1)`, one for every residue class `b`, and that of
`diag(1, ϖ)`.
-/

open IsDedekindDomain NumberField

namespace ComplementaryLemmas.Hecke

variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}

/-- A matrix with entries in `𝒪_v` whose determinant is a unit is in `GL_2(𝒪_v)`. -/
theorem mem_glIntegral_two_of_det {g : GL (Fin 2) (v.adicCompletion F)}
    (hg : ∀ i j, g.1 i j ∈ v.adicCompletionIntegers F) (hdet : Valued.v g.1.det = 1) :
    g ∈ glIntegral F 2 v := by
  refine mem_glIntegral_iff.2 ⟨hg, fun i j => ?_⟩
  have hd : (g.1.det)⁻¹ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hdet, inv_one]
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_fin_two,
    Matrix.smul_apply, smul_eq_mul]
  refine mul_mem hd ?_
  fin_cases i <;> fin_cases j
  exacts [hg 1 1, neg_mem (hg 0 1), neg_mem (hg 1 0), hg 0 0]

theorem valued_det_eq_one {n : ℕ} {g : GL (Fin n) (v.adicCompletion F)}
    (hg : g ∈ glIntegral F n v) : Valued.v g.1.det = 1 := by
  obtain ⟨h, rfl⟩ := hg
  have e : Valued.v (h.det⁻¹.1.1 : v.adicCompletion F) * Valued.v (h.det.1.1 : v.adicCompletion F) =
      1 := by
    rw [← map_mul, ← MulMemClass.coe_mul, ← Units.val_mul, inv_mul_cancel]
    exact map_one _
  have h1 : Valued.v (h.det.1.1 : v.adicCompletion F) = 1 := le_antisymm h.det.1.2
    (e.symm.le.trans (mul_le_of_le_one_left' h.det⁻¹.1.2))
  refine (congrArg Valued.v ?_).trans h1
  exact (RingHom.map_det (v.adicCompletionIntegers F).subtype h.1).symm

theorem valued_det_inv_mul {n : ℕ} {k x y : GL (Fin n) (v.adicCompletion F)}
    (hk : k ∈ glIntegral F n v) (h : x.1.det = y.1.det) :
    Valued.v (x⁻¹ * (k * y)).1.det = 1 := by
  have hy : y.1.det ≠ 0 := (Matrix.GeneralLinearGroup.det y).ne_zero
  rw [Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, Matrix.coe_units_inv,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', h, mul_left_comm, inv_mul_cancel₀ hy, mul_one,
    valued_det_eq_one hk]

theorem valued_algebraMap_lt_one_iff {a : 𝓞 F} :
    Valued.v (algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F a)) < 1 ↔ a ∈ v.asIdeal := by
  rw [← v.valuation_lt_one_iff_mem (K := F)]
  exact iff_of_eq (congrArg (· < 1) (v.valuedAdicCompletion_eq_valuation' (algebraMap (𝓞 F) F a)))

/-- Every element of `𝒪_v` is congruent to an algebraic integer of `F`. -/
theorem exists_valued_sub_lt_one {x : v.adicCompletion F} (hx : x ∈ v.adicCompletionIntegers F) :
    ∃ a : 𝓞 F, Valued.v (x - algebraMap F (v.adicCompletion F) a) < 1 := by
  have h1 : {z : v.adicCompletion F | Valued.v z < 1} ∈ nhds 0 :=
    Valued.mem_nhds_zero.2 ⟨1, fun z hz => by
      simpa [Valuation.restrict_lt_iff_lt_embedding] using hz⟩
  have h0 : (fun y => x - y) ⁻¹' {z : v.adicCompletion F | Valued.v z < 1} ∈ nhds x :=
    (continuous_sub_left x).continuousAt.preimage_mem_nhds (by rwa [sub_self])
  obtain ⟨y, hy⟩ := (v.denseRange_algebraMap F).mem_nhds h0
  have hv (z : F) : Valued.v (algebraMap F (v.adicCompletion F) z) = v.valuation F z :=
    v.valuedAdicCompletion_eq_valuation' z
  have hy1 : v.valuation F y ≤ 1 := by
    rw [← hv, ← sub_sub_cancel x (algebraMap F _ y)]
    exact (Valuation.map_sub _ _ _).trans (max_le hx (le_of_lt hy))
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy1 1
  refine ⟨a, ?_⟩
  rw [← sub_add_sub_cancel x (algebraMap F _ y), ← map_sub]
  refine Valuation.map_add_lt _ hy ?_
  rw [hv, Valuation.map_sub_swap]
  exact ha

variable (ϖ : (v.adicCompletion F)ˣ)

/-- The matrix `(ϖ, a; 0, 1)`. -/
noncomputable def upperRep (a : v.adicCompletion F) : GL (Fin 2) (v.adicCompletion F) where
  val := !![ϖ.1, a; 0, 1]
  inv := !![ϖ⁻¹.1, -(ϖ⁻¹.1 * a); 0, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The matrix `diag(1, ϖ)`. -/
noncomputable def lowerRep : GL (Fin 2) (v.adicCompletion F) where
  val := !![1, 0; 0, ϖ.1]
  inv := !![1, 0; 0, ϖ⁻¹.1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- The cosets of `GL_2(𝒪_v)` in the double coset of `diag(ϖ, 1)`. -/
noncomputable def cosetRep :
    Option (𝓞 F ⧸ v.asIdeal) → GL (Fin 2) (v.adicCompletion F) ⧸ glIntegral F 2 v
  | none => lowerRep ϖ
  | some b => upperRep ϖ (algebraMap F (v.adicCompletion F) b.out)

variable {ϖ} (hϖ : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))

include hϖ in
theorem inv_mul_mem_iff {x : v.adicCompletion F} :
    ϖ⁻¹.1 * x ∈ v.adicCompletionIntegers F ↔ Valued.v x < 1 := by
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hϖ,
    ← mul_le_mul_iff_right₀ (a := WithZero.exp (-1 : ℤ)) (by simp), mul_inv_cancel_left₀ (by simp),
    mul_one, ← WithZero.lt_mul_exp_iff_le (by simp), ← WithZero.exp_add, neg_add_cancel,
    WithZero.exp_zero]

include hϖ in
theorem cosetRep_injective : Function.Injective (cosetRep ϖ) := by
  have h1 (b : v.adicCompletion F) : (lowerRep ϖ)⁻¹ * upperRep ϖ b ∉ glIntegral F 2 v := fun h => by
    have h11 : ϖ⁻¹.1 * 1 ∈ v.adicCompletionIntegers F := by
      have := (mem_glIntegral_iff.1 h).1 1 1
      simpa [lowerRep, upperRep, Matrix.mul_apply] using this
    rw [inv_mul_mem_iff hϖ, map_one] at h11
    exact lt_irrefl _ h11
  rintro (_ | b) (_ | b') h
  · rfl
  · exact (h1 _ (QuotientGroup.eq.1 h)).elim
  · exact (h1 _ (QuotientGroup.eq.1 h.symm)).elim
  · have h2 : ϖ⁻¹.1 * (algebraMap F (v.adicCompletion F) b'.out -
        algebraMap F (v.adicCompletion F) b.out) ∈ v.adicCompletionIntegers F := by
      have := (mem_glIntegral_iff.1 (QuotientGroup.eq.1 h)).1 0 1
      simpa [upperRep, Matrix.mul_apply, mul_sub, ← sub_eq_add_neg] using this
    rw [inv_mul_mem_iff hϖ, ← map_sub, ← map_sub, valued_algebraMap_lt_one_iff] at h2
    exact congrArg some (by simpa using (Ideal.Quotient.eq.2 h2).symm)

theorem upperRep_mem_leftCosets {a : v.adicCompletion F} (ha : a ∈ v.adicCompletionIntegers F) :
    (upperRep ϖ a : GL (Fin 2) (v.adicCompletion F) ⧸ glIntegral F 2 v) ∈
      leftCosets (glIntegral F 2 v) (upperRep ϖ 0) := by
  have hu : upperRep 1 a ∈ glIntegral F 2 v := mem_glIntegral_two_of_det
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [upperRep, zero_mem, one_mem, ha])
    (by simp [upperRep])
  exact mk_mem_leftCosets_iff.2 ⟨_, hu, 1, one_mem _, Units.ext (by simp [upperRep])⟩

theorem lowerRep_mem_leftCosets :
    (lowerRep ϖ : GL (Fin 2) (v.adicCompletion F) ⧸ glIntegral F 2 v) ∈
      leftCosets (glIntegral F 2 v) (upperRep ϖ 0) := by
  let w : GL (Fin 2) (v.adicCompletion F) := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
  have hw : w ∈ glIntegral F 2 v := mem_glIntegral_two_of_det
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [w, zero_mem, one_mem]) (by simp [w])
  exact mk_mem_leftCosets_iff.2 ⟨w, hw, w, hw, Units.ext (by simp [w, lowerRep, upperRep])⟩

include hϖ

theorem inv_lowerRep_mul_mem {k : GL (Fin 2) (v.adicCompletion F)} (hk : k ∈ glIntegral F 2 v)
    (hd : Valued.v (k.1 1 1) < 1) : (lowerRep ϖ)⁻¹ * (k * upperRep ϖ 0) ∈ glIntegral F 2 v := by
  have hk' := (mem_glIntegral_iff.1 hk).1
  have hϖ1 : ϖ.1 ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hϖ]
    exact (WithZero.exp_le_exp.2 (by norm_num)).trans_eq WithZero.exp_zero
  have h00 := mul_mem (hk' 0 0) hϖ1
  have h10 : ϖ.1⁻¹ * (k.1 1 0 * ϖ.1) ∈ v.adicCompletionIntegers F := by
    rw [mul_left_comm, inv_mul_cancel₀ ϖ.ne_zero, mul_one]
    exact hk' 1 0
  have h11 := (inv_mul_mem_iff hϖ).2 hd
  rw [Units.val_inv_eq_inv_val] at h11
  refine mem_glIntegral_two_of_det (fun i j => ?_)
    (valued_det_inv_mul hk (by simp [lowerRep, upperRep]))
  fin_cases i <;> fin_cases j <;>
    simp [lowerRep, upperRep, Matrix.mul_apply, hk' 0 1, h00, h10, h11]

theorem inv_upperRep_mul_mem {k : GL (Fin 2) (v.adicCompletion F)} (hk : k ∈ glIntegral F 2 v)
    {a : v.adicCompletion F} (ha : a ∈ v.adicCompletionIntegers F)
    (h : Valued.v (k.1 0 1 - a * k.1 1 1) < 1) :
    (upperRep ϖ a)⁻¹ * (k * upperRep ϖ 0) ∈ glIntegral F 2 v := by
  have hk' := (mem_glIntegral_iff.1 hk).1
  have hϖ1 : ϖ.1 ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, hϖ]
    exact (WithZero.exp_le_exp.2 (by norm_num)).trans_eq WithZero.exp_zero
  have h00 : ϖ.1⁻¹ * (k.1 0 0 * ϖ.1) + -(ϖ.1⁻¹ * a * (k.1 1 0 * ϖ.1)) ∈
      v.adicCompletionIntegers F := by
    convert sub_mem (hk' 0 0) (mul_mem ha (hk' 1 0)) using 1
    field_simp
    ring
  have h01 : ϖ.1⁻¹ * k.1 0 1 + -(ϖ.1⁻¹ * a * k.1 1 1) ∈ v.adicCompletionIntegers F := by
    rw [← sub_eq_add_neg, mul_assoc, ← mul_sub, ← Units.val_inv_eq_inv_val]
    exact (inv_mul_mem_iff hϖ).2 h
  have h10 := mul_mem (hk' 1 0) hϖ1
  refine mem_glIntegral_two_of_det (fun i j => ?_)
    (valued_det_inv_mul hk (by simp [upperRep]))
  fin_cases i <;> fin_cases j <;>
    simp [upperRep, Matrix.mul_apply, hk' 1 1, h00, h01, h10]

theorem range_cosetRep :
    Set.range (cosetRep ϖ) = leftCosets (glIntegral F 2 v) (upperRep ϖ 0) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_ | b, rfl⟩
    · exact lowerRep_mem_leftCosets
    · exact upperRep_mem_leftCosets (v.coe_mem_adicCompletionIntegers b.out)
  · rintro _ ⟨k, rfl⟩
    by_cases hd : Valued.v (k.1.1 1 1) < 1
    · exact ⟨none, QuotientGroup.eq.2 (inv_lowerRep_mul_mem hϖ k.2 hd)⟩
    · have hk := (mem_glIntegral_iff.1 k.2).1
      have hd1 : Valued.v (k.1.1 1 1) = 1 := le_antisymm (hk 1 1) (not_lt.1 hd)
      obtain ⟨a, ha⟩ := exists_valued_sub_lt_one (v := v) (x := k.1.1 0 1 / k.1.1 1 1) (by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀, hd1, div_one]
        exact hk 0 1)
      refine ⟨some (Ideal.Quotient.mk _ a), QuotientGroup.eq.2 (inv_upperRep_mul_mem hϖ k.2
        (v.coe_mem_adicCompletionIntegers _) ?_)⟩
      have hab : a - (Ideal.Quotient.mk v.asIdeal a).out ∈ v.asIdeal :=
        Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk v.asIdeal a)).symm
      have h1 := Valuation.map_add_lt _ ha (valued_algebraMap_lt_one_iff.2 hab)
      have hne : k.1.1 1 1 ≠ 0 := fun h => by simp [h] at hd1
      rw [map_sub, map_sub, sub_add_sub_cancel, ← mul_one (Valued.v (_ - _)), ← hd1, ← map_mul,
        sub_mul, div_mul_cancel₀ _ hne, hd1] at h1
      exact h1

/-- The double coset of `diag(ϖ, 1)` consists of `q + 1` cosets. -/
theorem ncard_leftCosets_diagonal_one {g : GL (Fin 2) (v.adicCompletion F)}
    (hg : g.1 = .diagonal fun j => if j.1 < 1 then ϖ.1 else 1) :
    (leftCosets (glIntegral F 2 v) g).ncard = Nat.card (𝓞 F ⧸ v.asIdeal) + 1 := by
  have e : g = upperRep ϖ 0 := Units.ext (hg.trans (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upperRep]))
  rw [e, ← range_cosetRep hϖ, ← Set.image_univ,
    Set.ncard_image_of_injective _ (cosetRep_injective hϖ), Set.ncard_univ]
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  exact Finite.card_option

omit hϖ in
/-- The double coset of `diag(ϖ, ϖ)` is one coset. -/
theorem ncard_leftCosets_diagonal_two {g : GL (Fin 2) (v.adicCompletion F)}
    (hg : g.1 = .diagonal fun j => if j.1 < 2 then ϖ.1 else 1) :
    (leftCosets (glIntegral F 2 v) g).ncard = 1 := by
  have e : g ∈ Subgroup.center _ := by
    rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar, hg]
    refine ⟨ϖ.1, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [leftCosets_of_mem_normalizer (Subgroup.center_le_normalizer _ e), Set.ncard_singleton]

end ComplementaryLemmas.Hecke
