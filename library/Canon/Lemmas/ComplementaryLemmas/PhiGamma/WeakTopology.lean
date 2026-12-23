import Canon.Lemmas.ComplementaryLemmas.PhiGamma.CohenRing
import Mathlib.Topology.Algebra.Nonarchimedean.Bases

/-!
# The weak topology of the Cohen ring of the cyclotomic tower

The Cohen ring `A` of the cyclotomic tower over `ℚ_p` has the weak topology, in which the subgroups
`p ^ n A + X ^ m ℤ_p⟦X⟧` are a base at zero.  It makes `A` a topological ring on which the group
`Γ = ℤ_p^×` acts continuously, and the map from `ℤ_p⟦X⟧` is continuous.
-/

namespace ComplementaryLemmas.PhiGamma.CohenRing

open PowerSeries Filter Topology Pointwise

variable (p : ℕ) [Fact p.Prime]

/-- The subgroup `p ^ n A + X ^ m ℤ_p⟦X⟧` of the Cohen ring `A`, for `i = (n, m)`. -/
noncomputable def weakSubgroup (i : ℕ × ℕ) : AddSubgroup (CohenRing p) where
  carrier := {x | ∃ f y, x = ofPowerSeries p (X ^ i.2 * f) + (p : CohenRing p) ^ i.1 * y}
  zero_mem' := ⟨0, 0, by rw [mul_zero, map_zero, mul_zero, add_zero]⟩
  add_mem' := by
    rintro _ _ ⟨f, y, rfl⟩ ⟨g, z, rfl⟩
    exact ⟨f + g, y + z, by rw [mul_add, map_add, mul_add]; ring⟩
  neg_mem' := by
    rintro _ ⟨f, y, rfl⟩
    exact ⟨-f, -y, by rw [mul_neg, map_neg, mul_neg]; ring⟩

variable {p}

theorem weakSubgroup_mono {i j : ℕ × ℕ} (h : i ≤ j) : weakSubgroup p j ≤ weakSubgroup p i := by
  rintro _ ⟨f, y, rfl⟩
  refine ⟨X ^ (j.2 - i.2) * f, (p : CohenRing p) ^ (j.1 - i.1) * y, ?_⟩
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Nat.add_sub_cancel' h.1,
    Nat.add_sub_cancel' h.2]

theorem pow_mul_mem_weakSubgroup (i : ℕ × ℕ) (y : CohenRing p) :
    (p : CohenRing p) ^ i.1 * y ∈ weakSubgroup p i :=
  ⟨0, y, by rw [mul_zero, map_zero, zero_add]⟩

theorem mul_mem_weakSubgroup {i : ℕ × ℕ} {x : CohenRing p} (hx : x ∈ weakSubgroup p i)
    (f : ℤ_[p]⟦X⟧) : ofPowerSeries p f * x ∈ weakSubgroup p i := by
  obtain ⟨g, y, rfl⟩ := hx
  exact ⟨f * g, ofPowerSeries p f * y, by rw [mul_left_comm, map_mul _ f]; ring⟩

/-- Multiplication by an element divided by `X ^ k` moves the second index by `k`. -/
theorem mul_mem_weakSubgroup_of_X_pow {i : ℕ × ℕ} {k : ℕ} {x z : CohenRing p} {f : ℤ_[p]⟦X⟧}
    {y : CohenRing p}
    (hx : ofPowerSeries p X ^ k * x = ofPowerSeries p f + (p : CohenRing p) ^ i.1 * y)
    (hz : z ∈ weakSubgroup p (i.1, i.2 + k)) : x * z ∈ weakSubgroup p i := by
  obtain ⟨g, w, rfl⟩ := hz
  refine ⟨f * g, y * ofPowerSeries p (X ^ i.2 * g) + x * w, ?_⟩
  have : x * ofPowerSeries p (X ^ (i.2 + k) * g) =
      (ofPowerSeries p X ^ k * x) * ofPowerSeries p (X ^ i.2 * g) := by
    rw [pow_add]
    simp only [map_mul, map_pow]
    ring
  rw [mul_add, this, hx]
  simp only [map_mul, map_pow]
  ring

variable (p) in
theorem ringSubgroupsBasis : RingSubgroupsBasis (weakSubgroup p) :=
  .of_comm _ (fun i j => ⟨i ⊔ j, le_inf (weakSubgroup_mono le_sup_left)
    (weakSubgroup_mono le_sup_right)⟩)
  (fun i => ⟨i, by
    rintro _ ⟨x, ⟨f, y, rfl⟩, z, hz, rfl⟩
    change (_ + _) * z ∈ weakSubgroup p i
    rw [add_mul, mul_assoc]
    exact add_mem (mul_mem_weakSubgroup hz _) (pow_mul_mem_weakSubgroup i _)⟩)
  (fun x i => by
    obtain ⟨k, f, y, h⟩ := exists_X_pow_mul_eq p i.1 x
    exact ⟨(i.1, i.2 + k), fun z hz => mul_mem_weakSubgroup_of_X_pow h hz⟩)

/-- The weak topology: the subgroups `p ^ n A + X ^ m ℤ_p⟦X⟧` are a base at zero. -/
noncomputable instance : TopologicalSpace (CohenRing p) :=
  (ringSubgroupsBasis p).topology

instance : IsTopologicalRing (CohenRing p) :=
  (ringSubgroupsBasis p).toRingFilterBasis.isTopologicalRing

theorem hasBasis_nhds (x : CohenRing p) :
    (𝓝 x).HasBasis (fun _ => True) fun i => {y | y - x ∈ weakSubgroup p i} :=
  (ringSubgroupsBasis p).hasBasis_nhds x

theorem continuous_iff {Y : Type*} [TopologicalSpace Y] {F : Y → CohenRing p} :
    Continuous F ↔ ∀ y i, ∀ᶠ z in 𝓝 y, F z - F y ∈ weakSubgroup p i := by
  simp only [continuous_iff_continuousAt, ContinuousAt, (hasBasis_nhds _).tendsto_right_iff,
    true_imp_iff]
  rfl

open scoped PowerSeries.WithPiTopology

/-- The power series whose first `m` coefficients are divisible by `p ^ n` go to
`p ^ n A + X ^ m ℤ_p⟦X⟧`. -/
theorem ofPowerSeries_mem {i : ℕ × ℕ} {f : ℤ_[p]⟦X⟧}
    (hf : ∀ m < i.2, (p : ℤ_[p]) ^ i.1 ∣ coeff m f) : ofPowerSeries p f ∈ weakSubgroup p i := by
  choose! c hc using hf
  refine ⟨mk fun m => coeff (m + i.2) f,
    ofPowerSeries p (mk fun m => if m < i.2 then c m else 0), ?_⟩
  rw [← map_natCast (ofPowerSeries p), ← map_pow, ← map_mul, ← map_add]
  congr 1
  ext m
  rw [map_add, coeff_X_pow_mul', coeff_mk, ← map_natCast (C (R := ℤ_[p])), ← map_pow, coeff_C_mul,
    coeff_mk]
  by_cases h : m < i.2
  · rw [if_pos h, if_neg (not_le.2 h), zero_add, hc m h]
  · rw [if_neg h, if_pos (not_lt.1 h), mul_zero, add_zero, Nat.sub_add_cancel (not_lt.1 h)]

variable (p) in
/-- The map from the power series, with the topology of coefficientwise convergence, is
continuous. -/
theorem continuous_ofPowerSeries : Continuous (ofPowerSeries p) := by
  refine continuous_iff.2 fun f i => ?_
  have h0 : ∀ᶠ c in 𝓝 (0 : ℤ_[p]), (p : ℤ_[p]) ^ i.1 ∣ c := by
    have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos hp (-i.1 : ℤ))] with c hc
    rwa [mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton] at hc
  have h : ∀ m < i.2, ∀ᶠ g in 𝓝 f, (p : ℤ_[p]) ^ i.1 ∣ coeff m (g - f) := fun m _ => by
    have hc := ((WithPiTopology.continuous_coeff ℤ_[p] m).tendsto f).sub_const (coeff m f)
    rw [sub_self] at hc
    simpa only [map_sub] using hc.eventually h0
  filter_upwards [(Set.finite_lt_nat i.2).eventually_all.2 h] with g hg
  rw [← map_sub]
  exact ofPowerSeries_mem hg

/-- The endomorphisms `X ↦ (1 + X) ^ a - 1` preserve the subgroups `p ^ n A + X ^ m ℤ_p⟦X⟧`. -/
theorem cycHom_mem {a : ℤ_[p]} (ha : IsUnit (ofPowerSeries p (cycSeries p a))) {i : ℕ × ℕ}
    {x : CohenRing p} (hx : x ∈ weakSubgroup p i) : cycHom a ha x ∈ weakSubgroup p i := by
  obtain ⟨f, y, rfl⟩ := hx
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (constantCoeff_cycSeries p a)
  refine ⟨q ^ i.2 * cycEnd p a f, cycHom a ha y, ?_⟩
  rw [map_add, map_mul (cycHom a ha), map_pow (cycHom a ha), map_natCast, cycHom_ofPowerSeries,
    map_mul (cycEnd p a), map_pow (cycEnd p a), cycEnd_apply p a X,
    subst_X (hasSubst_cycSeries p a), hq, mul_pow, mul_assoc]

theorem smul_mem {i : ℕ × ℕ} {x : CohenRing p} (γ : CycGamma p) (hx : x ∈ weakSubgroup p i) :
    γ • x ∈ weakSubgroup p i :=
  cycHom_mem _ hx

/-- The inverse of `X`. -/
noncomputable def invX (p : ℕ) [Fact p.Prime] : CohenRing p :=
  ↑(isUnit_ofPowerSeries_X p).unit⁻¹

theorem invX_mul : invX p * ofPowerSeries p X = 1 :=
  (isUnit_ofPowerSeries_X p).val_inv_mul

/-- The group multiplies `1 / X` by power series. -/
theorem exists_smul_invX (γ : CycGamma p) : ∃ f, γ • invX p = invX p * ofPowerSeries p f := by
  obtain ⟨q, hq⟩ := X_dvd_iff.2 (constantCoeff_cycSeries p (cycChar p γ))
  have hu : IsUnit q := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h := congrArg (coeff (0 + 1)) hq
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply] at h
    rw [← h, zero_add, coeff_one_cycSeries]
    exact Units.isUnit _
  obtain ⟨u, rfl⟩ := hu
  refine ⟨↑u⁻¹, left_inv_eq_right_inv (a := γ • ofPowerSeries p X) ?_ ?_⟩
  · rw [← smul_mul', invX_mul, smul_one]
  · rw [smul_ofPowerSeries, smul_def, cycEnd_apply, subst_X (hasSubst_cycSeries p _), hq, map_mul,
      mul_mul_mul_comm, mul_comm _ (invX p), invX_mul, one_mul, ← map_mul, Units.mul_inv, map_one]

theorem continuous_smul_ofPowerSeries (f : ℤ_[p]⟦X⟧) :
    Continuous fun γ : CycGamma p => γ • ofPowerSeries p f := by
  simp only [smul_ofPowerSeries]
  exact (continuous_ofPowerSeries p).comp (continuous_id.smul continuous_const)

theorem continuous_smul_invX : Continuous fun γ : CycGamma p => γ • invX p := by
  refine continuous_iff.2 fun γ₀ i => ?_
  filter_upwards [continuous_iff.1 (continuous_smul_ofPowerSeries X) γ₀ (i.1, i.2 + 2)] with γ hγ
  obtain ⟨f, hf⟩ := exists_smul_invX γ
  obtain ⟨f₀, hf₀⟩ := exists_smul_invX γ₀
  have h : γ • invX p - γ₀ • invX p =
      γ • invX p * γ₀ • invX p * -(γ • ofPowerSeries p X - γ₀ • ofPowerSeries p X) := by
    have h₁ : γ • invX p * γ • ofPowerSeries p X = 1 := by rw [← smul_mul', invX_mul, smul_one]
    have h₂ : γ₀ • invX p * γ₀ • ofPowerSeries p X = 1 := by rw [← smul_mul', invX_mul, smul_one]
    linear_combination (γ₀ • invX p) * h₁ - (γ • invX p) * h₂
  rw [h]
  refine mul_mem_weakSubgroup_of_X_pow (k := 2) (f := f * f₀) (y := 0) ?_ (neg_mem hγ)
  rw [hf, hf₀, map_mul]
  have h₁ := invX_mul (p := p)
  linear_combination (ofPowerSeries p f * ofPowerSeries p f₀) *
    (invX p * ofPowerSeries p X + 1) * h₁

theorem continuous_smul_const (x : CohenRing p) : Continuous fun γ : CycGamma p => γ • x := by
  refine continuous_iff.2 fun γ₀ i => ?_
  obtain ⟨k, f, y, h⟩ := exists_X_pow_mul_eq p i.1 x
  have hx : x = invX p ^ k * ofPowerSeries p f + (p : CohenRing p) ^ i.1 * (invX p ^ k * y) := by
    calc x = (invX p * ofPowerSeries p X) ^ k * x := by rw [invX_mul, one_pow, one_mul]
      _ = invX p ^ k * (ofPowerSeries p X ^ k * x) := by ring
      _ = _ := by rw [h]; ring
  have hp (γ : CycGamma p) : γ • (p : CohenRing p) = p :=
    map_natCast (MulSemiringAction.toRingHom _ _ γ) p
  have hc : Continuous fun γ : CycGamma p => (γ • invX p) ^ k * γ • ofPowerSeries p f :=
    (continuous_smul_invX.pow k).mul (continuous_smul_ofPowerSeries f)
  filter_upwards [continuous_iff.1 hc γ₀ i] with γ hγ
  have h' := add_mem hγ (pow_mul_mem_weakSubgroup i (γ • (invX p ^ k * y) - γ₀ • (invX p ^ k * y)))
  convert h' using 1
  rw [hx]
  simp only [smul_add, smul_mul', smul_pow', hp]
  ring

instance : ContinuousSMul (CycGamma p) (CohenRing p) where
  continuous_smul := by
    refine continuous_iff.2 fun q i => ?_
    filter_upwards [prod_mem_nhds ((continuous_iff.1 (continuous_smul_const q.2)) q.1 i)
      ((hasBasis_nhds q.2).mem_of_mem (i := i) trivial)] with r hr
    have h := add_mem (smul_mem r.1 hr.2) hr.1
    rwa [smul_sub, sub_add_sub_cancel] at h

end ComplementaryLemmas.PhiGamma.CohenRing
