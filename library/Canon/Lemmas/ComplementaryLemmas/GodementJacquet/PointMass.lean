import Canon.NumberTheory.Automorphic.GodementJacquet
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Local factors of Godement and Jacquet for point masses

For the trivial representation of `GL_n(K)`, the trivial additive character and the point masses at
a matrix `g₀` with integral entries and `v(det g₀) = m`, every zeta integral is a monomial of degree
`m`. Both polynomials of the local factors are then `1`, and the local constant is `q^{-m} t^{-2m}`.
These factors are not those of a representation of the source, where the measures are Haar measures;
they serve to tell formulas for the local constant apart when `n` is at least `2`.

## Main results

* `ComplementaryLemmas.GodementJacquet.pointMass`: the local factors.
* `ComplementaryLemmas.GodementJacquet.exists_schwartzBruhat_ne_zero`: over a field with compact valuation
  ring there is a test function that does not vanish at `g₀`.
* `ComplementaryLemmas.GodementJacquet.finite_residueField`: the residue field is then finite.
* `ComplementaryLemmas.GodementJacquet.compactSpace_integer_laurentSeries`: the valuation ring of the field
  of Laurent series over a finite field is compact.
-/

open MeasureTheory WithZero Matrix.GeneralLinearGroup

noncomputable section

namespace ComplementaryLemmas.GodementJacquet

section PointMass

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [Valued K ℤᵐ⁰]
  [MeasurableSpace (Matrix n n K)]

/-- The trace of the identity of `ℂ` is `1`. -/
theorem finiteRankTrace_id : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).finiteRankTrace = 1 := by
  have hr : (LinearMap.id : ℂ →ₗ[ℂ] ℂ).restrict
      (fun x _ => LinearMap.mem_range_self LinearMap.id x) = LinearMap.id := by
    ext
    rfl
  rw [LinearMap.finiteRankTrace, hr, LinearMap.trace_id, LinearMap.range_id, finrank_top,
    Module.finrank_self, Nat.cast_one]

/-- The coefficients of the trivial representation on `ℂ` are constant. -/
theorem coefficient_trivial {G : Type*} [Group G] (u : Module.End ℂ ℂ) (g : G) :
    (Representation.trivial ℂ G ℂ).coefficient u g = u.finiteRankTrace := by
  simp only [Representation.coefficient, Representation.isTrivial_def, LinearMap.comp_id]

/-- A polynomial times a monomial has finitely many coefficients. -/
theorem finite_support_mul_single (P : Polynomial ℂ) (m : ℤ) (c : ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ) * HahnSeries.single m c).support.Finite := by
  have h1 : (HahnSeries.ofPowerSeries ℤ ℂ (P : PowerSeries ℂ)).support.Finite := by
    rw [HahnSeries.ofPowerSeries_apply]
    refine Set.Finite.subset (Set.Finite.image _ ?_) HahnSeries.support_embDomain_subset
    refine P.support.finite_toSet.subset fun k hk => Polynomial.mem_support_iff.mpr fun h => hk ?_
    rw [HahnSeries.coeff_toPowerSeries_symm, Polynomial.coeff_coe, h]
  exact (h1.add ((Set.finite_singleton m).subset HahnSeries.support_single_subset)).subset
    HahnSeries.support_mul_subset

/-- The zeta integral of a point mass is a monomial. -/
theorem zeta_dirac [MeasurableSingletonClass (GL n K)] {g₀ : GL n K} {m : ℤ}
    (hg₀ : Valued.v (g₀ : Matrix n n K).det = exp (-m)) (φ : Matrix n n K → ℂ) (f : GL n K → ℂ) :
    godementJacquetZeta (Measure.dirac g₀) φ f =
      HahnSeries.single m ((Real.sqrt (Nat.card (Valued.ResidueField K)) : ℂ) ^
        ((1 - (Fintype.card n : ℤ)) * m) * (φ g₀ * f g₀)) := by
  classical
  have key : ∀ (a : ℤ → ℂ) (x : LaurentSeries ℂ), a = x.coeff →
      (if h : BddBelow (Function.support a) then HahnSeries.ofSuppBddBelow a h else 0) = x := by
    rintro a x rfl
    split_ifs with h
    · rfl
    · exact absurd ⟨x.order, fun i hi => HahnSeries.order_le_of_coeff_ne_zero hi⟩ h
  refine (Eq.trans (by rfl) (key _ _ (funext fun k => ?_)))
  rw [setIntegral_dirac, HahnSeries.coeff_single]
  by_cases h : k = m
  · subst h
    rw [if_pos (show g₀ ∈ {g : GL n K | Valued.v (g : Matrix n n K).det = exp (-k)} from hg₀),
      if_pos rfl]
  · rw [if_neg (fun hk : g₀ ∈ {g : GL n K | Valued.v (g : Matrix n n K).det = exp (-k)} =>
      h (neg_injective (exp_injective (Eq.trans (Eq.symm hk) hg₀)))), if_neg h, mul_zero]

/-- For the trivial additive character and the point mass at an integral matrix, the Fourier
transform is constant. -/
theorem fourierTransform_dirac [MeasurableSingletonClass (Matrix n n K)] {a : Matrix n n K}
    (ha : ∀ i j, Valued.v (a i j) ≤ 1) (φ : Matrix n n K → ℂ) (y : Matrix n n K) :
    Matrix.fourierTransform 1 (Measure.dirac a) φ y = φ a := by
  have hμ : Matrix.selfDualMeasure 1 (Measure.dirac a) = Measure.dirac a := by
    rw [Matrix.selfDualMeasure, Measure.dirac_apply_of_mem
      (show a ∈ {x : Matrix n n K | ∀ i j, Valued.v (x i j) ≤ 1} from ha),
      Measure.dirac_apply_of_mem (show a ∈ {y : Matrix n n K | ∀ x : Matrix n n K,
        (∀ i j, Valued.v (x i j) ≤ 1) → (1 : AddChar K Circle) (Matrix.trace (x * y)) = 1} from
          fun _ _ => AddChar.one_apply _), one_mul, ENNReal.one_rpow, one_smul]
  rw [Matrix.fourierTransform, VectorFourier.fourierIntegral, hμ, integral_dirac, AddChar.one_apply,
    one_smul]

/-- The local factors of the trivial representation of `GL_n(K)` for point masses at `g₀`. -/
def pointMass [MeasurableSingletonClass (Matrix n n K)] [MeasurableSingletonClass (GL n K)]
    [Finite (Valued.ResidueField K)] {g₀ : GL n K} {m : ℤ}
    (hg : ∀ i j, Valued.v ((g₀ : Matrix n n K) i j) ≤ 1)
    (hg₀ : Valued.v (g₀ : Matrix n n K).det = exp (-m)) {φ₀ : Matrix n n K → ℂ}
    (hφ₀ : φ₀ ∈ Matrix.schwartzBruhat) (h₀ : φ₀ g₀ ≠ 0) :
    (Representation.trivial ℂ (GL n K) ℂ).GodementJacquetFactors 1
      (Measure.dirac (g₀ : Matrix n n K)) (Measure.dirac g₀) where
  L := 1
  Lv := 1
  ε := (Nat.card (Valued.ResidueField K) : ℂ) ^ (-m)
  exponent := -(2 * m)
  L_coeff_zero := Polynomial.coeff_one_zero
  Lv_coeff_zero := Polynomial.coeff_one_zero
  ε_ne_zero := zpow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  L_dvd_iff P := by
    simp only [one_dvd, true_iff]
    intro φ _ u _
    rw [zeta_dirac hg₀]
    exact finite_support_mul_single _ _ _
  Lv_dvd_iff P := by
    simp only [one_dvd, true_iff]
    intro φ _ u _
    rw [zeta_dirac hg₀]
    exact finite_support_mul_single _ _ _
  zeta_ne_zero := by
    refine ⟨φ₀, hφ₀, LinearMap.id, ⟨inferInstance, ⊤, isOpen_univ, fun _ _ => ?_⟩, ?_⟩
    · constructor <;> ext <;>
        simp only [Representation.isTrivial_def, LinearMap.comp_id, LinearMap.id_coe, id_eq]
    · rw [zeta_dirac hg₀, coefficient_trivial, finiteRankTrace_id, mul_one]
      exact HahnSeries.single_ne_zero (mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.2
        (Real.sqrt_pos.2 (Nat.cast_pos.2 Nat.card_pos)).ne')) h₀)
  functional_equation φ _ u _ k := by
    rw [zeta_dirac hg₀, zeta_dirac hg₀, fourierTransform_dirac hg, coefficient_trivial,
      coefficient_trivial, Polynomial.coe_one, map_one, one_mul, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    by_cases hk : k = -m
    · rw [if_pos (by omega), if_pos (by omega), hk]
    · rw [if_neg (by omega), if_neg (by omega), mul_zero, mul_zero]

omit [MeasurableSpace (Matrix n n K)] [DecidableEq n] in
/-- Over a field with compact valuation ring the indicator function of the integral matrices is a
test function. -/
theorem exists_schwartzBruhat_ne_zero [CompactSpace (Valued.integer K)] {a : Matrix n n K}
    (ha : ∀ i j, Valued.v (a i j) ≤ 1) :
    ∃ φ : Matrix n n K → ℂ, φ ∈ Matrix.schwartzBruhat ∧ φ a ≠ 0 := by
  let L : Set (Matrix n n K) := Set.univ.pi fun _ => Set.univ.pi fun _ => Valued.integer K
  have hcl : IsClopen L :=
    ⟨isClosed_set_pi fun _ _ => isClosed_set_pi fun _ _ => Valued.isClosed_integer K,
      isOpen_set_pi Set.finite_univ fun _ _ => isOpen_set_pi Set.finite_univ fun _ _ =>
        Valued.isOpen_integer K⟩
  refine ⟨LocallyConstant.charFn ℂ hcl, ⟨LocallyConstant.isLocallyConstant _, ?_⟩, ?_⟩
  · exact HasCompactSupport.intro (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_iff_compactSpace.2 inferInstance) fun x hx => Set.indicator_of_notMem hx _
  · have h1 : LocallyConstant.charFn ℂ hcl a = 1 :=
      (LocallyConstant.charFn_eq_one ℂ a hcl).2 fun i _ j _ => ha i j
    exact h1 ▸ one_ne_zero

end PointMass

/-- A compact valuation ring has a finite residue field. -/
theorem finite_residueField {K : Type*} [Field K] [Valued K ℤᵐ⁰]
    [CompactSpace (Valued.integer K)] : Finite (Valued.ResidueField K) := by
  have ho : IsOpen ((IsLocalRing.maximalIdeal (Valued.integer K)).toAddSubgroup :
      Set (Valued.integer K)) := by
    convert (Valued.isOpen_ball K 1).preimage continuous_subtype_val using 1
    ext x
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Valuation.restrict_lt_one_iff]
    exact (IsLocalRing.mem_maximalIdeal x).trans Valuation.Integer.not_isUnit_iff_valuation_lt_one
  exact AddSubgroup.quotient_finite_of_isOpen _ ho

section LaurentSeries

open scoped PowerSeries.WithPiTopology

/-- The valuation ring of the field of Laurent series over a finite field is compact: it is the
image of the ring of power series with the product topology. -/
theorem compactSpace_integer_laurentSeries (k : Type*) [Field k] [Finite k] :
    CompactSpace (Valued.integer (LaurentSeries k)) := by
  let _ : TopologicalSpace k := ⊥
  have : DiscreteTopology k := ⟨rfl⟩
  have hcomp : CompactSpace (PowerSeries k) :=
    inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → k))
  have hc : Continuous fun F : PowerSeries k => (F : LaurentSeries k) := by
    refine continuous_iff_continuousAt.2 fun F => ?_
    refine Filter.tendsto_def.2 fun s hs => ?_
    obtain ⟨γ, hγ⟩ := Valued.mem_nhds.1 hs
    have hg : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (γ.isUnit.map MonoidWithZeroHom.ValueGroup₀.embedding).ne_zero
    set N : ℕ := (-(log (MonoidWithZeroHom.ValueGroup₀.embedding γ.1)) + 1).toNat with hN
    have hopen : IsOpen {G : PowerSeries k | ∀ n ∈ Finset.range N,
        PowerSeries.coeff n G = PowerSeries.coeff n F} := by
      have : {G : PowerSeries k | ∀ n ∈ Finset.range N,
          PowerSeries.coeff n G = PowerSeries.coeff n F} =
          ⋂ n ∈ Finset.range N, PowerSeries.coeff n ⁻¹' {PowerSeries.coeff n F} := by
        ext G
        simp
      rw [this]
      exact isOpen_biInter_finset fun n _ =>
        (isOpen_discrete _).preimage (PowerSeries.WithPiTopology.continuous_coeff k n)
    refine Filter.mem_of_superset (hopen.mem_nhds fun n _ => rfl) fun G hG => hγ ?_
    rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
    refine lt_of_le_of_lt (b := exp (-(N : ℤ))) ?_ ?_
    · refine (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k).2 fun n hn => ?_
      rw [HahnSeries.coeff_sub, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
      split_ifs with h0
      · exact sub_zero 0
      · rw [hG _ (Finset.mem_range.2 (by omega)), sub_self]
    · exact lt_of_lt_of_eq (exp_lt_exp.mpr (by omega)) (exp_log hg)
  refine isCompact_iff_compactSpace.1 ?_
  have := isCompact_range hc
  convert this using 1
  ext x
  exact LaurentSeries.val_le_one_iff_eq_coe k x

end LaurentSeries

end ComplementaryLemmas.GodementJacquet
