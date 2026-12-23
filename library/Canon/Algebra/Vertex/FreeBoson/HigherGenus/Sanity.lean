import Canon.Algebra.Vertex.FreeBoson.HigherGenus
import Canon.Geometry.Manifold.RiemannSurface.Moduli
import Canon.Algebra.Vertex.FreeBoson.ZTwoOrbifold

open Complex MeasureTheory ConformalFieldTheory FreeBoson
open scoped Real ContDiff Manifold

noncomputable section

namespace HigherGenusSanity

variable {g : ℕ}

/-- A one-configuration path integral of unit mass whose vertex operators all take the value `v`.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
abbrev pointTheory (v : ℂ) : PathIntegral Unit Unit where
  Config := Unit
  measure := Measure.dirac ()
  vertex := fun _ _ _ => v

/-- String-amplitude data concentrated in genus `g₀`: every `M_{g,n}` is a point, with ghost
measure the unit point mass in genus `g₀` and zero otherwise; the matter theory is
`pointTheory v`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
abbrev genusData (g₀ n : ℕ) (v : ℂ) : PolyakovData.{0, 0} Unit n where
  moduli := fun _ => Unit
  ghostMeasure := fun g => if g = g₀ then Measure.dirac () else 0
  surface := fun _ _ => Unit
  puncture := fun _ _ _ => ()
  theory := fun _ _ => pointTheory v
  particle := fun _ => ()

/-- String-amplitude data with a term in every genus: every `M_{g,2}` is a point of unit ghost
mass and the matter theory is `pointTheory v`, so every genus contributes `v²`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
abbrev everyGenus (v : ℂ) : PolyakovData.{0, 0} Unit 2 where
  moduli := fun _ => Unit
  ghostMeasure := fun _ => Measure.dirac ()
  surface := fun _ _ => Unit
  puncture := fun _ _ _ => ()
  theory := fun _ _ => pointTheory v
  particle := fun _ => ()

/-- Vacuum string-amplitude data over the library's moduli space `M_g` (in `Type 1`), with ghost
measure `μ_g`, the surface `Σ_m` a representative of `m`, and the trivial unit-mass theory.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
abbrev moduliSpaceData (μ : ∀ g, @Measure (RiemannSurface.ModuliSpace g) ⊤) :
    PolyakovData.{1, 0} Unit 0 where
  moduli := RiemannSurface.ModuliSpace
  measurableSpace := fun _ => ⊤
  ghostMeasure := μ
  surface := fun _ m => (Quot.out m).carrier
  puncture := fun _ _ i => i.elim0
  theory := fun _ _ => { Config := Unit, measure := Measure.dirac (), vertex := fun _ _ _ => 1 }
  particle := fun i => i.elim0

/-- The coefficient of a power series, embedded as a Laurent series, at an index `z = k`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem ofPowerSeries_coeff_eq (P : PowerSeries ℂ) (k : ℕ) (z : ℤ) (h : z = k) :
    (HahnSeries.ofPowerSeries ℤ ℂ P).coeff z = PowerSeries.coeff k P := by
  subst h
  exact HahnSeries.ofPowerSeries_apply_coeff P k

/-- `∫_γ c η = c ∫_γ η`.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem integralAlong_const_mul {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] (c : ℂ) (η : X → ℂ) (γ : ℝ → X) :
    TopologicalRecursion.integralAlong (fun x => c * η x) γ =
      c * TopologicalRecursion.integralAlong η γ := by
  simp only [TopologicalRecursion.integralAlong, mul_assoc]
  exact intervalIntegral.integral_const_mul c _

/-- The empty correlator is the partition function (the total mass of the path-integral measure).
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
theorem nPointFunction_zero {ι X : Type} (P : PathIntegral ι X) (q : Fin 0 → ι) (z : Fin 0 → X) :
    nPointFunction P q z = (P.measure.real Set.univ : ℂ) := by
  simp [nPointFunction, Complex.real_smul]

/-- Two insertions of `V = v` in the point theory give `v²`: the correlator multiplies.
Catalogue: qt-not-n-point-function-of-vertex-operators. -/
theorem nPointFunction_point_two (v : ℂ) :
    nPointFunction (pointTheory v) (fun _ : Fin 2 => ()) (fun _ => ()) = v ^ 2 := by
  simp [nPointFunction, pointTheory]

/-- Tree level (`g = 0`, `n = 3`): the genus-`0` term is the coefficient of `λ^{2·0-2+3} = λ`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem amplitude_tree (v : ℂ) :
    (genusData 0 3 v).amplitude.coeff 1 = v ^ 3 := by
  rw [PolyakovData.amplitude, HahnSeries.coeff_single_mul, one_mul,
    ofPowerSeries_coeff_eq _ 0 _ (by norm_num), PowerSeries.coeff_mk]
  simp [PolyakovData.genusAmplitude, nPointFunction, pointTheory]

/-- One loop (`g = 1`, `n = 3`): the genus-`1` term is the coefficient of `λ^{2·1-2+3} = λ³`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem amplitude_one_loop (v : ℂ) :
    (genusData 1 3 v).amplitude.coeff 3 = v ^ 3 := by
  rw [PolyakovData.amplitude, HahnSeries.coeff_single_mul, one_mul,
    ofPowerSeries_coeff_eq _ 2 _ (by norm_num), PowerSeries.coeff_mk]
  simp [PolyakovData.genusAmplitude, nPointFunction, pointTheory]

/-- The vacuum amplitude (`n = 0`) concentrated at genus `0`, where the empty correlator of the
unit-mass point theory is `1`, has coefficient `1` at `λ^{2·0-2+0} = λ⁻²`: the exponent is not
truncated at `0`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem amplitude_vacuum_genus_zero (v : ℂ) :
    (genusData 0 0 v).amplitude.coeff (-2) = 1 := by
  rw [PolyakovData.amplitude, HahnSeries.coeff_single_mul, one_mul,
    ofPowerSeries_coeff_eq _ 0 _ (by norm_num), PowerSeries.coeff_mk]
  simp [PolyakovData.genusAmplitude, nPointFunction]

/-- A genus expansion with a term in every genus (`n = 2`, each genus contributing `v²`): every
even coefficient `λ^{2g}` is `v²`, nonzero for `v ≠ 0`. The amplitude is a formal series, not a
sum, so a divergent genus expansion is not collapsed to a junk value.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem amplitude_every_genus (v : ℂ) (g : ℕ) :
    (everyGenus v).amplitude.coeff (2 * g) = v ^ 2 := by
  rw [PolyakovData.amplitude, HahnSeries.coeff_single_mul, one_mul,
    ofPowerSeries_coeff_eq _ (2 * g) _ (by push_cast; ring), PowerSeries.coeff_mk]
  simp [PolyakovData.genusAmplitude, nPointFunction, pointTheory]

/-- Over the library's moduli space `M_g : Type 1` (the `moduli` field is universe-polymorphic),
the genus-`g` vacuum term of the unit-mass theory is the total ghost mass `μ_g(M_g)`.
Catalogue: qt-con-string-scattering-amplitude-polyakov-path-integral-form. -/
theorem genusAmplitude_moduliSpace (μ : ∀ g, @Measure (RiemannSurface.ModuliSpace g) ⊤)
    (g : ℕ) : (moduliSpaceData μ).genusAmplitude g = ((μ g).real Set.univ : ℂ) := by
  simp [PolyakovData.genusAmplitude, nPointFunction, Complex.real_smul]

/-- Genus zero: one spin structure, `ϑ = 1`, so `Z^{spin} = |det ∂̄_0|⁻¹`.
Catalogue: qt-def-partition-function-of-the-bosonic-spin-model-sum-over-spin-s. -/
theorem spinModelPartitionFunction_genus_zero (d : ℂ) (τ : Matrix (Fin 0) (Fin 0) ℂ) :
    spinModelPartitionFunction d τ = ‖d‖⁻¹ := by
  rw [spinModelPartitionFunction, Finset.sum_eq_single default
    (fun b _ hb => (hb (Subsingleton.elim _ _)).elim) (fun h => (h (Finset.mem_univ _)).elim),
    riemannThetaChar, tsum_eq_single default fun b hb => (hb (Subsingleton.elim _ _)).elim]
  simp

/-- `Z^{spin}` is `|det ∂̄_0|⁻¹` times a function of `τ` alone.
Catalogue: qt-def-partition-function-of-the-bosonic-spin-model-sum-over-spin-s. -/
theorem spinModelPartitionFunction_eq_inv_mul (d : ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    spinModelPartitionFunction d τ = ‖d‖⁻¹ * spinModelPartitionFunction 1 τ := by
  simp [spinModelPartitionFunction, Finset.mul_sum]

/-- Genus one: the classical part over `|η|²` is the torus partition function `Z_R` of `Basic`.
Catalogue: qt-def-compactified-free-boson-partition-function. -/
theorem partitionFunction_eq_classical_genus_one (R : ℝ) (t : ℂ) :
    partitionFunction R t =
      classicalPartitionFunction R (Matrix.of fun _ _ => t : Matrix (Fin 1) (Fin 1) ℂ) /
      (ModularForm.eta t * starRingEnd ℂ (ModularForm.eta t)) := by
  rw [classicalPartitionFunction, ← tsum_div_const,
    ← (Equiv.funUnique (Fin 1) (momentumLattice R)).symm.tsum_eq, partitionFunction]
  congr 1
  funext p
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, Fin.sum_univ_one, Matrix.of_apply,
    u1Character, map_div₀, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    map_pow]
  rw [div_mul_div_comm, ← Complex.exp_add]
  congr 2
  ring

/-- Genus zero: no instantons, `Z(R) = Z_qu = |det ∂̄_0|⁻¹`.
Catalogue: qt-def-compactified-free-boson-partition-function. -/
theorem compactifiedPartitionFunction_genus_zero (R : ℝ) (d : ℂ) (τ : Matrix (Fin 0) (Fin 0) ℂ) :
    compactifiedPartitionFunction R d τ = (‖d‖⁻¹ : ℝ) := by
  rw [compactifiedPartitionFunction, classicalPartitionFunction,
    tsum_eq_single default fun b hb => (hb (Subsingleton.elim _ _)).elim]
  simp

/-- Genus one with `det ∂̄_0 = η²` (so `Z_qu = |η|⁻²`): `Z(R)` is the torus partition function.
Catalogue: qt-def-compactified-free-boson-partition-function. -/
theorem compactifiedPartitionFunction_genus_one (R : ℝ) (t : ℂ) :
    compactifiedPartitionFunction R (ModularForm.eta t ^ 2)
      (Matrix.of fun _ _ => t : Matrix (Fin 1) (Fin 1) ℂ) =
      partitionFunction R t := by
  rw [partitionFunction_eq_classical_genus_one, compactifiedPartitionFunction, Complex.mul_conj,
    norm_pow, Complex.sq_norm, div_eq_inv_mul, Complex.ofReal_inv]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]

/-- For `∂φ = 2πi p ω` with `∮_{A_i} ω = 1`, the loop momentum around `A_i` is `p`.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem loopMomentum_of_normalized (A : Fin g → ℝ → X) (ω' : X → ℂ) (i : Fin g) (p : ℂ)
    (h : TopologicalRecursion.integralAlong ω' (A i) = 1) :
    loopMomentum A (fun x => 2 * π * I * p * ω' x) i = p := by
  rw [loopMomentum, integralAlong_const_mul (2 * π * I * p), h, mul_one,
    mul_div_cancel_left₀ _ two_pi_I_ne_zero]

/-- For `∂̄φ = -2πi p̄ ω̄` with `∮_{A_i} ω = 1`, the antiholomorphic loop momentum is `p̄`.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem loopMomentumBar_of_normalized (A : Fin g → ℝ → X) (ω' : X → ℂ) (i : Fin g) (p : ℂ)
    (h : TopologicalRecursion.integralAlong ω' (A i) = 1) :
    loopMomentumBar A (fun x => -(2 * π * I * p * starRingEnd ℂ (ω' x))) i = p := by
  have hc : (fun x => starRingEnd ℂ (-(2 * π * I * p * starRingEnd ℂ (ω' x)))) =
      fun x => 2 * π * I * starRingEnd ℂ p * ω' x := by
    funext x
    simp [map_ofNat]
  rw [loopMomentumBar, hc, loopMomentum_of_normalized A ω' i _ h, Complex.conj_conj]

omit [IsManifold 𝓘(ℂ) ω X] in
/-- A real field, with `∂̄φ` conjugate to `∂φ`, has conjugate loop momenta.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem loopMomentumBar_real (A : Fin g → ℝ → X) (dφ : X → ℂ) (i : Fin g) :
    loopMomentumBar A (fun x => starRingEnd ℂ (dφ x)) i = starRingEnd ℂ (loopMomentum A dφ i) := by
  simp only [loopMomentumBar, Complex.conj_conj]

/-- The unit circle as the only `A`-cycle of the plane.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
def unitCircle : Fin 1 → ℝ → ℂ := fun _ t => cexp (2 * π * I * t)

/-- Around the origin `∂φ = p/z` has the loop momentum `p`.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem loopMomentum_unitCircle (p : ℂ) : loopMomentum unitCircle (fun z => p / z) 0 = p := by
  have hd (t : ℝ) : deriv (unitCircle 0) t = 2 * π * I * unitCircle 0 t := by
    have h := ((hasDerivAt_id (t : ℂ)).const_mul (2 * π * I)).cexp.comp_ofReal
    refine h.deriv.trans ?_
    simp only [id_eq, mul_one, unitCircle]
    ring
  have h (t : ℝ) : p / unitCircle 0 t *
      deriv (extChartAt 𝓘(ℂ) (unitCircle 0 t) ∘ unitCircle 0) t = p * (2 * π * I) := by
    have hc : extChartAt 𝓘(ℂ) (unitCircle 0 t) ∘ unitCircle 0 = unitCircle 0 := by
      ext s
      simp [chartAt_self_eq]
    have h0 : unitCircle 0 t ≠ 0 := exp_ne_zero _
    rw [hc, hd]
    field_simp
  simp only [loopMomentum, TopologicalRecursion.integralAlong, h]
  simp [Real.pi_ne_zero]

/-- In the sector `(n, m)`, where the currents `i∂φ = p/z` and `i∂̄φ = p̄/z̄` have the zero modes
`(p, p̄)` of the momentum lattice, the loop momenta around the origin are `-i (p, p̄)`.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem loopMomentum_sector (R : ℝ) (nm : ℤ × ℤ) :
    loopMomentum unitCircle (fun z => -I * (momentumWinding R nm).1 / z) 0 =
        -I * (momentumWinding R nm).1 ∧
      loopMomentumBar unitCircle (fun z => -I * (momentumWinding R nm).2 / starRingEnd ℂ z) 0 =
        -I * (momentumWinding R nm).2 := by
  refine ⟨loopMomentum_unitCircle _, ?_⟩
  simp only [loopMomentumBar, map_div₀, Complex.conj_conj, loopMomentum_unitCircle]

/-- The field `R m arg z`, with `∂φ = R m/(2iz)` and `∂̄φ = -R m/(2i z̄)`, only winds around the
circle: its loop momenta are opposite.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem loopMomentum_winding (R m : ℝ) :
    loopMomentumBar unitCircle (fun z => -(R * m / (2 * I)) / starRingEnd ℂ z) 0 =
      -loopMomentum unitCircle (fun z => R * m / (2 * I) / z) 0 := by
  simp only [loopMomentumBar, map_div₀, Complex.conj_conj, loopMomentum_unitCircle]

omit [IsManifold 𝓘(ℂ) ω X] in
/-- The zero one-form has no loop momentum: `p_i = p̄_i = 0` for `∂φ = ∂̄φ = 0`.
Catalogue: qt-def-momentum-and-winding-operators-around-the-a-cycles. -/
theorem loopMomentum_zero (A : Fin g → ℝ → X) (i : Fin g) :
    loopMomentum A (fun _ => 0) i = 0 ∧ loopMomentumBar A (fun _ => 0) i = 0 := by
  simp [loopMomentum, loopMomentumBar, TopologicalRecursion.integralAlong]

/-- Genus zero: the character is the chiral factor alone.
Catalogue: qt-def-genus-g-characters-of-a-rational-free-boson-gaussian-cft. -/
theorem genusCharacter_genus_zero (N : ℕ) (c : ℂ) (τ : Matrix (Fin 0) (Fin 0) ℂ)
    (k : Fin 0 → ZMod N) : genusCharacter N c τ k = c := by
  rw [genusCharacter, tsum_eq_single default fun b hb => (hb (Subsingleton.elim _ _)).elim]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Complex.exp_zero, mul_one]

/-- Genus one with chiral factor `1/η`: `χ_k` is the `A_N` character, the sum of the `U(1)`
characters over the momenta `(Nn + k)/√N` of the representation `[φ_k]`.
Catalogue: qt-def-genus-g-characters-of-a-rational-free-boson-gaussian-cft. -/
theorem genusCharacter_genus_one (N : ℕ) [NeZero N] (t : ℂ) (k : Fin 1 → ZMod N) :
    genusCharacter N (ModularForm.eta t)⁻¹ (Matrix.of fun _ _ => t : Matrix (Fin 1) (Fin 1) ℂ) k =
      ∑' n : ℤ, u1Character (((N : ℝ) * n + (k 0).val) / Real.sqrt N) t := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hs : ((Real.sqrt N : ℝ) : ℂ) ^ 2 = N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    norm_cast
  rw [genusCharacter, ← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq, ← tsum_mul_left]
  congr 1
  funext n
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, Fin.sum_univ_one, Matrix.of_apply,
    u1Character]
  rw [div_eq_mul_inv _ (ModularForm.eta t), mul_comm (ModularForm.eta t)⁻¹]
  congr 2
  push_cast
  rw [div_pow, hs]
  field_simp

/-- Genus zero: only the untwisted sector, and `2⁰ = 1`. The normalisation is the fixed `2^{-g}`.
Catalogue: qt-def-orbifold-partition-function-as-a-sum-over-twisted-sectors -/
theorem orbifold_genus_zero (Z : (Fin 0 → ZMod 2) × (Fin 0 → ZMod 2) → ℂ) :
    orbifoldPartitionFunction Z = Z default := by
  rw [orbifoldPartitionFunction, Finset.sum_eq_single default
    (fun b _ hb => (hb (Subsingleton.elim _ _)).elim) (fun h => (h (Finset.mem_univ _)).elim)]
  simp

/-- Genus one with every sector equal to `1`: four sectors and the factor `2⁻¹`, so `2`, the
`½ Σ` of the torus. It follows the genus-one example above, whose value `4 T` depended on the free
normalisation `T` (`4` at `T = 1`); the printed `2^{-g}` fixes it.
Catalogue: qt-def-orbifold-partition-function-as-a-sum-over-twisted-sectors -/
theorem orbifold_genus_one_const :
    orbifoldPartitionFunction (g := 1) (fun _ => 1) = 2 := by
  simp [orbifoldPartitionFunction, Fintype.card_prod, ZMod.card]
  norm_num

/-- Genus two with every sector equal to `1`: sixteen sectors and the factor `2⁻²`, so `4`; a
prefactor `2⁻¹` without the power of the genus would give `8`.
Catalogue: qt-def-orbifold-partition-function-as-a-sum-over-twisted-sectors -/
theorem orbifold_genus_two_const :
    orbifoldPartitionFunction (g := 2) (fun _ => 1) = 4 := by
  simp [orbifoldPartitionFunction, Fintype.card_prod, ZMod.card]
  norm_num

/-- Genus one with one twisted sector of value `1` and all others `0`: the sum is `1/2`.
Catalogue: qt-def-orbifold-partition-function-as-a-sum-over-twisted-sectors -/
theorem orbifold_twisted_sector :
    orbifoldPartitionFunction (g := 1)
      (fun s => if s = (fun _ => 1, fun _ => 1) then 1 else 0) = 1 / 2 := by
  simp [orbifoldPartitionFunction]

/-- Genus one with the sectors the torus blocks `Z^{gh}` (`ofAdd 0 = 1` the untwisted label): the
normalised sum is the `ℤ₂` orbifold partition function `½ (Z^{++} + Z^{+-} + Z^{-+} + Z^{--})` of
the torus, term for term.
Catalogue: qt-def-orbifold-partition-function-as-a-sum-over-twisted-sectors -/
theorem orbifold_genus_one_eq_ZTwo (R : ℝ) (τ : UpperHalfPlane) :
    orbifoldPartitionFunction (g := 1) (fun s =>
      ZTwoOrbifold.block R (.ofAdd (s.1 0)) (.ofAdd (s.2 0)) τ) =
      ZTwoOrbifold.partitionFunction R τ := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [orbifoldPartitionFunction, ZTwoOrbifold.partitionFunction, Fintype.sum_prod_type,
    ← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
  simp only [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, hu, Finset.sum_pair h01, ofAdd_zero,
    pow_one, one_div]
  ring

end HigherGenusSanity
