import Canon.Cluster.CanonicalTwoForm
import Canon.Lemmas.Cluster.EulerDerivation
import Canon.Lemmas.Cluster.RankTwoSeed

/-!
# Tests for `ClusterEnsemble.LatticeSeed.canonicalTwoForm`

* The matrix `ε̃` is skew-symmetric, and `ε̃_ij = d_i ε_ij` for the exchange matrix `ε` of the
  seed (`epsTilde_skew`, `epsTilde_eq`).
* The form `d log A_i` is `dA_i / A_i` (`single_smul_dlogA`) and has the value `1` on the Euler
  vector field `A_i ∂/∂A_i` and `0` on the other ones (`euler_dlogA`).
* The value of the canonical 2-form on the vector fields `A_k ∂/∂A_k` and `A_l ∂/∂A_l` is the
  constant `2 ε̃_kl` (`evalTwo_euler`); for a seed of rank two the form is
  `2 ε̃_01 d log A_0 ∧ d log A_1` (`canonicalTwoForm_fin_two`).
* For the seed of type `B₂` with multipliers `(1, 2)` this value is `4`; the form is not zero and
  is not the sum over the pairs `i < j` only. For a seed with two frozen vectors and
  `(e_0, e_1) = 1/2`, which has an exchange number that is not an integer, the value is `1`.
-/

noncomputable section

namespace ClusterEnsemble.LatticeSeed.canonicalTwoForm

open AddMonoidAlgebra KaehlerDifferential

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed I Λ)

/-- The matrix `ε̃` is skew-symmetric. -/
theorem epsTilde_skew (i j : I) : s.epsTilde i j = -s.epsTilde j i := by
  rw [epsTilde, epsTilde, s.form_skew]
  ring

/-- The number `ε̃_ij` is `d_i ε_ij`, where `ε` is the exchange matrix of the seed. -/
theorem epsTilde_eq (i j : I) : s.epsTilde i j = s.d i * s.toSeed.ε i j :=
  rfl

/-- The number `ε̃_ij` is `d_i d_j (e_i, e_j)`. -/
theorem epsTilde_eq_mul_form (i j : I) :
    s.epsTilde i j = s.d i * s.d j * s.form (s.basis i) (s.basis j) := by
  rw [epsTilde]
  ring

variable [DecidableEq I]

/-- The coordinate of a vector of `Λ°` along the vector `f_k` of the quasidual basis, as an
additive map to `ℚ`. -/
def coordinate (k : I) : s.quasidualLattice →+ ℚ :=
  (Int.castAddHom ℚ).comp (s.quasidualBasis.coord k).toAddMonoidHom

/-- The coordinate of `f_i` along `f_k` is `1` if `i = k` and `0` otherwise. -/
theorem coordinate_basis (k i : I) :
    coordinate s k (s.quasidualBasis i) = if i = k then 1 else 0 := by
  simp [coordinate, Finsupp.single_apply]

/-- The Euler vector field `A_k ∂/∂A_k` of the seed torus. -/
def euler (k : I) : Derivation ℚ (AddMonoidAlgebra ℚ s.quasidualLattice)
    (AddMonoidAlgebra ℚ s.quasidualLattice) :=
  eulerDerivation (coordinate s k)

/-- The vector field `A_k ∂/∂A_k` multiplies `A_k` by `1` and kills the other cluster
coordinates. -/
theorem euler_single (k i : I) :
    euler s k (single (s.quasidualBasis i) 1) =
      if i = k then single (s.quasidualBasis i) 1 else 0 := by
  rw [euler, eulerDerivation_single, coordinate_basis]
  split_ifs <;> simp

/-- The form `d log A_i` has the value `1` on the vector field `A_i ∂/∂A_i` and `0` on the
vector fields `A_k ∂/∂A_k` with `k ≠ i`. -/
theorem euler_dlogA (k i : I) :
    (euler s k).liftKaehlerDifferential (s.dlogA i) = if i = k then 1 else 0 := by
  rw [dlogA, euler, eulerDerivation_single_smul_D, coordinate_basis, neg_add_cancel]
  split_ifs <;> simp [one_def]

/-- The value of the canonical 2-form on the vector fields `A_k ∂/∂A_k` and `A_l ∂/∂A_l` is the
constant `ε̃_kl - ε̃_lk`. -/
theorem evalTwo_euler_eq_sub (k l : I) :
    evalTwo (euler s k) (euler s l) s.canonicalTwoForm =
      algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (s.epsTilde k l - s.epsTilde l k) := by
  rw [canonicalTwoForm, euler, euler]
  simp only [dlogA]
  rw [evalTwo_sum_single_smul_D]
  simp only [coordinate_basis, neg_add_cancel, add_zero]
  rw [coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, single_sub]
  simp only [mul_sub, single_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    apply_ite (single (0 : s.quasidualLattice)), single_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

/-- The value of the canonical 2-form on the vector fields `A_k ∂/∂A_k` and `A_l ∂/∂A_l` is the
constant `2 ε̃_kl = 2 d_k d_l (e_k, e_l)`. -/
theorem evalTwo_euler (k l : I) :
    evalTwo (euler s k) (euler s l) s.canonicalTwoForm =
      algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (2 * s.epsTilde k l) := by
  rw [evalTwo_euler_eq_sub, epsTilde_skew s l k, sub_neg_eq_add, two_mul]

/-- The form `d log A_i` is `dA_i / A_i`: multiplied by `A_i` it is `dA_i`. -/
theorem single_smul_dlogA (i : I) :
    single (s.quasidualBasis i) (1 : ℚ) • s.dlogA i =
      D ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (single (s.quasidualBasis i) 1) := by
  rw [dlogA, smul_smul, single_mul_single, add_neg_cancel, mul_one, ← one_def, one_smul]

/-- The canonical 2-form of a seed whose form vanishes is zero. -/
theorem eq_zero_of_form (h : ∀ i j, s.form (s.basis i) (s.basis j) = 0) :
    s.canonicalTwoForm = 0 := by
  simp [canonicalTwoForm, epsTilde, h]

end General

/-! ### Seeds of rank two -/

section RankTwo

variable {Λ : Type*} [AddCommGroup Λ] (s : LatticeSeed (Fin 2) Λ)

/-- A sum `∑ c_ij v_i ∧ v_j` over two indices is `(c_01 - c_10) v_0 ∧ v_1`. -/
theorem sum_fin_two_ιMulti {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    (c : Fin 2 → Fin 2 → S) (v : Fin 2 → M) :
    ∑ i, ∑ j, c i j • exteriorPower.ιMulti S 2 ![v i, v j] =
      (c 0 1 - c 1 0) • exteriorPower.ιMulti S 2 ![v 0, v 1] := by
  have h00 : exteriorPower.ιMulti S 2 ![v 0, v 0] = 0 :=
    (exteriorPower.ιMulti S 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have h11 : exteriorPower.ιMulti S 2 ![v 1, v 1] = 0 :=
    (exteriorPower.ιMulti S 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  have h10 : exteriorPower.ιMulti S 2 ![v 1, v 0] = -exteriorPower.ιMulti S 2 ![v 0, v 1] := by
    rw [← (exteriorPower.ιMulti S 2).map_swap ![v 0, v 1] (i := 0) (j := 1) (by decide)]
    congr 1
    ext i
    fin_cases i <;> rfl
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, h00, h11, h10, smul_zero, smul_zero,
    zero_add, add_zero, smul_neg]
  exact (sub_eq_add_neg _ _).symm.trans (sub_smul _ _ _).symm

/-- The canonical 2-form of a seed of rank two is `2 ε̃_01 d log A_0 ∧ d log A_1`: the two
terms of the sum with `i ≠ j` are equal, and the terms with `i = j` vanish. -/
theorem canonicalTwoForm_fin_two :
    s.canonicalTwoForm =
      algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (2 * s.epsTilde 0 1) •
        exteriorPower.ιMulti (AddMonoidAlgebra ℚ s.quasidualLattice) 2
          ![s.dlogA 0, s.dlogA 1] := by
  have hc : algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (s.epsTilde 0 1) -
      algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (s.epsTilde 1 0) =
        algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (2 * s.epsTilde 0 1) := by
    rw [← map_sub, epsTilde_skew s 1 0, sub_neg_eq_add, two_mul]
  exact (sum_fin_two_ιMulti (fun i j =>
    algebraMap ℚ (AddMonoidAlgebra ℚ s.quasidualLattice) (s.epsTilde i j)) s.dlogA).trans
      (congrArg (· • exteriorPower.ιMulti (AddMonoidAlgebra ℚ s.quasidualLattice) 2
        ![s.dlogA 0, s.dlogA 1]) hc)

/-- The numbers `ε̃_ij` of the seed of type `B₂`: `ε̃_01 = d_0 d_1 (e_0, e_1) = 2`. -/
theorem epsTilde_b2Seed (i j : Fin 2) : b2Seed.epsTilde i j = ![![0, 2], ![-2, 0]] i j := by
  change ((![1, 2] : Fin 2 → ℤ) i : ℚ) *
    (detForm 1 (Pi.basisFun ℤ (Fin 2) i) (Pi.basisFun ℤ (Fin 2) j) *
      ((![1, 2] : Fin 2 → ℤ) j : ℚ)) = _
  rw [detForm_basis]
  fin_cases i <;> fin_cases j <;> norm_num

/-- For the seed of type `B₂` the value of the canonical 2-form on the vector fields
`A_0 ∂/∂A_0` and `A_1 ∂/∂A_1` is `4 = 2 d_0 d_1 (e_0, e_1)`. -/
theorem evalTwo_euler_b2Seed :
    evalTwo (euler b2Seed 0) (euler b2Seed 1) b2Seed.canonicalTwoForm =
      algebraMap ℚ (AddMonoidAlgebra ℚ b2Seed.quasidualLattice) 4 := by
  rw [evalTwo_euler, epsTilde_b2Seed]
  norm_num

/-- The canonical 2-form of the seed of type `B₂` is not zero. -/
theorem canonicalTwoForm_b2Seed_ne_zero : b2Seed.canonicalTwoForm ≠ 0 := by
  intro h
  have h' := evalTwo_euler_b2Seed
  rw [h, map_zero, coe_algebraMap, Function.comp_apply, Algebra.algebraMap_self,
    RingHom.id_apply] at h'
  exact absurd (single_eq_zero.1 h'.symm) (by norm_num)

/-- The canonical 2-form of the seed of type `B₂` is not the form
`ε̃_01 d log A_0 ∧ d log A_1`, the sum over the pairs `i < j` only. -/
theorem canonicalTwoForm_b2Seed_ne_half :
    b2Seed.canonicalTwoForm ≠
      algebraMap ℚ (AddMonoidAlgebra ℚ b2Seed.quasidualLattice) (b2Seed.epsTilde 0 1) •
        exteriorPower.ιMulti (AddMonoidAlgebra ℚ b2Seed.quasidualLattice) 2
          ![b2Seed.dlogA 0, b2Seed.dlogA 1] := by
  intro h
  have h' := evalTwo_euler_b2Seed
  rw [h, map_smul, evalTwo_ιMulti, euler_dlogA, euler_dlogA, euler_dlogA, euler_dlogA,
    epsTilde_b2Seed, coe_algebraMap, Function.comp_apply, Function.comp_apply,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at h'
  simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, mul_one, mul_zero, sub_zero,
    smul_eq_mul, one_def, single_mul_single, add_zero, single_right_inj] at h'
  norm_num at h'

/-- The numbers `ε̃_ij` of the seed with two frozen vectors: `ε̃_01 = (e_0, e_1) = 1/2`. -/
theorem epsTilde_halfSeed (i j : Fin 2) :
    halfSeed.epsTilde i j = ![![0, 1 / 2], ![-(1 / 2), 0]] i j := by
  change ((![1, 1] : Fin 2 → ℤ) i : ℚ) *
    (detForm (1 / 2) (Pi.basisFun ℤ (Fin 2) i) (Pi.basisFun ℤ (Fin 2) j) *
      ((![1, 1] : Fin 2 → ℤ) j : ℚ)) = _
  rw [detForm_basis]
  fin_cases i <;> fin_cases j <;> norm_num

/-- The seed with two frozen vectors has an exchange number `ε_01 = (e_0, e_1) d_1 = 1/2` that
is not an integer. -/
theorem halfSeed_not_integral :
    ¬ ∃ n : ℤ, halfSeed.form (halfSeed.basis 0) (halfSeed.basis 1) * halfSeed.d 1 = n := by
  rintro ⟨n, hn⟩
  change detForm (1 / 2) (Pi.basisFun ℤ (Fin 2) 0) (Pi.basisFun ℤ (Fin 2) 1) *
    ((![1, 1] : Fin 2 → ℤ) 1 : ℚ) = n at hn
  rw [detForm_basis] at hn
  have h2 : (2 * n : ℚ) = 1 := by
    rw [← hn]
    norm_num
  have h3 : 2 * n = 1 := by exact_mod_cast h2
  omega

/-- The frozen vectors are in the sum: for the seed with two frozen vectors the value of the
canonical 2-form on the vector fields `A_0 ∂/∂A_0` and `A_1 ∂/∂A_1` is `1 = 2 (e_0, e_1)`. -/
theorem evalTwo_euler_halfSeed :
    evalTwo (euler halfSeed 0) (euler halfSeed 1) halfSeed.canonicalTwoForm = 1 := by
  rw [evalTwo_euler, epsTilde_halfSeed]
  exact (congrArg _ (by norm_num)).trans (map_one _)

end RankTwo

end ClusterEnsemble.LatticeSeed.canonicalTwoForm

end
