import Canon.Lemmas.ComplementaryLemmas.FockSpace.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Second quantisation

A unitary operator `U` of a complex inner product space `K` gives a unitary operator of the bosonic
Fock space of `K`, which moves every boson by `U`. This is a homomorphism of groups, and it turns
strongly continuous families into strongly continuous families.

## Main definitions

* `ComplementaryLemmas.FockSpace.secondQuantisation`: the homomorphism.

## Main results

* `ComplementaryLemmas.FockSpace.secondQuantisation_create`,
  `ComplementaryLemmas.FockSpace.secondQuantisation_annihilate`: creation and annihilation operators are
  covariant.
* `ComplementaryLemmas.FockSpace.continuous_secondQuantisation`: strong continuity.
* `ComplementaryLemmas.FockSpace.tendsto_inner_secondQuantisation`: the cluster property.
* `ComplementaryLemmas.FockSpace.eq_smul_vacuum`: only the multiples of the vacuum are fixed by unitary
  operators that move all states of one boson away.
-/

open Filter
open scoped InnerProductSpace Topology

noncomputable section

namespace ComplementaryLemmas.FockSpace

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable (K) in
/-- The combinations of powers with given coefficients. -/
private def combine : (ℕ × K →₀ ℂ) →ₗ[ℂ] Fock K :=
  Finsupp.linearCombination ℂ fun x : ℕ × K => power x.1 x.2

private theorem denseRange_combine : DenseRange (combine K) := by
  rw [DenseRange, ← LinearMap.coe_range, combine, Finsupp.range_linearCombination]
  exact dense_domain

/-- The action of a unitary operator of the one-boson space on the coefficients. -/
private def move (U : K ≃ₗᵢ[ℂ] K) : (ℕ × K →₀ ℂ) ≃ₗ[ℂ] (ℕ × K →₀ ℂ) :=
  Finsupp.domLCongr ((Equiv.refl ℕ).prodCongr U.toEquiv)

private theorem norm_combine_move (U : K ≃ₗᵢ[ℂ] K) (f : ℕ × K →₀ ℂ) :
    ‖combine K (move U f)‖ = ‖combine K f‖ := by
  rw [@norm_eq_sqrt_re_inner ℂ, @norm_eq_sqrt_re_inner ℂ, move, combine, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.linearCombination_equivMapDomain]
  congr 2
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, Function.comp_apply, Equiv.prodCongr_apply,
    Equiv.refl_apply, Prod.map_fst, Prod.map_snd, inner_power]
  refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun y _ => ?_)
  have h : ⟪U.toEquiv y.2, U.toEquiv x.2⟫_ℂ = ⟪y.2, x.2⟫_ℂ := U.inner_map_map _ _
  rw [h]

/-- The unitary operator of the Fock space that a unitary operator of the one-boson space gives. -/
private def quant (U : K ≃ₗᵢ[ℂ] K) : Fock K ≃ₗᵢ[ℂ] Fock K :=
  (move U).extendOfIsometry (combine K) (combine K) denseRange_combine denseRange_combine
    (norm_combine_move U)

private theorem quant_power (U : K ≃ₗᵢ[ℂ] K) (n : ℕ) (v : K) :
    quant U (power n v) = power n (U v) := by
  have h (n : ℕ) (v : K) : combine K (Finsupp.single (n, v) 1) = power n v := by
    rw [combine, Finsupp.linearCombination_single, one_smul]
  have h' : move U (Finsupp.single (n, v) 1) = Finsupp.single (n, U v) 1 :=
    Finsupp.domLCongr_single _ _ _
  rw [← h n v, ← h n (U v), ← h']
  exact (move U).extendOfIsometry_eq (combine K) (combine K) denseRange_combine
    denseRange_combine (norm_combine_move U) (Finsupp.single (n, v) (1 : ℂ))

/-- Isometries that agree on the powers are equal. -/
theorem isometry_ext {S T : Fock K ≃ₗᵢ[ℂ] Fock K}
    (h : ∀ n (v : K), S (power n v) = T (power n v)) : S = T :=
  LinearIsometryEquiv.ext fun φ => dense_domain.induction (P := fun φ => S φ = T φ)
    (fun _ hφ => eqOn_domain (S := S.toLinearEquiv.toLinearMap) (T := T.toLinearEquiv.toLinearMap)
      h hφ) (isClosed_eq S.continuous T.continuous) φ

/-- **Second quantisation**: the unitary operators of the one-boson space act on the Fock space. -/
def secondQuantisation : (K ≃ₗᵢ[ℂ] K) →* (Fock K ≃ₗᵢ[ℂ] Fock K) where
  toFun := quant
  map_one' := isometry_ext fun n v => quant_power 1 n v
  map_mul' U V := isometry_ext fun n v => (quant_power (U * V) n v).trans <| by
    rw [LinearIsometryEquiv.coe_mul, Function.comp_apply, ← quant_power, ← quant_power]
    rfl

/-- Each of the bosons of a power is moved. -/
theorem secondQuantisation_power (U : K ≃ₗᵢ[ℂ] K) (n : ℕ) (v : K) :
    secondQuantisation U (power n v) = power n (U v) := quant_power U n v

/-- The vacuum is invariant. -/
theorem secondQuantisation_vacuum (U : K ≃ₗᵢ[ℂ] K) :
    secondQuantisation U (vacuum K) = vacuum K := by
  rw [vacuum, secondQuantisation_power, map_zero]

/-- The domain is invariant. -/
theorem secondQuantisation_mem_domain (U : K ≃ₗᵢ[ℂ] K) {φ : Fock K} (hφ : φ ∈ domain K) :
    secondQuantisation U φ ∈ domain K := by
  refine (Submodule.span_le (p := (domain K).comap
    (secondQuantisation U).toLinearEquiv.toLinearMap)).2 ?_ hφ
  rintro _ ⟨x, rfl⟩
  change secondQuantisation U (power x.1 x.2) ∈ domain K
  exact secondQuantisation_power U x.1 x.2 ▸ power_mem_domain _ _

/-- A boson that is annihilated in the state `v` is annihilated in the state `U v` after the
motion. -/
theorem secondQuantisation_annihilate (U : K ≃ₗᵢ[ℂ] K) (v : K) {φ : Fock K} (hφ : φ ∈ domain K) :
    secondQuantisation U (annihilate v φ) = annihilate (U v) (secondQuantisation U φ) := by
  refine eqOn_domain (S := (secondQuantisation U).toLinearEquiv.toLinearMap ∘ₗ annihilate v)
    (T := annihilate (U v) ∘ₗ (secondQuantisation U).toLinearEquiv.toLinearMap) (fun n u => ?_) hφ
  change secondQuantisation U (annihilate v (power n u)) =
    annihilate (U v) (secondQuantisation U (power n u))
  rw [secondQuantisation_power, annihilate_power, annihilate_power, map_smul,
    secondQuantisation_power, U.inner_map_map]

/-- A boson that is created in the state `v` is moved to the state `U v`. -/
theorem secondQuantisation_create (U : K ≃ₗᵢ[ℂ] K) (v : K) {φ : Fock K} (hφ : φ ∈ domain K) :
    secondQuantisation U (create v φ) = create (U v) (secondQuantisation U φ) := by
  refine ext_power fun n w => ?_
  obtain ⟨w, rfl⟩ := U.surjective w
  rw [← secondQuantisation_power, LinearIsometryEquiv.inner_map_map, ← inner_conj_symm,
    inner_create _ hφ (power_mem_domain _ _), ← inner_conj_symm (secondQuantisation U _),
    inner_create _ (secondQuantisation_mem_domain U hφ)
      (secondQuantisation_mem_domain U (power_mem_domain _ _)),
    ← secondQuantisation_annihilate U v (power_mem_domain _ _), LinearIsometryEquiv.inner_map_map]

section Family

variable {X : Type*} {U : X → K ≃ₗᵢ[ℂ] K}

/-- Second quantisation turns strongly continuous families into strongly continuous families. -/
theorem continuous_secondQuantisation [TopologicalSpace X] (hU : ∀ v, Continuous fun x => U x v)
    (φ : Fock K) : Continuous fun x => secondQuantisation (U x) φ := by
  refine continuous_iff_continuousAt.2 fun x => dense_domain.induction
    (P := fun φ => Tendsto (fun y => secondQuantisation (U y) φ) (𝓝 x)
      (𝓝 (secondQuantisation (U x) φ))) (fun φ hφ => ?_)
    ((LipschitzWith.uniformEquicontinuous (fun y => secondQuantisation (U y)) 1
      fun y => (secondQuantisation (U y)).lipschitz).equicontinuous.isClosed_setOfPred_tendsto
        (secondQuantisation (U x)).continuous) φ
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨y, rfl⟩ := hφ
    simp only [secondQuantisation_power]
    exact ((continuous_power y.1).comp (hU y.2)).tendsto x
  | zero => simp
  | add φ ψ _ _ hφ hψ => simpa only [map_add] using hφ.add hψ
  | smul c φ _ hφ => simpa only [map_smul] using hφ.const_smul c

private theorem tendsto_inner_power {l : Filter X}
    (hU : ∀ v w, Tendsto (fun x => ⟪v, U x w⟫_ℂ) l (𝓝 0)) (m n : ℕ) (v w : K) :
    Tendsto (fun x => ⟪power m v, power n (U x w)⟫_ℂ) l
      (𝓝 (⟪power m v, vacuum K⟫_ℂ * ⟪vacuum K, power n w⟫_ℂ)) := by
  rcases m with _ | m
  · simpa [vacuum, inner_power] using tendsto_const_nhds
  · have := ((hU v w).pow (m + 1)).const_mul ((m + 1).factorial : ℂ)
    rw [zero_pow m.succ_ne_zero, mul_zero] at this
    simp only [vacuum, inner_power, m.succ_ne_zero, if_false, zero_mul]
    split_ifs
    exacts [this, tendsto_const_nhds]

/-- **The cluster property**: unitary operators that move all states of one boson away move all
states away, except for the part that is in the vacuum. -/
theorem tendsto_inner_secondQuantisation {l : Filter X}
    (hU : ∀ v w, Tendsto (fun x => ⟪v, U x w⟫_ℂ) l (𝓝 0)) (φ ψ : Fock K) :
    Tendsto (fun x => ⟪φ, secondQuantisation (U x) ψ⟫_ℂ) l
      (𝓝 (⟪φ, vacuum K⟫_ℂ * ⟪vacuum K, ψ⟫_ℂ)) := by
  have hl : Equicontinuous fun x (φ : Fock K) => ⟪φ, secondQuantisation (U x) ψ⟫_ℂ :=
    (LipschitzWith.uniformEquicontinuous _ ‖ψ‖₊ fun x => .of_dist_le_mul fun φ χ => by
      rw [dist_eq_norm, ← inner_sub_left, mul_comm, dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans_eq (by
        rw [LinearIsometryEquiv.norm_map, coe_nnnorm])).equicontinuous
  refine dense_domain.induction (P := fun φ => Tendsto (fun x => ⟪φ, secondQuantisation (U x) ψ⟫_ℂ)
    l (𝓝 (⟪φ, vacuum K⟫_ℂ * ⟪vacuum K, ψ⟫_ℂ))) (fun φ hφ => ?_)
      (hl.isClosed_setOfPred_tendsto (by fun_prop)) φ
  have hr : Equicontinuous fun x (ψ : Fock K) => ⟪φ, secondQuantisation (U x) ψ⟫_ℂ :=
    (LipschitzWith.uniformEquicontinuous _ ‖φ‖₊ fun x => .of_dist_le_mul fun ψ χ => by
      rw [dist_eq_norm, ← inner_sub_right, ← map_sub, dist_eq_norm]
      exact (norm_inner_le_norm _ _).trans_eq (by
        rw [LinearIsometryEquiv.norm_map, coe_nnnorm])).equicontinuous
  refine dense_domain.induction (P := fun ψ => Tendsto (fun x => ⟪φ, secondQuantisation (U x) ψ⟫_ℂ)
    l (𝓝 (⟪φ, vacuum K⟫_ℂ * ⟪vacuum K, ψ⟫_ℂ))) (fun ψ hψ => ?_)
      (hr.isClosed_setOfPred_tendsto (by fun_prop)) ψ
  clear hl hr
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨y, rfl⟩ := hφ
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨z, rfl⟩ := hψ
      simp only [secondQuantisation_power]
      exact tendsto_inner_power hU _ _ _ _
    | zero => simpa using tendsto_const_nhds
    | add ψ χ _ _ hψ hχ => simpa only [map_add, inner_add_right, mul_add] using hψ.add hχ
    | smul c ψ _ hψ =>
      simpa only [map_smul, inner_smul_right, mul_left_comm] using hψ.const_mul c
  | zero => simpa using tendsto_const_nhds
  | add φ χ _ _ hφ hχ => simpa only [inner_add_left, add_mul] using hφ.add hχ
  | smul c φ _ hφ => simpa only [inner_smul_left, mul_assoc] using hφ.const_mul _

/-- Only the multiples of the vacuum are fixed by unitary operators that move all states of one
boson away. -/
theorem eq_smul_vacuum {l : Filter X} [l.NeBot]
    (hU : ∀ v w, Tendsto (fun x => ⟪v, U x w⟫_ℂ) l (𝓝 0)) {ψ : Fock K}
    (h : ∀ x, secondQuantisation (U x) ψ = ψ) : ψ = ⟪vacuum K, ψ⟫_ℂ • vacuum K := by
  refine ext_inner_left ℂ fun φ => ?_
  have := tendsto_inner_secondQuantisation hU φ ψ
  simp only [h] at this
  rw [inner_smul_right, mul_comm]
  exact tendsto_nhds_unique tendsto_const_nhds this

end Family

end ComplementaryLemmas.FockSpace
