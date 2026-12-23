/-
The phase space of a feed.
-/
import Canon.Cluster.FeedTransformation
import Canon.Cluster.QuantumIntertwiner
import Canon.Cluster.SaturatedModularGroup
import Canon.Lemmas.Analysis.WeylSystem.Metaplectic
import Canon.Lemmas.QuantumTeichmuller.Dilog.Mutation

/-!
# The phase space of a feed

In the Schrödinger representation of a feed the generators `x_p`, `x̃_p` and `b_p = 2 a_p` of the
quantum double are given by vectors of `(ℝ^I) × (ℝ^I)`; this identifies the form of the double with
the standard symplectic form.

## Main definitions

* `Cluster.RationalFeed.phaseMap`: the map of the double onto phase space.
* `Cluster.RationalFeed.doubleSystem`: the Weyl system of the double on `L²(ℝ^I)`.

## Main results

* `Cluster.RationalFeed.weylSystem_doubleSystem`, `Cluster.RationalFeed.schur_doubleSystem`.
* `Cluster.RationalFeed.IsMutation.exchange_eq`: a mutated feed is determined by the bijection.
-/

noncomputable section

open WeylSystem QuantumTeichmuller MeasureTheory

universe u

namespace Cluster.RationalFeed

section Mutation

/-- The matrix of the elementary mutation of a feed is the mutated matrix. -/
theorem mutation_ε {I : Type*} [Finite I] [DecidableEq I] (f : RationalFeed I) (k : I) :
    (ClusterTransformation.mutation f k).ε = matrixMutation id f.ε k := by
  ext a b
  simp [ClusterTransformation.mutation, ClusterTransformation.mutationMatrix, matrixMutation]

variable {I J : Type u} [Finite I] [Finite J]

/-- The mutated feed is a mutation with the identity bijection. -/
theorem isMutation_mutation (f : RationalFeed I) (k : I) :
    f.IsMutation (ClusterTransformation.mutation f k) k (Equiv.refl I) := by
  classical
  refine ⟨fun a => rfl, fun a b h => ?_, fun a b ha hb h => ?_, fun a b ha hb h => ?_⟩ <;>
    simp only [Equiv.refl_apply, mutation_ε]
  · simp [matrixMutation, h]
  · rw [matrixMutation_apply_of_ne f.ε (t := 1) (Or.inl rfl) ha hb, one_mul, one_mul]
    rcases mul_nonpos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_left h1, max_eq_left (neg_nonneg.2 h2)]; ring
    · rw [max_eq_right h1, max_eq_right (neg_nonpos.2 h2)]; ring
  · rw [matrixMutation_apply_of_ne f.ε (t := 1) (Or.inl rfl) ha hb, one_mul, one_mul]
    rcases mul_pos_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [max_eq_left h1.le, max_eq_right (neg_nonpos.2 h2.le), abs_of_pos h1]; ring
    · rw [max_eq_right h1.le, max_eq_left (neg_nonneg.2 h2.le), abs_of_neg h1]; ring

/-- A mutated feed is the transport of the mutation along its bijection. -/
theorem IsMutation.exchange_eq {f : RationalFeed I} {g : RationalFeed J} {k : I} {μ : I ≃ J}
    (h : f.IsMutation g k μ) (a b : I) :
    g.ε (μ a) (μ b) = (ClusterTransformation.mutation f k).ε a b := by
  obtain ⟨-, h1, h2, h3⟩ := f.isMutation_mutation k
  by_cases hk : a = k ∨ b = k
  · exact (h.2.1 a b hk).trans (h1 a b hk).symm
  obtain ⟨ha, hb⟩ := not_or.1 hk
  rcases le_or_gt (f.ε a k * f.ε k b) 0 with hle | hlt
  · exact (h.2.2.1 a b ha hb hle).trans (h2 a b ha hb hle).symm
  · exact (h.2.2.2 a b ha hb hlt).trans (h3 a b ha hb hlt).symm

/-- A mutated feed is determined by the feed, the direction and the bijection. -/
theorem eq_of_isMutation {f g : RationalFeed I} {k : I}
    (h : f.IsMutation g k (Equiv.refl I)) : g = ClusterTransformation.mutation f k :=
  RationalFeed.ext (funext₂ fun a b => by simpa using h.exchange_eq a b) (funext fun a => h.1 a)

end Mutation

variable {I : Type*} [Fintype I]

/-- The multipliers as real numbers are positive. -/
theorem multiplier_pos (f : RationalFeed I) (p : I) : 0 < (f.d p : ℝ) := by
  exact_mod_cast f.d_pos p

/-- The real form of skew-symmetrisability. -/
theorem skew_real (f : RationalFeed I) (a b : I) :
    (f.d a : ℝ) * f.ε a b = -((f.d b : ℝ) * f.ε b a) := by
  exact_mod_cast ClusterTransformation.d_mul_ε_eq_neg f a b

variable [DecidableEq I]

/-- The map of the double onto phase space: `(x, b) ↦ Σ x_p x_p + Σ b_p b_p`. -/
def phaseMap (f : RationalFeed I) (ħ : ℝ) : (I → ℝ) × (I → ℝ) →ₗ[ℝ] (I → ℝ) × (I → ℝ) :=
  LinearMap.prod
    ((2 : ℝ) • LinearMap.snd ℝ _ _ -
      (Matrix.of fun p q => (f.ε p q : ℝ)).vecMulLinear ∘ₗ LinearMap.fst ℝ _ _)
    (LinearMap.pi fun q =>
      (-(Real.pi * (ħ / f.d q))) • LinearMap.proj q ∘ₗ LinearMap.fst ℝ _ _)

omit [DecidableEq I] in
/-- The values of the map. -/
theorem phaseMap_apply (f : RationalFeed I) (ħ : ℝ) (v : (I → ℝ) × (I → ℝ)) :
    f.phaseMap ħ v = ((2 : ℝ) • v.2 - Matrix.vecMul v.1 (Matrix.of fun p q => (f.ε p q : ℝ)),
      fun q => -(Real.pi * (ħ / f.d q)) * v.1 q) := by
  refine Prod.ext ?_ (funext fun q => ?_) <;> simp [phaseMap]

/-- The image of `x_p`. -/
theorem phaseMap_doubleX (f : RationalFeed I) (ħ : ℝ) (p : I) :
    f.phaseMap ħ (doubleX p) =
      (fun q => -(f.ε p q : ℝ), Pi.single p (-(Real.pi * (ħ / f.d p)))) := by
  rw [phaseMap_apply]
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · simp [doubleX, xFrame]
  · rcases eq_or_ne q p with rfl | h <;> simp [doubleX, xFrame, *]

/-- The image of `x̃_p`. -/
theorem phaseMap_doubleXTilde (f : RationalFeed I) (ħ : ℝ) (p : I) :
    f.phaseMap ħ (doubleXTilde f.ε p) =
      (fun q => (f.ε p q : ℝ), Pi.single p (-(Real.pi * (ħ / f.d p)))) := by
  rw [phaseMap_apply]
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · simp [doubleXTilde, xFrame]
    ring
  · rcases eq_or_ne q p with rfl | h <;> simp [doubleXTilde, xFrame, *]

/-- The image of `b_p`. -/
theorem phaseMap_doubleB (f : RationalFeed I) (ħ : ℝ) (p : I) :
    f.phaseMap ħ (doubleB p) = (Pi.single p 2, 0) := by
  rw [phaseMap_apply]
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_) <;>
    simp [doubleB, xFrame, Pi.single_apply]

omit [DecidableEq I] in
/-- The map is onto. -/
theorem surjective_phaseMap (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) :
    Function.Surjective (f.phaseMap ħ) := by
  rintro ⟨a, s⟩
  refine ⟨(fun q => -(s q / (Real.pi * (ħ / f.d q))),
    (2 : ℝ)⁻¹ • (a + Matrix.vecMul (fun q => -(s q / (Real.pi * (ħ / f.d q))))
      (Matrix.of fun p q => (f.ε p q : ℝ)))), ?_⟩
  rw [phaseMap_apply]
  refine Prod.ext ?_ (funext fun q => ?_)
  · simp [smul_smul]
  · have := f.multiplier_pos q
    field_simp

/-- The standard form pulls back to the form of the double. -/
theorem stdForm_phaseMap (f : RationalFeed I) (ħ : ℝ) (u v : (I → ℝ) × (I → ℝ)) :
    stdForm I (f.phaseMap ħ u) (f.phaseMap ħ v) =
      doubleForm ħ f.ε (fun q => (f.d q : ℝ)) u v := by
  suffices h : (stdForm I).compl₁₂ (f.phaseMap ħ) (f.phaseMap ħ) =
      doubleForm ħ f.ε (fun q => (f.d q : ℝ)) from LinearMap.congr_fun₂ h u v
  have hd := f.multiplier_pos
  refine ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)).ext fun l =>
    ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)).ext fun l' => ?_
  have hx : ∀ p, ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inl p) = doubleX p := fun p => by
    simp [doubleX, xFrame, Module.Basis.prod_apply]
  have hb : ∀ p, ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inr p) = doubleB p := fun p => by
    simp [doubleB, xFrame, Module.Basis.prod_apply]
  have hbx : ∀ p q, doubleForm ħ f.ε (fun q => (f.d q : ℝ)) (doubleB p) (doubleX q) =
      -(if q = p then 2 * Real.pi * ħ / f.d q else 0) := fun p q => by
    simp [doubleForm, doubleX, doubleB, doublePairing_xFrame_right]
    rcases eq_or_ne q p with rfl | h <;> simp [xFrame, *]
  rcases l with p | p <;> rcases l' with q | q <;>
    simp only [hx, hb, LinearMap.compl₁₂_apply, phaseMap_doubleX, phaseMap_doubleB, stdForm,
      LinearMap.mk₂_apply, doubleForm_x_x, doubleForm_x_b, hbx, dotProduct_single,
      dotProduct_zero]
  · have := (hd p).ne'
    have := (hd q).ne'
    field_simp
    linear_combination (-ħ) * f.skew_real p q
  · rcases eq_or_ne p q with rfl | h <;> simp [*]
    ring
  · rcases eq_or_ne q p with rfl | h <;> simp [*]
    ring
  · simp [doubleForm, doubleB, xForm]

/-- The Weyl system of the double on `L²(ℝ^I)`. -/
def doubleSystem (f : RationalFeed I) (ħ : ℝ) (v : (I → ℝ) × (I → ℝ)) :
    Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I :=
  schrodinger (f.phaseMap ħ v)

/-- The operators of the double form a Weyl system. -/
theorem weylSystem_doubleSystem (f : RationalFeed I) (ħ : ℝ) :
    WeylSystem (doubleForm ħ f.ε fun q => (f.d q : ℝ)) (f.doubleSystem ħ) where
  alt u := by rw [← stdForm_phaseMap, weylSystem_schrodinger.alt]
  map_zero := by rw [doubleSystem, _root_.map_zero, weylSystem_schrodinger.map_zero]
  map_mul u v := by
    rw [doubleSystem, doubleSystem, doubleSystem, weylSystem_schrodinger.map_mul, map_add,
      stdForm_phaseMap]
  norm_map u := weylSystem_schrodinger.norm_map _
  continuous u x := by
    simpa [doubleSystem] using weylSystem_schrodinger.continuous (f.phaseMap ħ u) x

omit [DecidableEq I] in
/-- The system of the double has trivial commutant. -/
theorem schur_doubleSystem (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ)
    (S : Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) (hS : ∀ v, Commute S (f.doubleSystem ħ v)) :
    ∃ a : ℂ, S = a • 1 :=
  WeylSystem.exists_eq_smul_one_of_commute weylSystem_schrodinger irreducible_schrodinger
    fun w => by
      obtain ⟨v, rfl⟩ := f.surjective_phaseMap hħ w
      exact hS v

/-- The group of `x_p` belongs to the system of the double. -/
theorem xGroup_eq (f : RationalFeed I) (ħ : ℝ) (p : I) :
    f.xGroup ħ p = fun t : ℝ => f.doubleSystem ħ (t • doubleX p) := by
  funext t
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  rw [xGroup, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, doubleSystem, map_smul,
    phaseMap_doubleX]
  filter_upwards [Schrodinger.coeFn_phase ⟨fun a => -t * f.logMonomial p a, by fun_prop⟩
      (Schrodinger.translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h),
    Schrodinger.coeFn_translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h,
    coeFn_schrodinger (t • (fun q => -(f.ε p q : ℝ), Pi.single p (-(Real.pi * (ħ / f.d p))))) h]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp only [Prod.smul_fst, Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_neg,
    neg_mul, dotProduct_single, Pi.smul_apply, f.exchange_self, ContinuousMap.coe_mk]
  congr 3
  simp [dotProduct, logMonomial, Finset.mul_sum, mul_assoc]

/-- The group of `x̃_p` belongs to the system of the double. -/
theorem oppositeXGroup_eq (f : RationalFeed I) (ħ : ℝ) (p : I) :
    f.oppositeXGroup ħ p = fun t : ℝ => f.doubleSystem ħ (t • doubleXTilde f.ε p) := by
  funext t
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  rw [oppositeXGroup, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, doubleSystem,
    map_smul, phaseMap_doubleXTilde]
  filter_upwards [Schrodinger.coeFn_phase ⟨fun a => t * f.logMonomial p a, by fun_prop⟩
      (Schrodinger.translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h),
    Schrodinger.coeFn_translation (Pi.single p (-t * (Real.pi * (ħ / f.d p)))) h,
    coeFn_schrodinger (t • (fun q => (f.ε p q : ℝ), Pi.single p (-(Real.pi * (ħ / f.d p))))) h]
    with x h1 h2 h3
  rw [h1, h2, h3]
  simp only [Prod.smul_fst, Prod.smul_snd, ← Pi.single_smul, smul_eq_mul, mul_neg,
    neg_mul, dotProduct_single, Pi.smul_apply, f.exchange_self, ContinuousMap.coe_mk]
  congr 3
  simp [dotProduct, logMonomial, Finset.mul_sum, mul_assoc]

end Cluster.RationalFeed
