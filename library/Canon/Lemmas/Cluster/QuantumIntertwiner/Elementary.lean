/-
The operators of the letters of feed cluster transformations.
-/
import Canon.Lemmas.Cluster.QuantumIntertwiner.Phase
import Canon.Lemmas.QuantumTeichmuller.Dilog.Relations

/-!
# The operators of mutations and relabellings

The relabellings form a functor by unitary operators. The operator of a mutation is a mutation
operator of the double in the Schrödinger representation; it is natural for feed isomorphisms and
its square is a scalar.

## Main results

* `Cluster.relabelling_trans`, `Cluster.relabelling_schrodinger`: the relabellings.
* `Cluster.RationalFeed.mutationIntertwiner_eq_comp`: the bijection factors out.
* `Cluster.RationalFeed.relabelling_comp_mutationIntertwiner`: naturality.
* `Cluster.RationalFeed.isDoubleMutationOperator`: the mutation operators.
* `Cluster.RationalFeed.exists_mutationIntertwiner_sq`: a mutation and its inverse.
-/

noncomputable section

open MeasureTheory WeylSystem QuantumTeichmuller
open scoped BoundedContinuousFunction

namespace Cluster

section Relabel

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]

/-- A relabelling, almost everywhere. -/
theorem coeFn_relabelling (σ : I ≃ J) (h : Schrodinger.L2 J) :
    (relabelling σ h : (I → ℝ) → ℂ) =ᵐ[volume] fun a => h fun j => a (σ.symm j) := by
  filter_upwards [Lp.coeFn_compMeasurePreserving h
    (volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume))] with a ha
  exact ha

/-- A relabelling is an isometry. -/
theorem norm_relabelling_apply (σ : I ≃ J) (h : Schrodinger.L2 J) : ‖relabelling σ h‖ = ‖h‖ :=
  LinearIsometry.norm_map _ h

/-- The identity relabelling. -/
theorem relabelling_refl : relabelling (Equiv.refl I) = ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  filter_upwards [coeFn_relabelling (Equiv.refl I) h] with a ha
  simpa using ha

/-- Relabellings compose. -/
theorem relabelling_trans (σ : I ≃ J) (τ : J ≃ K) :
    relabelling (σ.trans τ) = relabelling σ ∘L relabelling τ := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  have hq : Measure.QuasiMeasurePreserving (fun (a : I → ℝ) j => a (σ.symm j)) volume volume :=
    (volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume)).quasiMeasurePreserving
  filter_upwards [coeFn_relabelling (σ.trans τ) h, coeFn_relabelling σ (relabelling τ h),
    hq.ae (coeFn_relabelling τ h)] with a h1 h2 h3
  rw [ContinuousLinearMap.comp_apply, h1, h2, h3]
  simp

/-- A relabelling is bijective. -/
theorem bijective_relabelling (σ : I ≃ J) : Function.Bijective (relabelling σ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨relabelling σ.symm, fun h => ?_, fun h => ?_⟩
  · have := DFunLike.congr_fun (relabelling_trans σ.symm σ) h
    rw [Equiv.symm_trans_self, relabelling_refl] at this
    simpa using this.symm
  · have := DFunLike.congr_fun (relabelling_trans σ σ.symm) h
    rw [Equiv.self_trans_symm, relabelling_refl] at this
    simpa using this.symm

/-- A relabelling moves the Schrödinger operator at `(a, s)` to the one at `(a ∘ σ, s ∘ σ)`. -/
theorem relabelling_schrodinger (σ : I ≃ J) (u : (J → ℝ) × (J → ℝ)) (h : Schrodinger.L2 J) :
    relabelling σ (schrodinger u h) = schrodinger (u.1 ∘ σ, u.2 ∘ σ) (relabelling σ h) := by
  refine Lp.ext ?_
  have hq : Measure.QuasiMeasurePreserving (fun (a : I → ℝ) j => a (σ.symm j)) volume volume :=
    (volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume)).quasiMeasurePreserving
  filter_upwards [coeFn_relabelling σ (schrodinger u h), hq.ae (coeFn_schrodinger u h),
    coeFn_schrodinger (u.1 ∘ σ, u.2 ∘ σ) (relabelling σ h),
    (measurePreserving_add_right (volume : Measure (I → ℝ))
      (u.2 ∘ σ)).quasiMeasurePreserving.ae (coeFn_relabelling σ h)] with a h1 h2 h3 h4
  rw [h1, h2, h3, h4]
  congr 3
  · simp only [dotProduct, Function.comp_apply, σ.sum_comp fun j => u.1 j * u.2 j]
    rw [← σ.sum_comp fun j => u.1 j * a (σ.symm j)]
    simp
  · ext j
    simp

end Relabel

namespace RationalFeed

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The intertwiner of a mutation with a bijection is that with the identity, followed by the
relabelling. -/
theorem mutationIntertwiner_eq_comp (f : RationalFeed I) (ħ : ℝ) (k : I) (μ : I ≃ J) :
    f.mutationIntertwiner ħ k μ =
      f.mutationIntertwiner ħ k (Equiv.refl I) ∘L relabelling μ := by
  simp [mutationIntertwiner, mutationPullback, relabelling_refl, ContinuousLinearMap.comp_assoc]

/-- The values of the monomial part. -/
theorem logMutationPrime_apply (f : RationalFeed I) (k : I) (x : I → ℝ) :
    f.logMutationPrime k x =
      x + (f.logMonomialMinus k x - 2 * x k) • Pi.single k (1 : ℝ) := by
  funext j
  change Function.update x k (f.logMonomialMinus k x - x k) j = _
  rcases eq_or_ne j k with rfl | hj
  · simp
    ring
  · simp [hj]

/-- The pull-back along the monomial part, almost everywhere. -/
theorem coeFn_mutationPullback (f : RationalFeed I) (k : I) (h : Schrodinger.L2 I) :
    (f.mutationPullback k (Equiv.refl I) h : (I → ℝ) → ℂ) =ᵐ[volume]
      fun a => h (f.logMutationPrime k a) := by
  have hL := LinearMap.measurePreserving_volume_of_involutive (f.logMutationPrime_involutive k)
  filter_upwards [Lp.coeFn_compMeasurePreserving h hL] with a ha
  simpa [mutationPullback, relabelling_refl] using ha

/-- The pull-back intertwines along the monomial map of the double. -/
theorem intertwines_mutationPullback (f : RationalFeed I) (ħ : ℝ) (k : I) :
    Intertwines ((ClusterTransformation.mutation f k).doubleSystem ħ) (f.doubleSystem ħ)
      (doubleMap f.ε k) (f.mutationPullback k (Equiv.refl I)) := by
  set A := LinearEquiv.ofInvolutive (f.logMutationPrime k) (f.logMutationPrime_involutive k)
  set c : I → ℝ := fun q => ((max (-f.ε k q) 0 : ℤ) : ℝ) with hc
  have hck : c k = 0 := by simp [hc, f.exchange_self]
  have hcx : ∀ x, f.logMonomialMinus k x = c ⬝ᵥ x := fun x => by
    simp [hc, logMonomialMinus, dotProduct]
  set At : (I → ℝ) → I → ℝ := fun a => a + a k • (c - Pi.single k 2) with hAt
  have hT := comp_linear_schrodinger (f.mutationPullback k (Equiv.refl I)) A At
    (fun a x => by
      change a ⬝ᵥ f.logMutationPrime k x = _
      simp only [f.logMutationPrime_apply, hcx, hAt, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, sub_dotProduct, dotProduct_single, single_dotProduct,
        smul_eq_mul]
      ring)
    (LinearMap.measurePreserving_volume_of_involutive
      (f.logMutationPrime_involutive k)).quasiMeasurePreserving
    (f.coeFn_mutationPullback k)
  intro v x
  rw [doubleSystem, doubleSystem,
    show (f.phaseMap ħ (doubleMap f.ε k v)) =
        (At ((ClusterTransformation.mutation f k).phaseMap ħ v).1,
          f.logMutationPrime k ((ClusterTransformation.mutation f k).phaseMap ħ v).2) from ?_]
  · exact hT _ _ x
  set g := ClusterTransformation.mutation f k with hg
  obtain ⟨Atl, hAtl⟩ : ∃ L : (I → ℝ) →ₗ[ℝ] (I → ℝ), ⇑L = At :=
    ⟨LinearMap.id + (LinearMap.proj k).smulRight (c - Pi.single k 2), rfl⟩
  rw [← hAtl]
  refine LinearMap.congr_fun (f := f.phaseMap ħ ∘ₗ doubleMap f.ε k)
    (g := (Atl.prodMap (f.logMutationPrime k)) ∘ₗ g.phaseMap ħ) ?_ v
  refine ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)).ext fun l => ?_
  rcases l with p | p
  · rw [show ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inl p) = doubleX p by
      simp [doubleX, xFrame, Module.Basis.prod_apply]]
    simp only [LinearMap.comp_apply, doubleMap_doubleX, map_frameMutation, phaseMap_doubleX,
      LinearMap.prodMap_apply, hAtl, f.logMutationPrime_apply, hcx, hAt, hg, mutation_ε]
    rcases eq_or_ne p k with rfl | hp
    · rw [frameMutation_self, Function.comp_apply, phaseMap_doubleX]
      ext q <;>
        simp [f.exchange_self, hck, matrixMutation_row, dotProduct_single,
          Pi.single_apply, ClusterTransformation.mutation]
      split_ifs <;> ring
    rw [frameMutation_of_ne _ hp]
    ext q
    · simp only [Function.comp_apply, phaseMap_doubleX, Prod.fst_add,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, zsmul_eq_mul, smul_eq_mul,
        matrixMutation_col]
      rcases eq_or_ne q k with rfl | hq
      · simp [matrixMutation_col, hck, f.exchange_self]
        ring
      · rw [matrixMutation_apply_of_ne f.ε (t := 1) (Or.inl rfl) hp hq]
        simp [hc, hq]
        ring
    · simp only [Function.comp_apply, phaseMap_doubleX, dotProduct_single, Prod.snd_add, Pi.add_apply, Pi.smul_apply, Pi.single_apply, zsmul_eq_mul, smul_eq_mul,
        ClusterTransformation.mutation]
      rcases eq_or_ne q k with rfl | hq
      · have h1 := f.skew_real p q
        have h2 := f.multiplier_pos p
        have h3 := f.multiplier_pos q
        have hmax : (f.d q : ℝ) * max (-(f.ε q p : ℝ)) 0 = f.d p * max (f.ε p q : ℝ) 0 := by
          rw [mul_max_of_nonneg _ _ h3.le, mul_max_of_nonneg _ _ h2.le, mul_zero, mul_zero]
          congr 1
          linear_combination -h1
        simp [hp.symm, hc]
        field_simp
        linear_combination -ħ * hmax
      · simp [hq]
  · rw [show ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inr p) = doubleB p by
      simp [doubleB, xFrame, Module.Basis.prod_apply]]
    simp only [LinearMap.comp_apply, doubleMap_doubleB, phaseMap_doubleB, LinearMap.prodMap_apply,
      hAtl, _root_.map_zero]
    rw [phaseMap_apply]
    refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
    · rcases eq_or_ne p k with rfl | hp
      · simp [dualFrameMutation, hAt, hc, xFrame, Pi.single_apply]
        split_ifs <;> ring
      · simp [dualFrameMutation, hp, hp.symm, hAt, xFrame, Pi.single_apply]
    · simp

/-- The functional calculus of `x_p` in the Schrödinger system. -/
theorem functionalCalculus_xGroup (f : RationalFeed I) (ħ : ℝ) (p : I) :
    (f.unitaryGroup_xGroup ħ p).functionalCalculus =
      ((f.weylSystem_doubleSystem ħ).group (doubleX p)).calculus := by
  generalize f.unitaryGroup_xGroup ħ p = hU
  revert hU
  rw [f.xGroup_eq ħ p]
  exact fun hU => hU.functionalCalculus_eq_calculus

/-- The functional calculus of `x̃_p` in the Schrödinger system. -/
theorem functionalCalculus_oppositeXGroup (f : RationalFeed I) (ħ : ℝ) (p : I) :
    (f.unitaryGroup_oppositeXGroup ħ p).functionalCalculus =
      ((f.weylSystem_doubleSystem ħ).group (doubleXTilde f.ε p)).calculus := by
  generalize f.unitaryGroup_oppositeXGroup ħ p = hU
  revert hU
  rw [f.oppositeXGroup_eq ħ p]
  exact fun hU => hU.functionalCalculus_eq_calculus

omit [DecidableEq I] in
/-- The parameter `ħ / d_p` is positive. -/
theorem div_multiplier_pos (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) (p : I) : 0 < ħ / f.d p :=
  div_pos hħ (by exact_mod_cast f.d_pos p)

/-- The dilogarithm factor in the Schrödinger system. -/
theorem dilogFactor_eq (f : RationalFeed I) (ħ : ℝ) (k : I) :
    f.dilogFactor ħ k =
      ((f.weylSystem_doubleSystem ħ).group (doubleX k)).calculus (Complex.fockGoncharovPhiLine (ħ / f.d k)) *
        ((f.weylSystem_doubleSystem ħ).group (doubleXTilde f.ε k)).calculus
          (star (Complex.fockGoncharovPhiLine (ħ / f.d k))) := by
  rw [dilogFactor, functionalCalculus_xGroup, functionalCalculus_oppositeXGroup]

/-- The operator of a mutation is an isometry. -/
theorem norm_mutationIntertwiner_apply (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I)
    (μ : I ≃ J) (h : Schrodinger.L2 J) : ‖f.mutationIntertwiner ħ k μ h‖ = ‖h‖ := by
  have hu : f.dilogFactor ħ k ∈ unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) := by
    rw [dilogFactor_eq f ħ k]
    refine mul_mem (UnitaryGroup.calculus_mem_unitary _ fun x => ?_)
      (UnitaryGroup.calculus_mem_unitary _ fun x => ?_) <;>
      simp [norm_fockGoncharovPhiLine (f.div_multiplier_pos hħ k)]
  rw [mutationIntertwiner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.norm_map_of_mem_unitary hu]
  simp [mutationPullback, norm_relabelling_apply]

/-- The operator of a mutation is bijective. -/
theorem bijective_mutationIntertwiner (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I)
    (μ : I ≃ J) : Function.Bijective (f.mutationIntertwiner ħ k μ) := by
  have hu : f.dilogFactor ħ k ∈ unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) := by
    rw [dilogFactor_eq f ħ k]
    refine mul_mem (UnitaryGroup.calculus_mem_unitary _ fun x => ?_)
      (UnitaryGroup.calculus_mem_unitary _ fun x => ?_) <;>
      simp [norm_fockGoncharovPhiLine (f.div_multiplier_pos hħ k)]
  have h1 : Function.Bijective (f.dilogFactor ħ k) :=
    Function.bijective_iff_has_inverse.2 ⟨⇑(star (f.dilogFactor ħ k)),
      fun x => by simpa using DFunLike.congr_fun hu.1 x,
      fun x => by simpa using DFunLike.congr_fun hu.2 x⟩
  have h2 : Function.Involutive (f.mutationPullback k (Equiv.refl I)) := fun h => by
    refine Lp.ext ?_
    filter_upwards [f.coeFn_mutationPullback k (f.mutationPullback k (Equiv.refl I) h),
      (LinearMap.measurePreserving_volume_of_involutive
        (f.logMutationPrime_involutive k)).quasiMeasurePreserving.ae
          (f.coeFn_mutationPullback k h)] with a e1 e2
    rw [e1, e2, f.logMutationPrime_involutive k a]
  have h3 : ⇑(f.mutationPullback k μ) =
      f.mutationPullback k (Equiv.refl I) ∘ relabelling μ := by
    funext h
    simp [mutationPullback, relabelling_refl]
  rw [mutationIntertwiner, ContinuousLinearMap.coe_comp, h3]
  exact h1.comp (h2.bijective.comp (bijective_relabelling μ))

variable [DecidableEq J]

omit [DecidableEq I] [DecidableEq J] in
/-- A feed isomorphism moves one system of the double to the other. -/
theorem relabelling_doubleSystem {f : RationalFeed I} {g : RationalFeed J} (σ : I ≃ J)
    (hε : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, g.d (σ a) = f.d a) (ħ : ℝ)
    (v : (J → ℝ) × (J → ℝ)) (h : Schrodinger.L2 J) :
    relabelling σ (g.doubleSystem ħ v h) =
      f.doubleSystem ħ (v.1 ∘ σ, v.2 ∘ σ) (relabelling σ h) := by
  rw [doubleSystem, doubleSystem, relabelling_schrodinger]
  congr 2
  simp only [phaseMap_apply]
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, Matrix.vecMul, dotProduct,
      Matrix.of_apply]
    rw [← σ.sum_comp fun j => v.1 j * (g.ε j (σ q) : ℝ)]
    simp [hε]
  · simp [hd]

/-- The operators of mutations are natural for feed isomorphisms. -/
theorem relabelling_comp_mutationIntertwiner {f : RationalFeed I} {g : RationalFeed J}
    (σ : I ≃ J) (hε : ∀ a b, g.ε (σ a) (σ b) = f.ε a b) (hd : ∀ a, g.d (σ a) = f.d a) (ħ : ℝ)
    (k : I) :
    relabelling σ ∘L g.mutationIntertwiner ħ (σ k) (Equiv.refl J) =
      f.mutationIntertwiner ħ k (Equiv.refl I) ∘L relabelling σ := by
  set L : (J → ℝ) × (J → ℝ) →ₗ[ℝ] (I → ℝ) × (I → ℝ) :=
    (LinearMap.funLeft ℝ ℝ σ).prodMap (LinearMap.funLeft ℝ ℝ σ) with hL
  have hR : ∀ v h, relabelling σ (g.doubleSystem ħ v h) =
      Complex.exp (((0 : (J → ℝ) × (J → ℝ) →ₗ[ℝ] ℝ) v : ℝ) * Complex.I) •
        f.doubleSystem ħ (L v) (relabelling σ h) := fun v h => by
    rw [relabelling_doubleSystem σ hε hd]
    simp [hL, LinearMap.funLeft, Function.comp_def]
  have hcalc : ∀ u (φ : ℝ →ᵇ ℂ) h,
      relabelling σ (((g.weylSystem_doubleSystem ħ).group u).calculus φ h) =
        ((f.weylSystem_doubleSystem ħ).group (L u)).calculus φ (relabelling σ h) := fun u φ h => by
    rw [(g.weylSystem_doubleSystem ħ).intertwine_calculus (f.weylSystem_doubleSystem ħ) _ L 0 hR
      u φ h]
    congr 3
    ext y
    simp
  have hx : L (doubleX (σ k)) = doubleX k := by
    ext q <;> simp [hL, doubleX, xFrame, LinearMap.funLeft_apply, Pi.single_apply]
  have hx' : L (doubleXTilde g.ε (σ k)) = doubleXTilde f.ε k := by
    ext q <;> simp [hL, doubleXTilde, xFrame, LinearMap.funLeft_apply, Pi.single_apply, hε]
  have hP : ∀ h, relabelling σ (g.mutationPullback (σ k) (Equiv.refl J) h) =
      f.mutationPullback k (Equiv.refl I) (relabelling σ h) := fun h => by
    refine Lp.ext ?_
    have hq : Measure.QuasiMeasurePreserving (fun (a : I → ℝ) j => a (σ.symm j)) volume volume :=
      (volume_preserving_arrowCongr' σ (.refl ℝ) (.id volume)).quasiMeasurePreserving
    filter_upwards [coeFn_relabelling σ (g.mutationPullback (σ k) (Equiv.refl J) h),
      hq.ae (g.coeFn_mutationPullback (σ k) h),
      f.coeFn_mutationPullback k (relabelling σ h),
      (LinearMap.measurePreserving_volume_of_involutive
        (f.logMutationPrime_involutive k)).quasiMeasurePreserving.ae
          (coeFn_relabelling σ h)] with a h1 h2 h3 h4
    rw [h1, h2, h3, h4]
    congr 1
    ext j
    obtain ⟨q, rfl⟩ := σ.surjective j
    simp only [logMutationPrime_apply, Equiv.symm_apply_apply, Pi.add_apply, Pi.smul_apply]
    congr 1
    simp only [logMonomialMinus, sum_apply, smul_apply, ContinuousLinearMap.proj_apply]
    rw [← σ.sum_comp]
    simp [hε, Pi.single_apply]
  refine ContinuousLinearMap.ext fun h => ?_
  simp only [mutationIntertwiner, ContinuousLinearMap.comp_apply, dilogFactor_eq,
    mul_apply_eq_comp, hcalc, hx, hx', hP, hd]

omit [Fintype J] [DecidableEq J]

/-- The intertwiner of a mutation is a mutation operator of the double. -/
theorem isDoubleMutationOperator (f : RationalFeed I) (ħ : ℝ) (k : I) :
    IsDoubleMutationOperator ħ (fun q => (f.d q : ℝ)) f.ε k (f.weylSystem_doubleSystem ħ)
      ((ClusterTransformation.mutation f k).doubleSystem ħ)
      (f.mutationIntertwiner ħ k (Equiv.refl I)) := by
  refine ⟨1, _, f.intertwines_mutationPullback ħ k, ?_⟩
  rw [one_smul, mutationIntertwiner, dilogFactor_eq f ħ]

/-- Mutating twice in one direction gives the feed back. -/
theorem mutation_mutation (f : RationalFeed I) (k : I) :
    ClusterTransformation.mutation (ClusterTransformation.mutation f k) k = f := by
  refine RationalFeed.ext ?_ rfl
  rw [mutation_ε, mutation_ε]
  ext a b
  rcases eq_or_ne a k with rfl | ha
  · simp [matrixMutation_row]
  rcases eq_or_ne b k with rfl | hb
  · simp [matrixMutation_col]
  simp only [matrixMutation_apply_of_ne _ (t := 1) (Or.inl rfl) ha hb, matrixMutation_col,
    matrixMutation_row]
  have := f.exchange_self k
  rcases le_total 0 (f.ε a k) with h1 | h1 <;> rcases le_total 0 (f.ε k b) with h2 | h2 <;>
    simp [h1, h2]

/-- A mutation followed by the mutation back gives a scalar. -/
theorem exists_mutationIntertwiner_sq (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ f.mutationIntertwiner ħ k (Equiv.refl I) ∘L
      (ClusterTransformation.mutation f k).mutationIntertwiner ħ k (Equiv.refl I) =
        a • ContinuousLinearMap.id ℂ _ := by
  set g := ClusterTransformation.mutation f k with hg
  have hgg : ClusterTransformation.mutation g k = f := f.mutation_mutation k
  have hskew : ∀ h : RationalFeed I, ∀ a b,
      (h.d a : ℝ) * h.ε a b = -((h.d b : ℝ) * h.ε b a) := fun h => h.skew_real
  obtain ⟨c₁, K₁, hK₁, h₁⟩ := (f.isDoubleMutationOperator ħ k).exists_signed hħ f.multiplier_pos
    (hskew f) (f.weylSystem_doubleSystem ħ) (t := 1) (Or.inl rfl)
  obtain ⟨c₂, K₂, hK₂, h₂⟩ := (g.isDoubleMutationOperator ħ k).exists_signed hħ g.multiplier_pos
    (hskew g) (g.weylSystem_doubleSystem ħ) (t := -1) (Or.inr rfl)
  rw [hgg] at hK₂
  rw [one_smul] at hK₁
  have hmap : doubleMap ((-1 : ℤ) • g.ε) k = doubleMap f.ε k := by
    have e1 : frameMutation ((-1 : ℤ) • g.ε) k (xFrame (I := I)) =
        frameMutation f.ε k xFrame := by
      funext l
      rcases eq_or_ne l k with rfl | hl
      · simp
      · simp [frameMutation_of_ne _ hl, hg, mutation_ε, matrixMutation_col]
    have e2 : dualFrameMutation ((-1 : ℤ) • g.ε) k = dualFrameMutation f.ε k := by
      funext l
      simp [dualFrameMutation, hg, mutation_ε, matrixMutation_row]
    simp only [doubleMap, monomialMap, e1, e2]
  rw [hmap] at hK₂
  have hK₁' : ∀ v x, K₁ (g.doubleSystem ħ v x) = f.doubleSystem ħ (doubleMap f.ε k v) (K₁ x) :=
    hK₁
  have hinv : ∀ v, doubleMap f.ε k (doubleMap f.ε k v) = v := by
    intro v
    refine LinearMap.congr_fun (f := doubleMap f.ε k ∘ₗ doubleMap f.ε k) (g := LinearMap.id) ?_ v
    refine ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)).ext fun l => ?_
    rcases l with p | p
    · rw [show ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inl p) = doubleX p by
        simp [doubleX, xFrame, Module.Basis.prod_apply]]
      simp only [LinearMap.comp_apply, doubleMap_doubleX, map_frameMutation, LinearMap.id_apply]
      rcases eq_or_ne p k with rfl | hp
      · simp
      · simp [frameMutation_of_ne _ hp]
    · rw [show ((Pi.basisFun ℝ I).prod (Pi.basisFun ℝ I)) (Sum.inr p) = doubleB p by
        simp [doubleB, xFrame, Module.Basis.prod_apply]]
      simp only [LinearMap.comp_apply, doubleMap_doubleB, LinearMap.id_apply]
      simp only [doubleMap, LinearMap.prodMap_apply, _root_.map_zero, doubleB]
      refine Prod.ext rfl (funext fun q => ?_)
      change _ = xFrame p q
      dsimp only
      rw [linearCombination_dualFrameMutation]
      rcases eq_or_ne p k with hp | hp <;> rcases eq_or_ne q k with hq | hq <;>
        simp [dualFrameMutation, xFrame, f.exchange_self, *]
  obtain ⟨a, ha⟩ := f.schur_doubleSystem hħ (K₁ ∘L K₂) fun v => by
    refine ContinuousLinearMap.ext fun h => ?_
    simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hK₂ v h, hK₁', hinv]
  set U := ((f.weylSystem_doubleSystem ħ).group (doubleX k)).calculus
  set V := ((f.weylSystem_doubleSystem ħ).group (doubleXTilde f.ε k)).calculus
  set φ := Complex.fockGoncharovPhiLine (ħ / f.d k) with hφ
  have hφ1 : ∀ x, ‖φ x‖ = 1 := norm_fockGoncharovPhiLine (f.div_multiplier_pos hħ k)
  have hflip : ∀ (ψ : ℝ →ᵇ ℂ) (u : (I → ℝ) × (I → ℝ)),
      ((f.weylSystem_doubleSystem ħ).group (-u)).calculus (signedDilog ψ (-1)) =
        ((f.weylSystem_doubleSystem ħ).group u).calculus (star ψ) := fun ψ u => by
    rw [calculus_signedDilog (f.weylSystem_doubleSystem ħ) ψ (Or.inr rfl)]
    simp
  have hX : doubleMap f.ε k (doubleX k) = -doubleX k := by simp
  have hXT : doubleMap f.ε k (doubleXTilde g.ε k) = -doubleXTilde f.ε k := by
    have := doubleMap_doubleXTilde f.ε (t := 1) (Or.inl rfl) (f.exchange_self k) k
    simpa [hg, mutation_ε] using this
  have key : ∀ h, f.mutationIntertwiner ħ k (Equiv.refl I)
      (g.mutationIntertwiner ħ k (Equiv.refl I) h) = (c₁ * c₂ * a) • h := fun h => by
    have hkk := DFunLike.congr_fun ha h
    simp only [smul_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply] at hkk
    have hd : g.d k = f.d k := rfl
    rw [h₁, h₂]
    simp only [smul_apply, map_smul, ContinuousLinearMap.comp_apply, smul_smul]
    rw [Intertwines.generatorProd_apply (W' := g.doubleSystem ħ) (f.weylSystem_doubleSystem ħ)
      (g.weylSystem_doubleSystem ħ) hK₁]
    simp only [List.map_cons, List.map_nil, hX, hXT, hd, generatorProd, List.prod_cons,
      List.prod_nil, mul_one, signedDilog_one, mul_apply_eq_comp, hflip, star_star, ← hφ, hkk,
      map_smul, smul_smul]
    rw [show c₂ * c₁ * a = c₁ * c₂ * a by ring]
    congr 1
    have e : V (star φ) (U (star φ) (V φ h)) = U (star φ) h := by
      have e1 := DFunLike.congr_fun ((f.weylSystem_doubleSystem ħ).commute_calculus
        (u := doubleXTilde f.ε k) (v := doubleX k)
        (doubleForm_xTilde_x ħ f.ε _ k k) (star φ) (star φ)).eq (V φ h)
      simp only [mul_apply_eq_comp] at e1
      have e2 : V (star φ) (V φ h) = h := by
        rw [← mul_apply_eq_comp, ← _root_.map_mul,
          show star φ * φ = 1 by ext x; simp [Complex.conj_mul', hφ1], map_one, one_apply_eq_self]
      rw [e1, e2]
    rw [e, ← mul_apply_eq_comp, ← _root_.map_mul,
      show φ * star φ = 1 by ext x; simp [Complex.mul_conj', hφ1], map_one, one_apply_eq_self]
  by_cases hne : ∀ h : Schrodinger.L2 I, h = 0
  · exact ⟨1, norm_one, ContinuousLinearMap.ext fun h => by rw [hne h, _root_.map_zero, _root_.map_zero]⟩
  obtain ⟨h, hh⟩ := not_forall.1 hne
  refine ⟨c₁ * c₂ * a, ?_, ContinuousLinearMap.ext fun h => by simpa using key h⟩
  have := congrArg (‖·‖) (key h)
  simp only [norm_mutationIntertwiner_apply _ hħ, norm_smul] at this
  exact (mul_eq_right₀ (norm_ne_zero_iff.2 hh)).1 this.symm

end RationalFeed

end Cluster
