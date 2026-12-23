/-
The inverse of the intertwiner of a mutation.
-/
import Canon.Lemmas.Cluster.QuantumIntertwiner.Elementary

/-!
# The inverse of the intertwiner of a mutation

The intertwiner `K = K♯ K'` has the inverse `K'⁻¹ K♯⁻¹`, and `K'⁻¹` is again a pull-back, as the
monomial part of a mutation is an involution. The order of the two factors matters: as soon as
`ε_kq ≠ 0` for some `q`, no multiple of `K♯ K'` is `K' K♯`.

## Main results

* `Cluster.RationalFeed.mutationIntertwiner_inverse`: the inverse.
* `Cluster.RationalFeed.mutationPullback_comp_dilogFactor_ne`: the factors do not commute.
-/

noncomputable section

open MeasureTheory QuantumTeichmuller WeylSystem
open Complex (fockGoncharovPhiLine)
open scoped BoundedContinuousFunction

namespace WeylSystem

variable {ι : Type*} [Fintype ι]

/-- The Schrödinger operators of different vectors differ. -/
theorem schrodinger_injective : Function.Injective (schrodinger (ι := ι)) := by
  intro w w' e
  have hW := weylSystem_schrodinger (ι := ι)
  set f : Lp ℂ 2 (volume : Measure (ι → ℝ)) := indicatorConstLp 2
    (measurableSet_Icc (a := fun _ : ι => (0 : ℝ)) (b := fun _ => (4 : ℝ)))
    isCompact_Icc.measure_ne_top (1 : ℂ) with hf
  have hf0 : f ≠ 0 := norm_ne_zero_iff.1 <| by
    rw [hf, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
    simp [measureReal_def, Real.volume_Icc_pi_toReal (fun _ => (by norm_num : (0 : ℝ) ≤ 4))]
  set δ := fun v => stdForm ι w v - stdForm ι w' v with hδ
  have hexp : ∀ v, Complex.exp ((δ v : ℝ) * Complex.I) = 1 := fun v => by
    have h1 := hW.mul_comm_smul w v
    rw [e, hW.mul_comm_smul w' v] at h1
    have h2 := congrArg (fun T => T f) h1
    simp only [smul_apply, mul_apply_eq_comp] at h2
    have hne : schrodinger v (schrodinger w' f) ≠ 0 := fun h0 => hf0 <| norm_eq_zero.1 <| by
      rw [← hW.norm_map w' f, ← hW.norm_map v, h0, norm_zero]
    have h3 := smul_left_injective ℂ hne h2
    rw [hδ]
    calc Complex.exp ((stdForm ι w v - stdForm ι w' v : ℝ) * Complex.I)
        = Complex.exp ((-stdForm ι w' v : ℝ) * Complex.I) *
            Complex.exp ((stdForm ι w v : ℝ) * Complex.I) := by
          rw [← Complex.exp_add]
          push_cast
          ring_nf
      _ = 1 := by
          rw [h3, ← Complex.exp_add]
          simp
  have hzero : ∀ v, δ v = 0 := fun v => by
    by_contra hv
    have h := hexp ((Real.pi / δ v) • v)
    simp only [hδ, map_smul, smul_eq_mul, ← mul_sub] at h
    rw [div_mul_cancel₀ _ hv, Complex.exp_pi_mul_I] at h
    norm_num at h
  classical
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · have := hzero (0, Pi.single q 1)
    simpa [hδ, stdForm, sub_eq_zero] using this
  · have := hzero (Pi.single q 1, 0)
    simp [hδ, stdForm] at this
    linarith

end WeylSystem

namespace Cluster.RationalFeed

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

/-- The pull-back along the monomial part is an involution. -/
theorem mutationPullback_comp_self (f : RationalFeed I) (k : I) :
    f.mutationPullback k (Equiv.refl I) ∘L f.mutationPullback k (Equiv.refl I) =
      ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.ext fun h => Lp.ext ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  filter_upwards [f.coeFn_mutationPullback k (f.mutationPullback k (Equiv.refl I) h),
    (LinearMap.measurePreserving_volume_of_involutive
      (f.logMutationPrime_involutive k)).quasiMeasurePreserving.ae
        (f.coeFn_mutationPullback k h)] with a e1 e2
  rw [e1, e2, f.logMutationPrime_involutive k a]

/-- The functions of `x_p` commute with those of `x̃_q`. -/
theorem commute_functionalCalculus (f : RationalFeed I) (ħ : ℝ) (p q : I) (φ ψ : ℝ →ᵇ ℂ) :
    Commute ((f.unitaryGroup_oppositeXGroup ħ q).functionalCalculus ψ)
      ((f.unitaryGroup_xGroup ħ p).functionalCalculus φ) := by
  rw [functionalCalculus_xGroup, functionalCalculus_oppositeXGroup]
  exact (f.weylSystem_doubleSystem ħ).commute_calculus (doubleForm_xTilde_x ħ f.ε _ q p) ψ φ

/-- The inverse of `K♯` is `Φ^(ħ_k)(x̃_k) Φ^(ħ_k)(x_k)⁻¹`. -/
theorem dilogFactor_inverse (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I) :
    let D := (f.unitaryGroup_oppositeXGroup ħ k).functionalCalculus
        (fockGoncharovPhiLine (ħ / f.d k)) *
      (f.unitaryGroup_xGroup ħ k).functionalCalculus (star (fockGoncharovPhiLine (ħ / f.d k)))
    f.dilogFactor ħ k * D = 1 ∧ D * f.dilogFactor ħ k = 1 := by
  set φ := fockGoncharovPhiLine (ħ / f.d k)
  set U := (f.unitaryGroup_xGroup ħ k).functionalCalculus
  set V := (f.unitaryGroup_oppositeXGroup ħ k).functionalCalculus
  have h1 : star φ * φ = 1 := by
    ext x
    simp [φ, Complex.conj_mul', norm_fockGoncharovPhiLine (f.div_multiplier_pos hħ k)]
  have h2 : φ * star φ = 1 := by rw [mul_comm, h1]
  refine ⟨?_, ?_⟩
  · rw [dilogFactor, mul_assoc, ← mul_assoc (V (star φ)), ← _root_.map_mul, h1, _root_.map_one,
        one_mul,
      ← _root_.map_mul, h2, _root_.map_one]
  · rw [dilogFactor, mul_assoc, ← mul_assoc (U (star φ)), ← _root_.map_mul, h1, _root_.map_one,
        one_mul,
      ← _root_.map_mul, h2, _root_.map_one]

/-- **The inverse of the intertwiner**, formula (76) of Fock and Goncharov in the form of
operators: first the inverse `Φ^(ħ_k)(x̃_k) Φ^(ħ_k)(x_k)⁻¹` of `K♯`, then the pull-back along the
monomial part, which is its own inverse. -/
theorem mutationIntertwiner_inverse (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) (k : I)
    (μ : I ≃ J) :
    let Kinv := relabelling μ.symm ∘L (f.mutationPullback k (Equiv.refl I) ∘L
      ((f.unitaryGroup_oppositeXGroup ħ k).functionalCalculus
          (fockGoncharovPhiLine (ħ / f.d k)) *
        (f.unitaryGroup_xGroup ħ k).functionalCalculus (star (fockGoncharovPhiLine (ħ / f.d k)))))
    f.mutationIntertwiner ħ k μ ∘L Kinv = ContinuousLinearMap.id ℂ _ ∧
      Kinv ∘L f.mutationIntertwiner ħ k μ = ContinuousLinearMap.id ℂ _ := by
  obtain ⟨h1, h2⟩ := f.dilogFactor_inverse hħ k
  have hR : ∀ h, relabelling μ (relabelling μ.symm h) = h := fun h => by
    rw [← ContinuousLinearMap.comp_apply, ← relabelling_trans, Equiv.self_trans_symm,
      relabelling_refl, ContinuousLinearMap.id_apply]
  have hR' : ∀ h, relabelling μ.symm (relabelling μ h) = h := fun h => by
    rw [← ContinuousLinearMap.comp_apply, ← relabelling_trans, Equiv.symm_trans_self,
      relabelling_refl, ContinuousLinearMap.id_apply]
  have hP := fun h => DFunLike.congr_fun (f.mutationPullback_comp_self k) h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hP
  have hμ : ∀ x, f.mutationPullback k μ x =
      f.mutationPullback k (Equiv.refl I) (relabelling μ x) := fun x => by
    simp [mutationPullback, relabelling_refl]
  refine ⟨ContinuousLinearMap.ext fun h => ?_, ContinuousLinearMap.ext fun h => ?_⟩ <;>
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      mutationIntertwiner, hμ]
  · rw [hR, hP]
    exact DFunLike.congr_fun h1 h
  · have e := DFunLike.congr_fun h2 (f.mutationPullback k (Equiv.refl I) (relabelling μ h))
    simp only [mul_apply_eq_comp, one_apply_eq_self] at e ⊢
    rw [e, hP, hR']

/-- `K'` and `K♯` do not commute, even up to a factor, when some `ε_kq` is not zero: the product
in the other order is no intertwiner of the mutation. -/
theorem mutationPullback_comp_dilogFactor_ne (f : RationalFeed I) {ħ : ℝ} (hħ : 0 < ħ) {k q : I}
    (hq : f.ε k q ≠ 0) (c : ℂ) :
    f.mutationPullback k (Equiv.refl I) ∘L f.dilogFactor ħ k ≠
      c • f.mutationIntertwiner ħ k (Equiv.refl I) := by
  intro heq
  set g := ClusterTransformation.mutation f k with hg
  set P := f.mutationPullback k (Equiv.refl I)
  set hW := f.weylSystem_doubleSystem ħ
  set U := (hW.group (doubleX k)).calculus
  set V := (hW.group (doubleXTilde f.ε k)).calculus
  set φ := fockGoncharovPhiLine (ħ / f.d k) with hφ
  have hk := f.div_multiplier_pos hħ k
  -- the generators `x_k`, `x̃_k` of `f` are `x̃_k`, `x_k` of the mutated feed
  have hgk : ∀ r, g.ε k r = -f.ε k r := fun r => by simp [hg, mutation_ε, matrixMutation_row]
  have hgx : g.phaseMap ħ (doubleXTilde g.ε k) = f.phaseMap ħ (doubleX k) := by
    rw [phaseMap_doubleXTilde, phaseMap_doubleX]
    simp [hgk]
    rfl
  have hgx' : g.phaseMap ħ (doubleX k) = f.phaseMap ħ (doubleXTilde f.ε k) := by
    rw [phaseMap_doubleXTilde, phaseMap_doubleX]
    simp [hgk]
    rfl
  have hP : ∀ (v v' : (I → ℝ) × (I → ℝ)) (ψ : ℝ →ᵇ ℂ) (x : Schrodinger.L2 I),
      g.phaseMap ħ v' = f.phaseMap ħ v →
      P ((hW.group v).calculus ψ x) =
        (hW.group (doubleMap f.ε k v')).calculus ψ (P x) := fun v v' ψ x hv => by
    have hgr : (fun t : ℝ => f.doubleSystem ħ (t • v)) = fun t => g.doubleSystem ħ (t • v') := by
      funext t
      rw [doubleSystem, doubleSystem, map_smul, map_smul, hv]
    refine (hW.group v).intertwine_calculus (hW.group (doubleMap f.ε k v')) P (fun t y => ?_) ψ x
    have e := f.intertwines_mutationPullback ħ k (t • v') y
    rw [map_smul] at e
    rw [congrFun hgr t]
    exact e
  have hneg : ∀ (u : (I → ℝ) × (I → ℝ)) (ψ : ℝ →ᵇ ℂ), (hW.group (-u)).calculus ψ =
      (hW.group u).calculus (ψ.compContinuous ⟨fun x => -x, continuous_neg⟩) := fun u ψ => by
    simpa using hW.calculus_smul_vector (-1) u ψ
  have hX : doubleMap f.ε k (doubleX k) = -doubleX k := by simp
  have hXT : doubleMap f.ε k (doubleXTilde g.ε k) = -doubleXTilde f.ε k := by
    have := doubleMap_doubleXTilde f.ε (t := 1) (Or.inl rfl) (f.exchange_self k) k
    simpa [hg, mutation_ε] using this
  set n : C(ℝ, ℝ) := ⟨fun x => -x, continuous_neg⟩
  have h1 : φ * star φ = 1 := by
    ext x
    simp [hφ, Complex.mul_conj', norm_fockGoncharovPhiLine hk]
  -- `Φ(x) Φ(-x)` of `x̃_k` is a multiple of the same function of `x_k`
  have main : ∀ h, V (φ * φ.compContinuous n) h = c • U (φ * φ.compContinuous n) h := fun h => by
    have e := DFunLike.congr_fun heq (P h)
    have hPP := fun y => DFunLike.congr_fun (f.mutationPullback_comp_self k) y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hPP
    simp only [smul_apply, mutationIntertwiner, dilogFactor_eq, ContinuousLinearMap.comp_apply,
      mul_apply_eq_comp, P, hPP] at e
    rw [hP (doubleX k) _ φ _ hgx, hP (doubleXTilde f.ε k) _ (star φ) _ hgx', hPP, hXT, hX,
      hneg, hneg] at e
    change V (φ.compContinuous n) (U ((star φ).compContinuous n) h) =
      c • U φ (V (star φ) h) at e
    have e' := congrArg (fun y => U (φ.compContinuous n) (V φ y)) e
    have hc : ∀ a b y, V a (U b y) = U b (V a y) := fun a b y =>
      DFunLike.congr_fun (hW.commute_calculus (doubleForm_xTilde_x ħ f.ε _ k k) a b).eq y
    have hmU : ∀ a b y, U a (U b y) = U (a * b) y := fun a b y => by
      rw [_root_.map_mul]; rfl
    have hmV : ∀ a b y, V a (V b y) = V (a * b) y := fun a b y => by
      rw [_root_.map_mul]; rfl
    have h2 : φ.compContinuous n * (star φ).compContinuous n = 1 := by
      ext x
      exact DFunLike.congr_fun h1 (-x)
    simp only [map_smul] at e'
    rw [hmV, hc, hmU, h2, _root_.map_one, one_apply_eq_self, hc, hmU, hmV, h1, _root_.map_one,
      one_apply_eq_self] at e'
    rwa [mul_comm (φ.compContinuous n) φ] at e'
  -- a Gaussian of a generator moves `b_k` along that generator
  obtain ⟨a, ha⟩ := fockGoncharovPhiLine_mul_neg hk
  set r := -(4 * Real.pi * (ħ / f.d k))⁻¹ with hr
  set G := gaussian r with hG
  have hφn : φ * φ.compContinuous n = a • G := by
    ext x
    simpa [hG, gaussian, n, hr] using ha x
  have ha0 : a ≠ 0 := fun h0 => by
    have := congrArg (fun s => ‖s‖) (ha 0)
    simp [h0, norm_fockGoncharovPhiLine hk] at this
  have main' : ∀ h, V G h = c • U G h := fun h => by
    have := main h
    rw [hφn, _root_.map_smul, _root_.map_smul] at this
    simp only [smul_apply, smul_comm c a] at this
    exact smul_right_injective _ ha0 this
  have hVu : V G ∈ unitary (Schrodinger.L2 I →L[ℂ] Schrodinger.L2 I) :=
    UnitaryGroup.calculus_mem_unitary _ fun x => by
      simp only [hG, gaussian, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
      exact Complex.norm_exp_ofReal_mul_I _
  have hf := fun u => hW.gaussian_mul u (doubleB k) r (g := G) fun x => by simp [hG, gaussian]
  have hm : ∀ u, doubleForm ħ f.ε (fun i => (f.d i : ℝ)) u (doubleB k) =
      2 * Real.pi * ħ / f.d k →
      doubleB k - (2 * r * doubleForm ħ f.ε (fun i => (f.d i : ℝ)) u (doubleB k)) • u =
        doubleB k + u := fun u hu => by
    rw [hu, show 2 * r * (2 * Real.pi * ħ / f.d k) = -1 by
      rw [hr]
      have := f.multiplier_pos k
      field_simp
      ring, neg_one_smul, sub_neg_eq_add]
  have hWeq : f.doubleSystem ħ (doubleB k + doubleXTilde f.ε k) =
      f.doubleSystem ħ (doubleB k + doubleX k) := by
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y, V G y = x := ⟨star (V G) x, by
      simpa using DFunLike.congr_fun hVu.2 x⟩
    have e1 := DFunLike.congr_fun (hf (doubleXTilde f.ε k)) y
    have e2 := DFunLike.congr_fun (hf (doubleX k)) y
    rw [hm _ (by simp [doubleForm_xTilde_b]), mul_apply_eq_comp, mul_apply_eq_comp] at e1
    rw [hm _ (by simp [doubleForm_x_b]), mul_apply_eq_comp, mul_apply_eq_comp] at e2
    calc _ = V G (f.doubleSystem ħ (doubleB k) y) := e1.symm
      _ = c • U G (f.doubleSystem ħ (doubleB k) y) := main' _
      _ = c • f.doubleSystem ħ (doubleB k + doubleX k) (U G y) := by rw [e2]
      _ = _ := by rw [← map_smul, ← main']
  have := congrFun (congrArg Prod.fst (schrodinger_injective hWeq)) q
  simp only [map_add, phaseMap_doubleX, phaseMap_doubleXTilde, Prod.fst_add, Pi.add_apply,
    add_right_inj] at this
  exact hq (by exact_mod_cast (by linarith : (f.ε k q : ℝ) = 0))

end Cluster.RationalFeed

end
