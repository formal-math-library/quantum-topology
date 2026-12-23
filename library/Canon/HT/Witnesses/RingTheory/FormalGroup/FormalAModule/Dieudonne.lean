import Canon.RingTheory.FormalGroup.FormalAModule.Dieudonne
import Canon.RingTheory.FormalGroup.FormalAModule.Dieudonne.Sanity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section

open MvPowerSeries CategoryTheory TensorProduct FormalAModule

namespace HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Dieudonne

/-- The boundary setting `(𝔽_3, π = 0, q = 3, σ = id)` (`b^3 = b`). -/
def boundarySetting : LubinTateSetting (ZMod 3) 0 3 (ZMod 3) where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by
    rw [IsLocalRing.maximalIdeal_eq_bot, map_zero, Ideal.span_singleton_eq_bot.mpr rfl]
  sub_pow_mem b := by
    rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot, AlgHom.id_apply,
      ZMod.pow_card, sub_self]

/-- At `π = 0`, `a_{k+1} = π⁻¹ D σ(a_k) = 0` (`0⁻¹ = 0`). -/
theorem logCoeff_succ {h : ℕ} (σ : ZMod 3 →ₐ[ZMod 3] ZMod 3) (D : Matrix (Fin h) (Fin h) (ZMod 3))
    (k : ℕ) : lubinTateLogCoeff (ZMod 3) (0 : ZMod 3) σ D (k + 1) = 0 := by
  rw [lubinTateLogCoeff, map_zero, inv_zero, TensorProduct.tmul_zero, zero_smul]

/-- At `π = 0`, the logarithm `g` is `X`. -/
theorem log_eq_X {h : ℕ} (σ : ZMod 3 →ₐ[ZMod 3] ZMod 3) (D : Matrix (Fin h) (Fin h) (ZMod 3))
    (i : Fin h) : lubinTateLog (ZMod 3) (0 : ZMod 3) 3 σ D i = X i := by
  classical
  ext n
  rw [coeff_X]
  change (∑ j : Fin h, _) = _
  have key : ∀ j, (if n = Finsupp.single j (3 ^ Nat.log 3 (n j)) then
      lubinTateLogCoeff (ZMod 3) (0 : ZMod 3) σ D (Nat.log 3 (n j)) i j else 0) =
      if n = Finsupp.single j 1 then (1 : Matrix (Fin h) (Fin h) (ZMod 3 ⊗[ZMod 3] ZMod 3)) i j
        else 0 := by
    intro j
    rcases hk : Nat.log 3 (n j) with _ | k
    · rw [pow_zero]; rfl
    · rw [logCoeff_succ, Matrix.zero_apply, ite_self, if_neg]
      rintro rfl
      simp at hk
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.one_apply_ne (Ne.symm hj), ite_self]) (by simp),
    Matrix.one_apply_eq]

/-- The compositional inverse of `X` is `X`. -/
theorem compInv_X {R : Type*} [CommRing R] {m : ℕ} :
    compInv (X : Fin m → MvPowerSeries (Fin m) R) = X := by
  funext i
  ext n
  have hfix : (fun (g : Fin m → MvPowerSeries (Fin m) R) (j : Fin m) ↦
      (X j : MvPowerSeries (Fin m) R) - ((X j : MvPowerSeries (Fin m) R) - X j).subst g) =
      fun _ ↦ X := by
    funext g j
    rw [sub_self, ← MvPolynomial.coe_zero, subst_coe, map_zero, sub_zero]
  change coeff n ((fun (g : Fin m → MvPowerSeries (Fin m) R) (j : Fin m) ↦
    (X j : MvPowerSeries (Fin m) R) - ((X j : MvPowerSeries (Fin m) R) - X j).subst g)^[n.degree]
      X i) = _
  rw [hfix, Function.iterate_fixed rfl]

/-- `b ↦ b ⊗ 1` is injective on `𝔽_3 → 𝔽_3 ⊗_{𝔽_3} 𝔽_3`. -/
theorem includeLeft_injective :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom :
      ZMod 3 →+* ZMod 3 ⊗[ZMod 3] ZMod 3) := by
  intro a b hab
  have h := congrArg (Algebra.TensorProduct.rid (ZMod 3) (ZMod 3) (ZMod 3)) hab
  simpa [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.rid_tmul] using h

/-- At `π = 0`, `v = g⁻¹(D σ_* g(X))` is `D X` over `𝔽_3 ⊗_{𝔽_3} 𝔽_3` (`g = X`). -/
theorem map_epsilon_eq {n : ℕ} (D : Matrix (Fin n) (Fin n) (ZMod 3)) (i : Fin n) :
    MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
      ZMod 3 →+* ZMod 3 ⊗[ZMod 3] ZMod 3) (Classical.epsilon
      (fun v : Fin n → MvPowerSeries (Fin n) (ZMod 3) ↦
        ∀ i, MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom (v i) =
          (compInv (lubinTateLog (ZMod 3) (0 : ZMod 3) 3 boundarySetting.σ D) i).subst
            fun j ↦ ∑ k, (D j k ⊗ₜ[ZMod 3] (1 : ZMod 3)) •
              MvPowerSeries.map (Algebra.TensorProduct.map boundarySetting.σ
                (AlgHom.id (ZMod 3) (ZMod 3))).toRingHom
                (lubinTateLog (ZMod 3) (0 : ZMod 3) 3 boundarySetting.σ D k)) i) =
      ∑ k, (D i k ⊗ₜ[ZMod 3] (1 : ZMod 3)) • X k := by
  have hlog : lubinTateLog (ZMod 3) (0 : ZMod 3) 3 boundarySetting.σ D = X :=
    funext (log_eq_X boundarySetting.σ D)
  have hrhs : ∀ i, (compInv (lubinTateLog (ZMod 3) (0 : ZMod 3) 3 boundarySetting.σ D) i).subst
      (fun j ↦ ∑ k, (D j k ⊗ₜ[ZMod 3] (1 : ZMod 3)) •
        MvPowerSeries.map (Algebra.TensorProduct.map boundarySetting.σ
          (AlgHom.id (ZMod 3) (ZMod 3))).toRingHom
          (lubinTateLog (ZMod 3) (0 : ZMod 3) 3 boundarySetting.σ D k)) =
      ∑ k, (D i k ⊗ₜ[ZMod 3] (1 : ZMod 3)) • X k := by
    intro i
    rw [hlog, compInv_X]
    simp only [map_X]
    exact subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by simp) i
  rw [← hrhs i]
  refine Classical.epsilon_spec (p := fun v : Fin n → MvPowerSeries (Fin n) (ZMod 3) ↦
    ∀ i, MvPowerSeries.map Algebra.TensorProduct.includeLeftRingHom (v i) =
      (compInv (lubinTateLog (ZMod 3) (0 : ZMod 3) 3 boundarySetting.σ D) i).subst
        fun j ↦ ∑ k, (D j k ⊗ₜ[ZMod 3] (1 : ZMod 3)) •
          MvPowerSeries.map (Algebra.TensorProduct.map boundarySetting.σ
            (AlgHom.id (ZMod 3) (ZMod 3))).toRingHom
            (lubinTateLog (ZMod 3) (0 : ZMod 3) 3 boundarySetting.σ D k))
    ⟨fun i ↦ ∑ k, D i k • X k, fun i ↦ ?_⟩ i
  rw [hrhs i, map_sum]
  simp only [smul_eq_C_mul, map_mul, map_C, map_X, Algebra.TensorProduct.includeLeftRingHom_apply]

/-- The object `(𝔽_3, id)` of `Mod_σ(𝔽_3)`. -/
def idPair : SemilinearPair.{0, 0} (boundarySetting.σ : ZMod 3 →+* ZMod 3) :=
  ⟨Fin 1 → ZMod 3, { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }⟩

/-- There is no functor `LT` at the boundary setting `(𝔽_3, π = 0, q = 3, σ = id)`: for
`(𝔽_3, id)` the Verschiebung `v = D X = X` (as `g = X`) must reduce mod `πB = 0` to
`𝒱([0]_G) = 0`. So `LubinTateFunctor` has no degenerate witness at `π = 0`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateFunctor_boundary :
    IsEmpty (LubinTateFunctor.{0} (ZMod 3) boundarySetting) := by
  refine ⟨fun L ↦ ?_⟩
  obtain ⟨e, G, hv, -⟩ := L.exists_obj idPair
  have : Nonempty (Fin (L.toFunctor.obj idPair).dim) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h0 : (fun _ ↦ 1 : Fin 1 → ZMod 3) = 0 := e.repr.injective (Subsingleton.elim _ _)
    exact one_ne_zero (congrFun h0 0)
  obtain ⟨i₀⟩ := this
  have hD : semilinearMatrix e idPair.η i₀ i₀ = 1 := by
    change e.repr (e i₀) i₀ = 1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  have hlog := log_eq_X boundarySetting.σ (semilinearMatrix e idPair.η)
  have hρ : G.smul 0 i₀ = 0 := by
    have h := G.log_smul 0 i₀
    rw [hlog, map_zero, zero_smul, subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        G.constantCoeff_smul, map_zero])] at h
    ext d
    apply includeLeft_injective
    rw [map_zero, ← coeff_map, h, map_zero, map_zero]
  have hc : coeff (Finsupp.single i₀ 1)
      (lubinTateVerschiebung (ZMod 3) boundarySetting e idPair.η i₀) = 1 := by
    have hs := map_epsilon_eq (semilinearMatrix e idPair.η) i₀
    change MvPowerSeries.map _ (lubinTateVerschiebung (ZMod 3) boundarySetting e idPair.η i₀) = _
      at hs
    apply includeLeft_injective
    rw [← coeff_map, hs, map_sum,
      Finset.sum_eq_single i₀ (fun k _ hk ↦ by
        rw [MvPowerSeries.coeff_smul, coeff_X,
          if_neg fun h ↦ hk ((Finsupp.single_left_inj one_ne_zero).mp h).symm, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      MvPowerSeries.coeff_smul, coeff_X, if_pos rfl, mul_one, hD, map_one,
      ← Algebra.TensorProduct.one_def]
  have hr := congrArg (coeff (Finsupp.single i₀ 1)) (hv.map_reduce i₀)
  rw [hρ, coeff_map, hc] at hr
  have h0 : coeff (Finsupp.single i₀ 1) (verschiebungSeries 3
      ((0 : MvPowerSeries (Fin (L.toFunctor.obj idPair).dim) (ZMod 3)).map
        (Ideal.Quotient.mk (Ideal.span {algebraMap (ZMod 3) (ZMod 3) 0})))) = 0 := by
    rw [map_zero]
    exact map_zero (coeff (3 • Finsupp.single i₀ 1))
  rw [h0] at hr
  have h1 := Ideal.Quotient.eq_zero_iff_mem.mp hr
  rw [map_zero, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.mem_bot] at h1
  exact one_ne_zero h1

/-- The boundary setting `(ℤ_3, π = 3, q = 1, σ = id)` (`b^1 = b`). -/
def unitSetting : LubinTateSetting ℤ_[3] (3 : ℤ_[3]) 1 ℤ_[3] where
  σ := AlgHom.id _ _
  maximalIdeal_eq := by
    rw [PadicInt.maximalIdeal_eq_span_p, Algebra.algebraMap_self, RingHom.id_apply]
    rfl
  sub_pow_mem b := by
    rw [AlgHom.id_apply, pow_one, sub_self]
    exact zero_mem _

/-- At `q = 1`, the logarithm `g` is `X` (`Nat.log 1 = 0`). -/
theorem log_one_eq_X {h : ℕ} (σ : ℤ_[3] →ₐ[ℤ_[3]] ℤ_[3]) (D : Matrix (Fin h) (Fin h) ℤ_[3])
    (i : Fin h) : lubinTateLog ℚ_[3] (3 : ℤ_[3]) 1 σ D i = X i := by
  classical
  ext n
  rw [coeff_X]
  change (∑ j : Fin h, _) = _
  have key : ∀ j, (if n = Finsupp.single j (1 ^ Nat.log 1 (n j)) then
      lubinTateLogCoeff ℚ_[3] (3 : ℤ_[3]) σ D (Nat.log 1 (n j)) i j else 0) =
      if n = Finsupp.single j 1 then (1 : Matrix (Fin h) (Fin h) (ℤ_[3] ⊗[ℤ_[3]] ℚ_[3])) i j
        else 0 := by
    intro j
    rw [Nat.log_one_left, pow_zero]; rfl
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.one_apply_ne (Ne.symm hj), ite_self]) (by simp),
    Matrix.one_apply_eq]

/-- `b ↦ b ⊗ 1` is injective on `ℤ_3 → ℤ_3 ⊗_{ℤ_3} ℚ_3`. -/
theorem includeLeft_injective_padic :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom :
      ℤ_[3] →+* ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) := by
  intro a b hab
  have h := congrArg (Algebra.TensorProduct.lid ℤ_[3] ℚ_[3]) hab
  simp only [Algebra.TensorProduct.includeLeftRingHom_apply, Algebra.TensorProduct.lid_tmul,
    Algebra.smul_def, mul_one] at h
  exact (IsFractionRing.injective ℤ_[3] ℚ_[3]) h

/-- There is no functor `LT` at the boundary setting `(ℤ_3, π = 3, q = 1, σ = id)`: for
`(ℤ_3, id)` the Verschiebung is `v = D X = X` (as `g = X`), while `[3]_G = 3X`, and the reduction
`v ≡ 𝒱_1([3]_G) = [3]_G` mod `3ℤ_3` would give `1 ≡ 3`. So `LubinTateFunctor` has no degenerate
witness at `q = 1` either: `q ≤ 1` makes `g = X` integral but breaks the lift of `𝒱`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateFunctor_unit :
    IsEmpty (LubinTateFunctor.{0} ℚ_[3] unitSetting) := by
  refine ⟨fun L ↦ ?_⟩
  let P : SemilinearPair.{0, 0} (unitSetting.σ : ℤ_[3] →+* ℤ_[3]) :=
    ⟨Fin 1 → ℤ_[3], { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }⟩
  obtain ⟨e, G, hv, -⟩ := L.exists_obj P
  have : Nonempty (Fin (L.toFunctor.obj P).dim) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have h0 : (fun _ ↦ 1 : Fin 1 → ℤ_[3]) = 0 := e.repr.injective (Subsingleton.elim _ _)
    exact one_ne_zero (congrFun h0 0)
  obtain ⟨i₀⟩ := this
  have hD : semilinearMatrix e P.η i₀ i₀ = 1 := by
    change e.repr (e i₀) i₀ = 1
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
  have hlog : lubinTateLog ℚ_[3] (3 : ℤ_[3]) 1 unitSetting.σ (semilinearMatrix e P.η) = X :=
    funext (log_one_eq_X unitSetting.σ _)
  have hρ : coeff (Finsupp.single i₀ 1) (G.smul 3 i₀) = 3 := by
    have h := G.log_smul 3 i₀
    rw [hlog, subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        G.constantCoeff_smul, map_zero])] at h
    apply includeLeft_injective_padic
    rw [← coeff_map, h, MvPowerSeries.coeff_smul, coeff_X, if_pos rfl, mul_one, map_ofNat]
    rfl
  have hc : coeff (Finsupp.single i₀ 1)
      (lubinTateVerschiebung ℚ_[3] unitSetting e P.η i₀) = 1 := by
    set D := semilinearMatrix e P.η
    have hrhs : ∀ i, (compInv (lubinTateLog ℚ_[3] (3 : ℤ_[3]) 1 unitSetting.σ D) i).subst
        (fun j ↦ ∑ k, (D j k ⊗ₜ[ℤ_[3]] (1 : ℚ_[3])) •
          MvPowerSeries.map (Algebra.TensorProduct.map unitSetting.σ
            (AlgHom.id ℤ_[3] ℚ_[3])).toRingHom
            (lubinTateLog ℚ_[3] (3 : ℤ_[3]) 1 unitSetting.σ D k)) =
        ∑ k, (D i k ⊗ₜ[ℤ_[3]] (1 : ℚ_[3])) • X k := by
      intro i
      rw [hlog, compInv_X]
      simp only [map_X]
      exact subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by simp) i
    have hs : ∀ i, MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
          ℤ_[3] →+* ℤ_[3] ⊗[ℤ_[3]] ℚ_[3])
        (lubinTateVerschiebung ℚ_[3] unitSetting e P.η i) =
        ∑ k, (D i k ⊗ₜ[ℤ_[3]] (1 : ℚ_[3])) • X k := by
      intro i
      rw [← hrhs i]
      refine Classical.epsilon_spec (p := fun v : Fin _ → MvPowerSeries (Fin _) ℤ_[3] ↦
        ∀ i, MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
          ℤ_[3] →+* ℤ_[3] ⊗[ℤ_[3]] ℚ_[3]) (v i) =
          (compInv (lubinTateLog ℚ_[3] (3 : ℤ_[3]) 1 unitSetting.σ D) i).subst
            fun j ↦ ∑ k, (D j k ⊗ₜ[ℤ_[3]] (1 : ℚ_[3])) •
              MvPowerSeries.map (Algebra.TensorProduct.map unitSetting.σ
                (AlgHom.id ℤ_[3] ℚ_[3])).toRingHom
                (lubinTateLog ℚ_[3] (3 : ℤ_[3]) 1 unitSetting.σ D k))
        ⟨fun i ↦ ∑ k, D i k • X k, fun i ↦ ?_⟩ i
      rw [hrhs i, map_sum]
      simp only [smul_eq_C_mul, map_mul, map_C, map_X,
        Algebra.TensorProduct.includeLeftRingHom_apply]
    apply includeLeft_injective_padic
    rw [← coeff_map, hs, map_sum,
      Finset.sum_eq_single i₀ (fun k _ hk ↦ by
        rw [MvPowerSeries.coeff_smul, coeff_X,
          if_neg fun h ↦ hk ((Finsupp.single_left_inj one_ne_zero).mp h).symm, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      MvPowerSeries.coeff_smul, coeff_X, if_pos rfl, mul_one, hD, map_one,
      ← Algebra.TensorProduct.one_def]
  have hr := congrArg (coeff (Finsupp.single i₀ 1)) (hv.map_reduce i₀)
  rw [coeff_map, hc] at hr
  have hv1 : ∀ f : MvPowerSeries (Fin (L.toFunctor.obj P).dim)
      (ℤ_[3] ⧸ Ideal.span {algebraMap ℤ_[3] ℤ_[3] 3}), verschiebungSeries 1 f = f := fun f ↦ by
    ext n
    change coeff (1 • n) f = coeff n f
    rw [one_smul]
  rw [hv1, coeff_map, hρ] at hr
  have h1 := Ideal.Quotient.eq.mp hr
  have h3 : (3 : ℤ_[3]) ∈ Ideal.span {algebraMap ℤ_[3] ℤ_[3] 3} := Ideal.mem_span_singleton_self _
  have hone : (1 : ℤ_[3]) ∈ Ideal.span {algebraMap ℤ_[3] ℤ_[3] 3} := by
    simpa using add_mem h1 h3
  rw [← unitSetting.maximalIdeal_eq] at hone
  exact (IsLocalRing.maximalIdeal.isMaximal ℤ_[3]).ne_top ((Ideal.eq_top_iff_one _).mpr hone)

section Boundary

universe u

variable {A B K : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
  [CommRing B] [Algebra A B] [IsLocalRing B] [Module.IsTorsionFree A B]

omit [IsLocalRing B] in
/-- `b ↦ b ⊗ 1` is injective on `B → B ⊗_A K` for `B` torsion free over the domain `A`
(`K ⊗_A B` is the localization of `B` at `A ∖ {0}`). -/
theorem includeLeft_injective_of_isTorsionFree :
    Function.Injective (Algebra.TensorProduct.includeLeftRingHom : B →+* B ⊗[A] K) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  have hloc : IsLocalizedModule (nonZeroDivisors A) (TensorProduct.mk A K B 1) :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors A) K _).mpr
      (TensorProduct.isBaseChange A B K)
  have h1 : (TensorProduct.mk A K B 1) b = 0 := by
    have := congrArg (TensorProduct.comm A B K) hb
    simpa [Algebra.TensorProduct.includeLeftRingHom_apply] using this
  obtain ⟨⟨s, hs⟩, hsb⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors A) _).mp h1
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  exact (Module.isTorsionFree_iff_smul_eq_zero.mp inferInstance s b hsb).resolve_left hs0

/-- The coefficient of `Xⁿ` in `𝒱_q(f)` is that of `X^{qn}` in `f`. -/
theorem coeff_verschiebungSeries {R : Type*} [CommRing R] {m : ℕ} (q : ℕ)
    (f : MvPowerSeries (Fin m) R) (n : Fin m →₀ ℕ) :
    coeff n (verschiebungSeries q f) = coeff (q • n) f := rfl

omit [IsDomain A] [IsFractionRing A K] [IsLocalRing B] [Module.IsTorsionFree A B] in
/-- At `π = 0` the logarithm `g` is `X`, for every `q` (`a_{k+1} = 0⁻¹ ⋯ = 0`). -/
theorem lubinTateLog_zero_eq_X {q h : ℕ} (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLog K (0 : A) q σ D = X := by
  classical
  funext i
  ext n
  rw [coeff_X]
  change (∑ j : Fin h, _) = _
  have key : ∀ j, (if n = Finsupp.single j (q ^ Nat.log q (n j)) then
      lubinTateLogCoeff K (0 : A) σ D (Nat.log q (n j)) i j else 0) =
      if n = Finsupp.single j 1 then (1 : Matrix (Fin h) (Fin h) (B ⊗[A] K)) i j else 0 := by
    intro j
    rcases hk : Nat.log q (n j) with _ | k
    · rw [pow_zero]; rfl
    · rw [lubinTateLogCoeff, map_zero, inv_zero, TensorProduct.tmul_zero, zero_smul,
        Matrix.zero_apply, ite_self, if_neg]
      rintro rfl
      simp at hk
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.one_apply_ne (Ne.symm hj), ite_self]) (by simp),
    Matrix.one_apply_eq]

omit [IsDomain A] [IsFractionRing A K] [IsLocalRing B] [Module.IsTorsionFree A B] in
/-- At `q = 1` the logarithm `g` is `X`, for every `π` (`Nat.log 1 = 0`). -/
theorem lubinTateLog_one_eq_X {π : A} {h : ℕ} (σ : B →ₐ[A] B) (D : Matrix (Fin h) (Fin h) B) :
    lubinTateLog K π 1 σ D = X := by
  classical
  funext i
  ext n
  rw [coeff_X]
  change (∑ j : Fin h, _) = _
  have key : ∀ j, (if n = Finsupp.single j (1 ^ Nat.log 1 (n j)) then
      lubinTateLogCoeff K π σ D (Nat.log 1 (n j)) i j else 0) =
      if n = Finsupp.single j 1 then (1 : Matrix (Fin h) (Fin h) (B ⊗[A] K)) i j else 0 := by
    intro j
    rw [Nat.log_one_left, pow_zero]; rfl
  rw [Finset.sum_congr rfl fun j _ ↦ key j, Finset.sum_eq_single i
    (fun j _ hj ↦ by rw [Matrix.one_apply_ne (Ne.symm hj), ite_self]) (by simp),
    Matrix.one_apply_eq]

/-- `x ↦ σ(x)` on `B¹`, a σ-semilinear endomorphism. -/
def sigmaSemilinear {B : Type u} [CommRing B] (σ : B →+* B) : (Fin 1 → B) →ₛₗ[σ] (Fin 1 → B) where
  toFun x i := σ (x i)
  map_add' x y := funext fun i ↦ map_add σ (x i) (y i)
  map_smul' b x := funext fun i ↦ map_mul σ b (x i)

/-- The object `(B, x ↦ σ(x))` of `Mod_σ(B)`. -/
def sigmaPair {B : Type u} [CommRing B] (σ : B →+* B) : SemilinearPair.{u, u} σ :=
  ⟨Fin 1 → B, sigmaSemilinear σ⟩

/-- If `g = X` for every `D` (the boundary settings), there is no functor `LT`: at `(B, σ)` the
lift `v = D X ≡ 𝒱_q(π X)` mod `πB` puts `D` in `πB`, so `η(M) ⊆ πM`, but `η(1) = 1`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateFunctor_of_log_eq_X {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalRing B] [Module.IsTorsionFree A B] {π : A} {q : ℕ} (S : LubinTateSetting A π q B)
    (hlog : ∀ {h : ℕ} (D : Matrix (Fin h) (Fin h) B), lubinTateLog K π q S.σ D = X) :
    IsEmpty (LubinTateFunctor K S) := by
  classical
  refine ⟨fun L ↦ ?_⟩
  have inj := includeLeft_injective_of_isTorsionFree (A := A) (B := B) (K := K)
  set P := sigmaPair (S.σ : B →+* B)
  obtain ⟨e, G, hv, -⟩ := L.exists_obj P
  set D := semilinearMatrix e P.η
  set I := Ideal.span {algebraMap A B π}
  have hρ : ∀ i, G.smul π i = algebraMap A B π • X i := by
    intro i
    have h := G.log_smul π i
    rw [hlog, subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        G.constantCoeff_smul, map_zero])] at h
    ext d
    apply inj
    rw [← coeff_map, h, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul, map_mul, coeff_X,
      coeff_X]
    split_ifs <;> simp [Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.includeLeftRingHom_apply]
  have hrhs : ∀ i, (compInv (lubinTateLog K π q S.σ D) i).subst
      (fun j ↦ ∑ k, (D j k ⊗ₜ[A] (1 : K)) •
        MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id A K)).toRingHom
          (lubinTateLog K π q S.σ D k)) = ∑ k, (D i k ⊗ₜ[A] (1 : K)) • X k := by
    intro i
    rw [hlog, compInv_X]
    simp only [map_X]
    exact subst_X (hasSubst_of_constantCoeff_zero fun j ↦ by simp) i
  have hs : ∀ i, MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
        B →+* B ⊗[A] K) (lubinTateVerschiebung K S e P.η i) =
      ∑ k, (D i k ⊗ₜ[A] (1 : K)) • X k := by
    intro i
    rw [← hrhs i]
    refine Classical.epsilon_spec (p := fun v : Fin _ → MvPowerSeries (Fin _) B ↦
      ∀ i, MvPowerSeries.map (Algebra.TensorProduct.includeLeftRingHom :
        B →+* B ⊗[A] K) (v i) =
        (compInv (lubinTateLog K π q S.σ D) i).subst
          fun j ↦ ∑ k, (D j k ⊗ₜ[A] (1 : K)) •
            MvPowerSeries.map (Algebra.TensorProduct.map S.σ (AlgHom.id A K)).toRingHom
              (lubinTateLog K π q S.σ D k))
      ⟨fun i ↦ ∑ k, D i k • X k, fun i ↦ ?_⟩ i
    rw [hrhs i, map_sum]
    simp only [smul_eq_C_mul, map_mul, map_C, map_X,
      Algebra.TensorProduct.includeLeftRingHom_apply]
  have hc : ∀ i j, coeff (Finsupp.single j 1) (lubinTateVerschiebung K S e P.η i) = D i j := by
    intro i j
    apply inj
    rw [← coeff_map, hs, map_sum, Finset.sum_eq_single j (fun k _ hk ↦ by
        rw [MvPowerSeries.coeff_smul, coeff_X,
          if_neg fun h ↦ hk ((Finsupp.single_left_inj one_ne_zero).mp h).symm, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h),
      MvPowerSeries.coeff_smul, coeff_X, if_pos rfl, mul_one]
    rfl
  have hD : ∀ i j, D i j ∈ I := by
    intro i j
    have hr := congrArg (coeff (Finsupp.single j 1)) (hv.map_reduce i)
    rw [coeff_map, hc, coeff_verschiebungSeries, coeff_map, hρ, MvPowerSeries.coeff_smul,
      map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _),
      zero_mul] at hr
    exact Ideal.Quotient.eq_zero_iff_mem.mp hr
  have hη : ∀ x : Fin 1 → B, P.η x 0 ∈ I := by
    intro x
    let ev : P.carrier →+ B :=
      { toFun := fun y ↦ (y : Fin 1 → B) 0, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    change ev (P.η x) ∈ I
    rw [← e.sum_repr x, map_sum, map_sum]
    refine Ideal.sum_mem _ fun j _ ↦ ?_
    rw [LinearMap.map_smulₛₗ, ← e.sum_repr (P.η (e j)), Finset.smul_sum, map_sum]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [smul_smul]
    change (_ * _) * ev (e i) ∈ I
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hD i j))
  have h1 : (1 : B) ∈ IsLocalRing.maximalIdeal B := by
    have h := hη fun _ ↦ 1
    change (S.σ : B →+* B) 1 ∈ I at h
    rw [map_one] at h
    exact S.maximalIdeal_eq ▸ h
  exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- There is no functor `LT` at any setting with `π = 0` (there `g = X`), any `A`, `B`, `q`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateFunctor_of_pi_eq_zero {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalRing B] [Module.IsTorsionFree A B] {q : ℕ} (S : LubinTateSetting A 0 q B) :
    IsEmpty (LubinTateFunctor K S) :=
  isEmpty_lubinTateFunctor_of_log_eq_X S fun D ↦ lubinTateLog_zero_eq_X S.σ D

/-- There is no functor `LT` at any setting with `q = 1` (there `g = X`), any `A`, `B`, `π`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateFunctor_of_q_eq_one {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalRing B] [Module.IsTorsionFree A B] {π : A} (S : LubinTateSetting A π 1 B) :
    IsEmpty (LubinTateFunctor K S) :=
  isEmpty_lubinTateFunctor_of_log_eq_X S fun D ↦ lubinTateLog_one_eq_X S.σ D

omit [IsDomain A] in
/-- There is no setting with `q = 0`: `σ(0) - 0⁰ = -1 ∈ πB` would make `πB = B`.
Catalogue: ht-con-functors-lt-and-lie-between-mod-b-and-fg-h-b. -/
theorem isEmpty_lubinTateSetting_q_zero {π : A} : IsEmpty (LubinTateSetting A π 0 B) := by
  refine ⟨fun S ↦ ?_⟩
  have h := S.sub_pow_mem 0
  rw [map_zero, pow_zero, zero_sub, neg_mem_iff, ← S.maximalIdeal_eq] at h
  exact (IsLocalRing.maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).mpr h)

end Boundary

end HT.Witnesses.RingTheory.FormalGroup.FormalAModule.Dieudonne
