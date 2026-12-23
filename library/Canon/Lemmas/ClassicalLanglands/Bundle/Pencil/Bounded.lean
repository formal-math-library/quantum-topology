/-
Boundedness of bundles on the projective line.
-/
import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Finiteness
import Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Horizontal

/-!
# A bundle on the projective line is bounded

In the setting of `Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Finiteness`, that is, for
finitely generated projective modules on the charts, a high negative twist has no sections
(`Pencil.exists_inf_twistChart_eq_bot`) and a high positive one no first cohomology
(`Pencil.exists_sup_twistChart_eq_top`). With
`Canon.Lemmas.ClassicalLanglands.Bundle.Pencil.Horizontal` a vector bundle with connection on the
projective line over any `ℚ`-algebra is therefore trivial
(`Pencil.bijective_evaluation_of_connection`).
-/

noncomputable section

open Polynomial

namespace ClassicalLanglands.Pencil

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L] {t : L ≃ₗ[R] L}
  {P Q : Submodule R L} {M : Type*} [AddCommGroup M] [Module R M] [Module R[X] M]
  [IsScalarTower R R[X] M] [Module.Finite R[X] M] (j : M →ₗ[R] L) (F : Finset L)

/-- **A high negative twist has no sections.** -/
theorem exists_inf_twistChart_eq_bot [Module.Projective R[X] M] (hj : Function.Injective j)
    (hjP : LinearMap.range j = P) (hjX : ∀ m, j ((X : R[X]) • m) = t (j m))
    (hF : Q ≤ Submodule.span R {y | ∃ f ∈ F, ∃ i : ℕ, y = (t.symm ^ i) f})
    (hN : ∀ f ∈ F, ∃ N : ℕ, (t ^ N) f ∈ P) :
    ∃ N : ℕ, P ⊓ twistChart t Q (N + 1) = ⊥ := by
  classical
  obtain ⟨M', hM', hM'P, hle⟩ := exists_fg_sections_le t j hj hjP hjX F hF hN
  obtain ⟨S, rfl⟩ := hM'
  obtain ⟨s, g, σ, -, -, hgσ⟩ := Module.Finite.exists_comp_eq_id_of_projective R[X] M
  have hS : ∀ f ∈ S, ∃ m, j m = f := fun f hf ↦ by
    have := hM'P (Submodule.subset_span hf)
    rwa [← hjP] at this
  choose! m hm using hS
  let D := S.sup fun f ↦ Finset.univ.sup fun l : Fin s ↦ (σ (m f) l).natDegree
  refine ⟨D, eq_bot_iff.2 fun x ⟨hxP, hxQ⟩ ↦ ?_⟩
  obtain ⟨y, rfl⟩ : x ∈ LinearMap.range j := hjP ▸ hxP
  have hmem : j ((X : R[X]) ^ (D + 1) • y) ∈ sections P Q := by
    refine ⟨hjP ▸ ⟨_, rfl⟩, ?_⟩
    rw [map_X_pow_smul t j hjX, ← zpow_natCast t]
    simpa using hxQ
  have hdeg : ∀ z ∈ Submodule.span R (S : Set L), ∃ w, j w = z ∧
      ∀ l i, D < i → (σ w l).coeff i = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      refine ⟨m z, hm z hz, fun l i hi ↦ coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hi)⟩
      exact (Finset.le_sup (f := fun l : Fin s ↦ (σ (m z) l).natDegree) (Finset.mem_univ l)).trans
        (Finset.le_sup (f := fun f ↦ Finset.univ.sup fun l : Fin s ↦ (σ (m f) l).natDegree) hz)
    | zero => exact ⟨0, map_zero j, by simp⟩
    | add u v _ _ hu hv =>
      obtain ⟨wu, rfl, hu⟩ := hu
      obtain ⟨wv, rfl, hv⟩ := hv
      exact ⟨wu + wv, map_add j wu wv, fun l i hi ↦ by simp [hu l i hi, hv l i hi]⟩
    | smul a u _ hu =>
      obtain ⟨w, rfl, hw⟩ := hu
      refine ⟨a • w, map_smul j a w, fun l i hi ↦ ?_⟩
      rw [← IsScalarTower.algebraMap_smul R[X] a w, map_smul, Pi.smul_apply, smul_eq_mul,
        Polynomial.algebraMap_eq, coeff_C_mul, hw l i hi, mul_zero]
  obtain ⟨w, hw, hw'⟩ := hdeg _ (hle hmem)
  have hy : σ y = 0 := by
    refine funext fun l ↦ Polynomial.ext fun i ↦ ?_
    have h := hw' l (i + (D + 1)) (by omega)
    rwa [hj hw, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, coeff_mul_X_pow] at h
  rw [Submodule.mem_bot, show y = g (σ y) from (LinearMap.congr_fun hgσ y).symm, hy, map_zero,
    map_zero]

/-- **A high positive twist has no first cohomology.** -/
theorem exists_sup_twistChart_eq_top (hQ : ∀ x ∈ Q, t.symm x ∈ Q)
    (hjP : LinearMap.range j = P) (hjX : ∀ m, j ((X : R[X]) • m) = t (j m))
    (hexh : ∀ x ∈ P, ∃ n : ℕ, (t.symm ^ n) x ∈ Q) (hloc : ∀ x : L, ∃ n : ℕ, (t ^ n) x ∈ P) :
    ∃ N : ℕ, P ⊔ twistChart t Q (1 - N) = ⊤ := by
  classical
  obtain ⟨s, g, hg⟩ := Module.Finite.exists_fin' R[X] M
  have hgen : ∀ l : Fin s, j (g (Pi.single l 1)) ∈ P := fun l ↦ hjP ▸ ⟨_, rfl⟩
  choose n hn using fun l ↦ hexh _ (hgen l)
  refine ⟨Finset.univ.sup n + 1, eq_top_iff.2 fun x _ ↦ ?_⟩
  set W := P ⊔ twistChart t Q (1 - ((Finset.univ.sup n + 1 : ℕ) : ℤ))
  have hpow : ∀ (i : ℤ) l, (t ^ i) (j (g (Pi.single l 1))) ∈ W := fun i l ↦ by
    rcases le_or_gt 0 i with hi | hi
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi
      refine le_sup_left (a := P) ?_
      rw [zpow_natCast, ← map_X_pow_smul t j hjX, ← hjP]
      exact ⟨_, rfl⟩
    · refine le_sup_right (a := P) ?_
      have hQn : ∀ (d : ℕ) {y : L}, y ∈ Q → (t ^ (-(d : ℤ))) y ∈ Q := fun d y hy ↦ by
        induction d with
        | zero => simpa using hy
        | succ d ih =>
          rw [show -((d + 1 : ℕ) : ℤ) = -1 + -(d : ℤ) by omega, ← zpow_apply_zpow, zpow_neg_one]
          exact hQ _ ih
      have hl : n l ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ l)
      obtain ⟨d, hd⟩ : ∃ d : ℕ, 1 - ((Finset.univ.sup n + 1 : ℕ) : ℤ) + i = -(d : ℤ) + -(n l : ℤ) :=
        ⟨(Finset.univ.sup n - n l) + (-i).toNat, by omega⟩
      change (t ^ (1 - ((Finset.univ.sup n + 1 : ℕ) : ℤ))) _ ∈ Q
      rw [zpow_apply_zpow, hd, ← zpow_apply_zpow]
      refine hQn d ?_
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact hn l
  obtain ⟨e, he⟩ := hloc x
  obtain ⟨y, hy⟩ : (t ^ e) x ∈ LinearMap.range j := hjP ▸ he
  have hspan : ∀ y, (t ^ (-(e : ℤ))) (j y) ∈ W := fun y ↦ by
    obtain ⟨c, rfl⟩ := hg y
    rw [show c = ∑ l, c l • Pi.single l (1 : R[X]) by
      ext l : 1; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum, map_sum]
    refine Submodule.sum_mem _ fun l _ ↦ ?_
    rw [map_smul]
    induction c l using Polynomial.induction_on' with
    | add p q hp hq => rw [add_smul, map_add, map_add]; exact add_mem hp hq
    | monomial i a =>
      rw [← C_mul_X_pow_eq_monomial, mul_smul, ← Polynomial.algebraMap_eq,
        IsScalarTower.algebraMap_smul, map_smul, map_smul, map_X_pow_smul t j hjX, ← zpow_natCast t,
        zpow_apply_zpow]
      exact Submodule.smul_mem _ _ (hpow _ l)
  have h := hspan y
  rwa [hy, ← zpow_natCast t e, zpow_apply_zpow, neg_add_cancel, zpow_zero] at h

/-- **A vector bundle with connection on the projective line is trivial.** -/
theorem bijective_evaluation_of_connection [Algebra ℚ R] [Module.Projective R[X] M]
    (hP : ∀ x ∈ P, t x ∈ P) (hQ : ∀ x ∈ Q, t.symm x ∈ Q) (hj : Function.Injective j)
    (hjP : LinearMap.range j = P) (hjX : ∀ m, j ((X : R[X]) • m) = t (j m))
    (hF : Q ≤ Submodule.span R {y | ∃ f ∈ F, ∃ i : ℕ, y = (t.symm ^ i) f})
    (hN : ∀ f ∈ F, ∃ N : ℕ, (t ^ N) f ∈ P)
    (hexh : ∀ x ∈ P, ∃ n : ℕ, (t.symm ^ n) x ∈ Q) (hloc : ∀ x : L, ∃ n : ℕ, (t ^ n) x ∈ P)
    (δ : L →ₗ[R] L) (hδ : ∀ x, δ (t x) = x + t (δ x)) (hδP : ∀ x ∈ P, δ x ∈ P)
    (hδQ : ∀ x ∈ Q, t (t (δ x)) ∈ Q) :
    Function.Bijective
        ((evaluation (t := t) (P := P) (Q := Q)).codRestrict P fun v ↦ evaluation_mem v hP) ∧
      ∀ x ∈ sections P Q, δ x = 0 := by
  obtain ⟨N, hbot⟩ := exists_inf_twistChart_eq_bot j F hj hjP hjX hF hN
  obtain ⟨K, htop⟩ := exists_sup_twistChart_eq_top j hQ hjP hjX hexh hloc
  have htw := twistSections_eq_bot hQ hδ hδP hδQ N hbot
  exact ⟨bijective_codRestrict_evaluation hQ hP htw (sup_comap_eq_top hQ hδ hδP hδQ hP K htop) hexh,
    fun x hx ↦ delta_eq_zero_of_mem_sections hQ hδQ hδ hδP htw hx⟩

end ClassicalLanglands.Pencil
