/-
Bordered operators of symmetric operators with compact resolvent.
-/
import Canon.Lemmas.Analysis.SymmetricFamilyCount.Bordered
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic

/-!
# Bordering an operator with compact resolvent

A symmetric operator `A` with compact resolvent, bordered by finitely many vectors, is Fredholm.
Its bordered operators are bijective when injective, and bordered by finitely many vectors it is
onto when these detect its kernel.

## Main results

* `SymmetricFamilyCount.bordered_bijective_of_injective`: the Fredholm alternative.
* `SymmetricFamilyCount.isFredholm_coprod`: bordering keeps Fredholm.
* `SymmetricFamilyCount.surjective_coprod_of_detect`: surjectivity from detection of the kernel.
-/

open Set Filter Topology
open scoped RealInnerProductSpace
open ContinuousLinearMap (IsFredholm)

namespace SymmetricFamilyCount

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {j A : D →L[ℝ] H}

/-- An injective bordered operator of an operator with compact resolvent is bijective. -/
theorem bordered_bijective_of_injective (hA : SpectralFlow.CompactResolvent j A) {v b : H} {l : ℝ}
    (hinj : Function.Injective (bordered j A v b l)) :
    Function.Bijective (bordered j A v b l) := by
  obtain ⟨k, hk⟩ := hA.exists_bijective
  let e : (D × ℝ × ℝ) ≃L[ℝ] (H × ℝ × ℝ) :=
    (SpectralFlow.CompactResolvent.equivOfBijective hk).prodCongr
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
  let K₁ : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ :=
    .inl ℝ H (ℝ × ℝ) ∘L (k • j) ∘L .fst ℝ D (ℝ × ℝ)
  let K₂ : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ :=
    .inl ℝ H (ℝ × ℝ) ∘L ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v
      + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b) ∘L .snd ℝ D (ℝ × ℝ)
  let R : D × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((innerSL ℝ v ∘L j) ∘L .fst ℝ D (ℝ × ℝ)).prod
      ((innerSL ℝ b ∘L j) ∘L .fst ℝ D (ℝ × ℝ) + l • (.snd ℝ ℝ ℝ ∘L .snd ℝ D (ℝ × ℝ)))
    - .snd ℝ D (ℝ × ℝ)
  let K₃ : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ := .inr ℝ H (ℝ × ℝ) ∘L R
  have hK₁ : IsCompactOperator K₁ := by
    have h0 : IsCompactOperator (k • j) := hA.isCompactOperator.smul k
    exact (h0.comp_clm (.fst ℝ D (ℝ × ℝ))).clm_comp (.inl ℝ H (ℝ × ℝ))
  have hK₂ : IsCompactOperator K₂ :=
    ((isCompactOperator_of_locallyCompactSpace_rng
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v
        + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b)).comp_clm
          (.snd ℝ D (ℝ × ℝ))).clm_comp (.inl ℝ H (ℝ × ℝ))
  have hK₃ : IsCompactOperator K₃ :=
    (isCompactOperator_of_locallyCompactSpace_dom R).clm_comp (.inr ℝ H (ℝ × ℝ))
  have heq : bordered j A v b l = (e : D × ℝ × ℝ →L[ℝ] H × ℝ × ℝ) + (K₁ + K₂ + K₃) := by
    refine ContinuousLinearMap.ext fun p => ?_
    simp only [e, K₁, K₂, K₃, R, bordered_apply, _root_.add_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.prodCongr_apply, ContinuousLinearEquiv.refl_apply,
      SpectralFlow.CompactResolvent.equivOfBijective_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, _root_.sub_apply,
      _root_.smul_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, innerSL_apply_apply,
      smul_eq_mul, Prod.mk_add_mk, add_zero, zero_add]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] <;> abel
  rw [heq] at hinj ⊢
  exact SpectralFlow.CompactResolvent.bijective_add_of_isCompactOperator e
    ((hK₁.add hK₂).add hK₃) hinj

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- An operator with compact resolvent bordered by finitely many vectors is Fredholm. -/
theorem isFredholm_coprod (hA : SpectralFlow.CompactResolvent j A) (R : V →L[ℝ] H) :
    IsFredholm (A ∘L .fst ℝ D V + R ∘L .snd ℝ D V) := by
  obtain ⟨k, hk⟩ := hA.exists_bijective
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  set B : D × V →L[ℝ] H := (A - k • j) ∘L .fst ℝ D V with hB
  have hker : FiniteDimensional ℝ B.ker := by
    refine Module.Finite.of_injective ((LinearMap.snd ℝ D V).comp B.ker.subtype) ?_
    refine (injective_iff_map_eq_zero _).2 fun p hp => Subtype.ext (Prod.ext ?_ hp)
    exact hk.1 (by simpa [hB] using p.2)
  have hrange : B.range = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨a, ha⟩ := hk.2 y
    exact ⟨(a, 0), by simpa [hB] using ha⟩
  have hBf : IsFredholm B := by
    refine FloerAnalysis.isFredholm_of_semiFredholm hker (by rw [hrange]; exact isClosed_univ) ?_
    rw [hrange]
    infer_instance
  have hK : IsCompactOperator ((k • j) ∘L .fst ℝ D V + R ∘L .snd ℝ D V) := by
    have h0 : IsCompactOperator (k • j) := hA.isCompactOperator.smul k
    exact (h0.comp_clm (.fst ℝ D V)).add
      ((isCompactOperator_of_locallyCompactSpace_rng R).comp_clm (.snd ℝ D V))
  have h := (FloerAnalysis.isFredholm_add_compact hBf hK).1
  have heq : B + ((k • j) ∘L .fst ℝ D V + R ∘L .snd ℝ D V) =
      A ∘L .fst ℝ D V + R ∘L .snd ℝ D V := ContinuousLinearMap.ext fun p => by simp [hB]; abel
  rwa [heq] at h

omit [CompleteSpace D] [CompleteSpace H] in
/-- A vector orthogonal to the range of an operator with compact resolvent is in its kernel. -/
theorem exists_eq_of_orthogonal_range (hA : SpectralFlow.CompactResolvent j A) {y : H}
    (hy : ∀ a, ⟪y, A a⟫ = 0) : ∃ w, j w = y ∧ A w = 0 := by
  obtain ⟨k, hk⟩ := hA.exists_bijective
  obtain ⟨a, ha⟩ := hk.2 ((-k) • y)
  have h0 : j a - y = 0 := by
    refine ext_inner_right ℝ fun u => ?_
    obtain ⟨b, rfl⟩ := hk.2 u
    have e := hA.symm_sub_smul k a b
    rw [ha] at e
    rw [inner_zero_left, inner_sub_left, ← e]
    simp only [_root_.sub_apply, _root_.smul_apply, inner_sub_right, real_inner_smul_right,
      real_inner_smul_left, hy]
    ring
  rw [sub_eq_zero] at h0
  refine ⟨a, h0, ?_⟩
  rwa [_root_.sub_apply, _root_.smul_apply, h0, neg_smul, sub_eq_neg_self] at ha

/-- Bordered by vectors which detect its kernel, an operator with compact resolvent is onto. -/
theorem surjective_coprod_of_detect (hA : SpectralFlow.CompactResolvent j A) (R : V →L[ℝ] H)
    (hdet : ∀ w, A w = 0 → (∀ r, ⟪R r, j w⟫ = 0) → w = 0) :
    Function.Surjective (A ∘L .fst ℝ D V + R ∘L .snd ℝ D V) := by
  set S := A ∘L .fst ℝ D V + R ∘L .snd ℝ D V
  have : CompleteSpace S.range := (isFredholm_coprod hA R).isClosed_range.completeSpace_coe
  refine LinearMap.range_eq_top.1 (?_ : S.range = ⊤)
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine (Submodule.eq_bot_iff _).2 fun y hy => ?_
  have h1 : ∀ p, ⟪y, S p⟫ = 0 := fun p =>
    Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ p) hy
  obtain ⟨w, hw, hw0⟩ :=
    exists_eq_of_orthogonal_range hA (y := y) fun a => by simpa [S] using h1 (a, 0)
  rw [← hw, hdet w hw0 (fun r => ?_), map_zero]
  rw [hw, real_inner_comm]
  simpa [S] using h1 (0, r)

omit [CompleteSpace D] [CompleteSpace H] in
/-- Surjectivity of the first row gives regularity where the phase direction `v = j u` is killed
by `A` and is orthogonal to `b`. -/
theorem isRegular_of_surjective {v b : H} {u : D} (hu : j u = v) (hAu : A u = 0) (hv : v ≠ 0)
    (hsurj : ∀ y, ∃ p : D × ℝ × ℝ, A p.1 + p.2.1 • v + p.2.2 • b = y) :
    IsRegular j A v b := by
  intro y r
  obtain ⟨⟨w, c, s⟩, hp⟩ := hsurj y
  refine ⟨(w + ((r - ⟪v, j w⟫) / ⟪v, v⟫) • u, c, s), ?_, ?_⟩
  · simpa [hAu] using hp
  · rw [map_add, map_smul, hu, inner_add_right, real_inner_smul_right,
      div_mul_cancel₀ _ (inner_self_ne_zero.2 hv)]
    ring

end SymmetricFamilyCount
