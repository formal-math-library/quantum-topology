/-
Schur's lemma for unitary representations on Hilbert spaces.
-/
import Canon.Lemmas.Analysis.WeylSystem.Schur
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Schur's lemma for unitary representations

A bounded map between irreducible unitary representations that commutes with the actions is zero or
a multiple of an equivalence, and a scalar on one irreducible representation.  So in a Hilbert sum
of inequivalent irreducible representations the number of copies of one of them is the dimension
of the space of its intertwiners.

## Main definitions

* `UnitaryRepresentation.IsIrreducible`: no closed invariant subspace but the trivial ones.
* `UnitaryRepresentation.intertwiners`: the bounded maps that commute with two actions.

## Main results

* `UnitaryRepresentation.exists_eq_smul_one`: Schur's lemma for one representation.
* `UnitaryRepresentation.exists_equiv_of_ne_zero`: Schur's lemma for two representations.
* `UnitaryRepresentation.finrank_intertwiners`: the number of copies in a Hilbert sum.
-/

open scoped InnerProductSpace ComplexStarModule

noncomputable section

namespace UnitaryRepresentation

variable {E : Type*} [Group E] {H H' F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {π : E →* (H ≃ₗᵢ[ℂ] H)} {π' : E →* (H' ≃ₗᵢ[ℂ] H')} {σ : E →* (F ≃ₗᵢ[ℂ] F)}

/-- The representation has no closed invariant subspace but zero and the whole space. -/
def IsIrreducible (π : E →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ W : Submodule ℂ H, IsClosed (W : Set H) → (∀ e, ∀ v ∈ W, π e v ∈ W) → W = ⊥ ∨ W = ⊤

/-- The bounded maps that commute with two actions. -/
def intertwiners (π : E →* (H ≃ₗᵢ[ℂ] H)) (π' : E →* (H' ≃ₗᵢ[ℂ] H')) : Submodule ℂ (H →L[ℂ] H') where
  carrier := {x | ∀ e v, x (π e v) = π' e (x v)}
  zero_mem' := fun e _ => (map_zero (π' e)).symm
  add_mem' := fun hx hy e v => by simp only [add_apply, hx e v, hy e v, map_add]
  smul_mem' := fun c x hx e v => by simp only [smul_apply, hx e v, map_smul]

/-- The action of an inverse moves to the other side of the inner product. -/
theorem inner_map_left (π : E →* (H ≃ₗᵢ[ℂ] H)) (e : E) (v w : H) :
    ⟪π e v, w⟫_ℂ = ⟪v, π e⁻¹ w⟫_ℂ := by
  have h : π e (π e⁻¹ w) = w := by
    have := congrArg (fun x : H ≃ₗᵢ[ℂ] H => x w) ((map_mul π e e⁻¹).symm.trans (by
      rw [mul_inv_cancel, map_one]))
    exact this
  conv_lhs => rw [← h]
  exact (π e).inner_map_map v _

/-- Composites of maps that commute with the actions do so. -/
theorem comp_mem_intertwiners {A : H →L[ℂ] H'} {B : H' →L[ℂ] F} (hA : A ∈ intertwiners π π')
    (hB : B ∈ intertwiners π' σ) : B.comp A ∈ intertwiners π σ := fun e v =>
  (congrArg B (hA e v)).trans (hB e _)

variable [CompleteSpace H]

/-- The adjoint of a map that commutes with unitary actions commutes with them. -/
theorem adjoint_mem_intertwiners [CompleteSpace H'] {T : H →L[ℂ] H'} (hT : T ∈ intertwiners π π') :
    ContinuousLinearMap.adjoint T ∈ intertwiners π' π := fun e v => by
  refine ext_inner_right ℂ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_map_left, inner_map_left,
    ContinuousLinearMap.adjoint_inner_left, hT e⁻¹ w]

/-- **Schur's lemma**: a bounded operator that commutes with an irreducible representation is a
scalar. -/
theorem exists_eq_smul_one (hπ : IsIrreducible π) {T : H →L[ℂ] H} (hT : T ∈ intertwiners π π) :
    ∃ c : ℂ, T = c • 1 := by
  let W : E → H →L[ℂ] H := fun e => (π e).toContinuousLinearEquiv.toContinuousLinearMap
  have hW : WeylSystem.Irreducible W := hπ
  have hc : ∀ {A : H →L[ℂ] H}, A ∈ intertwiners π π → ∀ e, Commute A (W e) := fun hA e =>
    ContinuousLinearMap.ext fun v => hA e v
  have hs : star T ∈ intertwiners π π := adjoint_mem_intertwiners hT
  have hre : ((ℜ T : H →L[ℂ] H)) ∈ intertwiners π π := by
    rw [realPart_apply_coe]
    exact Submodule.smul_of_tower_mem _ _ (add_mem hT hs)
  have him : ((ℑ T : H →L[ℂ] H)) ∈ intertwiners π π := by
    rw [imaginaryPart_apply_coe]
    exact Submodule.smul_mem _ _ (Submodule.smul_of_tower_mem _ _ (sub_mem hT hs))
  obtain ⟨r, hr⟩ := WeylSystem.exists_eq_smul_one_of_isSelfAdjoint hW (ℜ T).2 (hc hre)
  obtain ⟨s, hs⟩ := WeylSystem.exists_eq_smul_one_of_isSelfAdjoint hW (ℑ T).2 (hc him)
  refine ⟨(r : ℂ) + Complex.I * s, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T]
  rw [hr, hs, smul_smul, add_smul]

/-- **Schur's lemma** for two irreducible representations: where there is a nonzero bounded map that
commutes with the actions, they are unitarily equivalent. -/
theorem exists_equiv_of_ne_zero [CompleteSpace H'] (hπ : IsIrreducible π) (hπ' : IsIrreducible π')
    {T : H →L[ℂ] H'} (hT : T ∈ intertwiners π π') (h0 : T ≠ 0) :
    ∃ U : H ≃ₗᵢ[ℂ] H', ∀ e v, U (π e v) = π' e (U v) := by
  have hT' := adjoint_mem_intertwiners hT
  obtain ⟨c, hc⟩ := exists_eq_smul_one hπ (comp_mem_intertwiners hT hT')
  obtain ⟨c', hc'⟩ := exists_eq_smul_one hπ' (comp_mem_intertwiners hT' hT)
  have hc1 : ∀ v, ContinuousLinearMap.adjoint T (T v) = c • v := fun v => DFunLike.congr_fun hc v
  have hc2 : ∀ w, T (ContinuousLinearMap.adjoint T w) = c' • w := fun w => DFunLike.congr_fun hc' w
  have hn : ∀ v, ‖T v‖ ^ 2 = c.re * ‖v‖ ^ 2 := fun v => by
    have h := ContinuousLinearMap.adjoint_inner_right T v (T v)
    rw [hc1, inner_smul_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    have h' := congrArg Complex.re h
    simpa [← Complex.ofReal_pow] using h'.symm
  obtain ⟨v₀, hv₀⟩ : ∃ v, T v ≠ 0 := by
    by_contra! h
    exact h0 (ContinuousLinearMap.ext h)
  have hre : 0 < c.re := by
    have h1 : 0 < ‖T v₀‖ ^ 2 := by positivity
    rw [hn] at h1
    exact pos_of_mul_pos_left h1 (by positivity)
  have hcc : c' = c := smul_left_injective ℂ hv₀ (by
    show c' • T v₀ = c • T v₀
    rw [← hc2, hc1, map_smul])
  have hcne : c ≠ 0 := fun h => hre.ne' (by rw [h, Complex.zero_re])
  let r : ℝ := (Real.sqrt c.re)⁻¹
  have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hre)
  have hnorm : ∀ v, ‖((r : ℂ) • T) v‖ = ‖v‖ := fun v => by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [smul_apply, norm_smul, mul_pow, hn, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hre.le, inv_mul_cancel_left₀ hre.ne']
  let U : H ≃ₗᵢ[ℂ] H' := LinearIsometryEquiv.ofSurjective
    ⟨((r : ℂ) • T).toLinearMap, hnorm⟩ fun w =>
      ⟨(r : ℂ)⁻¹ • c⁻¹ • ContinuousLinearMap.adjoint T w, by
        show (r : ℂ) • T ((r : ℂ)⁻¹ • c⁻¹ • ContinuousLinearMap.adjoint T w) = w
        rw [map_smul, map_smul, hc2, hcc, inv_smul_smul₀ hcne,
          smul_inv_smul₀ (Complex.ofReal_ne_zero.2 hr.ne')]⟩
  refine ⟨U, fun e v => ?_⟩
  show (r : ℂ) • T (π e v) = π' e ((r : ℂ) • T v)
  rw [hT e v, map_smul]

section HilbertSum

variable {E : Type*} [Group E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {σ : E →* (F ≃ₗᵢ[ℂ] F)}

/-- A vector of a Hilbert sum which is orthogonal to all summands is zero. -/
theorem eq_zero_of_forall_inner_eq_zero {ι : Type*} {L : ι → Type*} [∀ k, NormedAddCommGroup (L k)]
    [∀ k, InnerProductSpace ℂ (L k)] {V : ∀ k, L k →ₗᵢ[ℂ] F} (hV : IsHilbertSum ℂ L V) {x : F}
    (h : ∀ k v, ⟪x, V k v⟫_ℂ = 0) : x = 0 := by
  obtain ⟨f, hf⟩ := hV.surjective_isometry x
  have hs := (innerSL ℂ x).hasSum (hV.OrthogonalFamily.hasSum_linearIsometry f)
  have h0 : ⟪x, x⟫_ℂ = 0 := by
    rw [hf] at hs
    refine hs.unique ?_
    simp [h]
  exact inner_self_eq_zero.1 h0

variable {κ : Type*} {L : κ → Type*} [∀ k, NormedAddCommGroup (L k)] [∀ k, InnerProductSpace ℂ (L k)]
  [∀ k, CompleteSpace (L k)] {ρ : ∀ k, E →* (L k ≃ₗᵢ[ℂ] L k)}

/-- **In a Hilbert sum of copies of inequivalent irreducible representations the number of copies of
one of them is the dimension of the space of its intertwiners.** -/
theorem finrank_intertwiners {N : κ → ℕ} {V : ∀ q : (Σ k, Fin (N k)), L q.1 →ₗᵢ[ℂ] F}
    (hV : IsHilbertSum ℂ (fun q : Σ k, Fin (N k) => L q.1) V)
    (hσ : ∀ q e v, V q (ρ q.1 e v) = σ e (V q v)) (hρ : ∀ k, IsIrreducible (ρ k))
    (hne : ∀ k l, (∃ U : L k ≃ₗᵢ[ℂ] L l, ∀ e v, U (ρ k e v) = ρ l e (U v)) → k = l)
    (k : κ) [Nontrivial (L k)] : FiniteDimensional ℂ (intertwiners (ρ k) σ) ∧
      Module.finrank ℂ (intertwiners (ρ k) σ) = N k := by
  have hmem : ∀ q : (Σ k, Fin (N k)), (V q).toContinuousLinearMap ∈ intertwiners (ρ q.1) σ :=
    fun q => hσ q
  let B : Fin (N k) → intertwiners (ρ k) σ := fun a => ⟨_, hmem ⟨k, a⟩⟩
  have hB : ∀ a v, (B a : L k →L[ℂ] F) v = V ⟨k, a⟩ v := fun _ _ => rfl
  let Φ := Fintype.linearCombination ℂ B
  have hΦ : ∀ c v, (Φ c : L k →L[ℂ] F) v = ∑ a, c a • V ⟨k, a⟩ v := fun c v => by
    simp only [Φ, Fintype.linearCombination_apply, Submodule.coe_sum, Submodule.coe_smul,
      sum_apply, smul_apply, hB]
  have hinner : ∀ c v a w, ⟪(Φ c : L k →L[ℂ] F) v, V ⟨k, a⟩ w⟫_ℂ = ⟪c a • v, w⟫_ℂ := by
    intro c v a w
    rw [hΦ, sum_inner, Finset.sum_eq_single a, inner_smul_left, inner_smul_left]
    · rw [(V ⟨k, a⟩).inner_map_map]
    · intro b _ hb
      rw [inner_smul_left, hV.OrthogonalFamily (by simpa using hb), mul_zero]
    · exact fun h => absurd (Finset.mem_univ a) h
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun c hc => funext fun a => ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : L k)
    have h := hinner c v a (c a • v)
    rw [hc] at h
    have h' : c a • v = 0 := inner_self_eq_zero.1 (h.symm.trans (by simp))
    exact (smul_eq_zero.1 h').resolve_right hv
  have hsurj : Function.Surjective Φ := by
    rintro ⟨T, hT⟩
    have hA : ∀ q : (Σ k, Fin (N k)),
        (ContinuousLinearMap.adjoint (V q).toContinuousLinearMap).comp T ∈
          intertwiners (ρ k) (ρ q.1) := fun q =>
      comp_mem_intertwiners hT (adjoint_mem_intertwiners (hmem q))
    choose c hc using fun a : Fin (N k) => exists_eq_smul_one (hρ k) (hA ⟨k, a⟩)
    refine ⟨c, Subtype.ext (ContinuousLinearMap.ext fun v => ?_)⟩
    refine sub_eq_zero.1 (eq_zero_of_forall_inner_eq_zero hV fun q w => ?_)
    rw [inner_sub_left, sub_eq_zero]
    have hTq : ⟪T v, V q w⟫_ℂ =
        ⟪(ContinuousLinearMap.adjoint (V q).toContinuousLinearMap).comp T v, w⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left (V q).toContinuousLinearMap w (T v)).symm
    refine Eq.trans ?_ hTq.symm
    obtain ⟨l, a⟩ := q
    by_cases hl : l = k
    · subst hl
      rw [hinner, hc]
      rfl
    · have h0 : (ContinuousLinearMap.adjoint (V ⟨l, a⟩).toContinuousLinearMap).comp T = 0 := by
        by_contra hne0
        exact hl (hne k l (exists_equiv_of_ne_zero (hρ k) (hρ l) (hA ⟨l, a⟩) hne0)).symm
      rw [h0, hΦ, sum_inner]
      simp only [zero_apply, inner_zero_left]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [inner_smul_left, hV.OrthogonalFamily (by simpa using fun h => absurd h.symm hl), mul_zero]
  let e := LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩
  exact ⟨Module.Finite.equiv e, by rw [← e.finrank_eq]; simp⟩

end HilbertSum

end UnitaryRepresentation

end
