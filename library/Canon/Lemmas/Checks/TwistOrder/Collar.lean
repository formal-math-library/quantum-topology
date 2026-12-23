/-
A square-root double has a bicollar whose fibres over a given region are vertical.
-/
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation

/-!
# Bicollars of square-root doubles

The double of the region `0 ≤ f` of a manifold `M` is the hypersurface `t ^ 2 = f p` of `M × ℝ`.
Let `Θ` be the flow of a field along which `f` does not fall, and which raises `f` at its zeros.
Then `((p, t), s) ↦ (Θ (-s) p, exp s * t)` is an injective immersion of the double times the line
in `M × ℝ`.  Over the points which the flow fixes, its fibres are vertical.

## Main results

* `Checks.TwistOrder.exists_field_nonneg`: the field.
* `Checks.TwistOrder.exists_bicollar`: the bicollar.
-/

open scoped Manifold ContDiff Topology
open Manifold Set Function Module

noncomputable section

namespace Checks.TwistOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {f : M → ℝ} (h : RegularZero n f)
include h

/-- Away from a closed set `K` without zeros of `f` there is a field of compact support along which
`f` does not fall, and which raises `f` at unit speed at its zeros. -/
theorem exists_field_nonneg (hc : IsCompact {p | f p = 0}) {K : Set M} (hK : IsClosed K)
    (hK0 : ∀ p ∈ K, f p ≠ 0) :
    ∃ (Y : (p : M) → TangentSpace (𝓡 n) p) (C : Set M), IsCompact C ∧
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle (𝓡 n) M)) ∧
      (∀ p, p ∉ C → Y p = 0) ∧ Disjoint C K ∧
      (∀ p, (0 : ℝ) ≤ mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (Y p)) ∧
      ∀ p, f p = 0 → mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (Y p) = (1 : ℝ) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (𝓡 n)
  obtain ⟨Y₁, hY₁, h1⟩ := exists_field_mfderiv_eq_one h.contMDiff
    (isClosed_eq h.contMDiff.continuous continuous_const : IsClosed {p | f p = 0}) fun p hp h0 =>
      h.mvfderiv_ne_zero p hp (by rw [mvfderiv, h0]; rfl)
  set u : M → ℝ := fun p => mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (Y₁ p) with hu
  have hus : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u := contMDiffOn_univ.1
    (contMDiffOn_mfderiv_apply_field h.contMDiff hY₁.contMDiffOn)
  obtain ⟨W, hW, hZW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hc
    ((isOpen_lt continuous_const hus.continuous).inter hK.isOpen_compl :
      IsOpen ({p | 0 < u p} ∩ Kᶜ)) fun p hp =>
        ⟨show (0 : ℝ) < u p from lt_of_lt_of_eq (one_pos (α := ℝ)) (h1 p hp).symm,
          fun hpK => hK0 p hpK hp⟩
  obtain ⟨χ, hχ, hχr, hχs, hχ1⟩ := exists_contMDiff_support_eq_eq_one_iff (𝓡 n) (n := ⊤) hW
    (isClosed_eq h.contMDiff.continuous continuous_const : IsClosed {p | f p = 0}) hZW
  have hχ0 : ∀ p, p ∉ W → χ p = 0 := fun p hp => by
    rw [← hχs] at hp
    exact notMem_support.1 hp
  have hY0 : ∀ p, p ∉ W → χ p • Y₁ p = 0 := fun p hp => by rw [hχ0 p hp, zero_smul]
  have hd : ∀ p, mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f p (χ p • Y₁ p) = χ p * u p := fun p => map_smul _ _ _
  refine ⟨fun p => χ p • Y₁ p, closure W, hWc, hχ.smul_section hY₁,
    fun p hp => hY0 p fun hpW => hp (subset_closure hpW),
    disjoint_left.2 fun p hp => (hWV hp).2,
    fun p => le_of_le_of_eq ?_ (hd p).symm, fun p hp => (hd p).trans ?_⟩
  · by_cases hp : p ∈ W
    · exact mul_nonneg (hχr (mem_range_self p)).1 (hWV (subset_closure hp)).1.le
    · rw [hχ0 p hp, zero_mul]
  · rw [(hχ1 p).1 hp, one_mul]
    exact h1 p hp

/-- **A bicollar of the double** with vertical fibres over `K`. -/
theorem exists_bicollar (hc : IsCompact {p | f p = 0}) {K : Set M} (hK : IsClosed K)
    (hK0 : ∀ p ∈ K, f p ≠ 0) :
    ∃ Ψ : h.Double × ℝ → M × ℝ,
      IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ Ψ ∧ Injective Ψ ∧
      ∀ y s, h.proj y ∈ K → Ψ (y, s) = (h.proj y, Real.exp s * h.height y) := by
  obtain ⟨Y, C, hC, hY, hYC, hCK, hYn, hY1⟩ := exists_field_nonneg h hc hK hK0
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, hΘout, -, -⟩ :=
    exists_contMDiff_flow hY hC (fun _ _ => BoundarylessManifold.isInteriorPoint) hYC
  have hder : ∀ p t, HasDerivAt (fun t => f (Θ t p))
      (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f (Θ t p) (Y (Θ t p))) t := fun p t =>
    hasDerivAt_comp_of_hasMFDerivAt ((h.contMDiff _).mdifferentiableAt (by simp)) (hΘc p t)
  have hmono : ∀ p, Monotone fun t => f (Θ t p) := fun p =>
    monotone_of_deriv_nonneg (fun t => (hder p t).differentiableAt) fun t => by
      rw [(hder p t).deriv]
      exact hYn _
  -- the levels at the zeros rise strictly
  have hzero : ∀ p, f p = 0 → ∀ u, 0 ≤ u → f (Θ (-u) p) = 0 → u = 0 := fun p hp u hu hfu => by
    by_contra hne
    have hlt : -u < 0 := neg_neg_iff_pos.2 (lt_of_le_of_ne hu (Ne.symm hne))
    have hg0 : f (Θ 0 p) = 0 := by rw [hΘ0, hp]
    have hcst : ∀ t ∈ Icc (-u) 0, f (Θ t p) = 0 := fun t ht =>
      le_antisymm (hg0 ▸ hmono p ht.2) (hfu ▸ hmono p ht.1)
    have h1 : HasDerivWithinAt (fun t => f (Θ t p)) 1 (Icc (-u) 0) 0 := by
      have h2 := (hder p 0).hasDerivWithinAt (s := Icc (-u) 0)
      rwa [hY1 _ hg0] at h2
    have h2 : HasDerivWithinAt (fun t => f (Θ t p)) 0 (Icc (-u) 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Icc (-u) 0) (0 : ℝ)).congr hcst hg0
    exact one_ne_zero ((uniqueDiffOn_Icc hlt 0 (right_mem_Icc.2 hlt.le)).eq_deriv _ h1 h2)
  have hΘs : ∀ s, ContMDiff (𝓡 n) (𝓡 n) ∞ (Θ s) := fun s =>
    hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  let Λ : ℝ → (M × ℝ) ≃ₘ⟮(𝓡 n).prod 𝓘(ℝ, ℝ), (𝓡 n).prod 𝓘(ℝ, ℝ)⟯ (M × ℝ) := fun s =>
    { toFun := fun q => (Θ (-s) q.1, Real.exp s * q.2)
      invFun := fun q => (Θ s q.1, Real.exp (-s) * q.2)
      left_inv := fun q => Prod.ext (by
          show Θ s (Θ (-s) q.1) = q.1
          rw [← hΘadd, add_neg_cancel, hΘ0]) (by
          show Real.exp (-s) * (Real.exp s * q.2) = q.2
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul])
      right_inv := fun q => Prod.ext (by
          show Θ (-s) (Θ s q.1) = q.1
          rw [← hΘadd, neg_add_cancel, hΘ0]) (by
          show Real.exp s * (Real.exp (-s) * q.2) = q.2
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul])
      contMDiff_toFun := ((hΘs _).comp contMDiff_fst).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd)
      contMDiff_invFun := ((hΘs _).comp contMDiff_fst).prodMk
        ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_snd) }
  let Ψ : h.Double × ℝ → M × ℝ := fun q => (Θ (-q.2) (h.proj q.1), Real.exp q.2 * h.height q.1)
  have hΨ : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ Ψ :=
    (hΘ.comp ((contDiff_neg.contMDiff.comp contMDiff_snd).prodMk
      (h.contMDiff_proj.comp contMDiff_fst))).prodMk
      ((Real.contDiff_exp.contMDiff.comp contMDiff_snd).mul (h.contMDiff_height.comp contMDiff_fst))
  refine ⟨Ψ, fun ⟨y, s⟩ => ?_, ?_, fun y s hy => ?_⟩
  · -- the map near the fibre over `0`, moved by the flow
    have h0 : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ Ψ (y, 0) := by
      refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun q => hΨ q) ?_
      let N : EuclideanSpace ℝ (Fin n) × ℝ := (-Y (h.proj y), h.height y)
      let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
        mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) h.incl y
      have hx : (fun z => Ψ (z, 0)) = h.incl := funext fun z => Prod.ext
        (by show Θ (-0) (h.proj z) = h.proj z; rw [neg_zero, hΘ0])
        (by show Real.exp 0 * h.height z = h.height z; rw [Real.exp_zero, one_mul])
      have hYe : (Y (Θ (-0) (h.proj y)) : EuclideanSpace ℝ (Fin n)) = Y (h.proj y) := by
        rw [neg_zero, hΘ0]
      have e1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 n) (fun s => Θ (-s) (h.proj y)) 0
          (((1 : ℝ →L[ℝ] ℝ).smulRight (Y (h.proj y) : EuclideanSpace ℝ (Fin n))).comp
            (ContinuousLinearMap.toSpanSingleton ℝ (-1 : ℝ))) := by
        rw [← hYe]
        exact HasMFDerivAt.comp (0 : ℝ) (hΘc (h.proj y) (-0))
          (hasDerivAt_neg (0 : ℝ)).hasFDerivAt.hasMFDerivAt
      have e2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => Real.exp s * h.height y) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight (h.height y)) := by
        have e3 := (Real.hasDerivAt_exp 0).mul_const (h.height y)
        rw [Real.exp_zero, one_mul] at e3
        exact e3.hasFDerivAt.hasMFDerivAt
      have hy : HasMFDerivAt 𝓘(ℝ, ℝ) ((𝓡 n).prod 𝓘(ℝ, ℝ)) (fun s => Ψ (y, s)) 0 _ := e1.prodMk e2
      let w : ℝ → EuclideanSpace ℝ (Fin n) × ℝ := fun σ =>
        ((σ * -1 : ℝ) • (Y (h.proj y) : EuclideanSpace ℝ (Fin n)), σ • h.height y)
      have hN : ∀ σ : ℝ, w σ = σ • N := fun σ => Prod.ext (by
        show (σ * -1 : ℝ) • (Y (h.proj y) : EuclideanSpace ℝ (Fin n)) =
          σ • (-Y (h.proj y) : EuclideanSpace ℝ (Fin n))
        rw [mul_neg_one, neg_smul, smul_neg]) rfl
      have hd : (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) Ψ (y, 0) :
          EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ) =
            normalExtension ι N := by
        refine ContinuousLinearMap.ext fun v => ?_
        refine (mfderiv_prod_eq_add_apply ((hΨ (y, 0)).mdifferentiableAt (by simp))).trans ?_
        rw [hy.mfderiv]
        refine Eq.trans ?_ (congrArg (ι v.1 + ·) (hN v.2))
        exact congrArg (fun g : h.Double → M × ℝ => (show EuclideanSpace ℝ (Fin n) × ℝ from
          mfderiv (𝓡 n) ((𝓡 n).prod 𝓘(ℝ, ℝ)) g y v.1) + w v.2) hx
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin n) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ =>
        Bijective L) hd).mpr (bijective_normalExtension (ι := ι)
        (φ := mvfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (squareRootFun f 0) (h.incl y))
        (h.injective_mfderiv_incl y) (h.mvfderiv_squareRootFun_incl y) (by simp) (ne_of_gt ?_))
      refine lt_of_lt_of_eq ?_ (h.mfderiv_squareRootFun (h.incl y) N).symm
      show (0 : ℝ) < 2 * h.height y * h.height y - mvfderiv (𝓡 n) f (h.proj y) (-Y (h.proj y))
      have hYp : (0 : ℝ) ≤ mvfderiv (𝓡 n) f (h.proj y) (Y (h.proj y)) := hYn (h.proj y)
      rw [map_neg, sub_neg_eq_add, mul_assoc]
      rcases eq_or_ne (h.height y) 0 with ht | ht
      · have h1 : mvfderiv (𝓡 n) f (h.proj y) (Y (h.proj y)) = 1 :=
          hY1 (h.proj y) (by rw [← h.height_sq, ht, zero_pow two_ne_zero])
        rw [h1, ht]
        norm_num
      · exact add_pos_of_pos_of_nonneg (mul_pos two_pos (mul_self_pos.2 ht)) hYp
    have h1 := IsLocalDiffeomorphAt.prodMap
      ((Diffeomorph.refl (𝓡 n) h.Double ∞).isLocalDiffeomorph y) (isLocalDiffeomorph_sub_const s s)
    have h2 : IsLocalDiffeomorphAt ((𝓡 n).prod 𝓘(ℝ, ℝ)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ Ψ
        (Prod.map (Diffeomorph.refl (𝓡 n) h.Double ∞) (fun b : ℝ => b - s) (y, s)) := by
      rw [Prod.map_apply, sub_self]
      exact h0
    have h3 := IsLocalDiffeomorphAt.comp ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ)
      (IsLocalDiffeomorphAt.comp ((𝓡 n).prod 𝓘(ℝ, ℝ)) (M × ℝ) h1 h2) ((Λ s).isLocalDiffeomorph _)
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq h3 (Filter.Eventually.of_forall fun q => ?_)
    refine Prod.ext ?_ ?_
    · show Θ (-s) (Θ (-(q.2 - s)) (h.proj q.1)) = Θ (-q.2) (h.proj q.1)
      rw [← hΘadd, neg_sub, neg_add_eq_sub, sub_sub_cancel_left]
    · show Real.exp s * (Real.exp (q.2 - s) * h.height q.1) = Real.exp q.2 * h.height q.1
      rw [← mul_assoc, ← Real.exp_add, add_sub_cancel]
  · -- injectivity
    have key : ∀ y y' s s', s' ≤ s → Ψ (y, s) = Ψ (y', s') → (y, s) = (y', s') := by
      intro y y' s s' hs he
      obtain ⟨he₁, he₂⟩ := Prod.ext_iff.1 he
      replace he₁ : Θ (-s) (h.proj y) = Θ (-s') (h.proj y') := he₁
      replace he₂ : Real.exp s * h.height y = Real.exp s' * h.height y' := he₂
      have hp : h.proj y' = Θ (-(s - s')) (h.proj y) := by
        rw [show -(s - s') = s' + -s by ring, hΘadd, he₁, ← hΘadd, add_neg_cancel, hΘ0]
      have ht : h.height y' = Real.exp (s - s') * h.height y := by
        rw [sub_eq_add_neg, add_comm, Real.exp_add, mul_assoc, he₂, ← mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, one_mul]
      have hu : s - s' = 0 := by
        by_cases h0 : h.height y = 0
        · refine hzero (h.proj y) ?_ _ (sub_nonneg.2 hs) ?_
          · rw [← h.height_sq, h0, zero_pow two_ne_zero]
          · rw [← hp, ← h.height_sq, ht, h0, mul_zero, zero_pow two_ne_zero]
        · have hle : h.height y' ^ 2 ≤ h.height y ^ 2 := by
            rw [h.height_sq, h.height_sq, hp]
            have := hmono (h.proj y) (show -(s - s') ≤ 0 by linarith)
            simpa only [hΘ0] using this
          rw [ht, mul_pow, mul_le_iff_le_one_left (sq_pos_of_ne_zero h0)] at hle
          have h1 : Real.exp (s - s') ≤ 1 := (sq_le_one_iff₀ (Real.exp_pos _).le).1 hle
          exact le_antisymm (Real.exp_le_one_iff.1 h1) (sub_nonneg.2 hs)
      have hss : s = s' := sub_eq_zero.1 hu
      rw [hu, neg_zero, hΘ0] at hp
      rw [hu, Real.exp_zero, one_mul] at ht
      rw [hss, h.ext_double hp ht]
    rintro ⟨y, s⟩ ⟨y', s'⟩ he
    rcases le_total s' s with hs | hs
    · exact key _ _ _ _ hs he
    · exact (key _ _ _ _ hs he.symm).symm
  · show (Θ (-s) (h.proj y), _) = _
    rw [hΘout _ _ (disjoint_right.1 hCK hy)]

end Checks.TwistOrder
