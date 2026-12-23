import Canon.Lemmas.DiscEmbedding.Plumbing.Fibres
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Straightening two sheets at a transverse crossing

Two local diffeomorphisms of `ℂ × ℂ` into a four-dimensional space, inducing the same orientation,
whose cores meet transversely at one point can be changed along their fibres so that they agree
after exchanging the factors and conjugating both or neither, according to the sign of the
crossing. The changes of fibres extend with compact support over the base.
-/

open Set Filter Function Metric
open scoped ContDiff Topology

noncomputable section

namespace DiscEmbedding.Plumbing

/-- The determinant of the exchange of the two factors of `ℂ × ℂ` is one. -/
theorem det_swap :
    LinearMap.det ((LinearMap.snd ℝ ℂ ℂ).prod (LinearMap.fst ℝ ℂ ℂ)) = 1 := by
  set b := Complex.basisOneI.prod Complex.basisOneI
  rw [← LinearMap.det_toMatrix b,
    ← Matrix.det_reindex_self (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4)]
  simp [b, Matrix.det_succ_row_zero, Fin.sum_univ_succ, LinearMap.toMatrix_apply,
    finSumFinEquiv, Fin.addCases, Matrix.submatrix, Fin.succAbove]

/-- The determinant of a map of `ℂ × ℂ` which fixes the first factor pointwise is that of the
induced map of the second. -/
theorem det_of_fixed_fst (f : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) (hf : ∀ a : ℂ, f (a, 0) = (a, 0)) :
    LinearMap.det f = LinearMap.det ((LinearMap.snd ℝ ℂ ℂ).comp (f.comp (LinearMap.inr ℝ ℂ ℂ))) := by
  set b := Complex.basisOneI
  set N := (LinearMap.snd ℝ ℂ ℂ).comp (f.comp (LinearMap.inr ℝ ℂ ℂ))
  set L := (LinearMap.fst ℝ ℂ ℂ).comp (f.comp (LinearMap.inr ℝ ℂ ℂ))
  rw [← LinearMap.det_toMatrix (b.prod b), ← LinearMap.det_toMatrix b]
  have : LinearMap.toMatrix (b.prod b) (b.prod b) f =
      Matrix.fromBlocks 1 (LinearMap.toMatrix b b L) 0 (LinearMap.toMatrix b b N) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, N, L, hf, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- For an invertible `C` of `ℂ × ℂ` the block of `C⁻¹` under the first factor has determinant
`det N / det C`, where `N` is that of `C`. -/
theorem det_lower_blocks (C : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ) :
    LinearMap.det (C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) * LinearMap.det ((LinearMap.snd ℝ ℂ ℂ).comp
        ((C.symm : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ))) =
      LinearMap.det ((LinearMap.snd ℝ ℂ ℂ).comp
        ((C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ))) := by
  set T : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ := (LinearMap.inl ℝ ℂ ℂ).coprod
    ((C.symm : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ))
  set U : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ :=
    ((C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp T).comp ((LinearMap.snd ℝ ℂ ℂ).prod (LinearMap.fst ℝ ℂ ℂ))
  have hU : ∀ a : ℂ, U (a, 0) = (a, 0) := fun a => by simp [U, T]
  have h := det_of_fixed_fst U hU
  have hT := det_of_fixed_fst T fun a => by simp [T]
  have e1 : (LinearMap.snd ℝ ℂ ℂ).comp (T.comp (LinearMap.inr ℝ ℂ ℂ)) = (LinearMap.snd ℝ ℂ ℂ).comp
      ((C.symm : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ)) := by
    apply LinearMap.ext; intro a; simp [T]
  have e2 : (LinearMap.snd ℝ ℂ ℂ).comp (U.comp (LinearMap.inr ℝ ℂ ℂ)) = (LinearMap.snd ℝ ℂ ℂ).comp
      ((C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ)) := by
    apply LinearMap.ext; intro a; simp [U, T]
  rw [e2, LinearMap.det_comp, det_swap, mul_one, LinearMap.det_comp, hT, e1] at h
  exact h

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One of the two changes of fibres: for a local diffeomorphism `g` and a sheet `k` through the
same point transverse to its core, the map `(u, v) ↦ g⁻¹ (g (u, 0) + k (R v) - g 0)`, extended
over a ball of any radius. -/
theorem exists_fibreChange {g : ℂ × ℂ → W} {k : ℂ → W} {U : Set (ℂ × ℂ)} {V : Set ℂ}
    (hU : IsOpen U) (h0U : (0 : ℂ × ℂ) ∈ U) (hg : ContDiffOn ℝ ∞ g U)
    (e : (ℂ × ℂ) ≃L[ℝ] W) (he : HasFDerivAt g (e : ℂ × ℂ →L[ℝ] W) 0)
    (hV : IsOpen V) (h0V : (0 : ℂ) ∈ V) (hk : ContDiffOn ℝ ∞ k V) (heq : k 0 = g 0)
    (R : ℂ ≃ₗᵢ[ℝ] ℂ) (hdet : 0 < LinearMap.det ((LinearMap.snd ℝ ℂ ℂ).comp
      (((e.symm : W →L[ℝ] ℂ × ℂ).comp (fderiv ℝ k 0) : ℂ →L[ℝ] ℂ × ℂ) : ℂ →ₗ[ℝ] ℂ × ℂ)) *
      LinearMap.det (R.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)) {r : ℝ} (hr : 0 < r) :
    ∃ Ψ : ℂ × ℂ → ℂ × ℂ, ContDiff ℝ ∞ Ψ ∧
      (∀ x : ℂ, Ψ (x, 0) = (x, 0)) ∧ (∀ x : ℂ, Bijective (fderiv ℝ Ψ (x, 0))) ∧
      (∀ p, r ≤ ‖p.1‖ → Ψ p = p) ∧
      ∀ᶠ p in 𝓝 0, g (Ψ p) = g (p.1, 0) + k (R p.2) - g 0 := by
  have hg0 : ContDiffAt ℝ ∞ g 0 := hg.contDiffAt (hU.mem_nhds h0U)
  set h := hg0.toOpenPartialHomeomorph g he (by simp)
  have hcoe : ∀ x, h x = g x := fun x => rfl
  have h0s : (0 : ℂ × ℂ) ∈ h.source := hg0.mem_toOpenPartialHomeomorph_source he (by simp)
  have h0t : g 0 ∈ h.target := hcoe 0 ▸ h.map_source h0s
  have hli : h.symm (g 0) = 0 := by rw [← hcoe 0, h.left_inv h0s]
  set Good : Set (ℂ × ℂ) := U ∩ fderiv ℝ g ⁻¹' range ((↑) : ((ℂ × ℂ) ≃L[ℝ] W) → _)
  have hGood : IsOpen Good := (hg.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage
    hU ContinuousLinearEquiv.isOpen
  set T : Set W := h.target ∩ h.symm ⁻¹' Good
  have hT : IsOpen T := h.isOpen_inter_preimage_symm hGood
  have h0T : g 0 ∈ T := ⟨h0t, by rw [mem_preimage, hli]; exact ⟨h0U, e, he.fderiv.symm⟩⟩
  have hsymm : ContDiffOn ℝ ∞ h.symm T := fun y hy => by
    obtain ⟨hyU, ey, hey⟩ := hy.2
    have hg' : ContDiffAt ℝ ∞ g (h.symm y) := hg.contDiffAt (hU.mem_nhds hyU)
    exact (h.contDiffAt_symm hy.1 (hey ▸ (hg'.differentiableAt (by simp)).hasFDerivAt)
      hg').contDiffWithinAt
  have hsymmd : HasFDerivAt h.symm (e.symm : W →L[ℝ] ℂ × ℂ) (g 0) :=
    h.hasFDerivAt_symm h0t (by rw [hli]; exact he)
  set kd := fderiv ℝ k 0
  have hkd : HasFDerivAt k kd 0 :=
    ((hk.contDiffAt (hV.mem_nhds h0V)).differentiableAt (by simp)).hasFDerivAt
  set Rl : ℂ →L[ℝ] ℂ := R.toContinuousLinearEquiv.toContinuousLinearMap
  set A : ℂ × ℂ → W := fun p => g (p.1, 0) + k (R p.2) - g 0
  set D : Set (ℂ × ℂ) :=
    (fun p : ℂ × ℂ => (p.1, (0 : ℂ))) ⁻¹' (U ∩ h.source) ∩ (fun p => R p.2) ⁻¹' V
  have hfz : Continuous fun p : ℂ × ℂ => (p.1, (0 : ℂ)) := continuous_fst.prodMk continuous_const
  have hD : IsOpen D :=
    ((hU.inter h.open_source).preimage hfz).inter (hV.preimage (R.continuous.comp continuous_snd))
  have hA : ContDiffOn ℝ ∞ A D :=
    ((hg.comp (contDiff_fst.prodMk contDiff_const).contDiffOn fun p hp => hp.1.1).add
      (hk.comp (Rl.contDiff.comp contDiff_snd).contDiffOn fun p hp => hp.2)).sub contDiffOn_const
  have hA0 : A 0 = g 0 := by simp [A, heq]; rfl
  set O : Set (ℂ × ℂ) := D ∩ A ⁻¹' T
  have hO : IsOpen O := hA.continuousOn.isOpen_inter_preimage hD hT
  have h0D : (0 : ℂ × ℂ) ∈ D := by
    refine ⟨⟨h0U, h0s⟩, ?_⟩
    show R (0 : ℂ) ∈ V
    rwa [map_zero]
  have h0O : (0 : ℂ × ℂ) ∈ O := ⟨h0D, by rwa [mem_preimage, hA0]⟩
  have hAd : HasFDerivAt A ((e : ℂ × ℂ →L[ℝ] W).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod 0)
      + (kd.comp Rl).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
    have h₁ : HasFDerivAt (fun p : ℂ × ℂ => g (p.1, 0))
        ((e : ℂ × ℂ →L[ℝ] W).comp ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod 0)) 0 :=
      he.comp (0 : ℂ × ℂ) (f := fun p : ℂ × ℂ => (p.1, (0 : ℂ)))
        (hasFDerivAt_fst.prodMk (hasFDerivAt_const 0 0))
    have h₂ : HasFDerivAt (fun p : ℂ × ℂ => k (R p.2))
        ((kd.comp Rl).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) 0 := by
      rw [ContinuousLinearMap.comp_assoc]
      refine HasFDerivAt.comp (0 : ℂ × ℂ) ?_ (Rl.hasFDerivAt.comp (0 : ℂ × ℂ) hasFDerivAt_snd)
      simpa using hkd
    exact (h₁.add h₂).sub_const _
  have hψd : HasFDerivAt (h.symm ∘ A) _ 0 :=
    (show HasFDerivAt h.symm _ (A 0) from hA0.symm ▸ hsymmd).comp 0 hAd
  obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_extension (ψ := h.symm ∘ A) hO h0O
    (hsymm.comp (hA.mono inter_subset_left) fun p hp => hp.2)
    (fun x hx => by
      show h.symm (A (x, 0)) = (x, 0)
      have : A (x, 0) = h (x, 0) := by simp [A, hcoe, heq]
      rw [this, h.left_inv hx.1.1.2])
    (by
      rw [← LinearMap.det_comp] at hdet
      refine lt_of_lt_of_eq hdet (congrArg _ (LinearMap.ext fun w => ?_))
      simp [hψd.fderiv, Rl, kd]) hr
  refine ⟨Ψ, h1, h2, h3, h4, ?_⟩
  filter_upwards [h5, hO.mem_nhds h0O] with p hp hpO
  rw [hp]
  show g (h.symm (A p)) = A p
  rw [← hcoe, h.right_inv hpO.2.1]

/-- **Straightening.** Two local diffeomorphisms with transverse cores, one carried to the other
with positive determinant, agree after changes of fibres over balls of any radius, up to
exchanging the factors and conjugating both or neither. -/
theorem exists_straightening {g₁ g₂ : ℂ × ℂ → W} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (h0U : (0 : ℂ × ℂ) ∈ U) (hg₁ : ContDiffOn ℝ ∞ g₁ U) (hg₂ : ContDiffOn ℝ ∞ g₂ U)
    (e₁ e₂ : (ℂ × ℂ) ≃L[ℝ] W) (he₁ : HasFDerivAt g₁ (e₁ : ℂ × ℂ →L[ℝ] W) 0)
    (he₂ : HasFDerivAt g₂ (e₂ : ℂ × ℂ →L[ℝ] W) 0) (heq : g₁ 0 = g₂ 0)
    (hor : 0 < LinearMap.det ((e₂.trans e₁.symm).toLinearEquiv : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ))
    (htr : ∀ a b : ℂ, e₁ (a, 0) = e₂ (b, 0) → b = 0) :
    ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ, (R = LinearIsometryEquiv.refl ℝ ℂ ∨ R = Complex.conjLIE) ∧
      ∀ r > (0 : ℝ), ∃ Ψ₁ Ψ₂ : ℂ × ℂ → ℂ × ℂ,
      (ContDiff ℝ ∞ Ψ₁ ∧ ContDiff ℝ ∞ Ψ₂) ∧
      (∀ x : ℂ, Ψ₁ (x, 0) = (x, 0) ∧ Ψ₂ (x, 0) = (x, 0)) ∧
      (∀ x : ℂ, Bijective (fderiv ℝ Ψ₁ (x, 0)) ∧ Bijective (fderiv ℝ Ψ₂ (x, 0))) ∧
      (∀ p, r ≤ ‖p.1‖ → Ψ₁ p = p ∧ Ψ₂ p = p) ∧
      ∀ᶠ p in 𝓝 0, g₁ (Ψ₁ p) = g₂ (Ψ₂ (R p.2, R p.1)) := by
  set C : (ℂ × ℂ) ≃ₗ[ℝ] ℂ × ℂ := (e₂.trans e₁.symm).toLinearEquiv
  set N₁ : ℂ →ₗ[ℝ] ℂ := (LinearMap.snd ℝ ℂ ℂ).comp
    ((C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ)) with hN₁
  set N₂ : ℂ →ₗ[ℝ] ℂ := (LinearMap.snd ℝ ℂ ℂ).comp
    ((C.symm : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ).comp (LinearMap.inl ℝ ℂ ℂ)) with hN₂
  have hblocks : LinearMap.det (C : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ) * LinearMap.det N₂ = LinearMap.det N₁ :=
    det_lower_blocks C
  have hne : LinearMap.det N₁ ≠ 0 := by
    have hi : Injective N₁ := (injective_iff_map_eq_zero _).2 fun b hb => by
      refine htr (e₁.symm (e₂ (b, 0))).1 b ?_
      rw [show ((e₁.symm (e₂ (b, 0))).1, (0 : ℂ)) = e₁.symm (e₂ (b, 0)) from
        Prod.ext rfl hb.symm, e₁.apply_symm_apply]
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective N₁
      ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)).ne_zero
  obtain ⟨R, hR, hR₁⟩ : ∃ R : ℂ ≃ₗᵢ[ℝ] ℂ,
      (R = LinearIsometryEquiv.refl ℝ ℂ ∨ R = Complex.conjLIE) ∧
      0 < LinearMap.det N₁ * LinearMap.det (R.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨Complex.conjLIE, Or.inr rfl, ?_⟩
      rw [Complex.det_conjLIE]
      linarith
    · exact ⟨LinearIsometryEquiv.refl ℝ ℂ, Or.inl rfl, by simpa using h⟩
  have hR₂ : 0 < LinearMap.det N₂ * LinearMap.det (R.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
    rw [← hblocks, mul_assoc] at hR₁
    exact pos_of_mul_pos_right hR₁ hor.le
  have hRR : ∀ z, R (R z) = z := fun z => by rcases hR with rfl | rfl <;> simp
  have hι : Continuous fun y : ℂ => (y, (0 : ℂ)) := continuous_id.prodMk continuous_const
  have hsheet : ∀ (g : ℂ × ℂ → W) (e : (ℂ × ℂ) ≃L[ℝ] W), ContDiffOn ℝ ∞ g U →
      HasFDerivAt g (e : ℂ × ℂ →L[ℝ] W) 0 →
      ContDiffOn ℝ ∞ (fun y : ℂ => g (y, 0)) ((fun y : ℂ => (y, (0 : ℂ))) ⁻¹' U) ∧
      fderiv ℝ (fun y : ℂ => g (y, 0)) 0 = (e : ℂ × ℂ →L[ℝ] W).comp (.inl ℝ ℂ ℂ) :=
    fun g e hg he => ⟨hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun y hy => hy,
      (he.comp (0 : ℂ) (f := fun y : ℂ => (y, (0 : ℂ))) (hasFDerivAt_prodMk_left 0 0)).fderiv⟩
  refine ⟨R, hR, fun r hr => ?_⟩
  obtain ⟨Ψ₁, a1, a2, a3, a4, a5⟩ := exists_fibreChange (k := fun y : ℂ => g₂ (y, 0)) hU h0U hg₁
    e₁ he₁ (hU.preimage hι) h0U (hsheet g₂ e₂ hg₂ he₂).1 heq.symm R
    (by rw [(hsheet g₂ e₂ hg₂ he₂).2]; exact hR₁) hr
  obtain ⟨Ψ₂, b1, b2, b3, b4, b5⟩ := exists_fibreChange (k := fun y : ℂ => g₁ (y, 0)) hU h0U hg₂
    e₂ he₂ (hU.preimage hι) h0U (hsheet g₁ e₁ hg₁ he₁).1 heq R
    (by rw [(hsheet g₁ e₁ hg₁ he₁).2]; exact hR₂) hr
  refine ⟨Ψ₁, Ψ₂, ⟨a1, b1⟩, fun x => ⟨a2 x, b2 x⟩, fun x => ⟨a3 x, b3 x⟩,
    fun p hp => ⟨a4 p hp, b4 p hp⟩, ?_⟩
  have hswap : Tendsto (fun p : ℂ × ℂ => (R p.2, R p.1)) (𝓝 0) (𝓝 0) :=
    (((R.continuous.comp continuous_snd).prodMk (R.continuous.comp continuous_fst)).tendsto'
      0 0 (by simp))
  filter_upwards [a5, hswap.eventually b5] with p hp hp'
  rw [hp, hp', heq, hRR]
  abel

end DiscEmbedding.Plumbing
