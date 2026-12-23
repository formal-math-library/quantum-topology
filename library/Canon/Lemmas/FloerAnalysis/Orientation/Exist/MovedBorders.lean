/-
Borders for near operators whose vectors move a little.
-/
import Canon.Lemmas.FloerApplications.Taubes.FramingAlgebra
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.NearMaps

/-!
# Moved borders

A border for an operator gives borders for near operators between other sections.  Their vectors may
be moved a little: this gives the same orientation.

## Main result

* `FloerAnalysis.Orientation.Realisation.eventually_relSign_moved`
-/

open Filter SingularInstanton Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

universe u₁ u₂ u₃ u₄

section Coefficients

variable {ι : Type*} [DecidableEq ι] {m : ℕ} (η ψ : Fin m → ι) (r : Fin m → ℝ)

/-- The coefficients of a combination of differences of vectors. -/
private def diffCoeff (f : ι) : ℝ :=
  ∑ j, r j * ((if η j = f then 1 else 0) - if ψ j = f then 1 else 0)

variable {η ψ} {F : Finset ι} (hη : ∀ j, η j ∈ F) (hψ : ∀ j, ψ j ∈ F)
include hη hψ

private theorem sum_diffCoeff {V : Type*} [AddCommGroup V] [Module ℝ V] (Φ : ι → V) :
    ∑ f ∈ F, diffCoeff η ψ r f • Φ f = ∑ j, r j • (Φ (η j) - Φ (ψ j)) := by
  simp only [diffCoeff, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [mul_smul, sub_smul, ← Finset.smul_sum, ite_smul, hη j, hψ j]

private theorem sum_abs_diffCoeff_le : ∑ f ∈ F, |diffCoeff η ψ r f| ≤ 2 * m * ‖r‖ := by
  have h1 (f : ι) : |diffCoeff η ψ r f| ≤
      ∑ j, ‖r‖ * ((if η j = f then 1 else 0) + if ψ j = f then 1 else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (norm_le_pi_norm r j) ((abs_sub _ _).trans_eq ?_) (abs_nonneg _)
      (norm_nonneg _)
    split_ifs <;> simp
  refine (Finset.sum_le_sum fun f _ => h1 f).trans_eq ?_
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq, hη, hψ, if_true]
  simp
  ring

end Coefficients

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- Two borders which differ in their vectors. -/
private theorem relSign_eq_sign_det_vectors (hD : IsLinearMap ℝ fun u : U0 => D u) {μ ν : ℕ}
    {ψ ψ' : Fin μ → T} {Q : U → Fin ν → ℝ} {M : Matrix (Fin ν) (Fin μ) ℝ}
    (hf : Border.IsFraming (⟨μ, ν, ψ, Q, M⟩ : Border U T) D U0 T0 Q0)
    (hg : Border.IsFraming (⟨μ, ν, ψ', Q, M⟩ : Border U T) D U0 T0 Q0) :
    relSign D (U0 : Set U) T0 Q0 (⟨μ, ν, ψ, Q, M⟩ : Border U T) ⟨μ, ν, ψ', Q, M⟩ =
      (SignType.sign (1 + Matrix.of fun i j =>
        (Border.solve D (U0 : Set U) ψ' Q M (ψ j - ψ' j, 0)).2 i).det : ℤ) := by
  rw [relSign_eq_sign_compMatrix hD hf hg]
  have h1 : Border.compMatrix D (U0 : Set U) ψ ψ' Q Q M M = Matrix.fromBlocks
      (1 + Matrix.of fun i j => (Border.solve D (U0 : Set U) ψ' Q M (ψ j - ψ' j, 0)).2 i)
      (Matrix.of fun i j => (Border.solve D (U0 : Set U) ψ' Q M (0, Pi.single j 1)).2 i) 0 1 := by
    ext (i | i) (j | j) <;> simp [Border.compMatrix, Matrix.one_apply]
  rw [h1, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace W] [CompleteSpace E] (R : Realisation U0 T0 Q0 W E)
  {L : W →L[ℝ] E} (hR : R.Realises D L) (hL : IsFredholm L) {b : Border U T}
  (hb : b.IsFraming D U0 T0 Q0)
include hR hL

/-- Solutions of carried bordered equations for differences of near vectors are small. -/
private theorem Realisation.eventually_norm_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {U' : Type u₁} {T' : Type u₂} [AddCommGroup U'] [Module ℝ U']
      [AddCommGroup T'] [Module ℝ T'] {U0' : Submodule ℝ U'} {D' : U' → T'} {Ψ : T → T'}
      {Θ : (U → ℝ) → U' → ℝ}, (∀ (F : Finset T0) (G : Finset (U → ℝ)),
        IsNearAt R L F G ε D' U0' Ψ Θ) →
      ∀ η : Fin b.m → T0, (∀ j, ‖R.tgt (η j) - R.tgt ⟨b.ψ j, hb.1 j⟩‖ ≤ ε) →
      ∀ w ∈ U0', ∀ p r : Fin b.m → ℝ,
      D' w + ∑ j, p j • Ψ (b.ψ j) = ∑ j, r j • (Ψ (η j) - Ψ (b.ψ j)) →
      (∀ i, Θ (fun u => b.Q u i) w + b.M.mulVec p i = 0) → ‖p‖ ≤ δ * ‖r‖ := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hb.2.1
  have h1 := (R.isFraming_iff hR hL b hb.1 hb.2.1 ℓ hℓ).1 hb
  let B := ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.2 h1.1)
    (LinearMap.range_eq_top.2 h1.2)
  set C := ‖(B.symm : E × (Fin b.n → ℝ) →L[ℝ] W × (Fin b.m → ℝ))‖
  have hC0 : 0 ≤ C := norm_nonneg _
  have hC (x) : ‖x‖ ≤ C * ‖bordered L (fun j => R.tgt ⟨b.ψ j, hb.1 j⟩) ℓ b.M x‖ := by
    have h2 := (B.symm : E × (Fin b.n → ℝ) →L[ℝ] W × (Fin b.m → ℝ)).le_opNorm (B x)
    rwa [ContinuousLinearEquiv.coe_coe, B.symm_apply_apply] at h2
  have h3 {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < r :=
    (tendsto_nhdsWithin_of_tendsto_nhds (hf.tendsto' _ _ h0)).eventually_lt_const hr
  filter_upwards [h3 (f := fun ε => C * (ε * (1 + b.m))) (by fun_prop) (by simp) one_half_pos,
    h3 (f := fun ε => 2 * (C * (b.m * ε) + 2 * b.m * (C * (ε * (1 + b.m))))) (by fun_prop)
      (by simp) hδ, self_mem_nhdsWithin]
    with ε h4 h5 hε U' T' _ _ _ _ U0' D' Ψ Θ h η hη w hw p r hD hQ
  classical
  let ψ (j : Fin b.m) : T0 := ⟨b.ψ j, hb.1 j⟩
  let F := Finset.univ.image ψ ∪ Finset.univ.image η
  let G := Finset.univ.image fun i u => b.Q u i
  have hψF (j) : ψ j ∈ F := by simp [F]
  have hηF (j) : η j ∈ F := by simp [F]
  have hk := sum_abs_diffCoeff_le r hηF hψF
  -- the solution of the bordered equation
  let v := ∑ j, r j • (R.tgt (η j) - R.tgt (ψ j))
  have hv : ‖v‖ ≤ b.m * ε * ‖r‖ := by
    refine (norm_sum_le_of_le _ fun j _ => (norm_smul _ _).trans_le
      (mul_le_mul (norm_le_pi_norm r j) (hη j) (norm_nonneg _) (norm_nonneg _))).trans_eq ?_
    simp
    ring
  have hx : ‖B.symm (v, 0)‖ ≤ C * (b.m * ε * ‖r‖) := by
    refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    refine (congrArg norm (B.apply_symm_apply (v, 0))).trans_le ?_
    simpa using hv
  obtain ⟨u, h6, -⟩ := (h F G).exists_norm_sub_le hε.le hψF (fun i => by simp [G]) hℓ hC hC0
    (diffCoeff η ψ r) ((B.apply_symm_apply (v, 0)).trans
      (congrArg (·, 0) (sum_diffCoeff r hηF hψF R.tgt).symm)) hw
    (hD.trans (sum_diffCoeff r hηF hψF fun f => Ψ f).symm) hQ
  have h7 := norm_snd_le (R.emb u, p)
  have h8 := norm_le_norm_add_norm_sub (B.symm (v, 0)) (R.emb u, p)
  rw [norm_sub_rev] at h8
  have h9 := mul_le_mul_of_nonneg_right h4.le (norm_nonneg (R.emb u, p))
  have h10 := mul_le_mul_of_nonneg_left hk
    (mul_nonneg hC0 (mul_nonneg hε.le (by positivity : (0 : ℝ) ≤ 1 + b.m)))
  have h11 := mul_le_mul_of_nonneg_right h5.le (norm_nonneg r)
  linarith

/-- **Borders for near maps** may have vectors near the carried ones. -/
theorem Realisation.eventually_relSign_moved :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {U' : Type u₁} {T' : Type u₂} {W' : Type u₃} {E' : Type u₄}
      [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] [NormedAddCommGroup W']
      [NormedSpace ℝ W'] [CompleteSpace W'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [CompleteSpace E'] {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)}
      (R' : Realisation U0' T0' Q0' W' E') {D' : U' → T'} {L' : W' →L[ℝ] E'}, R'.Realises D' L' →
      IsFredholm L' → L'.toLinearMap.index = L.toLinearMap.index →
      ∀ {Ψ : T → T'} {Θ : (U → ℝ) → U' → ℝ}, (∀ f ∈ T0, Ψ f ∈ T0') → (∀ q ∈ Q0, Θ q ∈ Q0') →
      (∀ (F : Finset T0) (G : Finset (U → ℝ)), IsNearAt R L F G ε D' U0' Ψ Θ) →
      ∀ η : Fin b.m → T0, (∀ j, ‖R.tgt (η j) - R.tgt ⟨b.ψ j, hb.1 j⟩‖ ≤ ε) →
      let b' : Border U' T' := ⟨b.m, b.n, fun j => Ψ (η j), (carryBorder Ψ Θ b).Q, b.M⟩
      b'.IsFraming D' U0' T0' Q0' ∧
        relSign D' (U0' : Set U') T0' Q0' b' (carryBorder Ψ Θ b) = 1 := by
  classical
  -- matrices near the unit matrix
  obtain ⟨δ, hδ, h1⟩ : ∃ δ > 0, ∀ P : Fin b.m → Fin b.m → ℝ, (∀ i j, |P i j| ≤ δ) →
      0 < (1 + Matrix.of P).det := by
    have h1 : Continuous fun P : Fin b.m → Fin b.m → ℝ => (1 + Matrix.of P).det := by
      fun_prop
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1
      ((h1.tendsto' 0 1 (by simp)).eventually_const_lt zero_lt_one)
    refine ⟨δ / 2, half_pos hδ, fun P hP => h2 ((dist_zero_right P).trans_lt ?_)⟩
    exact ((pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun i =>
      (pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 (hP i)).trans_lt (half_lt_self hδ)
  let F : Finset T0 := Finset.univ.image fun j => ⟨b.ψ j, hb.1 j⟩
  let G := Finset.univ.image fun i u => b.Q u i
  have hG (q) (hq : q ∈ G) : q ∈ Q0 := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
    exact hb.2.1 i
  filter_upwards [R.eventually_norm_le hR hL hb (lt_min hδ one_half_pos),
    R.eventually_isFraming_carryBorder (S := {0}) isCompact_singleton (D := fun _ => D)
      (L := fun _ => L) (fun _ _ => hR) (fun _ _ => hL) continuousOn_const hb.1 hb.2.1
        (fun _ _ => hb) (F := F) (G := G) (fun j => by simp [F]) fun i => by simp [G]]
    with ε h2 h3 U' T' W' E' _ _ _ _ _ _ _ _ _ _ U0' T0' Q0' R' D' L' hR' hL' hi Ψ Θ hΨ hΘ h η hη b'
  have hc := h3 R' hR' hL' 0 rfl hi (fun f _ => hΨ f f.2) (fun q hq => hΘ q (hG q hq)) (h F G)
  have hb' : b'.IsFraming D' U0' T0' Q0' := by
    refine FarFloer.Taubes.isFraming_of_injective hR'.isLinearMap hc rfl (fun j => hΨ _ (η j).2)
      hc.2.1 hc.2.2.1 hc.2.2.2.1 ?_
    rintro ⟨w, p : Fin b.m → ℝ⟩ hw hx
    have h4 : D' w + ∑ j, p j • Ψ (η j) = 0 := congrArg Prod.fst hx
    have h5 (i) : Θ (fun u => b.Q u i) w + b.M.mulVec p i = 0 := congrFun (congrArg Prod.snd hx) i
    have h6 := h2 h η hη w hw p (-p) (by
      rw [eq_neg_of_add_eq_zero_left h4]
      simp [smul_sub, neg_add_eq_sub]) h5
    rw [norm_neg] at h6
    obtain rfl : p = 0 := by
      by_contra hp
      have h7 := norm_pos_iff.2 hp
      have h8 := mul_le_mul_of_nonneg_right (min_le_right δ (1 / 2)) h7.le
      linarith
    refine (hc.2.2.2.2 0 T0'.zero_mem 0).unique ⟨hw, Prod.ext ?_ (funext h5)⟩
      ⟨U0'.zero_mem, Prod.ext ?_ ?_⟩
    · exact (congrArg (D' w + ·) (Finset.sum_congr rfl fun j _ =>
        (zero_smul ℝ _).trans (zero_smul ℝ _).symm)).trans h4
    · exact (congrArg₂ (· + ·) hR'.isLinearMap.map_zero
        (Finset.sum_eq_zero fun j _ => zero_smul ℝ _)).trans (add_zero _)
    · exact (congrArg₂ (fun y z : Fin b.n → ℝ => y + z) (hc.Q_zero U0'.zero_mem)
        b.M.mulVec_zero).trans (add_zero _)
  refine ⟨hb', (relSign_eq_sign_det_vectors hR'.isLinearMap hb' hc).trans ?_⟩
  refine (congrArg (fun s : SignType => (s : ℤ)) (sign_pos (h1 _ fun i j => ?_))).trans rfl
  obtain ⟨h4, h5⟩ := Border.solve_spec (hc.2.2.2.2 (Ψ (η j) - Ψ (b.ψ j))
    (T0'.sub_mem (hΨ _ (η j).2) (hΨ _ (hb.1 j))) 0).exists
  have h6 := h2 h η hη _ h4 _ (Pi.single j 1) ((congrArg Prod.fst h5).trans (by simp))
    fun i => congrFun (congrArg Prod.snd h5) i
  rw [Pi.norm_single, norm_one, mul_one] at h6
  exact (norm_le_pi_norm _ i).trans (h6.trans (min_le_left _ _))

end FloerAnalysis.Orientation
