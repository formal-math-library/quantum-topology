/-
Transport of orientations for operators that are near a path of operators.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.RealisedSigns
import Canon.Lemmas.Topology.FineSubdivision

/-!
# Near operators transport orientations alike

A path of operators between other sections is near a given path if its solutions, for finitely many
right-hand sides, are close to those of the given path, seen through finitely many functions.  Then
both transport orientations with the same sign: the framings of a subdivision carry over to the
near path, and so do their relative signs, which are values of solutions.

## Main definitions

* `FloerAnalysis.Orientation.carryBorder`: a border for other sections.
* `FloerAnalysis.Orientation.IsNear`: near maps.

## Main results

* `FloerAnalysis.Orientation.Realisation.eventually_isFraming_carryBorder`: framings.
* `FloerAnalysis.Orientation.Realisation.eventually_relSign_carryBorder`: relative signs.
* `FloerAnalysis.Orientation.Realisation.exists_forall_transportSign`: transported signs.
-/

open Filter Set SingularInstanton Topology
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis.Orientation

universe u₁ u₂ u₃ u₄

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  {U' T' : Type*} [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T']

/-- The border `b` for other sections: `Ψ` carries its vectors, and `Θ` its functions. -/
def carryBorder (Ψ : T → T') (Θ : (U → ℝ) → U' → ℝ) (b : Border U T) : Border U' T' :=
  ⟨b.m, b.n, fun j => Ψ (b.ψ j), fun w i => Θ (fun u => b.Q u i) w, b.M⟩

/-- The map `D'` of other sections is near the operator `L` up to `ε`, for the right-hand sides `F`
and the forms `G`: for a solution `w` for a combination of the vectors `Ψ f` there is a section `u`
that almost solves the equation with the same combination of the vectors `f` and has almost the
same values; if `u` and the combination are zero, so is `w`. -/
def IsNearAt (R : Realisation U0 T0 Q0 W E) (L : W →L[ℝ] E) (F : Finset T0)
    (G : Finset (U → ℝ)) (ε : ℝ) (D' : U' → T') (U0' : Submodule ℝ U') (Ψ : T → T')
    (Θ : (U → ℝ) → U' → ℝ) : Prop :=
  ∀ w ∈ U0', ∀ c : T0 → ℝ, D' w = ∑ f ∈ F, c f • Ψ f →
    ∃ u : U0, ‖L (R.emb u) - ∑ f ∈ F, c f • R.tgt f‖ ≤ ε * (‖R.emb u‖ + ∑ f ∈ F, |c f|) ∧
      (∀ q ∈ G, |Θ q w - q u| ≤ ε * (‖R.emb u‖ + ∑ f ∈ F, |c f|)) ∧
      (u = 0 → (∀ f ∈ F, c f = 0) → w = 0)

/-- The maps `D'` of other sections are near the operators `L` up to `ε`. -/
def IsNear (R : Realisation U0 T0 Q0 W E) (L : ℝ → W →L[ℝ] E) (F : Finset T0)
    (G : Finset (U → ℝ)) (ε : ℝ) (D' : ℝ → U' → T') (U0' : Submodule ℝ U') (Ψ : T → T')
    (Θ : (U → ℝ) → U' → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, IsNearAt R (L t) F G ε (D' t) U0' Ψ Θ

variable {R : Realisation U0 T0 Q0 W E} {L : W →L[ℝ] E} {F : Finset T0} {G : Finset (U → ℝ)}
  {ε : ℝ} {D' : U' → T'} {U0' : Submodule ℝ U'} {Ψ : T → T'} {Θ : (U → ℝ) → U' → ℝ}

/-- A combination of vectors of a finite set, some of which occur in a family. -/
private theorem sum_sub_smul {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    {F : Finset ι} {m : ℕ} {ψ : Fin m → ι} (hψ : ∀ j, ψ j ∈ F) (k : ι → ℝ) (p : Fin m → ℝ)
    (Φ : ι → V) : ∑ f ∈ F, (k f - ∑ j, if ψ j = f then p j else 0) • Φ f =
      ∑ f ∈ F, k f • Φ f - ∑ j, p j • Φ (ψ j) := by
  simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_smul, hψ j]

/-- Solutions of a bordered equation. -/
theorem IsNearAt.exists_add (h : IsNearAt R L F G ε D' U0' Ψ Θ) (hε : 0 ≤ ε) {m : ℕ}
    {ψ : Fin m → T0} (hψ : ∀ j, ψ j ∈ F) (k : T0 → ℝ) {w : U'} (hw : w ∈ U0') {p : Fin m → ℝ}
    (hD : D' w + ∑ j, p j • Ψ (ψ j) = ∑ f ∈ F, k f • Ψ f) :
    ∃ u : U0, ‖L (R.emb u) + ∑ j, p j • R.tgt (ψ j) - ∑ f ∈ F, k f • R.tgt f‖ ≤
        ε * (‖R.emb u‖ + (∑ j, |p j| + ∑ f ∈ F, |k f|)) ∧
      (∀ q ∈ G, |Θ q w - q u| ≤ ε * (‖R.emb u‖ + (∑ j, |p j| + ∑ f ∈ F, |k f|))) ∧
      (u = 0 → p = 0 → (∀ f ∈ F, k f = 0) → w = 0) := by
  classical
  let c (f : T0) : ℝ := k f - ∑ j, if ψ j = f then p j else 0
  have h2 : ∑ f ∈ F, |c f| ≤ ∑ j, |p j| + ∑ f ∈ F, |k f| := by
    refine (Finset.sum_le_sum fun f _ => (abs_sub (k f) _).trans
      (add_le_add_right (Finset.abs_sum_le_sum_abs _ _) _)).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_comm, add_comm]
    refine add_le_add_left (Finset.sum_le_sum fun j _ => ?_) _
    simp [apply_ite abs, hψ j]
  obtain ⟨u, h3, h4, h5⟩ := h w hw c
    (by rw [sum_sub_smul hψ k p fun f => Ψ f, ← hD, add_sub_cancel_right])
  have h6 := mul_le_mul_of_nonneg_left (add_le_add_right h2 ‖R.emb u‖) hε
  refine ⟨u, ?_, fun q hq => (h4 q hq).trans h6, fun hu hp hk => h5 hu fun f hf => ?_⟩
  · refine Eq.trans_le (congrArg norm ?_) (h3.trans h6)
    rw [sum_sub_smul hψ k p fun f => R.tgt f]
    abel
  · simp [c, hp, hk f hf]

/-- Solutions of a carried bordered equation are close to solutions of the bordered equation. -/
theorem IsNearAt.exists_norm_sub_le (h : IsNearAt R L F G ε D' U0' Ψ Θ) (hε : 0 ≤ ε)
    {b : Border U T} {hψ : ∀ j, b.ψ j ∈ T0} (hF : ∀ j, ⟨b.ψ j, hψ j⟩ ∈ F)
    (hG : ∀ i, (fun u => b.Q u i) ∈ G) {ℓ : Fin b.n → W →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) {C : ℝ}
    (hC : ∀ x, ‖x‖ ≤ C * ‖bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M x‖) (hC0 : 0 ≤ C)
    (k : T0 → ℝ) {y : Fin b.n → ℝ} {x : W × (Fin b.m → ℝ)}
    (hx : bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M x = (∑ f ∈ F, k f • R.tgt f, y))
    {w : U'} (hw : w ∈ U0') {p : Fin b.m → ℝ}
    (hD : D' w + ∑ j, p j • Ψ (b.ψ j) = ∑ f ∈ F, k f • Ψ f)
    (hQ : ∀ i, Θ (fun u => b.Q u i) w + b.M.mulVec p i = y i) :
    ∃ u : U0, ‖(R.emb u, p) - x‖ ≤
        C * (ε * (1 + b.m)) * (‖(R.emb u, p)‖ + ∑ f ∈ F, |k f|) ∧
      (∀ q ∈ G, |Θ q w - q u| ≤ ε * (1 + b.m) * (‖(R.emb u, p)‖ + ∑ f ∈ F, |k f|)) ∧
      (u = 0 → p = 0 → (∀ f ∈ F, k f = 0) → w = 0) := by
  obtain ⟨u, h1, h2, h3⟩ := h.exists_add hε (ψ := fun j => ⟨b.ψ j, hψ j⟩) hF k hw hD
  have h4 : ε * (‖R.emb u‖ + (∑ j, |p j| + ∑ f ∈ F, |k f|)) ≤
      ε * (1 + b.m) * (‖(R.emb u, p)‖ + ∑ f ∈ F, |k f|) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε
    have h5 : ∑ j, |p j| ≤ b.m * ‖(R.emb u, p)‖ := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun j _ =>
        (norm_le_pi_norm p j).trans (norm_snd_le (R.emb u, p))).trans_eq ?_
      simp
    have h6 := norm_fst_le (R.emb u, p)
    have h7 : 0 ≤ (b.m : ℝ) * ∑ f ∈ F, |k f| := by positivity
    linarith
  refine ⟨u, ?_, fun q hq => (h2 q hq).trans h4, h3⟩
  rw [mul_assoc C]
  refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  rw [map_sub, hx, bordered_apply]
  refine norm_prod_le_iff.2 ⟨h1.trans h4, (pi_norm_le_iff_of_nonneg ?_).2 fun i => ?_⟩
  · positivity
  · change |ℓ i (R.emb u) + b.M.mulVec p i - y i| ≤ _
    rw [← hQ i, ← hℓ, add_sub_add_right_eq_sub, abs_sub_comm]
    exact (h2 _ (hG i)).trans h4

/-- The solutions of a bordered equation are bounded, over a compact set. -/
private theorem exists_norm_le_bordered [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {S : Set ℝ} (hS : IsCompact S) {D : ℝ → U → T}
    {L : ℝ → W →L[ℝ] E} (hR : ∀ t ∈ S, R.Realises (D t) (L t)) (hL : ∀ t ∈ S, IsFredholm (L t))
    (hc : ContinuousOn L S) {b : Border U T} (hψ : ∀ j, b.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0) {ℓ : Fin b.n → W →L[ℝ] ℝ}
    (hℓ : ∀ i, ∀ u : U0, b.Q u i = ℓ i (R.emb u)) (hb : ∀ t ∈ S, b.IsFraming (D t) U0 T0 Q0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ x,
      ‖x‖ ≤ C * ‖bordered (L t) (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M x‖ := by
  set B := fun t => bordered (L t) (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M with hB
  have h1 (t : ℝ) (ht : t ∈ S) : (B t).IsInvertible := by
    have h1 := (R.isFraming_iff (hR t ht) (hL t ht) b hψ hQ ℓ hℓ).1 (hb t ht)
    exact ⟨_, ContinuousLinearEquiv.coe_ofBijective (B t) (LinearMap.ker_eq_bot.2 h1.1)
      (LinearMap.range_eq_top.2 h1.2)⟩
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := fun t => (B t).inverse) fun t ht =>
    ((h1 t ht).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      ((continuous_bordered _ ℓ b.M).comp_continuousOn hc t ht)
  refine ⟨max C 0, le_max_right _ _, fun t ht x => ?_⟩
  refine ((B t).inverse.le_of_opNorm_le ((hC t ht).trans (le_max_left C 0)) (B t x)).trans' ?_
  rw [(h1 t ht).inverse_apply_self]

/-- **Framings of near maps.** -/
theorem Realisation.eventually_isFraming_carryBorder [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {S : Set ℝ} (hS : IsCompact S) {D : ℝ → U → T}
    {L : ℝ → W →L[ℝ] E} (hR : ∀ t ∈ S, R.Realises (D t) (L t)) (hL : ∀ t ∈ S, IsFredholm (L t))
    (hc : ContinuousOn L S) {b : Border U T} (hψ : ∀ j, b.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0) (hb : ∀ t ∈ S, b.IsFraming (D t) U0 T0 Q0)
    {F : Finset T0} {G : Finset (U → ℝ)} (hF : ∀ j, ⟨b.ψ j, hψ j⟩ ∈ F)
    (hG : ∀ i, (fun u => b.Q u i) ∈ G) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {U' : Type u₁} {T' : Type u₂} {W' : Type u₃} {E' : Type u₄}
      [AddCommGroup U'] [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] [NormedAddCommGroup W']
      [NormedSpace ℝ W'] [CompleteSpace W'] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      [CompleteSpace E'] {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)}
      (R' : Realisation U0' T0' Q0' W' E') {D' : U' → T'} {L' : W' →L[ℝ] E'}, R'.Realises D' L' →
      IsFredholm L' → ∀ t ∈ S, L'.toLinearMap.index = (L t).toLinearMap.index →
      ∀ {Ψ : T → T'} {Θ : (U → ℝ) → U' → ℝ}, (∀ f ∈ F, Ψ f ∈ T0') → (∀ q ∈ G, Θ q ∈ Q0') →
      IsNearAt R (L t) F G ε D' U0' Ψ Θ → (carryBorder Ψ Θ b).IsFraming D' U0' T0' Q0' := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hQ
  obtain ⟨C, hC, hCb⟩ := exists_norm_le_bordered R hS hR hL hc hψ hQ hℓ hb
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * (ε * (1 + b.m)) < 1 := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_ |>.eventually_lt_const zero_lt_one
    exact (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  filter_upwards [hε, self_mem_nhdsWithin] with ε hε hε0 U' T' W' E' _ _ _ _ _ _ _ _ _ _ U0' T0' Q0'
    R' D' L' hR' hL' t ht hi Ψ Θ hΨ hΘ h
  refine R'.isFraming_of_injective hR' hL' (fun j => hΨ _ (hF j)) (fun i => hΘ _ (hG i)) ?_
    fun w hw p hp => ?_
  · have h1 := index_bordered (hL t ht) (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M
    rw [show (bordered (L t) _ ℓ b.M).toLinearMap.index = 0 from LinearEquiv.index_eq_zero
      (e := .ofBijective _ ((R.isFraming_iff (hR t ht) (hL t ht) b hψ hQ ℓ hℓ).1 (hb t ht)))] at h1
    change L'.toLinearMap.index + (b.m : ℤ) = b.n
    linarith
  · obtain ⟨u, h3, -, h4⟩ := h.exists_norm_sub_le hε0.le hF hG hℓ (hCb t ht) hC 0 (y := 0) (x := 0)
      (by rw [map_zero]; simp [Prod.zero_eq_mk]) hw (p := p)
      ((congrArg Prod.fst hp).trans (by simp)) fun i => congrFun (congrArg Prod.snd hp) i
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, add_zero, sub_zero] at h3
    have h5 : (R.emb u, p) = 0 := by
      by_contra h5
      exact (h3.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 h5) hε)).false
    have h6 := congrArg Prod.snd h5
    exact ⟨h4 (R.emb_injective ((congrArg Prod.fst h5).trans (map_zero R.emb).symm)) h6
      fun _ _ => rfl, h6⟩

/-- Solutions of carried bordered equations tend to those of the bordered equation. -/
private theorem Realisation.eventually_abs_sub_lt [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L)
    (hL : IsFredholm L) {b : Border U T} (hb : b.IsFraming D U0 T0 Q0) {F : Finset T0}
    {G : Finset (U → ℝ)} (hF : ∀ j, ⟨b.ψ j, hb.1 j⟩ ∈ F) (hG : ∀ i, (fun u => b.Q u i) ∈ G)
    (hGQ : ∀ q ∈ G, q ∈ Q0) (k : T0 → ℝ) {u₀ : U0} {p₀ : Fin b.m → ℝ}
    (hD : D u₀ + ∑ j, p₀ j • b.ψ j = ∑ f ∈ F, k f • (f : T)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {U' : Type u₁} {T' : Type u₂} [AddCommGroup U'] [Module ℝ U']
      [AddCommGroup T'] [Module ℝ T'] {U0' : Submodule ℝ U'} {D' : U' → T'} {Ψ : T → T'}
      {Θ : (U → ℝ) → U' → ℝ},
      IsNearAt R L F G ε D' U0' Ψ Θ → ∀ w ∈ U0', ∀ p : Fin b.m → ℝ,
      D' w + ∑ j, p j • Ψ (b.ψ j) = ∑ f ∈ F, k f • Ψ f →
      (∀ i, Θ (fun u => b.Q u i) w + b.M.mulVec p i = b.Q u₀ i + b.M.mulVec p₀ i) →
      (∀ j, |p j - p₀ j| < η) ∧ ∀ q ∈ G, |Θ q w - q u₀| < η := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hb.2.1
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_bordered R (S := {0}) isCompact_singleton
    (D := fun _ => D) (L := fun _ => L) (fun _ _ => hR) (fun _ _ => hL) continuousOn_const hb.1
    hb.2.1 hℓ fun _ _ => hb
  obtain ⟨Λ, hΛ0, hΛ⟩ : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ q ∈ G, ∀ u : U0,
      |q u - q u₀| ≤ Λ * ‖R.emb u - R.emb u₀‖ := by
    choose! m hm using R.exists_form
    refine ⟨∑ q ∈ G, ‖m q‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun q hq u => ?_⟩
    rw [hm q (hGQ q hq), hm q (hGQ q hq), ← map_sub]
    exact ((m q).le_opNorm _).trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun q => ‖m q‖) (fun _ _ => norm_nonneg _) hq) (norm_nonneg _))
  set x : W × (Fin b.m → ℝ) := (R.emb u₀, p₀) with hx
  set K := ∑ f ∈ F, |k f| with hK
  have hε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * (ε * (1 + b.m)) < 1 / 2 ∧
      C * (ε * (1 + b.m)) * (2 * (‖x‖ + K)) < η ∧
      ε * (1 + b.m) * (2 * (‖x‖ + K)) + Λ * (C * (ε * (1 + b.m)) * (2 * (‖x‖ + K))) < η := by
    have h1 {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {r : ℝ} (hr : 0 < r) :
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < r :=
      (tendsto_nhdsWithin_of_tendsto_nhds (hf.tendsto' _ _ h0)).eventually_lt_const hr
    exact (h1 (by fun_prop) (by simp) one_half_pos).and ((h1 (by fun_prop) (by simp) hη).and
      (h1 (by fun_prop) (by simp) hη))
  have hx' : bordered L (fun j => R.tgt ⟨b.ψ j, hb.1 j⟩) ℓ b.M x =
      (∑ f ∈ F, k f • R.tgt f, fun i => b.Q u₀ i + b.M.mulVec p₀ i) := by
    rw [bordered_apply]
    refine Prod.ext ?_ (funext fun i => congrArg (· + _) (hℓ i u₀).symm)
    change L (R.emb u₀) + ∑ j, p₀ j • R.tgt ⟨b.ψ j, hb.1 j⟩ = ∑ f ∈ F, k f • R.tgt f
    rw [hR.comm]
    simp only [← map_smul, ← map_sum, ← map_add]
    exact congrArg R.tgt (Subtype.ext (by simpa using hD))
  filter_upwards [hε, self_mem_nhdsWithin] with ε hε hε0 U' T' _ _ _ _ U0' D' Ψ Θ h w hw p hwp hQ
  obtain ⟨u, h1, h2, -⟩ := h.exists_norm_sub_le hε0.le hF hG hℓ (hC 0 rfl) hC0 k hx' hw hwp hQ
  obtain ⟨hε1, hε2, hε3⟩ := hε
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : ‖(R.emb u, p)‖ + K ≤ 2 * (‖x‖ + K) := by
    have h3 := norm_le_norm_add_norm_sub x (R.emb u, p)
    rw [norm_sub_rev] at h3
    have h4 : ‖(R.emb u, p) - x‖ ≤ 1 / 2 * (‖(R.emb u, p)‖ + K) :=
      h1.trans (mul_le_mul_of_nonneg_right hε1.le (by positivity))
    linarith
  have hε0' : 0 ≤ ε * (1 + b.m) := mul_nonneg hε0.le (by positivity)
  have h4 : ‖(R.emb u, p) - x‖ ≤ C * (ε * (1 + b.m)) * (2 * (‖x‖ + K)) :=
    h1.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hC0 hε0'))
  refine ⟨fun j => ?_, fun q hq => ?_⟩
  · exact ((norm_le_pi_norm (p - p₀) j).trans (norm_snd_le ((R.emb u, p) - x))).trans_lt
      (h4.trans_lt hε2)
  · refine (abs_sub_le _ (q u) _).trans_lt (lt_of_le_of_lt (add_le_add ((h2 q hq).trans
      (mul_le_mul_of_nonneg_left h3 hε0')) ((hΛ q hq u).trans (mul_le_mul_of_nonneg_left
        ((norm_fst_le ((R.emb u, p) - x)).trans h4) hΛ0))) hε3)

open Classical in
/-- The coefficients of a vector of a padded border. -/
private def padCoeff (b : Border U T) (hψ : ∀ j, b.ψ j ∈ T0) {μ : ℕ} (j : Fin μ) : T0 → ℝ :=
  if h : (j : ℕ) < b.m then Pi.single ⟨b.ψ ⟨j, h⟩, hψ _⟩ 1 else 0

omit [AddCommGroup U] [Module ℝ U] in
private theorem sum_padCoeff {V : Type*} [AddCommGroup V] [Module ℝ V] {b : Border U T}
    {hψ : ∀ j, b.ψ j ∈ T0} {F : Finset T0} (hF : ∀ j, ⟨b.ψ j, hψ j⟩ ∈ F) {μ : ℕ} (j : Fin μ)
    (Φ : T → V) : ∑ f ∈ F, padCoeff b hψ j f • Φ f =
      if h : (j : ℕ) < b.m then Φ (b.ψ ⟨j, h⟩) else 0 := by
  classical
  by_cases h : (j : ℕ) < b.m
  · simp [padCoeff, h, Pi.single_apply, hF]
  · simp [padCoeff, h]

/-- The coefficients of the vectors that compare two padded borders. -/
private def compCoeff (a b : Border U T) (ha : ∀ j, a.ψ j ∈ T0) (hb : ∀ j, b.ψ j ∈ T0) {μ ν : ℕ}
    (k : Fin μ ⊕ Fin ν) : T0 → ℝ :=
  Sum.elim (fun j => padCoeff a ha j - padCoeff b hb j) (fun _ => 0) k

omit [AddCommGroup U] [Module ℝ U] in
private theorem sum_compCoeff {V : Type*} [AddCommGroup V] [Module ℝ V] {a b : Border U T}
    {ha : ∀ j, a.ψ j ∈ T0} {hb : ∀ j, b.ψ j ∈ T0} {F : Finset T0} (hFa : ∀ j, ⟨a.ψ j, ha j⟩ ∈ F)
    (hFb : ∀ j, ⟨b.ψ j, hb j⟩ ∈ F) {μ ν : ℕ} (k : Fin μ ⊕ Fin ν) (Φ : T → V) :
    ∑ f ∈ F, compCoeff a b ha hb k f • Φ f = Sum.elim (fun j : Fin μ =>
      (if h : (j : ℕ) < a.m then Φ (a.ψ ⟨j, h⟩) else 0) -
        if h : (j : ℕ) < b.m then Φ (b.ψ ⟨j, h⟩) else 0) (fun _ => 0) k := by
  rcases k with k | k
  · simp only [compCoeff, Sum.elim_inl, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [sum_padCoeff hFa, sum_padCoeff hFb]
  · simp [compCoeff]

/-- The solutions that compare two borders. -/
private theorem solve_pad_spec {D : U → T} {a b : Border U T} (ha : a.IsFraming D U0 T0 Q0)
    (hb : b.IsFraming D U0 T0 Q0) (k : Fin (b.m + a.m) ⊕ Fin (b.n + a.m)) :
    let x := Border.solve D (U0 : Set U) (b.padψ (b.m + a.m)) (b.padQ (b.n + a.m))
      (b.padM (b.m + a.m) (b.n + a.m)) (Sum.elim
        (fun j => (a.padψ (b.m + a.m) j - b.padψ (b.m + a.m) j, (0 : Fin (b.n + a.m) → ℝ)))
        (fun i => ((0 : T), Pi.single i (1 : ℝ))) k)
    let y : Fin (b.n + a.m) → ℝ := Sum.elim (fun _ => 0) (fun i => Pi.single i 1) k
    x.1 ∈ U0 ∧ D x.1 + ∑ j, x.2 (Fin.castAdd a.m j) • b.ψ j =
        Sum.elim (fun j => a.padψ (b.m + a.m) j - b.padψ (b.m + a.m) j) (fun _ => 0) k ∧
      (∀ i, b.Q x.1 i + b.M.mulVec (fun j => x.2 (Fin.castAdd a.m j)) i = y (Fin.castAdd a.m i)) ∧
      ∀ i, x.2 (Fin.natAdd b.m i) = y (Fin.natAdd b.n i) := by
  intro x y
  have h1 : (Sum.elim (fun j => (a.padψ (b.m + a.m) j - b.padψ (b.m + a.m) j,
      (0 : Fin (b.n + a.m) → ℝ))) (fun i => ((0 : T), Pi.single i (1 : ℝ))) k) =
      (Sum.elim (fun j => a.padψ (b.m + a.m) j - b.padψ (b.m + a.m) j) (fun _ => 0) k, y) := by
    rcases k with k | k <;> rfl
  have h2 : Sum.elim (fun j => a.padψ (b.m + a.m) j - b.padψ (b.m + a.m) j) (fun _ => 0) k ∈
      T0 := by
    rcases k with k | k
    · exact T0.sub_mem (ha.padψ_mem T0.zero_mem _ k) (hb.padψ_mem T0.zero_mem _ k)
    · exact T0.zero_mem
  obtain ⟨h3, h4⟩ := Border.solve_spec (hb.existsUnique_pad a.m h2 y).exists
  rw [← h1] at h3 h4
  refine ⟨h3, ?_⟩
  change Border.extend D _ _ _ (x.1, x.2) = _ at h4
  rw [Border.extend_pad, h1] at h4
  refine ⟨congrArg Prod.fst h4, fun i => ?_, fun i => ?_⟩
  · have h5 := congrFun (congrArg Prod.snd h4) (Fin.castAdd a.m i)
    simp only [Fin.append_left] at h5
    exact h5
  · have h5 := congrFun (congrArg Prod.snd h4) (Fin.natAdd b.n i)
    simp only [Fin.append_right] at h5
    exact h5

/-- **Relative signs for near maps.** -/
theorem Realisation.eventually_relSign_carryBorder [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L)
    (hL : IsFredholm L) {a b : Border U T} (ha : a.IsFraming D U0 T0 Q0)
    (hb : b.IsFraming D U0 T0 Q0) {F : Finset T0} {G : Finset (U → ℝ)}
    (hFa : ∀ j, ⟨a.ψ j, ha.1 j⟩ ∈ F) (hFb : ∀ j, ⟨b.ψ j, hb.1 j⟩ ∈ F)
    (hGa : ∀ i, (fun u => a.Q u i) ∈ G) (hGb : ∀ i, (fun u => b.Q u i) ∈ G)
    (hGQ : ∀ q ∈ G, q ∈ Q0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {U' : Type u₁} {T' : Type u₂} [AddCommGroup U'] [Module ℝ U']
      [AddCommGroup T'] [Module ℝ T'] {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'}
      {Q0' : Set (U' → ℝ)} {D' : U' → T'} {Ψ : T → T'} {Θ : (U → ℝ) → U' → ℝ},
      IsLinearMap ℝ (fun u : U0' => D' u) → IsNearAt R L F G ε D' U0' Ψ Θ →
      (carryBorder Ψ Θ a).IsFraming D' U0' T0' Q0' →
      (carryBorder Ψ Θ b).IsFraming D' U0' T0' Q0' →
      relSign D' (U0' : Set U') T0' Q0' (carryBorder Ψ Θ a) (carryBorder Ψ Θ b) =
        relSign D (U0 : Set U) T0 Q0 a b := by
  have hi := ha.index_eq hR.isLinearMap hb
  have hμ : b.m + a.m = a.m + b.m := add_comm _ _
  have hν : b.n + a.m = a.n + b.m := by omega
  -- the matrix as a function of the values of the solutions
  let A (V : G → ℝ) (i : Fin (b.n + a.m)) : ℝ :=
    if h : (i : ℕ) < a.n then V ⟨_, hGa ⟨i, h⟩⟩ else 0
  let B (V : G → ℝ) (i : Fin (b.n + a.m)) : ℝ :=
    if h : (i : ℕ) < b.n then V ⟨_, hGb ⟨i, h⟩⟩ else 0
  let I := Fin (b.m + a.m) ⊕ Fin (b.n + a.m)
  let N := a.padM (b.m + a.m) (b.n + a.m) - b.padM (b.m + a.m) (b.n + a.m)
  let Z (x : I → (Fin (b.m + a.m) → ℝ) × (G → ℝ)) : Matrix I I ℝ := Matrix.of fun l k =>
    (1 : Matrix I I ℝ) l k + Sum.elim (x k).1 (A (x k).2 - B (x k).2 + N.mulVec (x k).1) l
  have hZ : Continuous fun x => (Z x).det := by
    refine Continuous.matrix_det (continuous_matrix fun l k => continuous_const.add ?_)
    rcases l with l | l
    · exact (continuous_apply l).comp (continuous_fst.comp (continuous_apply k))
    · have h1 (q : G) : Continuous fun x : I → (Fin (b.m + a.m) → ℝ) × (G → ℝ) => (x k).2 q :=
        (continuous_apply q).comp (continuous_snd.comp (continuous_apply k))
      refine (Continuous.sub ?_ ?_).add ((continuous_apply l).comp
        (continuous_const.matrix_mulVec (continuous_fst.comp (continuous_apply k))))
      · by_cases h : (l : ℕ) < a.n
        · simpa [A, h] using h1 _
        · simpa [A, h] using continuous_const
      · by_cases h : (l : ℕ) < b.n
        · simpa [B, h] using h1 _
        · simpa [B, h] using continuous_const
  let x (k : I) : U × (Fin (b.m + a.m) → ℝ) := Border.solve D (U0 : Set U) (b.padψ (b.m + a.m))
    (b.padQ (b.n + a.m)) (b.padM (b.m + a.m) (b.n + a.m)) (Sum.elim
      (fun j => (a.padψ (b.m + a.m) j - b.padψ (b.m + a.m) j, (0 : Fin (b.n + a.m) → ℝ)))
      (fun i => ((0 : T), Pi.single i (1 : ℝ))) k)
  have hx (k : I) := solve_pad_spec ha hb k
  let z (k : I) : (Fin (b.m + a.m) → ℝ) × (G → ℝ) := ((x k).2, fun q => q.1 (x k).1)
  have h1 : relSign D (U0 : Set U) T0 Q0 a b = SignType.sign (Z z).det :=
    relSign_eq hR.isLinearMap ha hb hμ hν rfl rfl
  have h2 : (Z z).det ≠ 0 :=
    Border.IsUniquelySolvable.det_compMatrix_ne_zero hR.isLinearMap
      (ha.isUniquelySolvable_pad b.m hμ hν) (hb.isUniquelySolvable_pad a.m rfl rfl)
  have h3 : ∀ᶠ y in 𝓝 z, SignType.sign (Z y).det = SignType.sign (Z z).det :=
    (ContinuousAt.comp (f := fun y => (Z y).det) (continuousAt_sign_of_ne_zero h2)
      hZ.continuousAt).eventually (p := fun s => s = SignType.sign (Z z).det)
        (by simp [nhds_discrete])
  obtain ⟨η, hη, h4⟩ := Metric.eventually_nhds_iff.1 h3
  have h5 (k : I) := R.eventually_abs_sub_lt hR hL hb hFb hGb hGQ (compCoeff a b ha.1 hb.1 k)
    (u₀ := ⟨(x k).1, (hx k).1⟩) (p₀ := fun j => (x k).2 (Fin.castAdd a.m j))
      ((hx k).2.1.trans (sum_compCoeff hFa hFb k fun f => f).symm) hη
  filter_upwards [eventually_all.2 h5] with ε hε U' T' _ _ _ _ U0' T0' Q0' D' Ψ Θ hl h ha' hb'
  let x' (k : I) : U' × (Fin (b.m + a.m) → ℝ) := Border.solve D' (U0' : Set U')
    ((carryBorder Ψ Θ b).padψ (b.m + a.m)) ((carryBorder Ψ Θ b).padQ (b.n + a.m))
      (b.padM (b.m + a.m) (b.n + a.m)) (Sum.elim (fun j => ((carryBorder Ψ Θ a).padψ (b.m + a.m) j -
        (carryBorder Ψ Θ b).padψ (b.m + a.m) j, (0 : Fin (b.n + a.m) → ℝ)))
          (fun i => ((0 : T'), Pi.single i (1 : ℝ))) k)
  have hx' (k : I) := solve_pad_spec ha' hb' k
  have h6 : relSign D' (U0' : Set U') T0' Q0' (carryBorder Ψ Θ a) (carryBorder Ψ Θ b) =
      SignType.sign (Z fun k => ((x' k).2, fun q => Θ q.1 (x' k).1)).det :=
    relSign_eq hl ha' hb' hμ hν rfl rfl
  rw [h1, h6, h4]
  refine (dist_pi_lt_iff hη).2 fun k => ?_
  obtain ⟨h7, h8⟩ := hε k h (x' k).1 (hx' k).1 (fun j => (x' k).2 (Fin.castAdd a.m j))
    ((hx' k).2.1.trans (sum_compCoeff hFa hFb k Ψ).symm)
      fun i => ((hx' k).2.2.1 i).trans ((hx k).2.2.1 i).symm
  refine max_lt ((dist_pi_lt_iff hη).2 fun j => ?_) ((dist_pi_lt_iff hη).2 fun q => h8 q q.2)
  refine Fin.addCases (fun j => h7 j) (fun j => ?_) j
  have h9 : (x' k).2 (Fin.natAdd b.m j) = (x k).2 (Fin.natAdd b.m j) :=
    ((hx' k).2.2.2 j).trans ((hx k).2.2.2 j).symm
  exact (dist_eq_zero.2 h9).trans_lt hη

/-- A chain of framings along a path, with vectors in `T1` and functions in `Q1`. -/
private theorem Realisation.exists_chain [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t))
    (hc : ContinuousOn L (Icc 0 1)) {T1 : Submodule ℝ T} {Q1 : Set (U → ℝ)}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b : Border U T, b.IsFraming (D t) U0 T0 Q0 ∧ (∀ j, b.ψ j ∈ T1) ∧
      ∀ i, (fun u => b.Q u i) ∈ Q1) {f g : Border U T} {σ : ℤ}
    (h : TransportSign D U0 T0 Q0 f g σ) : ∃ (N : ℕ) (r : Fin (N + 2) → ℝ)
      (b : Fin (N + 1) → Border U T), r 0 = 0 ∧ r (Fin.last (N + 1)) = 1 ∧ StrictMono r ∧
      (∀ i j, (b i).ψ j ∈ T1) ∧ (∀ i j, (fun u => (b i).Q u j) ∈ Q1) ∧
      (∀ i : Fin (N + 1), ∀ t ∈ Icc (r i.castSucc) (r i.succ), (b i).IsFraming (D t) U0 T0 Q0) ∧
      relSign (D 0) (U0 : Set U) T0 Q0 f (b 0) * (∏ i : Fin N,
        relSign (D (r i.succ.castSucc)) (U0 : Set U) T0 Q0 (b i.castSucc) (b i.succ)) *
          relSign (D 1) (U0 : Set U) T0 Q0 (b (Fin.last N)) g = σ := by
  obtain ⟨N, r, b, h0, h1, hr, hb'⟩ := exists_strictMono_forall_mem_Icc_of_eventually
    (S := fun (b : Border U T) t => b.IsFraming (D t) U0 T0 Q0 ∧ (∀ j, b.ψ j ∈ T1) ∧
      ∀ i, (fun u => b.Q u i) ∈ Q1) fun t ht =>
    let ⟨b, h1, h2⟩ := hb t ht
    ⟨b, (R.eventually_isFraming hR hL hc ht h1).mono fun _ h3 => ⟨h3, h2⟩⟩
  have hI (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (mem_Icc_of_subdivision h0 h1 hr _).1 (mem_Icc_of_subdivision h0 h1 hr _).2
  have hb0 (i : Fin (N + 1)) := (hb' i _ (left_mem_Icc.2 (hr i.castSucc_lt_succ).le)).2
  have hb1 (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (r i.castSucc) (r i.succ)) := (hb' i t ht).1
  exact ⟨N, r, b, h0, h1, hr, fun i => (hb0 i).1, fun i => (hb0 i).2, hb1,
    TransportSign.eq_sign ⟨fun t ht => R.isLinearOn (hR t ht), N, r, b, h0, h1, hr, hb1,
      fun i w hw y => R.continuousOn_solve (fun t ht => hR t (hI i ht)) (fun t ht => hL t (hI i ht))
        (hc.mono (hI i)) (hb1 i) w hw y, rfl⟩ h⟩

/-- **Near maps have the same signs.** -/
theorem Realisation.exists_forall_transportSign [CompleteSpace W] [CompleteSpace E]
    (R : Realisation U0 T0 Q0 W E) {D : ℝ → U → T} {L : ℝ → W →L[ℝ] E}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, R.Realises (D t) (L t)) (hL : ∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L t))
    (hc : ContinuousOn L (Icc 0 1)) {T1 : Submodule ℝ T} (hT : T1 ≤ T0) {Q1 : Set (U → ℝ)}
    (hQ : Q1 ⊆ Q0) (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∃ b : Border U T, b.IsFraming (D t) U0 T0 Q0 ∧
      (∀ j, b.ψ j ∈ T1) ∧ ∀ i, (fun u => b.Q u i) ∈ Q1)
    {f g : Border U T} (hf : (∀ j, f.ψ j ∈ T1) ∧ ∀ i, (fun u => f.Q u i) ∈ Q1)
    (hg : (∀ j, g.ψ j ∈ T1) ∧ ∀ i, (fun u => g.Q u i) ∈ Q1) {σ : ℤˣ}
    (h : TransportSign D U0 T0 Q0 f g σ) :
    ∃ (F : Finset T0) (G : Finset (U → ℝ)) (ε : ℝ), (∀ f ∈ F, f.1 ∈ T1) ∧ ↑G ⊆ Q1 ∧ 0 < ε ∧
      ∀ {U' : Type u₁} {T' : Type u₂} {W' : Type u₃} {E' : Type u₄} [AddCommGroup U'] [Module ℝ U']
        [AddCommGroup T'] [Module ℝ T'] [NormedAddCommGroup W'] [NormedSpace ℝ W']
        [CompleteSpace W'] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
        {U0' : Submodule ℝ U'} {T0' : Submodule ℝ T'} {Q0' : Set (U' → ℝ)}
        (R' : Realisation U0' T0' Q0' W' E') {D' : ℝ → U' → T'} {L' : ℝ → W' →L[ℝ] E'},
        (∀ t ∈ Icc (0 : ℝ) 1, R'.Realises (D' t) (L' t)) →
        (∀ t ∈ Icc (0 : ℝ) 1, IsFredholm (L' t) ∧
          (L' t).toLinearMap.index = (L t).toLinearMap.index) →
        ContinuousOn L' (Icc 0 1) → ∀ {Ψ : T → T'} {Θ : (U → ℝ) → U' → ℝ}, (∀ f ∈ F, Ψ f ∈ T0') →
        (∀ q ∈ G, Θ q ∈ Q0') → IsNear R L F G ε D' U0' Ψ Θ →
        TransportSign D' U0' T0' Q0' (carryBorder Ψ Θ f) (carryBorder Ψ Θ g) σ := by
  obtain ⟨N, r, b, h0, h1, hr, hψ, hQb, hb, hσ⟩ := R.exists_chain hR hL hc hb h
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hI (i : Fin (N + 1)) : Icc (r i.castSucc) (r i.succ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (mem_Icc_of_subdivision h0 h1 hr _).1 (mem_Icc_of_subdivision h0 h1 hr _).2
  have hσ0 := σ.ne_zero
  rw [← hσ, mul_ne_zero_iff, mul_ne_zero_iff] at hσ0
  have hf0 := (isFraming_of_relSign_ne_zero hσ0.1.1).1
  have hg1 := (isFraming_of_relSign_ne_zero hσ0.2).2.1
  -- the vectors and the functions of the chain
  let A : Set T := range f.ψ ∪ range g.ψ ∪ ⋃ i, range (b i).ψ
  have hA : A.Finite := ((finite_range _).union (finite_range _)).union
    (finite_iUnion fun i => finite_range _)
  let B : Set (U → ℝ) := range (fun i u => f.Q u i) ∪ range (fun i u => g.Q u i) ∪
    ⋃ i, range fun j u => (b i).Q u j
  have hB : B.Finite := ((finite_range _).union (finite_range _)).union
    (finite_iUnion fun i => finite_range _)
  let F : Finset T0 := (hA.preimage Subtype.val_injective.injOn).toFinset
  let G : Finset (U → ℝ) := hB.toFinset
  have hF {x : T0} (hx : x.1 ∈ A) : x ∈ F := (Finite.mem_toFinset _).2 hx
  have hG {q : U → ℝ} (hq : q ∈ B) : q ∈ G := (Finite.mem_toFinset _).2 hq
  have hGQ : ↑G ⊆ Q1 := by
    rintro q hq
    rcases (Finite.mem_toFinset _).1 hq with (⟨j, rfl⟩ | ⟨j, rfl⟩) | hq
    · exact hf.2 j
    · exact hg.2 j
    · obtain ⟨i, j, rfl⟩ := mem_iUnion.1 hq
      exact hQb i j
  have hFT (x) (hx : x ∈ F) : x.1 ∈ T1 := by
    rcases (Finite.mem_toFinset _).1 hx with (⟨j, hj⟩ | ⟨j, hj⟩) | hx
    · exact hj ▸ hf.1 j
    · exact hj ▸ hg.1 j
    · obtain ⟨i, j, hj⟩ := mem_iUnion.1 hx
      exact hj ▸ hψ i j
  have af (j) : f.ψ j ∈ A := .inl (.inl ⟨j, rfl⟩)
  have ag (j) : g.ψ j ∈ A := .inl (.inr ⟨j, rfl⟩)
  have ab (i j) : (b i).ψ j ∈ A := .inr (mem_iUnion.2 ⟨i, j, rfl⟩)
  have bf (j) : (fun u => f.Q u j) ∈ B := .inl (.inl ⟨j, rfl⟩)
  have bg (j) : (fun u => g.Q u j) ∈ B := .inl (.inr ⟨j, rfl⟩)
  have bb (i j) : (fun u => (b i).Q u j) ∈ B := .inr (mem_iUnion.2 ⟨i, j, rfl⟩)
  have hbr (i : Fin (N + 1)) := hb i _ (right_mem_Icc.2 (hr i.castSucc_lt_succ).le)
  have hbl (i : Fin (N + 1)) := hb i _ (left_mem_Icc.2 (hr i.castSucc_lt_succ).le)
  have hb0 : (b 0).IsFraming (D 0) U0 T0 Q0 := by simpa [h0] using hbl 0
  have hb1 : (b (Fin.last N)).IsFraming (D 1) U0 T0 Q0 := by simpa [h1] using hbr (Fin.last N)
  -- framings and relative signs
  have e1 (i : Fin (N + 1)) := R.eventually_isFraming_carryBorder isCompact_Icc
    (fun t ht => hR t (hI i ht)) (fun t ht => hL t (hI i ht)) (hc.mono (hI i))
    (fun j => hT (hψ i j)) (fun j => hQ (hQb i j)) (hb i) (F := F) (G := G) (fun j => hF (ab i j))
    fun j => hG (bb i j)
  have e2 {c : Border U T} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hct : c.IsFraming (D t) U0 T0 Q0)
      (ac : ∀ j, c.ψ j ∈ A) (bc : ∀ j, (fun u => c.Q u j) ∈ B) :=
    R.eventually_isFraming_carryBorder (S := {t}) isCompact_singleton
      (fun s hs => mem_singleton_iff.1 hs ▸ hR t ht) (fun s hs => mem_singleton_iff.1 hs ▸ hL t ht)
      (hc.mono (singleton_subset_iff.2 ht)) hct.1 hct.2.1 (fun s hs => mem_singleton_iff.1 hs ▸ hct)
      (F := F) (G := G) (fun j => hF (ac j)) fun j => hG (bc j)
  have e3 {c c' : Border U T} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hct : c.IsFraming (D t) U0 T0 Q0)
      (hct' : c'.IsFraming (D t) U0 T0 Q0) (ac : ∀ j, c.ψ j ∈ A) (bc : ∀ j, (fun u => c.Q u j) ∈ B)
      (ac' : ∀ j, c'.ψ j ∈ A) (bc' : ∀ j, (fun u => c'.Q u j) ∈ B) :=
    R.eventually_relSign_carryBorder (hR t ht) (hL t ht) hct hct' (F := F) (G := G)
      (fun j => hF (ac j)) (fun j => hF (ac' j)) (fun j => hG (bc j)) (fun j => hG (bc' j))
      fun q hq => hQ (hGQ hq)
  obtain ⟨ε, ⟨⟨⟨⟨⟨e4, e5⟩, e6⟩, e7⟩, e8⟩, e9⟩, hε⟩ := ((((((eventually_all.2 e1).and
    (e2 m0 hf0 af bf)).and (e2 m1 hg1 ag bg)).and (e3 m0 hf0 hb0 af bf (ab _) (bb _))).and
      (eventually_all.2 fun i : Fin N => e3 (mem_Icc_of_subdivision h0 h1 hr i.succ.castSucc)
        (hbr i.castSucc) (hbl i.succ) (ab _) (bb _) (ab _) (bb _))).and
          (e3 m1 hb1 hg1 (ab _) (bb _) ag bg)).and self_mem_nhdsWithin |>.exists
  refine ⟨F, G, ε, hFT, hGQ, hε, ?_⟩
  intro U' T' W' E' _ _ _ _ _ _ _ _ _ _ U0' T0' Q0' R' D' L' hR' hL' hc' Ψ Θ hΨ hΘ hn
  have k1 (i : Fin (N + 1)) (t : ℝ) (ht : t ∈ Icc (r i.castSucc) (r i.succ)) :
      (carryBorder Ψ Θ (b i)).IsFraming (D' t) U0' T0' Q0' :=
    e4 i R' (hR' t (hI i ht)) (hL' t (hI i ht)).1 t ht (hL' t (hI i ht)).2 hΨ hΘ (hn t (hI i ht))
  have k2 := e5 R' (hR' 0 m0) (hL' 0 m0).1 0 rfl (hL' 0 m0).2 hΨ hΘ (hn 0 m0)
  have k3 := e6 R' (hR' 1 m1) (hL' 1 m1).1 1 rfl (hL' 1 m1).2 hΨ hΘ (hn 1 m1)
  refine ⟨fun t ht => R'.isLinearOn (hR' t ht), N, r, fun i => carryBorder Ψ Θ (b i), h0, h1, hr,
    k1, fun i w hw y => R'.continuousOn_solve (fun t ht => hR' t (hI i ht))
      (fun t ht => (hL' t (hI i ht)).1) (hc'.mono (hI i)) (k1 i) w hw y, ?_⟩
  have kr (i : Fin (N + 1)) := k1 i _ (right_mem_Icc.2 (hr i.castSucc_lt_succ).le)
  have kl (i : Fin (N + 1)) := k1 i _ (left_mem_Icc.2 (hr i.castSucc_lt_succ).le)
  rw [← hσ, e7 (hR' 0 m0).isLinearMap (hn 0 m0) k2 (by simpa [h0] using kl 0),
    e9 (hR' 1 m1).isLinearMap (hn 1 m1) (by simpa [h1] using kr (Fin.last N)) k3]
  refine congrArg (· * _) (congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_))
  have hi := mem_Icc_of_subdivision h0 h1 hr i.succ.castSucc
  exact e8 i (hR' _ hi).isLinearMap (hn _ hi) (kr i.castSucc) (kl i.succ)

end FloerAnalysis.Orientation
