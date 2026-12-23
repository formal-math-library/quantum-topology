/-
Groups of isometries that preserve a horoball.
-/
import Canon.Lemmas.Checks.RankTwoCusps
import Canon.Lemmas.Hyperbolic.IsometryClassification

/-!
# Isometries that preserve a horoball

An isometry of hyperbolic 3-space that maps a horoball onto itself keeps the heights over the point
at infinity of this horoball.  So a group of such isometries acts freely and properly
discontinuously as soon as it does so on the horoball, and two commuting independent elements of it
are translations in independent directions.
-/

open Set Filter Topology Metric
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups ComplexConjugate

noncomputable section

namespace ComparisonTheorems.CompleteEnd

/-- A matrix that maps the horoball of height one about infinity onto itself keeps the heights. -/
theorem lower_left_eq_zero_and_normSq_eq_one {A : SL(2, ℂ)}
    (h : ∀ p : UpperHalfSpace, 1 < (A • p).t ↔ 1 < p.t) :
    A 1 0 = 0 ∧ Complex.normSq (A 0 0) = 1 := by
  have hc := lower_left_eq_zero_of_forall_one_lt_smul_t A fun p hp => (h p).2 hp
  refine ⟨hc, ?_⟩
  have ht : ∀ t > 0, 1 < Complex.normSq (A 0 0) * t ↔ 1 < t := fun t ht => by
    have h1 := h (UpperHalfSpace.mk 0 t ht)
    rwa [smul_t_of_lower_left_eq_zero A hc] at h1
  have hpos : 0 < Complex.normSq (A 0 0) := by linarith [(ht 2 two_pos).2 one_lt_two]
  refine le_antisymm (not_lt.1 fun h1 => ?_) (not_lt.1 fun h1 => ?_)
  · exact lt_irrefl _ ((ht 1 one_pos).1 (h1.trans_eq (mul_one _).symm))
  · exact ((ht _ (inv_pos.2 hpos)).2 ((one_lt_inv₀ hpos).2 h1)).ne' (mul_inv_cancel₀ hpos.ne')

/-- An isometry that maps the horoball of height one about infinity onto itself is a motion of the
horizontal planes. -/
theorem exists_forall_apply_eq_mk {σ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ p, 1 < (σ p).t ↔ 1 < p.t) :
    ∃ L : ℂ → ℂ, ∀ p, σ p = UpperHalfSpace.mk (L p.z) p.t p.t_pos := by
  obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection σ
  · obtain ⟨hc, hA⟩ := lower_left_eq_zero_and_normSq_eq_one h
    exact ⟨fun z => A 0 0 ^ 2 * z + A 0 0 * A 0 1, fun p =>
      UpperHalfSpace.ext (smul_z_of_lower_left_eq_zero A hc p)
        ((smul_t_of_lower_left_eq_zero A hc p).trans (by rw [hA, one_mul]; rfl))⟩
  · obtain ⟨hc, hA⟩ := lower_left_eq_zero_and_normSq_eq_one (A := A) fun p => by
      have h2 : reflection (reflection p) = p := congrArg (· p) reflection_mul_reflection
      have h1 := h (reflection p)
      rwa [IsometryEquiv.mul_apply, h2] at h1
    exact ⟨fun z => A 0 0 ^ 2 * conj z + A 0 0 * A 0 1, fun p =>
      UpperHalfSpace.ext (smul_z_of_lower_left_eq_zero A hc _)
        ((smul_t_of_lower_left_eq_zero A hc _).trans (by rw [hA, one_mul]; rfl))⟩

/-- An isometry that maps a horoball onto itself is a motion of the horospheres about its point at
infinity. -/
theorem exists_forall_apply_smul_eq {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {k : SL(2, ℂ)}
    (h : γ '' horoball k = horoball k) :
    ∃ L : ℂ → ℂ, ∀ p, γ (k • p) = k • UpperHalfSpace.mk (L p.z) p.t p.t_pos := by
  have hmem : ∀ p, k • p ∈ horoball k ↔ 1 < p.t := fun p =>
    (MulAction.injective k).mem_set_image
  obtain ⟨L, hL⟩ := exists_forall_apply_eq_mk (σ := moebius k⁻¹ * γ * moebius k) fun p => by
    rw [← hmem, ← hmem p]
    show k • k⁻¹ • γ (k • p) ∈ _ ↔ _
    rw [smul_inv_smul]
    conv_lhs => rw [← h]
    exact γ.injective.mem_set_image
  exact ⟨L, fun p => inv_smul_eq_iff.1 (hL p)⟩

/-- An isometry that maps a horoball onto itself keeps the heights over its point at infinity. -/
theorem inv_smul_apply_t_of_image_horoball {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace} {k : SL(2, ℂ)}
    (h : γ '' horoball k = horoball k) (q : UpperHalfSpace) : (k⁻¹ • γ q).t = (k⁻¹ • q).t := by
  obtain ⟨L, hL⟩ := exists_forall_apply_smul_eq h
  rw [← smul_inv_smul k q, hL, inv_smul_smul, inv_smul_smul]
  rfl

/-- **Independent commuting isometries that keep a horoball.** Let two commuting isometries map a
horoball onto itself.  If the group that they generate acts freely and properly discontinuously on
this horoball and has rank two, then they are translations along the horoball in independent
directions. -/
theorem exists_shift_shift_of_horoball {a b : UpperHalfSpace ≃ᵢ UpperHalfSpace} {k : SL(2, ℂ)}
    (ha : a '' horoball k = horoball k) (hb : b '' horoball k = horoball k) (hab : a * b = b * a)
    (hfree : ∀ i j : ℤ, ∀ p ∈ horoball k, (a ^ i * b ^ j) p = p → i = 0 ∧ j = 0)
    (hpd : ∀ K ⊆ horoball k, IsCompact K →
      {n : ℤ × ℤ | ((a ^ n.1 * b ^ n.2) '' K ∩ K).Nonempty}.Finite) :
    ∃ w₁ w₂ : ℂ, LinearIndependent ℝ ![w₁, w₂] ∧ (∀ p, a (k • p) = k • shift w₁ p) ∧
      ∀ p, b (k • p) = k • shift w₂ p := by
  have hc : ∀ i j : ℤ, Commute (b ^ i) (a ^ j) := fun i j =>
    (show Commute b a from hab.symm).zpow_zpow i j
  -- the elements of the group are products of powers and keep the heights
  have hpow : ∀ γ ∈ Subgroup.closure {a, b}, ∃ n : ℤ × ℤ, γ = a ^ n.1 * b ^ n.2 := fun γ hγ => by
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      exacts [⟨(1, 0), by simp⟩, ⟨(0, 1), by simp⟩]
    | one => exact ⟨0, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨n, rfl⟩ := hx
      obtain ⟨n', rfl⟩ := hy
      exact ⟨n + n', by
        rw [Prod.fst_add, Prod.snd_add, zpow_add, zpow_add, (hc n.2 n'.1).mul_mul_mul_comm]⟩
    | inv x _ hx =>
      obtain ⟨n, rfl⟩ := hx
      exact ⟨-n, by
        rw [mul_inv_rev, ← zpow_neg, ← zpow_neg, Prod.fst_neg, Prod.snd_neg, (hc _ _).eq]⟩
  have himg : ∀ γ ∈ Subgroup.closure {a, b}, γ '' horoball k = horoball k := fun γ hγ => by
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      exacts [ha, hb]
    | one => exact image_id _
    | mul x y _ _ hx hy => rw [IsometryEquiv.coe_mul, image_comp, hy, hx]
    | inv x _ hx =>
      conv_lhs => rw [← hx]
      rw [← image_comp, ← IsometryEquiv.coe_mul, inv_mul_cancel]
      exact image_id _
  -- so raising the points commutes with the group
  let up : UpperHalfSpace → UpperHalfSpace := fun p =>
    UpperHalfSpace.mk p.z (p.t + 1) (add_pos p.t_pos one_pos)
  have hup : ∀ p, k • up p ∈ horoball k := fun p => ⟨_, lt_add_of_pos_left 1 p.t_pos, rfl⟩
  have hupγ : ∀ γ ∈ Subgroup.closure {a, b}, ∀ p q, γ (k • p) = k • q →
      γ (k • up p) = k • up q := fun γ hγ p q h => by
    obtain ⟨L, hL⟩ := exists_forall_apply_smul_eq (himg γ hγ)
    rw [hL, smul_left_cancel_iff] at h
    rw [hL, ← h]
    rfl
  have hcont : Continuous up := isOpenEmbedding_coords.isInducing.continuous_iff.2
    ((continuous_fst.comp continuous_coords).prodMk
      ((continuous_snd.comp continuous_coords).add continuous_const))
  refine Checks.exists_shift_shift_of_commute (Γ := Subgroup.closure {a, b}) (fun γ hγ p hp => ?_)
    (fun c r => ?_) (Subgroup.subset_closure (Or.inl rfl)) (Subgroup.subset_closure (Or.inr rfl))
    hab (fun i j h => hfree i j _ (hup (UpperHalfSpace.mk 0 1 one_pos)) (by rw [h]; rfl)) ?_
  · obtain ⟨n, rfl⟩ := hpow γ hγ
    obtain ⟨q, rfl⟩ : ∃ q, k • q = p := ⟨_, smul_inv_smul k p⟩
    obtain ⟨h1, h2⟩ := hfree _ _ _ (hup q) (hupγ _ hγ q q hp)
    rw [h1, h2, zpow_zero, zpow_zero, one_mul]
  · have hK : IsCompact ((fun p => k • up (k⁻¹ • p)) '' closedBall c r) :=
      (isCompact_closedBall c r).image
        ((moebius k).continuous.comp (hcont.comp (moebius k⁻¹).continuous))
    refine ((hpd _ (image_subset_iff.2 fun p _ => hup _) hK).image
      fun n : ℤ × ℤ => a ^ n.1 * b ^ n.2).subset ?_
    rintro γ ⟨hγ, _, ⟨p, hp, rfl⟩, hγp⟩
    obtain ⟨n, rfl⟩ := hpow γ hγ
    refine ⟨n, ⟨_, ⟨_, mem_image_of_mem _ hp, rfl⟩, _, hγp, ?_⟩, rfl⟩
    exact (hupγ _ hγ _ _ (by rw [smul_inv_smul, smul_inv_smul])).symm
  · have e : closedHoroball k = closure (horoball k) := (closure_image_smul_setOf_one_lt_t k).symm
    rw [e]
    exact (a.toHomeomorph.image_closure _).trans (congrArg closure ha)

end ComparisonTheorems.CompleteEnd

end
