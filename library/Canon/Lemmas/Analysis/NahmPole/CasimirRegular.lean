/-
The Casimir of a principal su(2) in a Lie algebra with an invariant inner product.
-/
import Canon.Lemmas.Analysis.NahmPole.CasimirLadder

/-!
# Regular triples with integral speeds

Let `β` be the bracket of a Lie algebra with an invariant inner product and no centre, and `t` a
triple in it.  If the centraliser `K` of `t 2` has the least possible dimension, it is commutative:
`β (t 2 + s x)` has its zeros in `K` for small `s`.  So `β z`, for a common zero `z` of the
triple, commutes with the triple and kills `K`, and its image is an invariant subspace on which
`β (t 2)` is injective.  With integral speeds the ladder there would have its bottom above zero,
which the two values of the Casimir at the ends exclude.  Hence `z` is central, so zero, and the
Casimir is at least two.

## Main results

* `NahmPole.commutator_eq_zero_of_regular`: the centraliser is commutative.
* `NahmPole.eq_zero_of_regular`: the triple has no common zero.
* `NahmPole.two_mul_le_casimir_of_regular`: the Casimir is at least two.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace NahmPole

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A subspace invariant under a triple, on which `c 2` is injective with integral speeds, is
zero. -/
theorem eq_bot_of_integral {c : Fin 3 → V →ₗ[ℝ] V} (hc : ∀ a p q, ⟪c a p, q⟫ = -⟪p, c a q⟫)
    (hb : IsTriple c) {W : Submodule ℝ V} (hinv : ∀ a, ∀ p ∈ W, c a p ∈ W)
    (hinj : ∀ p ∈ W, c 2 p = 0 → p = 0)
    (hint : ∀ (p : V) (r : ℝ), c 2 (c 2 p) = r • p → p ≠ 0 → ∃ n : ℤ, r = -(n : ℝ) ^ 2) :
    W = ⊥ := by
  by_contra hW
  obtain ⟨m, hm, p, hp, -, -, hp0, -, hC, hmax⟩ :=
    exists_top hc hb hW hinv fun p hp h => hinj p hp (h 2)
  set lam := m * (m + 1)
  set W' := W ⊓ Module.End.eigenspace (casimirMap c) lam
  have hev : ∀ x ∈ W', casimir c x = lam • x := fun x hx => by
    rw [← casimirMap_apply, Module.End.mem_eigenspace_iff.1 hx.2]
  have hpW' : p ∈ W' := ⟨hp, Module.End.mem_eigenspace_iff.2 (by rw [casimirMap_apply, hC])⟩
  have hinv' : ∀ a, ∀ x ∈ W', c a x ∈ W' := fun a x hx => ⟨hinv a x hx.1,
    Module.End.mem_eigenspace_iff.2 (by rw [casimirMap_apply, casimir_comm hb, hev x hx, map_smul])⟩
  set T := {n : ℝ | 0 < n ∧ ∃ p ∈ W', ∃ q ∈ W', p ≠ 0 ∧ IsWeightPair c n p q}
  have hT : T.Nonempty := by
    rcases exists_speed hc (W := W') (fun h => hp0 ((Submodule.mem_bot ℝ).1 (h ▸ hpW')))
      (hinv' 2) with ⟨x, hx, hx0, hx2⟩ | ⟨n, hn, h⟩
    exacts [absurd (hinj x hx.1 hx2) hx0, ⟨n, hn, h⟩]
  obtain ⟨n, ⟨hn, x, hx, y, hy, hx0, h⟩, hmin⟩ := T.exists_min_image id (finite_speeds W') hT
  obtain ⟨k, hk⟩ := hint x _ h.sq_apply hx0
  have hk1 : 1 ≤ n := by
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp [hn.ne'] at hk
    have : (1 : ℤ) ≤ k ^ 2 := by nlinarith [Int.one_le_abs hk0, sq_abs k]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast this
    nlinarith
  have hd := h.reverse.raise hb
  set u := c 0 x - c 1 (-y)
  set v := c 0 (-y) + c 1 x
  have huW : u ∈ W' := W'.sub_mem (hinv' 0 x hx) (hinv' 1 _ (W'.neg_mem hy))
  have hvW : v ∈ W' := W'.add_mem (hinv' 0 _ (W'.neg_mem hy)) (hinv' 1 x hx)
  have huv : u = 0 ∧ v = 0 := by
    rcases hk1.eq_or_lt with h1 | h1
    · exact ⟨hinj u huW.1 (by rw [hd.1, ← h1]; simp), hinj v hvW.1 (by rw [hd.2, ← h1]; simp)⟩
    have hu : u = 0 := by
      by_contra hu
      have := hmin (n - 1) ⟨by linarith, u, huW, -v, W'.neg_mem hvW, hu,
        by simpa [sub_eq_add_neg, add_comm] using hd.reverse⟩
      simp only [id_eq] at this
      linarith
    exact ⟨hu, (smul_eq_zero.1 (by rw [← hd.1, hu, map_zero])).resolve_left (by linarith)⟩
  have hC' := h.reverse.casimir_eq hb (sub_eq_zero.1 huv.1) (eq_neg_of_add_eq_zero_left huv.2)
  rw [hev x hx] at hC'
  have := smul_left_injective ℝ hx0 hC'
  have hnm := hmax n hn x hx.1 y hy.1 hx0 h
  nlinarith

variable {β : V →ₗ[ℝ] V →ₗ[ℝ] V}

/-- The centraliser of an element with the least centraliser is commutative. -/
theorem commutator_eq_zero_of_regular (hskew : ∀ x p q, ⟪β x p, q⟫ = -⟪p, β x q⟫)
    (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z)) {h : V}
    (hreg : ∀ y, Module.finrank ℝ (LinearMap.ker (β h)) ≤ Module.finrank ℝ (LinearMap.ker (β y)))
    {x y : V} (hx : β h x = 0) (hy : β h y = 0) : β x y = 0 := by
  set K := LinearMap.ker (β h)
  have hK : ∀ p ∈ K, β x p ∈ K := fun p hp => by
    rw [LinearMap.mem_ker, hjac, hx, LinearMap.mem_ker.1 hp]
    simp
  have hKo : ∀ p ∈ Kᗮ, β x p ∈ Kᗮ := fun p hp => by
    rw [Submodule.mem_orthogonal]
    intro q hq
    rw [← neg_neg ⟪q, β x p⟫, ← hskew]
    simp [Submodule.inner_right_of_mem_orthogonal (hK q hq) hp]
  obtain ⟨κ, -, hκ⟩ := LinearMap.exists_antilipschitzWith (β h ∘ₗ Kᗮ.subtype)
    (LinearMap.ker_eq_bot'.2 fun p hp => Subtype.ext
      (Submodule.disjoint_def.1 K.orthogonal_disjoint _ hp p.2))
  set f := LinearMap.toContinuousLinearMap (β x) with hf
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℝ, 0 < s ∧ s * (κ * ‖f‖) < 1 :=
    ⟨(κ * ‖f‖ + 1)⁻¹, by positivity, by rw [inv_mul_lt_one₀ (by positivity)]; linarith⟩
  have hle : LinearMap.ker (β (h + s • x)) ≤ K := by
    intro p hp
    have hp' : β h p + s • β x p = 0 := by simpa using hp
    set p₀ := K.orthogonalProjectionOnto p
    set p₁ := p - p₀
    have hp₁ : p₁ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal p
    have e : (p₀ : V) + p₁ = p := by simp [p₁]
    have h1 : β h p₁ + s • β x p₁ = -(s • β x p₀) := by
      rw [← e] at hp'
      have e0 : β h p₀ = 0 := LinearMap.mem_ker.1 p₀.2
      simp only [map_add, smul_add, e0, zero_add] at hp'
      rw [eq_neg_iff_add_eq_zero, ← hp']
      abel
    have h2 : β h p₁ + s • β x p₁ ∈ Kᗮ := by
      refine Kᗮ.add_mem ?_ (Kᗮ.smul_mem s (hKo p₁ hp₁))
      rw [Submodule.mem_orthogonal]
      intro q hq
      rw [← neg_neg ⟪q, β h p₁⟫, ← hskew, LinearMap.mem_ker.1 hq]
      simp
    have h3 : β h p₁ + s • β x p₁ = 0 := Submodule.disjoint_def.1 K.orthogonal_disjoint _
      (h1 ▸ K.neg_mem (K.smul_mem s (hK _ p₀.2))) h2
    have h4 : ‖p₁‖ ≤ κ * ‖β h p₁‖ := by
      simpa [dist_eq_norm] using hκ.le_mul_dist ⟨p₁, hp₁⟩ 0
    have h5 : ‖β h p₁‖ ≤ s * (‖f‖ * ‖p₁‖) := by
      rw [eq_neg_of_add_eq_zero_left h3, norm_neg, norm_smul, Real.norm_of_nonneg hs0.le]
      exact mul_le_mul_of_nonneg_left (f.le_opNorm p₁) hs0.le
    have h6 : ‖p₁‖ ≤ s * (κ * ‖f‖) * ‖p₁‖ :=
      (h4.trans (mul_le_mul_of_nonneg_left h5 κ.coe_nonneg)).trans_eq (by ring)
    have h7 : p₁ = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg p₁])
    rw [← e, h7, add_zero]
    exact p₀.2
  have hy' : y ∈ LinearMap.ker (β (h + s • x)) :=
    (Submodule.eq_of_le_of_finrank_le hle (hreg _)).ge hy
  exact (smul_eq_zero.1 (by simpa [hy] using hy')).resolve_left hs0.ne'

/-- A triple whose third element has the least centraliser and integral speeds has no common zero
outside the centre. -/
theorem eq_zero_of_regular (hskew : ∀ x p q, ⟪β x p, q⟫ = -⟪p, β x q⟫)
    (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    (hcentre : ∀ z, (∀ y, β z y = 0) → z = 0) {t : Fin 3 → V}
    (hb : IsTriple fun a => β (t a))
    (hreg : ∀ y, Module.finrank ℝ (LinearMap.ker (β (t 2))) ≤
      Module.finrank ℝ (LinearMap.ker (β y)))
    (hint : ∀ (p : V) (r : ℝ), β (t 2) (β (t 2) p) = r • p → p ≠ 0 →
      ∃ n : ℤ, r = -(n : ℝ) ^ 2) {z : V} (hz : ∀ a, β (t a) z = 0) : z = 0 := by
  have hinv : ∀ a, ∀ p ∈ LinearMap.range (β z), β (t a) p ∈ LinearMap.range (β z) := by
    rintro a _ ⟨w, rfl⟩
    exact ⟨β (t a) w, by rw [hjac (t a) z w, hz a]; simp⟩
  have hinj : ∀ p ∈ LinearMap.range (β z), β (t 2) p = 0 → p = 0 := by
    rintro _ ⟨w, rfl⟩ hw
    refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
    rw [hskew, commutator_eq_zero_of_regular hskew hjac hreg (hz 2) hw]
    simp
  have := eq_bot_of_integral (c := fun a => β (t a)) (fun a => hskew (t a)) hb hinv hinj hint
  exact hcentre z fun y => (Submodule.mem_bot ℝ).1 (this ▸ LinearMap.mem_range_self _ y)

/-- **The Casimir of a regular triple with integral speeds is at least two.** -/
theorem two_mul_le_casimir_of_regular (hskew : ∀ x p q, ⟪β x p, q⟫ = -⟪p, β x q⟫)
    (hjac : ∀ x y z, β x (β y z) = β (β x y) z + β y (β x z))
    (hcentre : ∀ z, (∀ y, β z y = 0) → z = 0) {t : Fin 3 → V}
    (hb : IsTriple fun a => β (t a))
    (hreg : ∀ y, Module.finrank ℝ (LinearMap.ker (β (t 2))) ≤
      Module.finrank ℝ (LinearMap.ker (β y)))
    (hint : ∀ (p : V) (r : ℝ), β (t 2) (β (t 2) p) = r • p → p ≠ 0 →
      ∃ n : ℤ, r = -(n : ℝ) ^ 2) (p : V) :
    2 * ⟪p, p⟫ ≤ ⟪p, casimir (fun a => β (t a)) p⟫ := by
  refine two_mul_le_casimir (fun a => hskew (t a)) hb
    (fun z hz => eq_zero_of_regular hskew hjac hcentre hb hreg hint hz) (fun x hx => ?_) p
  by_contra hx0
  obtain ⟨n, hn⟩ := hint x _ hx hx0
  have h4 : (4 * n ^ 2 : ℤ) = 1 := by exact_mod_cast (by linarith : (4 * (n : ℝ) ^ 2 : ℝ) = 1)
  omega

end NahmPole
