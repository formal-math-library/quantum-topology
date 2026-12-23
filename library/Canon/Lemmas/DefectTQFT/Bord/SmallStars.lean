/-
Subdivisions of labelled complexes with small stars.
-/
import Canon.Lemmas.DefectTQFT.Bord.LinearCharts

/-!
# Subdivisions with small stars

After a subdivision the stars of the simplices that meet a closed set lie in a given neighbourhood.

## Main results

* `DefectTQFT.StratifiedComplex.exists_small_simplices`: subdivisions with small simplices.
* `DefectTQFT.StratifiedComplex.exists_stars_subset`: subdivisions with small stars.
-/

open Finset Metric

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- A complex has subdivisions with small simplices. -/
theorem exists_small_simplices (S : StratifiedComplex L c) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (C : R.Space ≃ₜ S.Space),
      IsLinearChart R S g C ∧ ∀ s ∈ R.faces, ∀ x y : R.Space, R.support x.1 ⊆ s →
        R.support y.1 ⊆ s → ∀ v, (C y).1 v ≤ (C x).1 v + ε := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let ℓ : ℕ × ℕ → (ℕ → ℝ) →ᵃ[ℝ] ℝ := fun q =>
    (LinearMap.proj q.1 : (ℕ → ℝ) →ₗ[ℝ] ℝ).toAffineMap -
      AffineMap.const ℝ _ ((q.2 : ℝ) / (N + 1))
  obtain ⟨K, hK, hsp, -, hsign⟩ := S.realisation.exists_subdivision_sign_of_finite
    (finite_faces_realisation S)
    (((S.vertexFinset ×ˢ range (N + 3)).finite_toSet).image ℓ)
  obtain ⟨R, g, C, -, hRf, -, hC, hlab, -, htop⟩ :=
    exists_complex_of_triangulation S K hK (hsp.trans (space_realisation S))
  refine ⟨R, g, C, ⟨hC, hlab, fun s t k hs ht hsT htT hsupp _ => ?_⟩,
    fun s hs x y hx hy v => ?_⟩
  · obtain ⟨V, hV, -, -, hVne, hsgn⟩ := htop s k hs hsT
    obtain rfl : V = t := eq_of_subset_of_card_le (fun l hl => by
      by_contra hlt
      obtain ⟨j, hj⟩ := hVne l hl
      exact hj (hsupp j l hlt)) (by omega)
    exact hsgn
  by_cases hv : v ∈ S.vertexFinset
  swap
  · rw [(C x).2.2.1 v hv, (C y).2.2.1 v hv]
    linarith
  have hmem : ∀ z : R.Space, R.support z.1 ⊆ s →
      (C z).1 ∈ convexHull ℝ (s.image g : Set (ℕ → ℝ)) := fun z hz => by
    rw [hC, evalAt_eq_sum R g z (subset_vertexFinset hs) hz]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => z.2.1 i)
      (sum_eq_one R z (subset_vertexFinset hs) hz)
      fun i hi => subset_convexHull ℝ _ (mem_coe.2 (mem_image_of_mem g hi))
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  have hx0 := (C x).2.1 v
  have hx1 : (C x).1 v ≤ 1 := by
    rw [← (C x).2.2.2.2]
    exact single_le_sum (fun i _ => (C x).2.1 i) hv
  set k := ⌊(N + 1) * (C x).1 v⌋₊ + 1 with hk
  have hk1 : (C x).1 v < k / (N + 1) := by
    rw [lt_div_iff₀ hN0, hk, mul_comm]
    exact_mod_cast Nat.lt_floor_add_one _
  have hk2 : (k : ℝ) / (N + 1) ≤ (C x).1 v + 1 / (N + 1) := by
    rw [div_le_iff₀ hN0, add_mul, one_div, inv_mul_cancel₀ hN0.ne', hk, mul_comm ((C x).1 v)]
    push_cast
    linarith [Nat.floor_le (mul_nonneg hN0.le hx0)]
  have hkN : k ∈ range (N + 3) := by
    have : ⌊(N + 1) * (C x).1 v⌋₊ ≤ N + 1 := Nat.floor_le_of_le (by push_cast; nlinarith)
    exact mem_range.2 (by omega)
  have h := hsign _ (hRf s hs) (ℓ (v, k)) ⟨(v, k), mem_coe.2 (mem_product.2 ⟨hv, hkN⟩), rfl⟩
  have hl : ∀ z : ℕ → ℝ, ℓ (v, k) z = z v - k / (N + 1) := fun z => rfl
  rcases h with h | h
  · have := h _ (hmem x hx)
    rw [hl] at this
    linarith
  · have := h _ (hmem y hy)
    rw [hl] at this
    linarith

/-- After a subdivision the stars of the simplices that meet a closed set lie in a given
neighbourhood. -/
theorem exists_stars_subset {S : StratifiedComplex L c} {F O : Set S.Space} (hF : IsClosed F)
    (hO : IsOpen O) (hFO : F ⊆ O) :
    ∃ (R : StratifiedComplex L c) (g : ℕ → ℕ → ℝ) (C : R.Space ≃ₜ S.Space),
      IsLinearChart R S g C ∧ ∀ x y : R.Space, C x ∈ F →
        (R.support x.1 ∩ R.support y.1).Nonempty → C y ∈ O := by
  let π : S.Space → S.vertexFinset → ℝ := fun x v => x.1 v
  have hπ : Continuous π :=
    continuous_pi fun v => (continuous_apply v.1).comp continuous_subtype_val
  have hinj : Function.Injective π := fun x y h => Subtype.ext (funext fun v => by
    by_cases hv : v ∈ S.vertexFinset
    · exact congrFun h ⟨v, hv⟩
    · rw [x.2.2.1 v hv, y.2.2.1 v hv])
  obtain ⟨δ, hδ, hdisj⟩ := ((Set.disjoint_image_iff hinj).2 (Set.disjoint_compl_right_iff_subset.2
    hFO)).exists_thickenings (hF.isCompact.image hπ) (hO.isClosed_compl.isCompact.image hπ).isClosed
  obtain ⟨R, g, C, hC, h⟩ := exists_small_simplices S (ε := δ / 3) (by positivity)
  refine ⟨R, g, C, hC, fun x y hx ⟨v, hv⟩ => by_contra fun hy => ?_⟩
  obtain ⟨hvx, hvy⟩ := mem_inter.1 hv
  obtain ⟨z, hz⟩ := exists_support_eq (mem_vertices_of_mem x.2.2.2.1 hvx)
  have hzx : R.support z.1 ⊆ R.support x.1 := hz ▸ singleton_subset_iff.2 hvx
  have hzy : R.support z.1 ⊆ R.support y.1 := hz ▸ singleton_subset_iff.2 hvy
  have hd : dist (π (C x)) (π (C y)) < δ := by
    refine (dist_pi_lt_iff hδ).2 fun v => ?_
    have h1 := h _ x.2.2.2.1 x z subset_rfl hzx v
    have h2 := h _ x.2.2.2.1 z x hzx subset_rfl v
    have h3 := h _ y.2.2.2.1 z y hzy subset_rfl v
    have h4 := h _ y.2.2.2.1 y z subset_rfl hzy v
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact Set.disjoint_left.1 hdisj (mem_thickening_iff.2 ⟨_, Set.mem_image_of_mem π hx,
    by rwa [dist_comm]⟩) (self_subset_thickening hδ _ (Set.mem_image_of_mem π hy))

end DefectTQFT.StratifiedComplex
