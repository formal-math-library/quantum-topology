/-
Consistency of the single-index constructions of the global basis of `f`.
-/
import Canon.Lemmas.Crystal.Global.FormLattice
import Canon.Lemmas.Crystal.Global.Kernel
import Canon.Lemmas.Crystal.Global.RationalStrings
import Canon.Lemmas.Crystal.HighestWeight
import Canon.Lemmas.QuantumGroup.IntegrableForm
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# Consistency of the single-index constructions

In the construction of the global basis of the negative part `f` by induction on the height,
the members of weight `ξ` are first produced one index `i` at a time, inside the span `M_i` of
the products `θ_i^(s) y`, `s ≥ 1`, with `y` in the rational form.  This file shows that two such
members, produced for two indices `i` and `j`, are equal as soon as they have the same class
modulo `q L(∞)`.

* `QuantumGroup.LusztigAlgebraB.exists_eq_mul_theta_of_mem_lowerForm`: a bar-invariant element
  `G` of `M_i ∩ L(∞)` of weight `ξ` that is congruent modulo `q L(∞)` to a monomial
  `f̃_{i₁} ⋯ f̃_{iᵣ} f̃_k 1` is a right multiple `R θ_k`.  Indeed, for the weight `λ` with
  `⟨h_k, λ⟩ = 0` and `⟨h_j, λ⟩ = ξ_j` for `j ≠ k`, the vector `G • v_λ` is bar-invariant, lies in
  `q L(λ)` and in the corresponding span of `V(λ)`, hence vanishes, and the kernel of
  `P ↦ P • v_λ` in weight `ξ` consists of right multiples of `θ_k`.
* `QuantumGroup.LusztigAlgebraB.eq_of_sub_mem_of_mem_lowerForm`: if `G ∈ M_i` and `G' ∈ M_j` are
  members of the global basis of weight `ξ ≠ 0` with the same class, then `G = G'`.  Their
  difference is `Q θ_k` for the last letter `k` of a word of the class; the anti-involution
  turns it into `θ_k Q*`, an element of `M_k` that lies in `q L(∞)` and is bar-invariant, hence
  zero.

Both statements take as hypotheses the vanishing of the bar-invariant elements of `q L` in the
single-index spans, in `f` and in every `V(λ)`, in the weight at hand.
-/

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- **Right multiples of the last letter.**  Let `G` be a bar-invariant element of `L(∞)` of
weight `ξ` that lies in the span of the products `θ_i^(s) y`, `s ≥ 1`, and is congruent modulo
`q L(∞)` to the monomial of a word ending with `k`.  If in every `V(λ)` the bar-invariant vectors
of weight `λ - ξ` of `q L(λ)` in the span of the `θ_i^(s) • y`, `s ≥ 1`, vanish, then `G` is a
right multiple of `θ_k`. -/
theorem exists_eq_mul_theta_of_mem_lowerForm (h : IntegrableModule.RootForm.LoopOutput C) {ξ : I →₀ ℕ}
    (hV : ∀ (n : I → ℕ) (i : I), ∀ x ∈ IntegrableModule.RootForm.lowerForm C n i 1,
      x ∈ IntegrableModule.RootForm.weightSpace C n ξ →
      x ∈ (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n →
      IntegrableModule.RootForm.bar C n x ∈ IntegrableModule.RootForm.crystalLattice C n → x = 0)
    {i : I} {G : LusztigAlgebraB C} (hGL : G ∈ crystalLattice C) (hGbar : bar C G = G)
    (hGξ : G ∈ weightSpace C ξ) (hGi : G ∈ lowerForm C i 1) (w : List I) (k : I)
    (hGw : G - mono C (w ++ [k]) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) :
    ∃ R : LusztigAlgebraB C, G = R * theta C k := by
  classical
  have hk : (fun j => if j = k then 0 else ξ j) k = 0 := if_pos rfl
  have hξn : ∀ j, j ≠ k → ξ j ≤ (fun j => if j = k then 0 else ξ j) j := fun j hj => by
    beta_reduce
    rw [if_neg hj]
  refine IntegrableModule.RootForm.exists_mul_theta_of_smul_vector_eq_zero C _ hk hξn hGξ ?_
  refine hV _ i _ (IntegrableModule.RootForm.smul_vector_mem_lowerForm C _ i 1 hGi)
    (IntegrableModule.smul_vector_mem_weightSpace C _ hGξ)
    (h.smul_vector_mem_X_smul_of_sub_mono hk w hGw) ?_
  rw [IntegrableModule.RootForm.bar_smul_vector, hGbar]
  exact h.smul_vector_mem hGL _

/-- **Consistency of the single-index constructions.**  Let `ξ ≠ 0`.  Suppose that in weight
`ξ` the bar-invariant elements of `q L` in the span of the `θ_k^(s) y`, `s ≥ 1`, vanish, in `f`
for every `k` and in every `V(λ)`.  Then two members `G`, `G'` of the global basis of weight `ξ`
with the same class modulo `q L(∞)`, lying in the spans for two indices `i` and `j`, are
equal. -/
theorem eq_of_sub_mem_of_mem_lowerForm (h : IntegrableModule.RootForm.LoopOutput C) {ξ : I →₀ ℕ}
    (hξ : ξ ≠ 0)
    (hV : ∀ (n : I → ℕ) (i : I), ∀ x ∈ IntegrableModule.RootForm.lowerForm C n i 1,
      x ∈ IntegrableModule.RootForm.weightSpace C n ξ →
      x ∈ (RatFunc.X : RatFunc ℚ) • IntegrableModule.RootForm.crystalLattice C n →
      IntegrableModule.RootForm.bar C n x ∈ IntegrableModule.RootForm.crystalLattice C n → x = 0)
    (hf : ∀ k : I, ∀ x ∈ lowerForm C k 1, x ∈ weightSpace C ξ →
      x ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C → bar C x ∈ crystalLattice C → x = 0)
    {i j : I} {G G' : LusztigAlgebraB C} (hG : G ∈ globalBasis C) (hGξ : G ∈ weightSpace C ξ)
    (hGi : G ∈ lowerForm C i 1) (hG' : G' ∈ globalBasis C) (hG'ξ : G' ∈ weightSpace C ξ)
    (hG'j : G' ∈ lowerForm C j 1)
    (hGG' : G - G' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) : G = G' := by
  obtain ⟨hGA, hGL, hGbar, hGB⟩ := (mem_globalBasis_iff C).mp hG
  obtain ⟨hGA', hGL', hGbar', -⟩ := (mem_globalBasis_iff C).mp hG'
  obtain ⟨hGq, w₀, hw₀⟩ := (mk_mem_crystalImage_iff C).mp hGB
  -- the word of the class of `G` is not empty
  rcases List.eq_nil_or_concat' w₀ with rfl | ⟨w, k, rfl⟩
  · rw [mono_nil] at hw₀
    have h1 := h.smul_vector_mem_X_smul hw₀ (fun j => ξ j)
    rw [sub_smul] at h1
    exact absurd (h.mem_X_smul_crystalLattice_of_smul_vector_mem hGξ (n := fun j => ξ j)
      (fun j => le_rfl) (IntegrableModule.RootForm.mem_smul_crystalLattice_of_sub_mem C _ hξ
        (IntegrableModule.smul_vector_mem_weightSpace C _ hGξ)
        (IntegrableModule.smul_vector_mem_weightSpace C _ (one_mem_weightSpace C)) h1)) hGq
  have hw₀' : G' - mono C (w ++ [k]) ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    have h1 := sub_mem hw₀ hGG'
    rwa [sub_sub_sub_cancel_left] at h1
  obtain ⟨R, hR⟩ := exists_eq_mul_theta_of_mem_lowerForm h hV hGL hGbar hGξ hGi w k hw₀
  obtain ⟨R', hR'⟩ := exists_eq_mul_theta_of_mem_lowerForm h hV hGL' hGbar' hG'ξ hG'j w k hw₀'
  -- the difference is a right multiple of `θ_k`; its image under `star` is a left multiple
  have hstar : star C (G - G') = theta C k * star C (R - R') := by
    rw [hR, hR', ← sub_mul, star_mul, star_theta]
  have h0 : star C (G - G') = 0 := by
    refine hf k _ ?_ (star_mem_weightSpace C (sub_mem hGξ hG'ξ))
      (h.star_mem_X_smul_crystalLattice hGG') ?_
    · rw [hstar]
      refine mem_lowerForm_of_theta_mul C k ?_
      rw [← hstar]
      exact star_mem_rationalForm C (sub_mem hGA hGA')
    · rw [bar_star, map_sub, hGbar, hGbar']
      exact h.star_mem_crystalLattice (sub_mem hGL hGL')
  exact sub_eq_zero.mp (star_injective C (by rw [h0, map_zero]))

end LusztigAlgebraB

end QuantumGroup
