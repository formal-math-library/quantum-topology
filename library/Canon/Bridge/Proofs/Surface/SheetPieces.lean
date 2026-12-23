/-
A family of collared surfaces in `G × ℝ` whose steps add up to one crossing.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Lemmas.Covering.CollarLevels

/-!
# Families of collared surfaces crossed once in all

Finitely many disjoint collared surfaces in `G × ℝ` whose steps have a common lift climbing from
`0` to `2 π`: a level of a map in the class of a fibration, seen in one sheet of the line times the
fibre. One of the surfaces separates the two ends, so it carries at least the complexity of `G`,
and the fundamental group in case of equality; a surface of smaller complexity does not separate,
so its step has a lift of compact support.

## Main results

* `Surface.IsOfType.exists_piece_degreeOne`
* `Surface.IsOfType.exists_compactSupport_lift_of_chiMinusOfType_lt`
-/

noncomputable section

open Set Function Topology Filter
open scoped Real

namespace Surface

/-- The clamped ramp is a step across the middle of a collar. -/
theorem ramp_step (ρ : C(ℝ, ℝ)) (hρ : ∀ t, ρ t = max 0 (min 1 (t + 1 / 2))) :
    (∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) ∧ ∀ t ≥ (1 / 2 : ℝ), ρ t = 1 := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩ <;> rw [hρ]
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · rw [min_eq_left (by linarith), max_eq_right zero_le_one]

variable {G : Type} [TopologicalSpace G] {g n : ℕ} (hG : IsOfType G g n 0)

section Piece

variable {S : Type} [TopologicalSpace S] {g' n' : ℕ} (hS : IsOfType S g' n' 0)
  {c : S × Ioo (-1 : ℝ) 1 → G × ℝ} (hc : IsOpenEmbedding c)
  {p : C(S, G)} (hp : ∀ s, p s = (c (s, ⟨0, by norm_num⟩)).1)
  {ρ : C(ℝ, ℝ)} (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1)
  {θ : C(G × ℝ, Circle)} (hθc : ∀ z, θ (c z) = Circle.exp (2 * π * ρ z.2))
  (hθ : ∀ y ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)}, θ y = 1)
  {Θ : C(G × ℝ, ℝ)} (hΘ : ∀ y, Circle.exp (Θ y) = θ y) {R m : ℝ} (hm : m ≠ 0)
  (hR : ∀ z : S × Ioo (-1 : ℝ) 1, (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → |(c z).2| < R)
  (hlow : ∀ x, ∀ t ≤ -R, Θ (x, t) = 0) (hup : ∀ x, ∀ t ≥ R, Θ (x, t) = m)

include hG hS hc hp h0 h1 hθc hθ hΘ hm hR hlow hup in
/-- A collared surface whose step has different values at the two ends is a degree one surface. -/
theorem IsOfType.degreeOne_of_lift :
    (n' = 0 ↔ n = 0) ∧ chiMinusOfType g n ≤ chiMinusOfType g' n' ∧
      (2 < 2 * g + n → chiMinusOfType g' n' = chiMinusOfType g n →
        ∀ s, Bijective (FundamentalGroup.map p s)) := by
  have := hS.compactSpace
  have := hG.t2Space
  obtain ⟨x⟩ : Nonempty G := hG.connectedSpace.toNonempty
  have hfar : ∀ t, R ≤ |t| → (x, t) ∉ c '' {z | (z.2 : ℝ) ∈ Icc (-(1 / 2) : ℝ) (1 / 2)} :=
    fun t ht ⟨z, hz, he⟩ => by
      have := hR z hz
      rw [he] at this
      exact this.not_ge ht
  obtain ⟨A, B, hA, hB, hAB, hcov, hmem⟩ := CrossingLine.exists_separation_of_lift hc h0 h1
    (fun z => (hΘ _).trans (hθc z))
    (fun y hy => (hΘ y).trans (hθ y fun h => hy (image_subset_range _ _ h)))
    (hfar (-|R|) (by rw [abs_neg, abs_abs]; exact le_abs_self R))
  have hZ : c '' {z | (z.2 : ℝ) = 0} = range fun s => c (s, ⟨0, by norm_num⟩) := by
    refine Subset.antisymm ?_ (range_subset_iff.2 fun s => ⟨_, rfl, rfl⟩)
    rintro _ ⟨⟨s, t⟩, ht, rfl⟩
    exact ⟨s, congrArg (fun u => c (s, u)) (Subtype.ext ht.symm)⟩
  have h := hG.degreeOne_of_separates hS hc hp hA hB hAB (hcov.trans (by rw [hZ])) (x := x)
    (R := |R|) fun t ht => by
      have h₁ := hfar (-t) (by rw [abs_neg]; linarith [le_abs_self t, le_abs_self R])
      have h₂ := hfar t (by linarith [le_abs_self t, le_abs_self R])
      have hl : ∀ s ≤ -|R|, Θ (x, s) = 0 := fun s hs => hlow x s (by linarith [le_abs_self R])
      refine ⟨(hmem _ h₁).1 ?_, (hmem _ h₂).2 ?_⟩
      · rw [hl _ (by linarith), hl _ le_rfl]
      · rwa [hup x t (by linarith [le_abs_self R]), hl _ le_rfl]
  exact ⟨h.2.1, h.2.2⟩

end Piece

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ j, TopologicalSpace (S j)] {g' n' : ι → ℕ}
  (hS : ∀ j, IsOfType (S j) (g' j) (n' j) 0) {c : ∀ j, S j × Ioo (-1 : ℝ) 1 → G × ℝ}
  (hc : ∀ j, IsOpenEmbedding (c j)) (hd : Pairwise fun i j => Disjoint (range (c i)) (range (c j)))
  {ρ : C(ℝ, ℝ)} (h0 : ∀ t ≤ -(1 / 2 : ℝ), ρ t = 0) (h1 : ∀ t ≥ (1 / 2 : ℝ), ρ t = 1)
  {B : C(G × ℝ, ℝ)} (hBc : ∀ j z, Circle.exp (B (c j z)) = Circle.exp (2 * π * ρ z.2))
  (hB : ∀ y, (∀ j, y ∉ range (c j)) → Circle.exp (B y) = 1) {R : ℝ}
  (hBlow : ∀ x, ∀ t ≤ -R, B (x, t) = 0) (hBup : ∀ x, ∀ t ≥ R, B (x, t) = 2 * π)

include hG hS hc hd h0 h1 hBc hB hBlow hBup in
/-- **One surface of the family has degree one.** It has boundary when `G` has, at least the
complexity of `G`, and with equality and `χ(G) < 0` the fundamental group of `G`. -/
theorem IsOfType.exists_piece_degreeOne : ∃ j, (n' j = 0 ↔ n = 0) ∧
    chiMinusOfType g n ≤ chiMinusOfType (g' j) (n' j) ∧
    ∀ p : C(S j, G), (∀ s, p s = (c j (s, ⟨0, by norm_num⟩)).1) →
      2 < 2 * g + n → chiMinusOfType (g' j) (n' j) = chiMinusOfType g n →
        ∀ s, Bijective (FundamentalGroup.map p s) := by
  classical
  have := fun j => (hS j).compactSpace
  have := hG.t2Space
  have := hG.connectedSpace
  choose θ hθc hθ using fun j => CrossingLine.exists_collarStep (hc j) ρ h0 h1
  choose Θ Rj m hΘ hRj hlow hup using fun j => CrossingLine.exists_lift (hc j) (hθ j)
  obtain ⟨x⟩ : Nonempty G := hG.connectedSpace.toNonempty
  -- the steps of the pieces add up to the common step
  have hprod : ∀ y, ∏ j, θ j y = Circle.exp (B y) := fun y => by
    by_cases hy : ∃ j, y ∈ range (c j)
    · obtain ⟨j, z, rfl⟩ := hy
      rw [hBc, ← hθc]
      refine Finset.prod_eq_single j (fun i _ hij => hθ i _ fun h => ?_)
        fun h => absurd (Finset.mem_univ j) h
      exact disjoint_left.1 (hd hij) (image_subset_range _ _ h) ⟨z, rfl⟩
    · push Not at hy
      rw [hB y fun j => hy j]
      exact Finset.prod_eq_one fun j _ => hθ j y fun h => hy j (image_subset_range _ _ h)
  have hexp : ∀ (s : Finset ι) (y : G × ℝ),
      Circle.exp (∑ j ∈ s, Θ j y) = ∏ j ∈ s, θ j y := fun s y => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, Circle.exp_add, ih, hΘ]
  set M := ∑ j, |Rj j|
  have hM : ∀ j, Rj j ≤ M := fun j => (le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |Rj i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j))
  have hline := CrossingLine.lift_unique (f := fun t => ∑ j, Θ j (x, t)) (g := fun t => B (x, t))
    (by fun_prop) (by fun_prop) (fun t => by rw [hexp, hprod])
    (eventually_atBot.2 ⟨-M, fun t ht => Finset.sum_eq_zero fun j _ => hlow j x t
      (by linarith [hM j])⟩)
    (eventually_atBot.2 ⟨-R, fun t ht => hBlow x t ht⟩)
  obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
    by_contra h
    push Not at h
    have := congrFun hline (max R M)
    rw [hBup x _ (le_max_left _ _), Finset.sum_eq_zero fun j _ => ?_] at this
    · linarith [Real.pi_pos]
    · rw [hup j x _ ((hM j).trans (le_max_right _ _)), h j]
  refine ⟨j, ?_⟩
  let p₀ : C(S j, G) := ⟨fun s => (c j (s, ⟨0, by norm_num⟩)).1,
    continuous_fst.comp ((hc j).continuous.comp (Continuous.prodMk_left _))⟩
  obtain ⟨hn, hle, -⟩ := hG.degreeOne_of_lift (hS j) (hc j) (p := p₀) (fun _ => rfl) h0 h1
    (hθc j) (hθ j) (hΘ j) hj (hRj j) (hlow j) (hup j)
  exact ⟨hn, hle, fun p hp => (hG.degreeOne_of_lift (hS j) (hc j) hp h0 h1
    (hθc j) (hθ j) (hΘ j) hj (hRj j) (hlow j) (hup j)).2.2⟩

omit [Fintype ι] hd hBc hB hBlow hBup in
include hG hS hc h0 h1 in
/-- **A surface of less complexity than `G` has a step with a lift of compact support.** -/
theorem IsOfType.exists_compactSupport_lift_of_chiMinusOfType_lt {j : ι}
    (hlt : chiMinusOfType (g' j) (n' j) < chiMinusOfType g n) :
    ∃ (Φ : C(G × ℝ, ℝ)) (K : Set (G × ℝ)), IsCompact K ∧ (∀ y ∉ K, Φ y = 0) ∧
      (∀ z, Circle.exp (Φ (c j z)) = Circle.exp (2 * π * ρ z.2)) ∧
      ∀ y ∉ range (c j), Circle.exp (Φ y) = 1 := by
  have := (hS j).compactSpace
  have := hG.compactSpace
  have := hG.t2Space
  have := hG.connectedSpace
  obtain ⟨θ, hθc, hθ⟩ := CrossingLine.exists_collarStep (hc j) ρ h0 h1
  obtain ⟨Θ, R, m, hΘ, hR, hlow, hup⟩ := CrossingLine.exists_lift (hc j) hθ
  have hm : m = 0 := by
    by_contra hm
    let p₀ : C(S j, G) := ⟨fun s => (c j (s, ⟨0, by norm_num⟩)).1,
      continuous_fst.comp ((hc j).continuous.comp (Continuous.prodMk_left _))⟩
    exact hlt.not_ge (hG.degreeOne_of_lift (hS j) (hc j) (p := p₀) (fun _ => rfl) h0 h1 hθc hθ
      hΘ hm hR hlow hup).2.1
  refine ⟨Θ, univ ×ˢ Icc (-R) R, isCompact_univ.prod isCompact_Icc, fun y hy => ?_,
    fun z => (hΘ _).trans (hθc z),
    fun y hy => (hΘ y).trans (hθ y fun h => hy (image_subset_range _ _ h))⟩
  by_cases h : y.2 ≤ -R
  · exact hlow y.1 y.2 h
  · have : R < y.2 := lt_of_not_ge fun h' => hy ⟨mem_univ _, (not_le.1 h).le, h'⟩
    rw [← hm]
    exact hup y.1 y.2 this.le

end Surface

end
