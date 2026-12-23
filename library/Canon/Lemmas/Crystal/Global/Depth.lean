/-
The ladders of the global basis of the negative part, in every weight.
-/
import Canon.Lemmas.Crystal.Global.LowerInfinity
import Canon.Lemmas.Crystal.InfinityImage
import Canon.Lemmas.Crystal.HighestWeightImage
import Canon.Lemmas.Crystal.GlobalImage

/-!
# The ladders of the global basis of `f`

Assume the invariant `QuantumGroup.LusztigAlgebraB.GlobalInv C r` of the construction of the
global basis at every height `r`.  For every `i` and every weight `ξ`, the members `G` of the
global basis of weight `ξ` on which `ẽ_i` does not vanish modulo `q L(∞)` are indexed by the
ladder along `i`: the pairs `(c, g)` of a depth `c ≥ 1` and a member `g` of the global basis of
weight `ξ - c i` with `ẽ_i g ∈ q L(∞)`.  The member `G (c, g)` is congruent to `f̃_i^c g` modulo
`q L(∞)`, and differs from the product `θ_i^(c) g` by a combination over `ℚ[q, q⁻¹]` of members
of greater depth.

## Main results

* `QuantumGroup.LusztigAlgebraB.exists_ladder`: the family `G` and its properties.
* `QuantumGroup.LusztigAlgebraB.exists_sub_mem_lowerForm`: every member of the global basis of
  nonzero weight is congruent to some `f̃_i^c g` with `c ≥ 1`, and differs from `θ_i^(c) g` by
  products of depth greater than `c`.
-/

namespace QuantumGroup

open scoped Pointwise

namespace LusztigAlgebraB

variable {I : Type*} {C : CartanDatum I}

/-- **The ladder along `θ_i`, in every weight.**  Given the invariant at every height, for every
`i` and every weight `ξ` there is a family `G` of members of the global basis of weight `ξ`,
indexed by the pairs `(c, g)` of the ladder, such that: `G (c, g)` differs from `θ_i^(c) g` by a
combination over `ℚ[q, q⁻¹]` of products of greater depth, and `θ_i^(c) g` differs from
`G (c, g)` by a combination of members of greater depth; `G (c, g)` is congruent to `f̃_i^c g`
modulo `q L(∞)`; `G` is injective; for `c ≥ 1`, the members of depth at least `c` span over
`ℚ[q, q⁻¹]` the part of weight `ξ` of the span of the `θ_i^(s) y` with `s ≥ c`; and every member
of the global basis of weight `ξ` that `ẽ_i` does not send into `q L(∞)` is some `G (c, g)`. -/
theorem exists_ladder (h : IntegrableModule.RootForm.LoopOutput C) (hf : ∀ r, GlobalInv C r) (i : I)
    (ξ : I →₀ ℕ) :
    ∃ G : lowerIndex C i ξ → LusztigAlgebraB C,
      (∀ j, G j ∈ globalBasis C) ∧ (∀ j, G j ∈ weightSpace C ξ) ∧
      (∀ j, G j - lowerProduct C i ξ j ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (lowerProduct C i ξ '' {j' | j.1.1 < j'.1.1})) ∧
      (∀ j, lowerProduct C i ξ j - G j ∈ Submodule.span (laurentSubalgebra ℚ ℚ)
        (G '' {j' | j.1.1 < j'.1.1})) ∧
      (∀ j, G j - (kashiwaraF C i ^ j.1.1) j.1.2 ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C) ∧
      Function.Injective G ∧
      (∀ c : ℕ, 1 ≤ c → ∀ x ∈ lowerForm C i c, x ∈ weightSpace C ξ →
        x ∈ Submodule.span (laurentSubalgebra ℚ ℚ) (G '' {j | c ≤ j.1.1})) ∧
      ∀ G' ∈ globalBasis C, G' ∈ weightSpace C ξ →
        kashiwaraE C i G' ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C → G' ∈ Set.range G := by
  rcases Nat.eq_zero_or_pos ξ.degree with h0 | hpos
  · -- weight zero: the ladder is empty
    have hξ : ξ = 0 := (Finsupp.degree_eq_zero_iff ξ).mp h0
    subst hξ
    have hemp : IsEmpty (lowerIndex C i 0) := by
      refine ⟨fun j => ?_⟩
      obtain ⟨h1, -, ⟨η, hη, -⟩, -⟩ := j.2
      have h2 := congrArg (fun ν : I →₀ ℕ => ν i) hη
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
        Pi.zero_apply] at h2
      omega
    refine ⟨fun _ => 0, fun j => hemp.elim j, fun j => hemp.elim j, fun j => hemp.elim j,
      fun j => hemp.elim j, fun j => hemp.elim j, fun j => hemp.elim j, ?_, ?_⟩
    · intro c hc x hx hxξ
      have h1 := mem_lowerFormPart C i hx hxξ
      have h2 : lowerFormPart C i c 0 = ⊥ := by
        refine Submodule.span_eq_bot.mpr ?_
        rintro _ ⟨s, η, y, hs, hη, -, -, rfl⟩
        have h2 := congrArg (fun ν : I →₀ ℕ => ν i) hη
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
          Pi.zero_apply] at h2
        omega
      rw [h2, Submodule.mem_bot] at h1
      rw [h1]
      exact zero_mem _
    · intro G' _ hG'ξ hE
      exfalso
      apply hE
      rw [weightSpace_zero] at hG'ξ
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hG'ξ
      rw [map_smul, kashiwaraE_one, smul_zero]
      exact zero_mem _
  · obtain ⟨r, hr⟩ : ∃ r, ξ.degree = r + 1 := ⟨ξ.degree - 1, by omega⟩
    obtain ⟨G, hG, hGw, hG1, hG1', hG4, hinj, hmono⟩ := (hf r).exists_ladder h i hr
    refine ⟨G, hG, hGw, hG1, hG1', hG4, fun j j' hjj' => hinj (by simp only [hjj']), ?_, ?_⟩
    · intro c hc x hx hxξ
      rw [Crystal.span_image_eq_of_sub_mem (fun j : lowerIndex C i ξ => j.1.1) _ G hG1 hG1' c]
      refine (Submodule.span_le.mpr ?_) (mem_lowerFormPart C i hx hxξ)
      rintro _ ⟨s, η, y, hs, hη, hy, hyη, rfl⟩
      have hsub : {j : lowerIndex C i ξ | s ≤ j.1.1} ⊆ {j | c ≤ j.1.1} := fun j hj =>
        le_trans hs hj
      exact Submodule.span_mono (Set.image_mono hsub)
        ((hf r).dividedPower_mul_mem_span i hr s (le_trans hc hs) hη hy hyη)
    · intro G' hG' hG'ξ hE
      obtain ⟨hG0, w, hGw'⟩ :=
        (mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hG')
      have hwξ : LusztigFree.weight w = ξ := by
        by_contra hne
        exact hG0 (mem_X_smul_of_sub_mem h (Ne.symm hne) hG'ξ (mono_mem_weightSpace C w) hGw')
      have hwq : mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
        intro hc
        have h1 := add_mem hGw' hc
        rw [sub_add_cancel] at h1
        exact hG0 h1
      have hwE : kashiwaraE C i (mono C w) ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
        intro hc
        have h1 := h.kashiwaraE_mem_X_smul i hGw'
        rw [map_sub] at h1
        have h2 := add_mem h1 hc
        rw [sub_add_cancel] at h2
        exact hE h2
      obtain ⟨j, hj⟩ := hmono w hwξ hwq hwE
      refine ⟨j, ?_⟩
      have h1 : G j - G' ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
        have h2 := sub_mem hj hGw'
        rwa [sub_sub_sub_cancel_right] at h2
      have h3 := (hf (r + 1)).inj ξ hr.le (G j - G')
        ((rationalForm C).sub_mem (hG j).1 hG'.1) (sub_mem (hGw j) hG'ξ) h1
        (by rw [map_sub, (hG j).2.2.1, hG'.2.2.1]; exact sub_mem (hG j).2.1 hG'.2.1)
      exact sub_eq_zero.mp h3

/-- **The generation rule of the global basis.**  Given the invariant at every height, every
member `G` of the global basis of nonzero weight `ξ` comes from a member `g` of lower height:
there are `i`, a depth `c ≥ 1` and a member `g` of the global basis of weight `ξ - c i` with
`ẽ_i g ∈ q L(∞)` such that `G` is congruent to `f̃_i^c g` modulo `q L(∞)` and `G - θ_i^(c) g`
is a combination over `ℚ[q, q⁻¹]` of products `θ_i^(s) y` with `s ≥ c + 1`. -/
theorem exists_sub_mem_lowerForm (h : IntegrableModule.RootForm.LoopOutput C) (hf : ∀ r, GlobalInv C r)
    {ξ : I →₀ ℕ} (hξ : ξ ≠ 0) {G : LusztigAlgebraB C} (hG : G ∈ globalBasis C)
    (hGξ : G ∈ weightSpace C ξ) :
    ∃ (i : I) (c : ℕ) (g : LusztigAlgebraB C) (η : I →₀ ℕ), 1 ≤ c ∧ g ∈ globalBasis C ∧
      g ∈ weightSpace C η ∧ η + Finsupp.single i c = ξ ∧
      kashiwaraE C i g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
      G - (kashiwaraF C i ^ c) g ∈ (RatFunc.X : RatFunc ℚ) • crystalLattice C ∧
      G - dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
        (theta C i) c * g ∈ lowerForm C i (c + 1) := by
  obtain ⟨hG0, w, hGw⟩ := (mk_mem_crystalImage_iff C).mp (mk_mem_crystalImage_of_mem_globalBasis hG)
  have hwξ : LusztigFree.weight w = ξ := by
    by_contra hne
    exact hG0 (mem_X_smul_of_sub_mem h (Ne.symm hne) hGξ (mono_mem_weightSpace C w) hGw)
  have hwq : mono C w ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
    intro hc
    have h1 := add_mem hGw hc
    rw [sub_add_cancel] at h1
    exact hG0 h1
  cases w with
  | nil =>
    rw [LusztigFree.weight_nil] at hwξ
    exact absurd hwξ.symm hξ
  | cons i w₁ =>
    have hE : kashiwaraE C i G ∉ (RatFunc.X : RatFunc ℚ) • crystalLattice C := by
      intro hc
      have h1 := h.kashiwaraE_mem_X_smul i hGw
      rw [map_sub, mono_cons, kashiwaraE_kashiwaraF_apply] at h1
      have h2 := sub_mem hc h1
      rw [sub_sub_cancel] at h2
      apply hwq
      rw [mono_cons]
      exact kashiwaraF_mem_X_smul C i h2
    obtain ⟨Gf, -, -, hG1, -, hG4, -, -, hall⟩ := exists_ladder h hf i ξ
    obtain ⟨j, rfl⟩ := hall G hG hGξ hE
    obtain ⟨hc, hg, ⟨η, hη, hgη⟩, hgE⟩ := j.2
    refine ⟨i, j.1.1, j.1.2, η, hc, hg, hgη, hη, hgE, hG4 j, ?_⟩
    refine (Submodule.span_le.mpr ?_) (hG1 j)
    rintro _ ⟨j', hj', rfl⟩
    exact Submodule.subset_span ⟨j'.1.1, hj', j'.1.2, j'.2.2.1.1, rfl⟩

end LusztigAlgebraB

end QuantumGroup
