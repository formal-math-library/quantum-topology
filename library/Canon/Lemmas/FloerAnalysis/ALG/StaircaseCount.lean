/-
Signed counts of generators of staircases, and the pattern of their coefficients.
-/
import Canon.Lemmas.FloerAnalysis.ALG.Staircase

/-!
# Signed counts in staircases

An acyclic block of a differential of degree `-1` has as many basis elements of even degree as of
odd degree.  So in a staircase with total signed count one the partial signed counts by level are
`0` or `1`: the coefficients by level lie in `{-1, 0, 1}`, alternate in sign and end with `+1`.

## Main results

* `FloerAnalysis.sum_negOnePow_eq_zero`: the signed count of an acyclic block.
* `FloerAnalysis.levelSum_le_eq_zero_or_one`: the partial signed counts.
* `FloerAnalysis.levelSum_eq_mem`, `FloerAnalysis.levelSum_eq_mul_neg`,
  `FloerAnalysis.exists_isGreatest_levelSum_eq`: the three consequences.
-/

namespace FloerAnalysis

open HeegaardFloer KnotFloer Finsupp Module

variable {G : Type*} {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A : G → ℤ} {M : G → ℤ}

/-- In an acyclic block of a differential that reverses parity the cycles of even degree are the
images of the elements of odd degree, so the two parities have equally many basis elements. -/
theorem finrank_supported_eq {α : Type*} [Finite α] (δ : (α →₀ ZMod 2) →ₗ[ZMod 2] (α →₀ ZMod 2))
    (E : Set α) (hEO : ∀ v ∈ supported (ZMod 2) (ZMod 2) E, δ v ∈ supported (ZMod 2) (ZMod 2) Eᶜ)
    (hOE : ∀ v ∈ supported (ZMod 2) (ZMod 2) Eᶜ, δ v ∈ supported (ZMod 2) (ZMod 2) E)
    (hd : δ ∘ₗ δ = 0) (h0 : LinearMap.ker δ ≤ LinearMap.range δ) :
    finrank (ZMod 2) (supported (ZMod 2) (ZMod 2) E) =
      finrank (ZMod 2) (supported (ZMod 2) (ZMod 2) Eᶜ) := by
  classical
  have hdis : ∀ v, v ∈ supported (ZMod 2) (ZMod 2) E → v ∈ supported (ZMod 2) (ZMod 2) Eᶜ →
      v = 0 := fun v h1 h2 =>
    Submodule.disjoint_def.1 (disjoint_supported_supported disjoint_compl_right) v h1 h2
  have hsplit : ∀ w, ∃ a ∈ supported (ZMod 2) (ZMod 2) E, ∃ b ∈ supported (ZMod 2) (ZMod 2) Eᶜ,
      w = a + b := fun w => ⟨w.filter (· ∈ E), fun x hx => by
        simp only [SetLike.mem_coe, support_filter, Finset.mem_filter] at hx
        exact hx.2, w.filter fun x => ¬x ∈ E, fun x hx => by
        simp only [SetLike.mem_coe, support_filter, Finset.mem_filter] at hx
        exact hx.2, Finsupp.ext fun x => by simp⟩
  have half : ∀ F F' : Submodule (ZMod 2) (α →₀ ZMod 2), (∀ v ∈ F, δ v ∈ F') →
      (∀ v ∈ F', δ v ∈ F) → (∀ v, v ∈ F → v ∈ F' → v = 0) →
      (∀ w, ∃ a ∈ F, ∃ b ∈ F', w = a + b) →
      finrank (ZMod 2) F = finrank (ZMod 2) (F.map δ) + finrank (ZMod 2) (F'.map δ) := by
    intro F F' hF hF' hd' hs
    have h1 := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (V := F) (V₂ := α →₀ ZMod 2)
      (δ ∘ₗ F.subtype)
    have hr : LinearMap.range (δ ∘ₗ F.subtype) = F.map δ := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hk : (LinearMap.ker (δ ∘ₗ F.subtype)).map F.subtype = F'.map δ := by
      ext v
      constructor
      · rintro ⟨⟨c, hc⟩, hck, rfl⟩
        obtain ⟨w, hw⟩ := h0 (show c ∈ LinearMap.ker δ from hck)
        obtain ⟨a, ha, b, hb, rfl⟩ := hs w
        refine ⟨b, hb, ?_⟩
        have h3 : δ a = c - δ b := by rw [← hw, map_add, add_sub_cancel_right]
        have h4 : δ a = 0 := hd' _ (h3 ▸ sub_mem hc (hF' b hb)) (hF a ha)
        rw [map_add, h4, zero_add] at hw
        exact hw
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨δ b, hF' b hb⟩, LinearMap.congr_fun hd b, rfl⟩
    rw [hr, ← Submodule.finrank_map_subtype_eq F, hk] at h1
    exact h1.symm
  rw [half _ _ hEO hOE hdis hsplit, half _ _ hOE hEO (fun v h1 h2 => hdis v h2 h1)
    (fun w => let ⟨a, ha, b, hb, h⟩ := hsplit w; ⟨b, hb, a, ha, h.trans (add_comm a b)⟩),
    add_comm]

/-- An acyclic block of a differential of degree `-1` has signed count zero. -/
theorem sum_negOnePow_eq_zero {P : Set (G × ℤ)} [Fintype P]
    (hd : projection D P P ∘ₗ projection D P P = 0)
    (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
    (h0 : finrank (ZMod 2) (differentialHomology (projection D P P)) = 0) :
    ∑ p : P, ((M (p : G × ℤ).1).negOnePow : ℤ) = 0 := by
  classical
  have := finite_differentialHomology (projection D P P)
  have hker : LinearMap.ker (projection D P P) ≤ LinearMap.range (projection D P P) :=
    fun c hc => by
      have : Subsingleton (differentialHomology (projection D P P)) :=
        Module.finrank_zero_iff.1 h0
      exact homologyMk_eq_zero_iff.1 (Subsingleton.elim (homologyMk _ ⟨c, hc⟩) 0)
  set E : Set P := {p | Even (M (p : G × ℤ).1)} with hE
  have hpar : ∀ (S T : Set P), (∀ p ∈ S, ∀ q : P,
      M (q : G × ℤ).1 + 2 * (q : G × ℤ).2 = M (p : G × ℤ).1 + 2 * (p : G × ℤ).2 - 1 → q ∈ T) →
      ∀ v ∈ supported (ZMod 2) (ZMod 2) S, projection D P P v ∈ supported (ZMod 2) (ZMod 2) T := by
    intro S T hST v hv
    rw [supported_eq_span_single] at hv
    refine (Submodule.span_le.2 ?_ : _ ≤ (supported (ZMod 2) (ZMod 2) T).comap _) hv
    rintro _ ⟨p, hp, rfl⟩
    intro q hq
    rw [SetLike.mem_coe, mem_support_iff, projection_single_apply] at hq
    exact hST p hp q (hdeg _ _ hq)
  have key := finrank_supported_eq (projection D P P) E
    (hpar _ _ fun p hp q h => by
      simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, Int.even_iff] at hp ⊢
      omega)
    (hpar _ _ fun p hp q h => by
      simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, Int.even_iff] at hp ⊢
      omega) hd hker
  rw [LinearEquiv.finrank_eq (supportedEquivFinsupp E),
    LinearEquiv.finrank_eq (supportedEquivFinsupp Eᶜ), finrank_finsupp_self,
    finrank_finsupp_self] at key
  have hcard : (Finset.univ.filter (· ∈ E)).card = (Finset.univ.filter (· ∉ E)).card := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact key
  have h1 : ∀ p ∈ Finset.univ.filter (· ∈ E), ((M (p : G × ℤ).1).negOnePow : ℤ) = 1 :=
    fun p hp => by
      have hp' : Even (M (p : G × ℤ).1) := (Finset.mem_filter.1 hp).2
      simp [Int.negOnePow_even _ hp']
  have h2 : ∀ p ∈ Finset.univ.filter (· ∉ E), ((M (p : G × ℤ).1).negOnePow : ℤ) = -1 :=
    fun p hp => by
      have hp' : Odd (M (p : G × ℤ).1) := Int.not_even_iff_odd.1 (Finset.mem_filter.1 hp).2
      simp [Int.negOnePow_odd _ hp']
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E), Finset.sum_congr rfl h1,
    Finset.sum_congr rfl h2]
  simp [hcard]

variable [Fintype G]

/-- The signed count of the generators whose level satisfies `P`. -/
noncomputable def levelSum (M A : G → ℤ) (P : ℤ → Prop) [DecidablePred P] : ℤ :=
  ∑ x with P (A x), ((M x).negOnePow : ℤ)

section Staircase

variable (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
  (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
  (hA : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
  (hχ : ∑ x : G, ((M x).negOnePow : ℤ) = 1)

include hD hfil hU hdeg hA hχ in
/-- The signed count of the generators of level at most `m` is zero or one. -/
theorem levelSum_le_eq_zero_or_one (m : ℤ) :
    levelSum M A (· ≤ m) = 0 ∨ levelSum M A (· ≤ m) = 1 := by
  classical
  have key : ∀ (S : Set (ℤ × ℤ)) (a : G → ℤ) (P : ℤ → Prop) [DecidablePred P],
      (∀ x b, ((b, b + A x) ∈ S ↔ P (A x) ∧ b = a x)) →
      (∀ p ∈ S, ∀ q ∈ S, ∀ t : ℤ × ℤ, q.1 ≤ t.1 → q.2 ≤ t.2 → t.1 ≤ p.1 → t.2 ≤ p.2 → t ∈ S) →
      regionRank D A S = 0 → levelSum M A P = 0 := by
    intro S a P _ hS hconv h0
    let e : {x // P (A x)} ≃ (regionBasis A S : Set (G × ℤ)) :=
      { toFun := fun x => ⟨(x, a x), (hS _ _).2 ⟨x.2, rfl⟩⟩
        invFun := fun p => ⟨(p : G × ℤ).1, ((hS (p : G × ℤ).1 (p : G × ℤ).2).1 p.2).1⟩
        left_inv := fun x => rfl
        right_inv := fun p => Subtype.ext (Prod.ext rfl
          ((hS (p : G × ℤ).1 (p : G × ℤ).2).1 p.2).2.symm) }
    let _ : Fintype (regionBasis A S : Set (G × ℤ)) := Fintype.ofEquiv _ e
    have h := sum_negOnePow_eq_zero (M := M) (P := regionBasis A S)
      (projection_comp_self hD fun p hp r hr y h1 h2 =>
        hconv _ hp _ hr (y.2, y.2 + A y.1) (hfil _ _ h2).1 (hfil _ _ h2).2 (hfil _ _ h1).1
          (hfil _ _ h1).2) hdeg h0
    rw [← Equiv.sum_comp e] at h
    rw [levelSum, Finset.sum_subtype (p := fun x => P (A x)) _ (fun x => by simp)]
    exact h
  have htot : levelSum M A (· ≤ m) + levelSum M A (fun i => ¬i ≤ m) = 1 := by
    rw [levelSum, levelSum, Finset.sum_filter_add_sum_filter_not]
    exact hχ
  rcases Nat.add_eq_one_iff.1 (regionRank_row_add_column_eq_one hD hfil hU hA m) with h | h
  · right
    have := key {p : ℤ × ℤ | p.1 < 0 ∧ p.2 = m} (fun x => m - A x) (fun i => ¬i ≤ m)
      (fun x b => by simp only [Set.mem_ofPred_eq]; omega)
      (fun p hp q hq t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega) h.1
    omega
  · left
    exact key {p : ℤ × ℤ | p.1 = 0 ∧ p.2 < m + 1} (fun _ => 0) (· ≤ m)
      (fun x b => by simp only [Set.mem_ofPred_eq]; omega)
      (fun p hp q hq t _ _ _ _ => by simp only [Set.mem_ofPred_eq] at hp hq ⊢; omega) h.2

end Staircase

/-- A level's signed count is the difference of two partial counts. -/
theorem levelSum_eq_sub (M A : G → ℤ) (i : ℤ) :
    levelSum M A (· = i) = levelSum M A (· ≤ i) - levelSum M A (· ≤ i - 1) := by
  classical
  rw [eq_sub_iff_add_eq, levelSum, levelSum, levelSum, ← Finset.sum_union]
  · refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · exact Finset.disjoint_filter.2 fun x _ h1 h2 => by omega

/-- Levels without signed count do not change the partial counts. -/
theorem levelSum_le_eq_of_gap {M A : G → ℤ} {a b : ℤ} (hab : a ≤ b)
    (h : ∀ c, a < c → c ≤ b → levelSum M A (· = c) = 0) :
    levelSum M A (· ≤ b) = levelSum M A (· ≤ a) := by
  induction b, hab using Int.leInduction with
  | base => rfl
  | succ b hab ih =>
    have h1 := levelSum_eq_sub M A (b + 1)
    rw [add_sub_cancel_right] at h1
    have h2 := h (b + 1) (by omega) le_rfl
    have h3 := ih fun c h4 h5 => h c h4 (by omega)
    omega

section Pattern

variable (hS : ∀ m, levelSum M A (· ≤ m) = 0 ∨ levelSum M A (· ≤ m) = 1)

include hS in
/-- The signed count of each level is `-1`, `0` or `1`. -/
theorem levelSum_eq_mem (i : ℤ) :
    levelSum M A (· = i) = -1 ∨ levelSum M A (· = i) = 0 ∨ levelSum M A (· = i) = 1 := by
  have := levelSum_eq_sub M A i
  rcases hS i with h | h <;> rcases hS (i - 1) with h' | h' <;> omega

include hS in
/-- Consecutive non-zero signed counts have opposite signs. -/
theorem levelSum_eq_mul_neg {a b : ℤ} (hab : a < b) (ha : levelSum M A (· = a) ≠ 0)
    (hb : levelSum M A (· = b) ≠ 0) (h : ∀ c, a < c → c < b → levelSum M A (· = c) = 0) :
    levelSum M A (· = a) * levelSum M A (· = b) < 0 := by
  have h1 := levelSum_eq_sub M A a
  have h2 := levelSum_eq_sub M A b
  have h3 : levelSum M A (· ≤ b - 1) = levelSum M A (· ≤ a) :=
    levelSum_le_eq_of_gap (by omega) fun c h4 h5 => h c h4 (by omega)
  rcases hS a with e | e <;> rcases hS (a - 1) with e' | e' <;> rcases hS b with e'' | e'' <;>
    simp_all

include hS in
/-- With total signed count one, the highest non-zero signed count is `1`. -/
theorem exists_isGreatest_levelSum_eq (hχ : ∑ x : G, ((M x).negOnePow : ℤ) = 1) :
    ∃ d, IsGreatest {i | levelSum M A (· = i) ≠ 0} d ∧ levelSum M A (· = d) = 1 := by
  classical
  obtain ⟨B, hB⟩ := (Set.finite_range A).bddAbove
  have hfull : levelSum M A (· ≤ B) = 1 := by
    rw [levelSum, Finset.filter_true_of_mem fun x _ => hB ⟨x, rfl⟩]
    exact hχ
  have hsub : {i | levelSum M A (· = i) ≠ 0} ⊆ Set.range A := by
    intro i hi
    by_contra hne
    refine hi (Finset.sum_eq_zero fun x hx => absurd ⟨x, (Finset.mem_filter.1 hx).2⟩ hne)
  have hne : {i | levelSum M A (· = i) ≠ 0}.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hne
    obtain ⟨L, hL⟩ := (Set.finite_range A).bddBelow
    have h0 : levelSum M A (· ≤ min (L - 1) B) = 0 := by
      rw [levelSum]
      refine Finset.sum_eq_zero fun x hx => ?_
      have := hL ⟨x, rfl⟩
      have := (Finset.mem_filter.1 hx).2
      omega
    rw [levelSum_le_eq_of_gap (min_le_right _ _) fun c _ _ => by simpa using hne c, h0] at hfull
    exact zero_ne_one hfull
  obtain ⟨d, hd, hmax⟩ := Set.exists_max_image _ id ((Set.finite_range A).subset hsub) hne
  refine ⟨d, ⟨hd, fun i hi => hmax i hi⟩, ?_⟩
  have h1 := levelSum_eq_sub M A d
  have h2 : levelSum M A (· ≤ d) = 1 := by
    rw [← hfull, levelSum_le_eq_of_gap (hB (hsub hd)) fun c hc _ => ?_]
    by_contra hne'
    exact absurd (hmax c hne') (not_le.2 hc)
  rcases hS (d - 1) with e | e
  · omega
  · exact absurd (by omega) hd

end Pattern

end FloerAnalysis
