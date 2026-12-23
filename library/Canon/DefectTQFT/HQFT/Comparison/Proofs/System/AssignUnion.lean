/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RimSum

/-!
# Sums over assignments on two overlapping sets

A product of a function of the values on `A` and one of the values on `B`, summed over the
assignments on `A ∪ B`, is the sum over the assignments on `A ∩ B` of the products of the two sums
with the values on `A ∩ B` frozen.  The same holds for the nested sums over labels and states.

## Main results

* `FieldTheoryResults.RimSystem.assignSum_union_mul_sdiff`: the sum over a union.
* `FieldTheoryResults.RimSystem.assignSum_assignSum_union_mul`: the nested sum over two unions.
* `FieldTheoryResults.RimSystem.assignSum_map`: points carried along an injective map.
-/

open Function Set StateSum
open scoped Classical

noncomputable section

namespace FieldTheoryResults.RimSystem

variable {W J I R : Type*} [CommSemiring R] {col : W → Finset J}

/-- A function of the values on a set does not see the base there and elsewhere off it. -/
theorem assignSum_congr_of_eqOn {A E : Finset W} {b b' : W → J} {F : (W → J) → R}
    (hF : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑A → F χ = F χ') (h : ∀ x ∈ A, x ∉ E → b x = b' x) :
    assignSum col E b F = assignSum col E b' F :=
  Finset.sum_congr rfl fun f _ => hF fun x hx => by
    split_ifs with hE
    exacts [rfl, h x hx hE]

/-- The assignment with given values on the set and the base elsewhere is the only one counted. -/
theorem assignSum_ite_eq_single {E : Finset W} {b κ : W → J} (G : (W → J) → R)
    (hκ : ∀ x ∈ E, κ x ∈ col x) (hb : ∀ x ∉ E, κ x = b x) :
    (assignSum col E b fun χ => if ∀ x ∈ E, χ x = κ x then G χ else 0) = G κ := by
  refine (Finset.sum_eq_single (fun x _ => κ x) (fun f _ hf => ?_) fun h => ?_).trans ?_
  · refine if_neg fun hx => hf (funext fun x => funext fun hxE => ?_)
    simpa only [dif_pos hxE] using hx x hxE
  · exact absurd (Finset.mem_pi.2 hκ) h
  · have e : (fun x => if _h : x ∈ E then κ x else b x) = κ := funext fun x => by
      by_cases hx : x ∈ E
      exacts [dif_pos hx, (dif_neg hx).trans (hb x hx).symm]
    exact (if_pos fun x hx => dif_pos hx).trans (congrArg G e)

/-- Freezing the values on a part of the set leaves the sum over the rest. -/
theorem assignSum_ite_eq_sdiff {K A : Finset W} (hKA : K ⊆ A) {b κ : W → J} (F : (W → J) → R)
    (hκ : ∀ x ∈ K, κ x ∈ col x) (hb : ∀ x ∉ K, κ x = b x) :
    (assignSum col A b fun χ => if ∀ x ∈ K, χ x = κ x then F χ else 0) =
      assignSum col (A \ K) κ F := by
  conv_lhs => rw [← Finset.union_sdiff_of_subset hKA]
  rw [assignSum_union Finset.disjoint_sdiff]
  refine Eq.trans (assignSum_congr (F' := fun χ => if ∀ x ∈ K, χ x = κ x then
    assignSum col (A \ K) χ F else 0) fun χ _ _ => ?_)
    (assignSum_ite_eq_single (fun χ => assignSum col (A \ K) χ F) hκ hb)
  have hK : ∀ ψ : W → J, (∀ x ∉ A \ K, ψ x = χ x) → ∀ x ∈ K, ψ x = χ x := fun ψ h x hx =>
    h x fun h' => (Finset.mem_sdiff.1 h').2 hx
  by_cases hχ : ∀ x ∈ K, χ x = κ x
  · rw [if_pos hχ]
    exact assignSum_congr fun ψ _ hψ =>
      if_pos fun x hx => (hK ψ hψ x hx).trans (hχ x hx)
  · rw [if_neg hχ]
    refine Finset.sum_eq_zero fun f _ => if_neg fun h => hχ fun x hx => ?_
    simpa only [dif_neg fun h' => (Finset.mem_sdiff.1 h').2 hx] using h x hx

/-- A factor on the right passes through the sum. -/
theorem assignSum_mul {E : Finset W} {b : W → J} (a : R) (F : (W → J) → R) :
    assignSum col E b F * a = assignSum col E b fun χ => F χ * a :=
  Finset.sum_mul _ _ _

/-- **The sum over a union of a product of functions of the values on the two sets**, in the
nested form. -/
theorem assignSum_union_mul_sdiff {A B : Finset W} (b : W → J) {F H : (W → J) → R}
    (hF : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑A → F χ = F χ') (hH : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑B → H χ = H χ') :
    (assignSum col (A ∪ B) b fun χ => F χ * H χ) =
      assignSum col (A ∩ B) b fun κ =>
        assignSum col (A \ (A ∩ B)) κ F * assignSum col (B \ (A ∩ B)) κ H := by
  have e : A ∪ B = A ∩ B ∪ (A \ (A ∩ B) ∪ B \ (A ∩ B)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have d₁ : Disjoint (A ∩ B) (A \ (A ∩ B) ∪ B \ (A ∩ B)) :=
    Finset.disjoint_left.2 fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
  have d₂ : Disjoint (A \ (A ∩ B)) (B \ (A ∩ B)) := Finset.disjoint_left.2 fun x hx => by
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    tauto
  rw [e, assignSum_union d₁]
  refine assignSum_congr fun κ _ _ => ?_
  rw [assignSum_union d₂, assignSum_mul]
  refine assignSum_congr fun χ _ hχ => ?_
  rw [mul_assignSum]
  refine Eq.trans (assignSum_congr (F' := fun ψ => F χ * H ψ) fun ψ _ hψ => ?_)
    (assignSum_congr_of_eqOn (A := B) (fun ψ ψ' h => congrArg (F χ * ·) (hH h)) fun x hxB hx =>
      hχ x fun h => hx (Finset.mem_sdiff.2 ⟨hxB, (Finset.mem_sdiff.1 h).2⟩))
  refine congrArg (· * H ψ) (hF fun x hx => hψ x fun h => ?_)
  obtain ⟨hxB, hxK⟩ := Finset.mem_sdiff.1 h
  exact hxK (Finset.mem_inter.2 ⟨hx, hxB⟩)

variable {st : (W → J) → W → Finset I}

/-- **The nested sum over two unions**: over the labels and states on the common points, the
products of the two sums with these frozen. -/
theorem assignSum_assignSum_union_mul {E₁ E₂ : Finset W} {F₁ F₂ : Finset W} (b : W → J)
    (b' : W → I) {P Q : (W → J) → (W → I) → R}
    (hP : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E₁ → EqOn s s' ↑F₁ → P χ s = P χ' s')
    (hQ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑E₂ → EqOn s s' ↑F₂ → Q χ s = Q χ' s')
    (hst₁ : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑E₁ → ∀ x ∈ F₁, st χ x = st χ' x)
    (hst₂ : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑E₂ → ∀ x ∈ F₂, st χ x = st χ' x)
    (hst : ∀ ⦃χ χ'⦄, EqOn χ χ' ↑(E₁ ∩ E₂) → ∀ x ∈ F₁ ∩ F₂, st χ x = st χ' x) :
    (assignSum col (E₁ ∪ E₂) b fun χ =>
        assignSum (st χ) (F₁ ∪ F₂) b' fun s => P χ s * Q χ s) =
      assignSum col (E₁ ∩ E₂) b fun κ => assignSum (st κ) (F₁ ∩ F₂) b' fun τ =>
        (assignSum col E₁ b fun χ => assignSum (st χ) F₁ b' fun s =>
            frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * P χ s) *
          assignSum col E₂ b fun χ => assignSum (st χ) F₂ b' fun s =>
            frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * Q χ s := by
  have e : E₁ ∪ E₂ = E₁ ∩ E₂ ∪ (E₁ \ (E₁ ∩ E₂) ∪ E₂ \ (E₁ ∩ E₂)) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have d₁ : Disjoint (E₁ ∩ E₂) (E₁ \ (E₁ ∩ E₂) ∪ E₂ \ (E₁ ∩ E₂)) :=
    Finset.disjoint_left.2 fun x hx => by
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
  have d₂ : Disjoint (E₁ \ (E₁ ∩ E₂)) (E₂ \ (E₁ ∩ E₂)) := Finset.disjoint_left.2 fun x hx => by
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hx ⊢
    tauto
  rw [e, assignSum_union d₁]
  refine assignSum_congr fun κ hκ hb => ?_
  rw [assignSum_union d₂]
  -- the states on the common faces come out
  have hfib : ∀ χ, (∀ x ∈ E₁ ∩ E₂, χ x = κ x) →
      (assignSum (st χ) (F₁ ∪ F₂) b' fun s => P χ s * Q χ s) =
        assignSum (st κ) (F₁ ∩ F₂) b' fun τ =>
          assignSum (st χ) (F₁ \ (F₁ ∩ F₂)) τ (P χ) *
            assignSum (st χ) (F₂ \ (F₁ ∩ F₂)) τ (Q χ) := fun χ hχ => by
    rw [assignSum_union_mul_sdiff b' (fun _ _ h => hP (eqOn_refl χ _) h)
      (fun _ _ h => hQ (eqOn_refl χ _) h)]
    exact assignSum_congr_col (fun x hx => hst hχ x hx) _ _
  -- each side sees the labels on its own points only
  have hPdep : ∀ τ ⦃χ χ'⦄, EqOn χ χ' ↑E₁ →
      assignSum (st χ) (F₁ \ (F₁ ∩ F₂)) τ (P χ) =
        assignSum (st χ') (F₁ \ (F₁ ∩ F₂)) τ (P χ') := fun τ χ χ' h => by
    rw [assignSum_congr_col (fun x hx => hst₁ h x (Finset.mem_sdiff.1 hx).1)]
    exact assignSum_congr fun s _ _ => hP h (eqOn_refl s _)
  have hQdep : ∀ τ ⦃χ χ'⦄, EqOn χ χ' ↑E₂ →
      assignSum (st χ) (F₂ \ (F₁ ∩ F₂)) τ (Q χ) =
        assignSum (st χ') (F₂ \ (F₁ ∩ F₂)) τ (Q χ') := fun τ χ χ' h => by
    rw [assignSum_congr_col (fun x hx => hst₂ h x (Finset.mem_sdiff.1 hx).1)]
    exact assignSum_congr fun s _ _ => hQ h (eqOn_refl s _)
  calc _ = assignSum col (E₁ \ (E₁ ∩ E₂)) κ (fun χ => assignSum col (E₂ \ (E₁ ∩ E₂)) χ fun ψ =>
        assignSum (st κ) (F₁ ∩ F₂) b' fun τ =>
          assignSum (st ψ) (F₁ \ (F₁ ∩ F₂)) τ (P ψ) *
            assignSum (st ψ) (F₂ \ (F₁ ∩ F₂)) τ (Q ψ)) := by
        refine assignSum_congr fun χ _ hχ => assignSum_congr fun ψ _ hψ => hfib ψ fun x hx => ?_
        rw [hψ x fun h => (Finset.mem_sdiff.1 h).2 hx, hχ x fun h => (Finset.mem_sdiff.1 h).2 hx]
    _ = assignSum (st κ) (F₁ ∩ F₂) b' fun τ =>
        assignSum col (E₁ \ (E₁ ∩ E₂)) κ fun χ => assignSum col (E₂ \ (E₁ ∩ E₂)) χ fun ψ =>
          assignSum (st ψ) (F₁ \ (F₁ ∩ F₂)) τ (P ψ) *
            assignSum (st ψ) (F₂ \ (F₁ ∩ F₂)) τ (Q ψ) := by
        refine Eq.trans (assignSum_congr fun χ _ _ => ?_) (assignSum_comm _ _ _ _ _)
        exact assignSum_comm _ _ _ _ _
    _ = _ := by
        refine assignSum_congr fun τ hτ hb' => ?_
        have hsplit : ∀ {F : Finset W} (hF : F₁ ∩ F₂ ⊆ F) (M : (W → J) → (W → I) → R)
            (χ : W → J), (∀ x ∈ E₁ ∩ E₂, χ x = κ x) →
            (assignSum (st χ) F b' fun s => frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * M χ s) =
              assignSum (st χ) (F \ (F₁ ∩ F₂)) τ (M χ) := fun hF M χ hχ => by
          rw [← assignSum_ite_eq_sdiff hF (M χ) (fun x hx => hst hχ x hx ▸ hτ x hx) hb']
          refine assignSum_congr fun s _ _ => ?_
          by_cases hs : ∀ x ∈ F₁ ∩ F₂, s x = τ x
          · rw [frozenAt, if_pos ⟨hχ, hs⟩, one_mul, if_pos hs]
          · rw [frozenAt, if_neg fun h => hs h.2, zero_mul, if_neg hs]
        have hleft : ∀ {E : Finset W} {F : Finset W} (hE : E₁ ∩ E₂ ⊆ E) (hF : F₁ ∩ F₂ ⊆ F)
            (M : (W → J) → (W → I) → R),
            (assignSum col E b fun χ => assignSum (st χ) F b' fun s =>
              frozenAt (E₁ ∩ E₂) (F₁ ∩ F₂) κ τ χ s * M χ s) =
              assignSum col (E \ (E₁ ∩ E₂)) κ fun χ =>
                assignSum (st χ) (F \ (F₁ ∩ F₂)) τ (M χ) := fun hE hF M => by
          rw [← assignSum_ite_eq_sdiff hE _ hκ hb]
          refine assignSum_congr fun χ _ _ => ?_
          by_cases hχ : ∀ x ∈ E₁ ∩ E₂, χ x = κ x
          · rw [if_pos hχ, hsplit hF M χ hχ]
          · rw [if_neg hχ]
            exact Finset.sum_eq_zero fun s _ => mul_eq_zero_of_left (if_neg fun h => hχ h.1) _
        rw [hleft Finset.inter_subset_left Finset.inter_subset_left P,
          hleft Finset.inter_subset_right Finset.inter_subset_right Q, assignSum_mul]
        refine assignSum_congr fun χ _ hχ => ?_
        rw [mul_assignSum]
        refine Eq.trans (assignSum_congr fun ψ _ hψ => ?_)
          (assignSum_congr_of_eqOn (A := E₂) (fun ψ ψ' h => congrArg
            (assignSum (st χ) (F₁ \ (F₁ ∩ F₂)) τ (P χ) * ·) (hQdep τ h)) fun x hx h =>
            hχ x fun h' => h (Finset.mem_sdiff.2 ⟨hx, (Finset.mem_sdiff.1 h').2⟩))
        refine congrArg (· * assignSum (st ψ) (F₂ \ (F₁ ∩ F₂)) τ (Q ψ)) (hPdep τ fun x hx => ?_)
        exact hψ x fun h => (Finset.mem_sdiff.1 h).2
          (Finset.mem_inter.2 ⟨hx, (Finset.mem_sdiff.1 h).1⟩)

/-- **Points carried along a map** that is injective on the set. -/
theorem assignSum_map {W' : Type*} {col' : W' → Finset J} {E : Finset W'} {i : W' → W}
    (hi : Injective i) (hcol : ∀ x ∈ E, col (i x) = col' x) (b : W → J) {F : (W → J) → R}
    {F' : (W' → J) → R}
    (hF : ∀ χ, (∀ x ∉ E.image i, χ x = b x) → F χ = F' (χ ∘ i)) :
    assignSum col (E.image i) b F = assignSum col' E (b ∘ i) F' := by
  refine Finset.sum_bij' (fun f _ x hx => f (i x) (Finset.mem_image_of_mem i hx))
    (fun g _ y hy => g (Finset.mem_image.1 hy).choose (Finset.mem_image.1 hy).choose_spec.1)
    (fun f hf => ?_) (fun g hg => ?_) (fun f _ => ?_) (fun g _ => ?_) fun f _ => ?_
  · exact Finset.mem_pi.2 fun x hx => hcol x hx ▸ Finset.mem_pi.1 hf _ _
  · refine Finset.mem_pi.2 fun y hy => ?_
    obtain ⟨h, e⟩ := (Finset.mem_image.1 hy).choose_spec
    have := Finset.mem_pi.1 hg _ h
    rwa [← hcol _ h, e] at this
  · funext y hy
    have hc : ∀ z (hz : z ∈ E.image i), z = y → f z hz = f y hy := by
      rintro z hz rfl
      rfl
    exact hc _ _ (Finset.mem_image.1 hy).choose_spec.2
  · funext x hx
    have hc : ∀ z (hz : z ∈ E), z = x → g z hz = g x hx := by
      rintro z hz rfl
      rfl
    exact hc _ _ (hi (Finset.mem_image.1 (Finset.mem_image_of_mem i hx)).choose_spec.2)
  · rw [hF _ fun x hx => dif_neg hx]
    refine congrArg F' (funext fun x => ?_)
    rw [comp_apply]
    by_cases hx : x ∈ E
    · rw [dif_pos (Finset.mem_image_of_mem i hx), dif_pos hx]
    · have h' : i x ∉ E.image i := fun h => by
        obtain ⟨z, hz, e⟩ := Finset.mem_image.1 h
        exact hx (hi e ▸ hz)
      rw [dif_neg h', dif_neg hx]
      rfl

end FieldTheoryResults.RimSystem

end
