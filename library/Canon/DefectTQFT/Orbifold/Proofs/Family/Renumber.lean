import Canon.DefectTQFT.Orbifold.Proofs.Family.Sum

/-!
# Renumbering disjoint unions of triangulations with full ends

The two ends of a disjoint union can be given any orders which keep the orders of the parts: after
the vertices of each part are renumbered with the incoming end first and the outgoing one next, a
renumbering of the union makes both ends increasing and keeps the order of each part.

## Main results

* `DefectTQFT.FullEndsTriangulation.exists_endsFirst`
* `DefectTQFT.FullEndsTriangulation.exists_renumber_sum`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {M N M' N' : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {W' : BordismB M' N'} {T₀ : TriangulationB M.carrier} {T₁ : TriangulationB N.carrier}
  {T₀' : TriangulationB M'.carrier} {T₁' : TriangulationB N'.carrier}

/-- The vertices can be renumbered with the incoming end first and the outgoing end next. -/
theorem exists_endsFirst (A : FullEndsTriangulation W T₀ T₁) :
    ∃ A' : FullEndsTriangulation W T₀ T₁,
      (∀ u v, v ∉ range A'.ι₀ → A'.ι₀ u < v) ∧
      ∀ u v, v ∉ range A'.ι₀ → v ∉ range A'.ι₁ → A'.ι₁ u < v := by
  classical
  let c : Fin A.T.numVertices → ℕ := fun v =>
    if v ∈ range A.ι₀ then 0 else if v ∈ range A.ι₁ then 1 else 2
  have hc₀ : ∀ v, c (A.ι₀ v) = 0 := fun v => if_pos (mem_range_self v)
  have hc₁ : ∀ v, c (A.ι₁ v) = 1 := fun v =>
    (if_neg fun ⟨w, hw⟩ => A.ne w v hw).trans (if_pos (mem_range_self v))
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun v => toLex (c v, v))
    fun a b h => (Prod.ext_iff.1 (toLex.injective h)).2
  have hlt : ∀ a b, c a < c b → σ a < σ b := fun a b h =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl h))
  refine ⟨A.transport (Diffeomorph.refl _ _ _) (EndIso.refl T₀ fun x => rfl)
    (EndIso.refl T₁ fun x => rfl) (fun x => rfl) (fun x => rfl) σ
    (fun a b h => hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [EndIso.refl, hc₀],
      A.strictMono₀ h⟩)))
    (fun a b h => hσ _ _ (Prod.Lex.lt_iff.2 (Or.inr ⟨by simp [EndIso.refl, hc₁],
      A.strictMono₁ h⟩))), fun u v hv => ?_, fun u v hv hv' => ?_⟩
  · refine lt_of_lt_of_eq (hlt (A.ι₀ u) (σ.symm v) ?_) (σ.apply_symm_apply v)
    rw [hc₀]
    simp only [c]
    rw [if_neg fun ⟨w, hw⟩ => hv ⟨w, (congrArg σ hw).trans (σ.apply_symm_apply v)⟩]
    split_ifs <;> omega
  · refine lt_of_lt_of_eq (hlt (A.ι₁ u) (σ.symm v) ?_) (σ.apply_symm_apply v)
    rw [hc₁]
    simp only [c]
    rw [if_neg fun ⟨w, hw⟩ => hv ⟨w, (congrArg σ hw).trans (σ.apply_symm_apply v)⟩,
      if_neg fun ⟨w, hw⟩ => hv' ⟨w, (congrArg σ hw).trans (σ.apply_symm_apply v)⟩]
    omega

/-- The disjoint union of two triangulations with full ends can be renumbered so that it induces
given orders on its ends, when these keep the orders of the parts, and keeps the order of each
part. -/
theorem exists_renumber_sum (A : FullEndsTriangulation W T₀ T₁)
    (B : FullEndsTriangulation W' T₀' T₁') {n₀ n₁ : ℕ}
    (e₀ : Fin n₀ ≃ Fin (T₀.sum T₀').numVertices) (e₁ : Fin n₁ ≃ Fin (T₁.sum T₁').numVertices)
    (l₀ : StrictMono fun u => e₀.symm (inlV (T₂ := T₀') u))
    (r₀ : StrictMono fun u => e₀.symm (inrV (T₁ := T₀) u))
    (l₁ : StrictMono fun u => e₁.symm (inlV (T₂ := T₁') u))
    (r₁ : StrictMono fun u => e₁.symm (inrV (T₁ := T₁) u)) :
    ∃ (A' : FullEndsTriangulation W T₀ T₁) (B' : FullEndsTriangulation W' T₀' T₁')
      (σ : Fin (A'.sum B').T.numVertices ≃ Fin (A'.sum B').T.numVertices),
      StrictMono (fun v => σ ((A'.sum B').ι₀ (e₀ v))) ∧
      StrictMono (fun v => σ ((A'.sum B').ι₁ (e₁ v))) ∧
      StrictMono (fun v => σ (inlV (T₂ := B'.T) v : Fin (A'.T.sum B'.T).numVertices)) ∧
      StrictMono fun v => σ (inrV (T₁ := A'.T) v : Fin (A'.T.sum B'.T).numVertices) := by
  classical
  obtain ⟨A', hA₀, hA₁⟩ := A.exists_endsFirst
  obtain ⟨B', hB₀, hB₁⟩ := B.exists_endsFirst
  refine ⟨A', B', ?_⟩
  let D := A'.sum B'
  let j₀ := fun v => D.ι₀ (e₀ v)
  let j₁ := fun v => D.ι₁ (e₁ v)
  have hj₀ : Injective j₀ := D.strictMono₀.injective.comp e₀.injective
  have hj₁ : Injective j₁ := D.strictMono₁.injective.comp e₁.injective
  -- incoming end in its order, outgoing end in its order, the rest
  let key : Fin D.T.numVertices → ℕ ×ₗ ℕ := fun v =>
    if h : v ∈ range j₀ then toLex (0, (h.choose : ℕ))
    else if h' : v ∈ range j₁ then toLex (1, (h'.choose : ℕ)) else toLex (2, (v : ℕ))
  have k₀ : ∀ u, key (j₀ u) = toLex (0, (u : ℕ)) := fun u => by
    have h : j₀ u ∈ range j₀ := mem_range_self u
    simp only [key, dif_pos h]
    rw [hj₀ h.choose_spec]
  have k₁ : ∀ u, key (j₁ u) = toLex (1, (u : ℕ)) := fun u => by
    have h : j₁ u ∈ range j₁ := mem_range_self u
    have hn : j₁ u ∉ range j₀ := fun ⟨w, hw⟩ => D.ne (e₀ w) (e₁ u) hw
    simp only [key, dif_neg hn, dif_pos h]
    rw [hj₁ h.choose_spec]
  have k₂ : ∀ v, v ∉ range j₀ → v ∉ range j₁ → key v = toLex (2, (v : ℕ)) := fun v h h' => by
    simp only [key, dif_neg h, dif_neg h']
  obtain ⟨σ, hσ⟩ := exists_perm_strictMono (fun v => toLex (key v, v))
    fun a b h => (Prod.ext_iff.1 (toLex.injective h)).2
  have hlt : ∀ {a b}, key a < key b → σ a < σ b := fun h =>
    hσ _ _ (Prod.Lex.lt_iff.2 (Or.inl h))
  -- a map from the vertices of one part which is increasing on each of the three blocks
  have part : ∀ {N₀ N₁ N : ℕ} (ι : Fin N₀ → Fin N) (ι' : Fin N₁ → Fin N)
      (k : Fin N → Fin D.T.numVertices) (f₀ : Fin N₀ → Fin n₀) (f₁ : Fin N₁ → Fin n₁),
      StrictMono ι → StrictMono ι' → StrictMono k → StrictMono f₀ → StrictMono f₁ →
      (∀ u v, v ∉ range ι → ι u < v) → (∀ u v, v ∉ range ι → v ∉ range ι' → ι' u < v) →
      (∀ u, k (ι u) = j₀ (f₀ u)) → (∀ u, k (ι' u) = j₁ (f₁ u)) →
      (∀ v, v ∉ range ι → v ∉ range ι' → k v ∉ range j₀ ∧ k v ∉ range j₁) →
      StrictMono fun v => σ (k v) := by
    intro N₀ N₁ N ι ι' k f₀ f₁ hι hι' hk hf₀ hf₁ h₀ h₁ e e' hrest a b hab
    refine hlt ?_
    by_cases ha : a ∈ range ι
    · obtain ⟨a, rfl⟩ := ha
      rw [e, k₀]
      by_cases hb : b ∈ range ι
      · obtain ⟨b, rfl⟩ := hb
        rw [e, k₀]
        exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, hf₀ (hι.lt_iff_lt.1 hab)⟩)
      by_cases hb' : b ∈ range ι'
      · obtain ⟨b, rfl⟩ := hb'
        rw [e', k₁]
        exact Prod.Lex.lt_iff.2 (Or.inl Nat.one_pos)
      · rw [k₂ _ (hrest b hb hb').1 (hrest b hb hb').2]
        exact Prod.Lex.lt_iff.2 (Or.inl Nat.two_pos)
    have hb : b ∉ range ι := fun ⟨u, hu⟩ => (h₀ u a ha).not_gt (hu ▸ hab)
    by_cases ha' : a ∈ range ι'
    · obtain ⟨a, rfl⟩ := ha'
      rw [e', k₁]
      by_cases hb' : b ∈ range ι'
      · obtain ⟨b, rfl⟩ := hb'
        rw [e', k₁]
        exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, hf₁ (hι'.lt_iff_lt.1 hab)⟩)
      · rw [k₂ _ (hrest b hb hb').1 (hrest b hb hb').2]
        exact Prod.Lex.lt_iff.2 (Or.inl Nat.one_lt_two)
    have hb' : b ∉ range ι' := fun ⟨u, hu⟩ => (h₁ u a ha ha').not_gt (hu ▸ hab)
    rw [k₂ _ (hrest a ha ha').1 (hrest a ha ha').2, k₂ _ (hrest b hb hb').1 (hrest b hb hb').2]
    exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, hk hab⟩)
  refine ⟨σ, fun a b h => hlt ?_, fun a b h => hlt ?_, ?_, ?_⟩
  · rw [show (A'.sum B').ι₀ (e₀ a) = j₀ a from rfl, show (A'.sum B').ι₀ (e₀ b) = j₀ b from rfl,
      k₀, k₀]
    exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, h⟩)
  · rw [show (A'.sum B').ι₁ (e₁ a) = j₁ a from rfl, show (A'.sum B').ι₁ (e₁ b) = j₁ b from rfl,
      k₁, k₁]
    exact Prod.Lex.lt_iff.2 (Or.inr ⟨rfl, h⟩)
  · refine part A'.ι₀ A'.ι₁ inlV _ _ A'.strictMono₀ A'.strictMono₁ strictMono_inlV l₀ l₁ hA₀ hA₁
      (fun u => ?_) (fun u => ?_) fun v h h' => ⟨?_, ?_⟩
    · simp [j₀, D, sum, sumMap]
    · simp [j₁, D, sum, sumMap]
    · rintro ⟨w, hw⟩
      rcases exists_inlV_or_inrV (e₀ w) with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact h ⟨x, strictMono_inlV.injective (by simpa [j₀, D, sum, sumMap, ← hx] using hw)⟩
      · exact inlV_ne_inrV v (B'.ι₀ x) (by simpa [j₀, D, sum, sumMap, ← hx] using hw.symm)
    · rintro ⟨w, hw⟩
      rcases exists_inlV_or_inrV (e₁ w) with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact h' ⟨x, strictMono_inlV.injective (by simpa [j₁, D, sum, sumMap, ← hx] using hw)⟩
      · exact inlV_ne_inrV v (B'.ι₁ x) (by simpa [j₁, D, sum, sumMap, ← hx] using hw.symm)
  · refine part B'.ι₀ B'.ι₁ inrV _ _ B'.strictMono₀ B'.strictMono₁ strictMono_inrV r₀ r₁ hB₀ hB₁
      (fun u => ?_) (fun u => ?_) fun v h h' => ⟨?_, ?_⟩
    · simp [j₀, D, sum, sumMap]
    · simp [j₁, D, sum, sumMap]
    · rintro ⟨w, hw⟩
      rcases exists_inlV_or_inrV (e₀ w) with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact inlV_ne_inrV (A'.ι₀ x) v (by simpa [j₀, D, sum, sumMap, ← hx] using hw)
      · exact h ⟨x, strictMono_inrV.injective (by simpa [j₀, D, sum, sumMap, ← hx] using hw)⟩
    · rintro ⟨w, hw⟩
      rcases exists_inlV_or_inrV (e₁ w) with ⟨x, hx⟩ | ⟨x, hx⟩
      · exact inlV_ne_inrV (A'.ι₁ x) v (by simpa [j₁, D, sum, sumMap, ← hx] using hw)
      · exact h' ⟨x, strictMono_inrV.injective (by simpa [j₁, D, sum, sumMap, ← hx] using hw)⟩

end DefectTQFT.FullEndsTriangulation

end
