import Canon.Geometry.Manifold.Bordism.OpenClosed

open Set

universe u v

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- `σ_x` keeps the black boundary: for `p ∈ C_n⃗* ⊔ C_n⃗`, `permuteShift σ p` lies in
`C_n⃗* ⊔ C_{σ ▷ n⃗}`.
Catalogue: qt-con-symmetric-group-action-on-objects-and-symmetry-morphisms-of. -/
theorem OpenClosedObject.permuteShift_mem_blackBoundary {S : Type v} (x : OpenClosedObject S)
    (σ : Equiv.Perm (Fin x.length)) {p : ℝ²} (hp : p ∈ x.blackBoundary x) :
    x.permuteShift σ p ∈ x.blackBoundary (x.permute σ) := by
  unfold OpenClosedObject.permuteShift
  split_ifs with h
  · right
    have hj := h.choose_spec
    generalize h.choose = j at hj ⊢
    simp only [stdOneManifold, mem_iUnion] at hj ⊢
    obtain ⟨i, hi⟩ := hj
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨σ j, ?_⟩
    have hs : (x.permute σ).seq (σ j) = x.seq j := by
      simp [OpenClosedObject.permute]
    rw [hs]
    simp only [Matrix.cons_val_zero, Fin.val_zero] at hi
    have e0 : (p + !₂[((σ j : ℕ) : ℝ) - (j : ℕ), 0]) 0 = p 0 + (((σ j : ℕ) : ℝ) - (j : ℕ)) := by
      simp
    have e1 : (p + !₂[((σ j : ℕ) : ℝ) - (j : ℕ), 0]) 1 = p 1 := by
      simp
    by_cases h0 : x.seq j = 0
    · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq] at hi ⊢
      rw [e0, e1]
      push_cast at hi ⊢
      linear_combination hi
    · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq, mem_Icc] at hi ⊢
      rw [e0, e1]
      push_cast at hi ⊢
      exact ⟨hi.1, by linarith [hi.2.1], by linarith [hi.2.2]⟩
  · rcases hp with hp | hp
    · exact Or.inl hp
    · exfalso
      apply h
      simp only [stdOneManifold, mem_iUnion] at hp
      obtain ⟨j, hj⟩ := hp
      refine ⟨j, ?_⟩
      simp only [stdOneManifold, mem_iUnion]
      refine ⟨0, ?_⟩
      simp only [Matrix.cons_val_zero, Fin.val_zero]
      by_cases h0 : x.seq j = 0
      · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq] at hj ⊢
        push_cast at hj ⊢
        linear_combination hj
      · simp only [h0, ↓reduceIte, Set.mem_ofPred_eq, mem_Icc] at hj ⊢
        push_cast at hj ⊢
        exact ⟨hj.1, by linarith [hj.2.1], by linarith [hj.2.2]⟩

/-- Off `C_n⃗* ⊔ C_n⃗'` the tangent `blackTangent` is the convention value `!₂[1, 0]` of
`stdTangent`.
Catalogue: qt-def-category-of-open-closed-cobordisms-2. -/
theorem OpenClosedObject.blackTangent_of_notMem {S : Type v} (x y : OpenClosedObject S)
    {p : ℝ²} (hp : p ∉ x.blackBoundary y) : x.blackTangent y p = !₂[1, 0] := by
  have h0 : p ∉ stdOneManifold 0 x.seq := fun h => hp (Or.inl h)
  have h1 : p ∉ stdOneManifold x.length y.seq := fun h => hp (Or.inr h)
  rw [OpenClosedObject.blackTangent, if_neg h0, stdTangent, if_neg]
  rintro ⟨j, hj, hc⟩
  apply h1
  simp only [stdOneManifold, mem_iUnion]
  exact ⟨j, by rw [if_pos hj]; exact hc⟩
