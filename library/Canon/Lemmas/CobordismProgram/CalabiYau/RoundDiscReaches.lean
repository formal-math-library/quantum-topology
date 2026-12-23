import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.DiscTuple

/-!
# Round discs reach the lower cut

Every component of every cell of a family of round discs reaches the lower cut, so such a family
lies in the noncompact part of the surfaces.

## Main results

* `CobordismProgram.isNoncompactTuple_of_isRoundDiscFamily`
-/

open CategoryTheory Simplicial Opposite Set Bundle HigherCat HigherBord

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {l : ℕ} {k : Fin 2 → ℕ} {p : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1 k l}

/-- **Families of round discs are noncompact**: every component reaches the lower cut. -/
theorem isNoncompactTuple_of_isRoundDiscFamily (h : IsRoundDiscFamily E p.1.1 (p.1.2 0)) :
    IsNoncompactTuple p := by
  intro β s lo hi _ x hx
  obtain rfl : β = 0 := Subsingleton.elim _ _
  by_cases hlow : x.2 1 ≤ (p.1.1 1).b (lo 1) s
  · exact ⟨x, mem_connectedComponentIn hx, hlow⟩
  obtain ⟨v, c, x₀, b, -, hc, -, hiff⟩ := h.2 s
  let F : (Fin 2 → ℝ) → (ℕ → ℝ) × (Fin 2 → ℝ) := fun u ↦
    (u 0 • v 0 + u 1 • v 1, ![c 0 * u 0 + c 1 * u 1, -(u 0 ^ 2 + u 1 ^ 2)])
  obtain ⟨⟨z, hz, hzx⟩, hbox⟩ := hx
  obtain ⟨w, a, hw, rfl⟩ := (hiff z (congrArg (fun y : TotalInf 2 l ↦ y.2.2) hzx :)).1 hz
  obtain rfl : F w = x := Prod.ext (congrArg Prod.fst hzx :)
    (congrArg (fun y : TotalInf 2 l ↦ y.2.1) hzx :)
  have hmem : ∀ u : Fin 2 → ℝ, u 0 ^ 2 + u 1 ^ 2 < 4 →
      (-2 < c 0 * u 0 + c 1 * u 1 ∧ c 0 * u 0 + c 1 * u 1 < 2) ∧
        (-4 < -(u 0 ^ 2 + u 1 ^ 2) ∧ -(u 0 ^ 2 + u 1 ^ 2) ≤ 0) := fun u hu ↦ by
    have : (c 0 * u 0 + c 1 * u 1) ^ 2 < 2 ^ 2 := by
      nlinarith [sq_nonneg (c 0 * u 1 - c 1 * u 0), sq_nonneg (c 0), sq_nonneg (c 1)]
    exact ⟨abs_lt.1 (abs_lt_of_sq_lt_sq this zero_le_two), by linarith,
      by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
  obtain ⟨⟨hw₀, hw₀'⟩, hw₁, hw₁'⟩ := hmem w hw
  obtain ⟨h0a, h0b⟩ := hbox 0
  obtain ⟨h1a, h1b⟩ := hbox 1
  simp only [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h0a h0b h1a h1b hlow
  rw [(h.1 _ _ _).1] at h0a h1a
  rw [(h.1 _ _ _).2] at h0b h1b hlow
  have hl₀ : (lo 0 : ℕ) = 0 := by
    by_contra h'
    rw [if_neg h'] at h0a
    linarith
  have hl₁ : (lo 1 : ℕ) = 0 := by
    by_contra h'
    rw [if_neg h'] at h1a
    linarith
  rw [if_pos hl₁] at hlow
  have hh₀ : (hi 0 : ℕ) ≠ 0 := fun h' ↦ by
    rw [if_pos h'] at h0b
    linarith
  have hh₁ : (hi 1 : ℕ) ≠ 0 := fun h' ↦ by
    rw [if_pos h'] at h1b
    linarith
  refine ⟨F ![3 / 2, 0], ?_, ?_⟩
  · have hsub : F '' {u | u 0 ^ 2 + u 1 ^ 2 < 4} ⊆
        cellFibre p.1.1 (p.1.2 0) s lo hi := by
      rintro _ ⟨u, hu, rfl⟩
      refine ⟨⟨_, (hiff _ rfl).2 ⟨u, 0, hu, rfl⟩, rfl⟩, fun i ↦ ?_⟩
      obtain ⟨⟨hu₀, hu₀'⟩, hu₁, hu₁'⟩ := hmem u hu
      rw [(h.1 _ _ _).1, (h.1 _ _ _).2]
      rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
      · rw [if_pos hl₀, if_neg hh₀]
        simp only [F, Matrix.cons_val_zero]
        constructor <;> linarith
      · rw [if_pos hl₁, if_neg hh₁]
        simp only [F, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        constructor <;> linarith
    have hcont : Continuous F := Continuous.prodMk (by fun_prop) (by fun_prop)
    exact (convex_openDisc.isPreconnected.image _ hcont.continuousOn).subset_connectedComponentIn
      ⟨w, hw, rfl⟩ hsub ⟨![3 / 2, 0], by simp; norm_num, rfl⟩
  · rw [(h.1 _ _ _).2, if_pos hl₁]
    simp [F]
    norm_num

end CobordismProgram
