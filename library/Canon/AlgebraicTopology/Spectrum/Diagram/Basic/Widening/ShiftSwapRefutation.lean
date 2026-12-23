import Canon.AlgebraicTopology.Spectrum.Diagram.Basic.Widening.ShiftSwap

section

open CategoryTheory MonoidalCategory OnePoint Topology
open scoped Matrix

/-- Over the swapped block `B ⊕ 1`, the balancing `[diag(1, -1), s₀, v] = [1, s₀, -v]` fails: the
entry `γ₂₂` of a non-collapsed point is invariant, and it is `-1` for `diag(1, -1)`, `1` for `1`. -/
theorem ShiftSwap.not_indexHom_orth_one_two_balance :
    ¬ ∀ (v : Fin (2 - 1) → ℝ) (D : Matrix.orthogonalGroup (Fin 2) ℝ),
      (D : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.diagonal ![1, -1] →
      (Quot.mk _ (.inl ⟨(D, ((0 : Fin 0 → ℝ) : sphere 0),
          (v : OnePoint (Fin (2 - 1) → ℝ))), by decide⟩) :
        ShiftSwap.MatrixGroupSpectrum.indexHom
          (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 2) =
      Quot.mk _ (.inl ⟨(1, ((0 : Fin 0 → ℝ) : sphere 0),
          ((-v : Fin (2 - 1) → ℝ) : OnePoint (Fin (2 - 1) → ℝ))), by decide⟩) := by
  classical
  intro h
  let D : Matrix.orthogonalGroup (Fin 2) ℝ := ⟨Matrix.diagonal ![1, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  have h1 := h 0 D rfl
  let f : (Subtype fun _ : Matrix.orthogonalGroup (Fin 2) ℝ × sphere 0 ×
      OnePoint (Fin (2 - 1) → ℝ) => 1 ≤ 2) ⊕ PUnit.{1} → ℝ :=
    Sum.elim (fun t => if t.1.2.1 = ∞ ∨ t.1.2.2 = ∞ then 0
      else (t.1.1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1) fun _ => 0
  have hdeg : ∀ x, Sum.elim (fun t => t.1.2.1 = ∞ ∨ t.1.2.2 = ∞) (fun _ => True) x →
      f x = 0 := by
    rintro (⟨⟨γ, s, u⟩, hs⟩ | ⟨⟩) hx
    · change s = ∞ ∨ u = ∞ at hx
      simp only [f, Sum.elim_inl, hx, ↓reduceIte]
    · rfl
  have hcol : ∀ (γ : Matrix.orthogonalGroup (Fin 2) ℝ)
      (B : Matrix.orthogonalGroup (Fin (2 - 1)) ℝ) (C : Matrix.orthogonalGroup (Fin 2) ℝ),
      (C : Matrix (Fin 2) (Fin 2) ℝ) = ShiftSwap.MatrixGroupSpectrum.blockMatrix
        (Nat.sub_add_cancel (by decide : 1 ≤ 2)) (B : Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℝ) 1 →
      ((γ * C : Matrix.orthogonalGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 =
        (γ : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    intro γ B C hC
    have e0 : (C : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by rw [hC]; rfl
    have e1 : (C : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := by rw [hC]; rfl
    rw [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, e0, e1, mul_zero, zero_add,
      mul_one]
  let F : ShiftSwap.MatrixGroupSpectrum.indexHom
      (fun n => Matrix.orthogonalGroup (Fin n) ℝ) 1 2 → ℝ :=
    Quot.lift f (by
      rintro x y (⟨hx, hy⟩ | ⟨⟨⟨γ, s, u⟩, hs⟩, B, C, hC, rfl, rfl⟩)
      · exact (hdeg x hx).trans (hdeg y hy).symm
      · cases u <;> simp [f, hcol γ B C hC])
  have h2 : f (.inl ⟨(D, ((0 : Fin 0 → ℝ) : sphere 0),
      ((0 : Fin (2 - 1) → ℝ) : OnePoint (Fin (2 - 1) → ℝ))), by decide⟩) =
      f (.inl ⟨(1, ((0 : Fin 0 → ℝ) : sphere 0),
        ((-0 : Fin (2 - 1) → ℝ) : OnePoint (Fin (2 - 1) → ℝ))), by decide⟩) := congrArg F h1
  norm_num [f, D] at h2

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
