import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Vortex


noncomputable section

namespace HoneycombLattice

open Complex Matrix

section Site

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem pauliEval_ι_eq_pauliAt (j : J) (α : Fin 3) :
    pauliEval (FreeAlgebra.ι ℂ (j, α)) = pauliAt j α := by
  simp [pauliEval, FreeAlgebra.lift_ι_apply]

theorem pauliAt_one_eq_sigmaY (j : J) :
    pauliAt j 1 = Matrix.of fun σ τ : J → Fin 2 =>
      if ∀ k, k ≠ j → σ k = τ k then (!![0, -I; I, 0] : Matrix (Fin 2) (Fin 2) ℂ) (σ j) (τ j)
      else 0 :=
  rfl

theorem pauliAt_two_eq_sigmaZ (j : J) :
    pauliAt j 2 = Matrix.of fun σ τ : J → Fin 2 =>
      if ∀ k, k ≠ j → σ k = τ k then (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) (σ j) (τ j)
      else 0 :=
  rfl

theorem mul_pauliAt_apply_sum (j : J) (α : Fin 3) (A : Matrix (J → Fin 2) (J → Fin 2) ℂ)
    (σ τ : J → Fin 2) :
    (A * pauliAt j α) σ τ = ∑ a : Fin 2, A σ (Function.update τ j a) *
      (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] α : Matrix (Fin 2) (Fin 2) ℂ)
        a (τ j) := by
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 2)), ∀ b ∈ (Finset.univ : Finset (Fin 2)),
      Function.update τ j a = Function.update τ j b → a = b := fun a _ b _ hab => by
    simpa using congrFun hab j
  have hzero : ∀ ρ ∈ (Finset.univ : Finset (J → Fin 2)),
      ρ ∉ Finset.univ.image (Function.update τ j) → A σ ρ * pauliAt j α ρ τ = 0 := by
    intro ρ _ hρ
    have h : ¬ ∀ k, k ≠ j → ρ k = τ k := fun h => hρ (Finset.mem_image.2 ⟨ρ j,
      Finset.mem_univ _, funext fun k => by
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]
        · rw [Function.update_of_ne hk]; exact (h k hk).symm⟩)
    simp only [pauliAt, of_apply, if_neg h, mul_zero]
  rw [mul_apply, ← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_image hinj]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h : ∀ k, k ≠ j → Function.update τ j a k = τ k := fun k hk =>
    Function.update_of_ne hk _ _
  simp only [pauliAt, of_apply, if_pos h, Function.update_self]

theorem mul_pauliAt_zero_apply (j : J) (A : Matrix (J → Fin 2) (J → Fin 2) ℂ)
    (σ τ : J → Fin 2) :
    (A * pauliAt j 0) σ τ = A σ (Function.update τ j (τ j + 1)) := by
  rw [mul_pauliAt_apply_sum, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨τ j, rfl⟩ with h | h <;> simp [h]

theorem mul_pauliAt_one_apply (j : J) (A : Matrix (J → Fin 2) (J → Fin 2) ℂ)
    (σ τ : J → Fin 2) :
    (A * pauliAt j 1) σ τ =
      A σ (Function.update τ j (τ j + 1)) * (I * (-1) ^ (τ j : ℕ)) := by
  rw [mul_pauliAt_apply_sum, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨τ j, rfl⟩ with h | h <;> simp [h]

theorem mul_pauliAt_two_apply (j : J) (A : Matrix (J → Fin 2) (J → Fin 2) ℂ)
    (σ τ : J → Fin 2) :
    (A * pauliAt j 2) σ τ = A σ τ * (-1) ^ (τ j : ℕ) := by
  rw [mul_pauliAt_apply_sum, Fin.sum_univ_two]
  rcases Fin.exists_fin_two.mp ⟨τ j, rfl⟩ with h | h
  · rw [show Function.update τ j 0 = τ from h ▸ Function.update_eq_self j τ]
    simp [h]
  · rw [show Function.update τ j 1 = τ from h ▸ Function.update_eq_self j τ]
    simp [h]

end Site

variable {L M : ℕ} [NeZero L] [NeZero M]

theorem conj_effectiveSpinEmbedding_apply (Jz : ℝ)
    (X : Matrix (Vertex L M → Fin 2) (Vertex L M → Fin 2) ℂ) (m m' : EffectiveSpin L M → Fin 2) :
    ((effectiveSpinEmbedding (L := L) (M := M) Jz)ᴴ * X * effectiveSpinEmbedding Jz :
      Matrix (EffectiveSpin L M → Fin 2) (EffectiveSpin L M → Fin 2) ℂ) m m' =
      X (fun v => if v.2 = 0 ∨ 0 ≤ Jz then m v.1 else m v.1 + 1)
        (fun v => if v.2 = 0 ∨ 0 ≤ Jz then m' v.1 else m' v.1 + 1) := by
  simp [mul_apply, effectiveSpinEmbedding, conjTranspose_apply, apply_ite (star : ℂ → ℂ),
    ite_mul, mul_ite, Finset.sum_ite_eq']

theorem ite_one_mul_congr {P Q : Prop} [Decidable P] [Decidable Q] {x y : ℂ} (hPQ : P ↔ Q)
    (h : P → x = y) : (if P then (1 : ℂ) else 0) * x = (if Q then (1 : ℂ) else 0) * y := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (hPQ.mp hP), h hP]
  · rw [if_neg hP, if_neg (fun hQ => hP (hPQ.mpr hQ)), zero_mul, zero_mul]

theorem plaquette_entry_core {a b c d : ZMod L × ZMod M} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (e : Fin 2)
    (m m' : EffectiveSpin L M → Fin 2) :
    (1 * pauliAt a 1 * pauliAt b 1 * pauliAt c 2 * pauliAt d 2 :
      Matrix (EffectiveSpin L M → Fin 2) (EffectiveSpin L M → Fin 2) ℂ) m m' =
    (1 * pauliAt ((a, 0) : Vertex L M) 2 * pauliAt ((a, 1) : Vertex L M) 2 *
        pauliAt ((c, 0) : Vertex L M) 0 * pauliAt ((a, 1) : Vertex L M) 0 *
        pauliAt ((c, 0) : Vertex L M) 1 * pauliAt ((b, 1) : Vertex L M) 1 *
        pauliAt ((b, 0) : Vertex L M) 2 * pauliAt ((b, 1) : Vertex L M) 2 *
        pauliAt ((b, 0) : Vertex L M) 0 * pauliAt ((d, 1) : Vertex L M) 0 *
        pauliAt ((a, 0) : Vertex L M) 1 * pauliAt ((d, 1) : Vertex L M) 1 :
      Matrix (Vertex L M → Fin 2) (Vertex L M → Fin 2) ℂ)
      (fun v => if v.2 = 0 then m v.1 else m v.1 + e)
      (fun v => if v.2 = 0 then m' v.1 else m' v.1 + e) := by
  have hfin : ∀ x : Fin 2, x + 1 + 1 = x := by decide
  simp only [mul_pauliAt_zero_apply, mul_pauliAt_one_apply, mul_pauliAt_two_apply]
  simp only [mul_assoc, one_apply]
  refine ite_one_mul_congr ⟨fun h1 => ?_, fun h2 => ?_⟩ (fun h1 => ?_)
  · subst h1
    funext ⟨r, i⟩
    by_cases ra : r = a
    · subst ra
      fin_cases i <;> simp [hfin, Function.update_apply, hab, hac, had, hab.symm, hac.symm,
        had.symm] <;> abel
    by_cases rb : r = b
    · subst rb
      fin_cases i <;> simp [hfin, Function.update_apply, hab, hbc, hbd, hab.symm, hbc.symm,
        hbd.symm] <;> abel
    by_cases rc : r = c
    · subst rc
      fin_cases i <;> simp [hfin, Function.update_apply, hac, hbc, hcd, hac.symm, hbc.symm,
        hcd.symm]
    by_cases rd : r = d
    · subst rd
      fin_cases i <;> simp [hfin, Function.update_apply, had, hbd, hcd, had.symm, hbd.symm,
        hcd.symm]
    fin_cases i <;> simp [Function.update_apply, ra, rb, rc, rd]
  · funext r
    have hr := congrFun h2 (r, 0)
    clear h2
    by_cases ra : r = a
    · subst ra
      simpa [hfin, Function.update_apply, hab, hac, had, hab.symm, hac.symm, had.symm] using hr
    by_cases rb : r = b
    · subst rb
      simpa [hfin, Function.update_apply, hab, hbc, hbd, hab.symm, hbc.symm, hbd.symm] using hr
    by_cases rc : r = c
    · subst rc
      simpa [hfin, Function.update_apply, hac, hbc, hcd, hac.symm, hbc.symm, hcd.symm] using hr
    by_cases rd : r = d
    · subst rd
      simpa [hfin, Function.update_apply, had, hbd, hcd, had.symm, hbd.symm, hcd.symm] using hr
    simpa [Function.update_apply, ra, rb, rc, rd] using hr
  · subst h1
    simp only [Function.update_apply, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm,
      hbc.symm, hbd.symm, hcd.symm, Prod.mk.injEq, if_true, if_false, and_true, and_false,
      true_and, false_and, hfin]
    rcases (Fin.exists_fin_two.mp ⟨e, rfl⟩ : e = 0 ∨ e = 1) with he | he <;>
    rcases (Fin.exists_fin_two.mp ⟨m' a, rfl⟩ : m' a = 0 ∨ m' a = 1) with ha | ha <;>
    rcases (Fin.exists_fin_two.mp ⟨m' b, rfl⟩ : m' b = 0 ∨ m' b = 1) with hb | hb <;>
    rcases (Fin.exists_fin_two.mp ⟨m' c, rfl⟩ : m' c = 0 ∨ m' c = 1) with hc | hc <;>
    rcases (Fin.exists_fin_two.mp ⟨m' d, rfl⟩ : m' d = 0 ∨ m' d = 1) with hd | hd <;>
    simp [he, ha, hb, hc, hd]

end HoneycombLattice

end
