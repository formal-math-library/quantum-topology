/-
The torsion of a splitting whose second handlebody is standard.
-/
import Canon.Lemmas.Gauge.SplittingTorsion.PairInvariance
import Canon.Other.Proofs.Lemmas.Combinatorics.SurfaceWord.Standard

/-!
# Reduction of the complex of a standard splitting

If the generators `aᵢ` of the surface go to the free generators of the second handlebody and the
`bᵢ` to `1`, the torsion of two representations that agree on the surface is that of the complex
of three matrices given by the first representation, the words of the `bᵢ` in the first
handlebody, and the second representation.  This is the shape of the complex of a triangulation
after spanning trees are removed.

* `Gauge.SplittingTorsion.foxRow`: the row of the blocks `ρ xᵢ - 1`.
* `Gauge.SplittingTorsion.fox_orientableWord`: the derivatives of the relator.
* `Gauge.SplittingTorsion.pairTorsion_eq_of_standard`: the reduction.
-/

open Matrix
open scoped commutatorElement

noncomputable section

namespace Gauge.SplittingTorsion

variable {g : ℕ} {α n : Type} [Fintype α] [DecidableEq α] [Fintype n] [DecidableEq n]

/-- The row of the blocks `ρ xᵢ - 1`. -/
def foxRow {ι R : Type*} [CommRing R] (ρ : FreeGroup ι →* Matrix n n R) : Matrix n (ι × n) R :=
  fun a p => (ρ (.of p.1) - 1) a p.2

/-- The derivative of a product of words that all go to `1` is the sum of the derivatives. -/
theorem fox_prod_of_forall_eq_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (ρ : FreeGroup ι →* Matrix n n R) :
    ∀ l : List (FreeGroup ι), (∀ w ∈ l, ρ w = 1) → fox ρ l.prod = (l.map (fox ρ)).sum
  | [], _ => by simp
  | w :: l, h => by
    rw [List.prod_cons, List.map_cons, List.sum_cons, fox_mul, h w List.mem_cons_self,
      Matrix.one_mul, fox_prod_of_forall_eq_one ρ l fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The derivatives of the surface relator at a representation that kills every `bᵢ`. -/
theorem fox_orientableWord (ρ : FreeGroup (Fin g × Fin 2) →* Matrix n n ℝ)
    (hb : ∀ i, ρ (.of (i, 1)) = 1) :
    fox ρ (Canon.SurfaceWord.orientableWord g) =
      Matrix.of fun a p => if p.1.2 = 1 then (ρ (.of (p.1.1, 0)) - 1) a p.2 else 0 := by
  have hb' : ∀ i, ρ (.of (i, 1))⁻¹ = 1 := fun i => by
    have := congrArg ρ (mul_inv_cancel (FreeGroup.of ((i, 1) : Fin g × Fin 2)))
    rwa [_root_.map_mul, hb, Matrix.one_mul, _root_.map_one] at this
  have hA : ∀ x, ρ x * ρ x⁻¹ = 1 := fun x => by
    rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  have hc : ∀ i, ρ ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆ = 1 :=
    fun i => by
    simp only [commutatorElement_def, _root_.map_mul, hb, hb', Matrix.mul_one, hA]
  have hf : ∀ i, fox ρ ⁅FreeGroup.of (i, (0 : Fin 2)), FreeGroup.of (i, (1 : Fin 2))⁆ =
      ρ (.of (i, 0)) * (generatorRow (i, 1) : Matrix n ((Fin g × Fin 2) × n) ℝ) -
        generatorRow (i, 1) := fun i => by
    simp only [commutatorElement_def, fox_mul, fox_inv, fox_of, _root_.map_mul, hb, hb',
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hA]
    ext a p
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring
  rw [Canon.SurfaceWord.orientableWord, fox_prod_of_forall_eq_one ρ _ (fun w hw => by
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hw
    exact hc i), List.map_ofFn, List.sum_ofFn]
  ext a ⟨⟨j, k⟩, b⟩
  simp only [Function.comp_apply, hf, Matrix.sum_apply, Matrix.sub_apply, Matrix.mul_apply,
    generatorRow_apply, Matrix.of_apply]
  fin_cases k <;>
    simp [Prod.ext_iff, Finset.sum_sub_distrib, Matrix.one_apply, ite_and, eq_comm]

/-- The rows of the surface generators, those of the `bᵢ` first. -/
def surfaceRows (g : ℕ) (n : Type) : (Fin g × n) ⊕ (Fin g × n) ≃ (Fin g × Fin 2) × n where
  toFun := Sum.elim (fun p => ((p.1, 1), p.2)) fun p => ((p.1, 0), p.2)
  invFun p := if p.1.2 = 1 then .inl (p.1.1, p.2) else .inr (p.1.1, p.2)
  left_inv x := by rcases x with x | x <;> simp
  right_inv p := by
    obtain ⟨⟨i, k⟩, a⟩ := p
    fin_cases k <;> simp

/-- **Reduction for a standard second handlebody.** -/
theorem pairTorsion_eq_of_standard {wU : Fin g × Fin 2 → FreeGroup α}
    {wV : Fin g × Fin 2 → FreeGroup (Fin g)} {u : FreeGroup α →* Matrix n n ℝ}
    {v : FreeGroup (Fin g) →* Matrix n n ℝ} (ha : ∀ i, wV (i, 0) = FreeGroup.of i)
    (hb : ∀ i, wV (i, 1) = 1)
    (hRU : FreeGroup.lift wU (Canon.SurfaceWord.orientableWord g) = 1)
    (hagree : u.comp (FreeGroup.lift wU) = v.comp (FreeGroup.lift wV)) :
    pairTorsion (Canon.SurfaceWord.orientableWord g) wU wV u v =
      fourTermTorsion (foxColumn u) (foxJacobian u fun i => wU (i, 1)) (foxRow v) := by
  have hRV : FreeGroup.lift wV (Canon.SurfaceWord.orientableWord g) = 1 := by
    rw [Canon.SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
    simp [map_commutatorElement, hb, commutatorElement_one_right]
  set ρ := u.comp (FreeGroup.lift wU) with hρ
  have hρa : ∀ i, ρ (.of (i, 0)) = v (.of i) := fun i => by rw [hagree]; simp [ha]
  have hρb : ∀ i, ρ (.of (i, 1)) = 1 := fun i => by rw [hagree]; simp [hb]
  obtain ⟨h₁, h₂⟩ := pairTorsion_complex hRU hRV hagree
  rw [← hρ] at h₂
  set d₁ := fromCols (foxJacobian u wU) (-foxJacobian v wV)
  set d₂ := fox ρ (Canon.SurfaceWord.orientableWord g) with hd₂
  have e₁ : d₁.submatrix (surfaceRows g n) id =
      fromBlocks (foxJacobian u fun i => wU (i, 1)) 0 (foxJacobian u fun i => wU (i, 0))
        (-1 : Matrix (Fin g × n) (Fin g × n) ℝ) := by
    ext (p | p) (q | q)
    · rfl
    · simp [d₁, surfaceRows, foxJacobian, hb]
    · rfl
    · simp [d₁, surfaceRows, foxJacobian, ha, Matrix.one_apply, eq_comm]
  have e₂ : d₂.submatrix id (surfaceRows g n) =
      fromCols (foxRow v) (0 : Matrix n (Fin g × n) ℝ) := by
    rw [hd₂, fox_orientableWord ρ hρb]
    ext a (p | p)
    · simp [surfaceRows, foxRow, hρa, Matrix.submatrix_apply]
    · simp [surfaceRows, Matrix.submatrix_apply]
  have k₁ : d₁.submatrix (surfaceRows g n) id *
      (fromRows (foxColumn u) (foxColumn v)).submatrix id id = 0 := by
    rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, h₁, submatrix_zero]
    rfl
  have k₂ : d₂.submatrix id (surfaceRows g n) * d₁.submatrix (surfaceRows g n) id = 0 := by
    rw [submatrix_mul_equiv, h₂, submatrix_zero]
    rfl
  rw [pairTorsion, ← hρ, ← fourTermTorsion_submatrix (Equiv.refl n) (Equiv.refl _)
    (surfaceRows g n) (Equiv.refl n) h₁ h₂]
  change fourTermTorsion ((fromRows (foxColumn u) (foxColumn v)).submatrix id id)
    (d₁.submatrix (surfaceRows g n) id) (d₂.submatrix id (surfaceRows g n)) = _
  rw [e₁, submatrix_id_id] at k₁ ⊢
  rw [e₁] at k₂
  rw [e₂] at k₂ ⊢
  rw [← fourTermTorsion_cancel_one (by rw [det_neg, det_one, mul_one, ← pow_mul, mul_comm,
    pow_mul, neg_one_sq, one_pow]) k₁ k₂, Matrix.zero_mul, Matrix.zero_mul, sub_zero]

end Gauge.SplittingTorsion
