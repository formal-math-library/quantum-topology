/-
The flattenings of principal decorations are strong.
-/
import Canon.Lemmas.ExtendedBloch.Decorated.StrongDecoration

/-!
# Principal decorations along a gluing

When the vectors at the vertices of glued tetrahedra agree after matrices of `SL(2, ℂ)`, the
flattenings of their principal decorations have potentials and parity signs along the gluing, so
they form a strong flattening.

## Main results

* `FiniteTypeFoundations.exists_potentials_principal`.
-/

noncomputable section

open CrossRatioCocycle DecoratedSimplex StrongFlattening RogersSheets
open scoped MatrixGroups

namespace FiniteTypeFoundations

variable {ι : Type*} {G : ι → Fin 4 → ι → Fin 4 → SL(2, ℂ) → Prop} {v : ι → Fin 4 → SignedVec}

/-- The length of a principal decoration on a glued side is that of the partner side. -/
theorem ofVertices_len_eq (hv : ∀ j a b, a ≠ b → areaSq (v j a) (v j b) ≠ 0) (hG : Respects v G)
    {j j' : ι} {i i' : Fin 4} {A : SL(2, ℂ)} (h : G j i j' i' A) {k k' : Fin 3} (hk : k ≠ k') :
    (Simplex.ofVertices (v j) (hv j)).len (i.succAbove k) (i.succAbove k') =
      (Simplex.ofVertices (v j') (hv j')).len (i'.succAbove k) (i'.succAbove k') := by
  simp only [Simplex.ofVertices, if_neg fun e => hk (Fin.succAbove_right_injective e)]
  rw [← hG j i j' i' A h k, ← hG j i j' i' A h k', areaSq_smul]

/-- **Potentials and parity signs of the principal flattenings.** -/
theorem exists_potentials_principal (hv : ∀ j a b, a ≠ b → areaSq (v j a) (v j b) ≠ 0)
    (hG : Respects v G) (σ : ι → Simplex 4) (hσ : ∀ j, σ j = .ofVertices (v j) (hv j)) :
    ∃ (c : ι → Fin 4 → ℂ) (g : ι → ℂ), (∀ j, g j * g j = 1) ∧
      (∀ j i j' i' A, G j i j' i' A → ∀ k : Fin 3,
        pairLog (flatFst (σ j).shape (σ j).flatP) (flatSnd (σ j).shape (σ j).flatQ)
            (pair (i.succAbove k) i) + c j (i.succAbove k) =
          pairLog (flatFst (σ j').shape (σ j').flatP) (flatSnd (σ j').shape (σ j').flatQ)
            (pair (i'.succAbove k) i') + c j' (i'.succAbove k)) ∧
      ∀ j i j' i' A, G j i j' i' A →
        g j * sideSign (σ j).flatP (σ j).flatQ i = g j' * sideSign (σ j').flatP (σ j').flatQ i' := by
  obtain rfl : σ = fun j => Simplex.ofVertices (v j) (hv j) := funext hσ
  set τ := fun j => Simplex.ofVertices (v j) (hv j)
  have hd : ∀ j a b, a ≠ b → repDet (v j) a b ≠ 0 := fun j a b h h0 =>
    hv j a b h (by rw [← repDet_sq, h0, zero_pow two_ne_zero])
  obtain ⟨c, g, hg₂, hc, hg⟩ := exists_potentials (fun j i j' i' => ∃ A, G j i j' i' A)
    (fun j => (τ j).flatP) (fun j => (τ j).flatQ) (fun j => (τ j).w0) (fun j => (τ j).w1) hd
    (fun j => by
      have e := (exp_flat (τ j).shape_ne_zero (τ j).shape_ne_one (τ j).flatP (τ j).flatQ).1
      rw [(τ j).flatFst_flatP, (shape_eq_repDet (τ j)).1] at e
      exact e)
    (fun j => by
      have e := (exp_flat (τ j).shape_ne_zero (τ j).shape_ne_one (τ j).flatP (τ j).flatQ).2
      rw [(τ j).flatSnd_flatQ, (shape_eq_repDet (τ j)).2] at e
      exact e)
    (fun j i j' i' ⟨A, h⟩ k => cornerRatio_eq_of_smul (hv j) (hv j') A (hG j i j' i' A h) k)
    (fun j => (τ j).len) (fun j => (τ j).len_comm)
    (fun j a b h => ((τ j).exp_len a b h).trans (repDet_sq (v j) a b).symm)
    (fun j => rfl) (fun j => rfl) (fun j i j' i' ⟨A, h⟩ k k' hk => ofVertices_len_eq hv hG h hk)
  refine ⟨c, g, hg₂, fun j i j' i' A h k => ?_, fun j i j' i' A h => hg j i j' i' ⟨A, h⟩⟩
  simp only [Simplex.flatFst_flatP, Simplex.flatSnd_flatQ]
  exact hc j i j' i' ⟨A, h⟩ k

end FiniteTypeFoundations

end
