/-
The homology matrix of the words of a marking, and a positive choice of free generators.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingWords
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingGroup

/-!
# The homology matrices of the two parts of the library

The matrix of exponent sums in consecutive pairs is that in pairs up to the renumbering of rows
and columns, so the determinants agree. Where first homology vanishes an inversion of one free
generator of the first handlebody, if need be, makes the determinant positive.

## Main results

* `Bridge.det_homologyMatrix_eq`
* `Bridge.exists_freeLeft_det_pos`
-/

noncomputable section

open scoped Manifold ContDiff
open Casson.IsCassonOrientation (homologyMatrix)

namespace Bridge

variable {g : ℕ}

/-- The number of an index in consecutive pairs. -/
theorem val_pairIdx (q : Fin (2 * g)) :
    2 * ((pairIdx g q).1 : ℕ) + (pairIdx g q).2 = q := by
  simp [pairIdx, Fin.divNat, Fin.modNat]
  omega

/-- The exponent sums in a basis are those of the word in the basis. -/
theorem exponentSum_eq_other {G : Type*} [Group G] (x : FreeGroupBasis (Fin g) G) (γ : G)
    (k : Fin g) : Casson.IsCassonOrientation.exponentSum x γ k =
      Canon.CassonHeegaard.exponentSum k (x.repr γ) := by
  have h : (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : Fin g => ℤ) k)).comp
      (FreeGroup.lift fun j : Fin g => Multiplicative.ofAdd (Pi.single j (1 : ℤ))) =
      FreeGroup.lift fun i => Multiplicative.ofAdd (if i = k then (1 : ℤ) else 0) :=
    FreeGroup.ext_hom _ _ fun i => by simp [Pi.single_apply, eq_comm]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h (x.repr γ))

/-- The determinants of the homology matrices of the two parts of the library agree. -/
theorem det_homologyMatrix_eq {F G₁ G₂ : Type*} [Group F] [Group G₁] [Group G₂]
    (c : Fin (2 * g) → F) (x₁ : FreeGroupBasis (Fin g) G₁) (x₂ : FreeGroupBasis (Fin g) G₂)
    (j₁ : F →* G₁) (j₂ : F →* G₂) (w₁ w₂ : Fin g × Fin 2 → FreeGroup (Fin g))
    (h₁ : ∀ s, x₁.repr (j₁ (c s)) = w₁ (pairIdx g s))
    (h₂ : ∀ s, x₂.repr (j₂ (c s)) = w₂ (pairIdx g s)) :
    (homologyMatrix c x₁ x₂ j₁ j₂).det = (Canon.CassonHeegaard.homologyMatrix w₁ w₂).det := by
  rw [← Matrix.det_submatrix_equiv_self (pairIdx g) (Canon.CassonHeegaard.homologyMatrix w₁ w₂)]
  congr 1
  ext q s
  simp only [homologyMatrix, Canon.CassonHeegaard.homologyMatrix, Matrix.submatrix_apply,
    Matrix.of_apply]
  by_cases h : (q : ℕ) < g
  · rw [dif_pos h, dif_pos (by rw [val_pairIdx]; exact h), exponentSum_eq_other, h₁]
    exact congrArg (Canon.CassonHeegaard.exponentSum · _) (Fin.ext (val_pairIdx q).symm)
  · rw [dif_neg h, dif_neg (by rw [val_pairIdx]; exact h), exponentSum_eq_other, h₂]
    exact congrArg (Canon.CassonHeegaard.exponentSum · _)
      (Fin.ext (congrArg (· - g) (val_pairIdx q).symm))

/-- The inversion of one free generator. -/
def invertOne (i₀ : Fin g) : FreeGroup (Fin g) ≃* FreeGroup (Fin g) :=
  let f : FreeGroup (Fin g) →* FreeGroup (Fin g) :=
    FreeGroup.lift fun i => if i = i₀ then (FreeGroup.of i)⁻¹ else FreeGroup.of i
  have h : f.comp f = MonoidHom.id _ := FreeGroup.ext_hom _ _ fun i => by
    by_cases hi : i = i₀ <;> simp [f, hi]
  MonoidHom.toMulEquiv f f h h

/-- The exponent sums after the inversion. -/
theorem exponentSum_invertOne (i₀ k : Fin g) (w : FreeGroup (Fin g)) :
    Canon.CassonHeegaard.exponentSum k ((invertOne i₀).symm w) =
      (if k = i₀ then -1 else 1) * Canon.CassonHeegaard.exponentSum k w := by
  induction w using FreeGroup.induction_on with
  | C1 => simp [Canon.CassonHeegaard.exponentSum]
  | of i =>
    by_cases hi : i = i₀ <;> by_cases hk : i = k <;>
      simp [Canon.CassonHeegaard.exponentSum, invertOne, hi, hk] <;> simp_all [eq_comm]
  | inv_of i h => simp_all [Canon.CassonHeegaard.exponentSum]
  | mul u v hu hv =>
    simp only [Canon.CassonHeegaard.exponentSum, map_mul, toAdd_mul] at hu hv ⊢
    rw [hu, hv]
    ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Canon.ManifoldOrientation (𝓡 3) M} {U V : Set M}

/-- Some free generators of the first handlebody give a marking a positive determinant. -/
theorem exists_freeLeft_det_pos (m : Canon.HeegaardMarking o g U V)
    [Subsingleton (Canon.AbelianizedFundamentalGroup M (m.base : M))] :
    ∃ e, 0 < (Canon.CassonHeegaard.homologyMatrix ({m with freeLeft := e} :
      Canon.HeegaardMarking o g U V).leftWord m.rightWord).det := by
  rcases Int.isUnit_iff.1 (m.isUnit_det_homologyMatrix) with h | h
  · exact ⟨m.freeLeft, by rw [h]; norm_num⟩
  rcases g.eq_zero_or_pos with rfl | hg
  · rw [Matrix.det_isEmpty] at h
    exact absurd h (by norm_num)
  refine ⟨(invertOne ⟨0, hg⟩).trans m.freeLeft, ?_⟩
  set A := Canon.CassonHeegaard.homologyMatrix m.leftWord m.rightWord
  have hA : Canon.CassonHeegaard.homologyMatrix ({m with
      freeLeft := (invertOne ⟨0, hg⟩).trans m.freeLeft} :
        Canon.HeegaardMarking o g U V).leftWord m.rightWord =
      A.updateRow (⟨0, hg⟩, 0) ((-1 : ℤ) • A (⟨0, hg⟩, 0)) := by
    ext r c
    by_cases hr : r = (⟨0, hg⟩, 0)
    · subst hr
      rw [Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul]
      simp only [A, Canon.CassonHeegaard.homologyMatrix, Matrix.of_apply]
      rw [dif_pos (by simpa using hg), dif_pos (by simpa using hg)]
      refine (exponentSum_invertOne ⟨0, hg⟩ _ (m.leftWord c)).trans ?_
      simp
    · rw [Matrix.updateRow_ne hr]
      simp only [A, Canon.CassonHeegaard.homologyMatrix, Matrix.of_apply]
      split_ifs with hlt
      · refine (exponentSum_invertOne ⟨0, hg⟩ _ (m.leftWord c)).trans ?_
        rw [if_neg, one_mul]
        intro e
        have h0 : 2 * (r.1 : ℕ) + r.2 = 0 := congrArg Fin.val e
        exact hr (Prod.ext (Fin.ext (show (r.1 : ℕ) = 0 by omega))
          (Fin.ext (show (r.2 : ℕ) = 0 by omega)))
      · rfl
  rw [hA, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, h]
  norm_num

end Bridge
