import Canon.AlgebraicTopology.Spectrum.Orthogonal.SmashProduct
import Canon.Lemmas.FurtherNotions.UnitCentral

/-!
# The product of two maps of ring spectra

Two maps `f : E → R` and `g : Y → R` of orthogonal ring spectra give the bimorphism
`(x, y) ↦ f(x)g(y)`, since the unit map of `R` is central.

## Main definitions

* `ComplementaryLemmas.productPairing`: this bimorphism.
-/

open CategoryTheory OrthogonalSpectrum FurtherNotions UnitCentral
open scoped Matrix

namespace ComplementaryLemmas

variable {E Y R : OrthogonalRing}

/-- The exchange of two blocks of coordinates behind a first one. -/
def swapBehind (n p m l : ℕ) (h : n + (m + p) = l) : Equiv.Perm (Fin l) :=
  blockPermutation h 1 (finAddFlip.trans (finCongr (Nat.add_comm p m)))

theorem swapBehind_apply {n m p l : ℕ} (h : n + (m + p) = l) (i : Fin l) :
    (swapBehind n p m l h i : ℕ) =
      if (i : ℕ) < n then (i : ℕ) else if (i : ℕ) < n + m then i + p else i - m := by
  rw [swapBehind, blockPermutation_apply]
  have := i.2
  split_ifs with h₁ _
  · rfl
  · have hj : (⟨i - n, by omega⟩ : Fin (m + p)) = Fin.castAdd p ⟨i - n, by omega⟩ := rfl
    rw [hj, Equiv.trans_apply, finAddFlip_apply_castAdd]
    simp
    omega
  · have hj : (⟨i - n, by omega⟩ : Fin (m + p)) = Fin.natAdd m ⟨i - n - m, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hj, Equiv.trans_apply, finAddFlip_apply_natAdd]
    simp
    omega

/-- In a product `x(zy)` the last two factors can be exchanged, up to the order of the coordinates,
if they commute. -/
theorem mul_mul_right_comm {n m p l k q : ℕ} (h : n + (m + p) = l) (h₁ : n + p = q)
    (h₂ : q + m = l) (h₃ : n + m = k) (h₄ : k + p = l) (x : R.X n) (y : R.X m) (z : R.X p)
    (hc : R.μ m p (m + p) rfl y z =
      R.act (m + p) (blockSwap m p (m + p) rfl) (R.μ p m (m + p) (Nat.add_comm p m) z y)) :
    R.μ k p l h₄ (R.μ n m k h₃ x y) z = R.act l (permutationMatrix (swapBehind n p m l h))
      (R.μ q m l h₂ (R.μ n p q h₁ x z) y) := by
  have hq : ∀ a (ha : p + m = a), R.μ n a l (by omega) x (R.μ p m a ha z y) =
      R.μ q m l h₂ (R.μ n p q h₁ x z) y := by
    rintro _ rfl
    exact (R.μ_assoc ..).symm
  have := mul_act h 1 (finAddFlip.trans (finCongr (Nat.add_comm p m))) R x
    (R.μ p m (m + p) (Nat.add_comm p m) z y)
  rw [permutationMatrix_one, R.act_one] at this
  rw [R.μ_assoc, hc, ← hq]
  exact this

/-- In a product `xvy` with a value `v` of the unit map the last two factors can be exchanged, up to
the order of the coordinates. -/
theorem mul_unit_mul {n m p q l k : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (x : R.X n) (y : R.X m) (u : OnePoint (Fin p → ℝ)) :
    R.σ k p l h₄ (R.μ n m k h₃ x y) u =
      R.act l (permutationMatrix (swapBehind n p m l (by omega)))
        (R.μ q m l h₂ (R.σ n p q h₁ x u) y) := by
  rw [R.σ_eq_μ n p q h₁, R.σ_eq_μ k p l h₄]
  exact mul_mul_right_comm _ h₁ h₂ h₃ h₄ x y _ (mul_unit_comm R rfl (Nat.add_comm p m) y u)

theorem append_eq_dite {a b : ℕ} (u : Fin a → ℝ) (v : Fin b → ℝ) (i : Fin (a + b)) :
    Fin.append u v i = if h : i.1 < a then u ⟨i, h⟩ else v ⟨i - a, by omega⟩ := by
  induction i using Fin.addCases <;> simp

/-- The orthogonal matrix that takes the coordinates `(a, b, c)` to `(a, c, b)` is inverse to the
one that takes `(a, c, b)` to `(a, b, c)`. -/
theorem mul_swapBehind {n m p q l k : ℕ} (h₁ : n + p = q) (h₂ : q + m = l) (h₃ : n + m = k)
    (h₄ : k + p = l) (C : Matrix.orthogonalGroup (Fin l) ℝ)
    (hC : ∀ (a : Fin n → ℝ) (b : Fin m → ℝ) (c : Fin p → ℝ),
      (C : Matrix (Fin l) (Fin l) ℝ) *ᵥ (Fin.append (Fin.append a b ∘ Fin.cast h₃.symm) c ∘
        Fin.cast h₄.symm) = Fin.append (Fin.append a c ∘ Fin.cast h₁.symm) b ∘ Fin.cast h₂.symm) :
    C * permutationMatrix (swapBehind n p m l (by omega)) = 1 := by
  refine Subtype.ext (Matrix.mulVec_injective (funext fun w => ?_))
  have hw : ((permutationMatrix (swapBehind n p m l (by omega))).1 *ᵥ w) =
      Fin.append (Fin.append (fun i => w ⟨i, by omega⟩ : Fin n → ℝ)
        (fun i => w ⟨q + i, by omega⟩ : Fin m → ℝ) ∘ Fin.cast h₃.symm)
          (fun i => w ⟨n + i, by omega⟩ : Fin p → ℝ) ∘ Fin.cast h₄.symm := by
    refine (Matrix.permMatrix_mulVec _).trans (funext fun i => ?_)
    simp only [Function.comp_apply, append_eq_dite, Fin.val_cast]
    have := i.2
    have := swapBehind_apply (show n + (m + p) = l by omega) i
    split_ifs at * <;> exact congrArg w (Fin.ext (by simp; omega))
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hw, hC, OneMemClass.coe_one, Matrix.one_mulVec]
  funext i
  simp only [Function.comp_apply, append_eq_dite, Fin.val_cast]
  split_ifs <;> exact congrArg w (Fin.ext (by grind))

/-- The bimorphism `(x, y) ↦ f(x)g(y)` of two maps of ring spectra. -/
def productPairing (f : E ⟶ R) (g : Y ⟶ R) :
    Bimorphism E.toMatrixGroupSpectrum Y.toMatrixGroupSpectrum R.toMatrixGroupSpectrum where
  map n m k h x y := R.μ n m k h (f.f n x) (g.f m y)
  continuous_map n m k h := (R.kcont_μ n m k h).comp
    ((f.continuous_f n).prodMap (g.continuous_f m)).continuousGeneratedBy
  map_base n m k h x y := by
    rw [f.f_base, g.f_base]
    exact ⟨(R.μ_base n m k h (R.base n) _).1, (R.μ_base n m k h _ (R.base m)).2⟩
  map_equivariant n m k h A B C hC x y := by
    rw [f.f_act, g.f_act]
    exact R.μ_equivariant n m k h A B C hC _ _
  map_σ_right n m p q k l h₁ h₂ h₃ h₄ x y u := by
    subst h₁
    rw [g.f_σ, R.σ_eq_μ, R.σ_eq_μ k, R.μ_assoc]
  map_σ_left n m p q k l h₁ h₂ h₃ h₄ C hC x y u := by
    rw [f.f_σ, mul_unit_mul h₁ h₂ h₃ h₄, ← R.act_mul, mul_swapBehind h₁ h₂ h₃ h₄ C hC, R.act_one]

end ComplementaryLemmas
