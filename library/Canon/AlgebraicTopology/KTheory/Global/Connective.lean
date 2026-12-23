import Canon.AlgebraicTopology.Spectrum.Equivariant.OrthogonalGSpectrum
import Canon.AlgebraicTopology.Spectrum.Global.PowerFunctor
import Canon.Lemmas.GlobalKTheory.Laws

/-!
# The connective global K-theory spectrum `ku`

The orthogonal spectrum with value `C(Sym(ℂⁿ), Sⁿ)` at `ℝⁿ`, multiplied by tensor product of
subspaces and concatenation of labels, as an ultra-commutative ring spectrum.
-/

open CategoryTheory
open scoped OnePoint Matrix

noncomputable section

namespace GlobalKTheory

/-- `ku` as an orthogonal ring spectrum, before its commutativity is recorded. -/
def kuRing : OrthogonalRingSpectrum.{0} where
  X n := Level n
  base n := levelBase n
  act n A := levelAct A
  σ n m _ h E v := levelMul h E (unitPoint m v)
  μ _ _ _ h := levelMul h
  ι := unitPoint 0 ((0 : Fin 0 → ℝ) : OnePoint (Fin 0 → ℝ))
  act_one _ := levelAct_one
  act_mul _ := levelAct_mul
  act_base _ := levelAct_empty
  continuous_act := continuous_levelAct
  continuous_σ _ _ _ h := continuous_levelMul_unitPoint h
  σ_base n m k h v := (levelMul_empty h (levelBase n) (unitPoint m v)).1
  σ_infty n m k h E := by
    show levelMul h E (unitPoint m ∞) = _
    rw [unitPoint_infty, (levelMul_empty h E (levelBase m)).2]
  σ_zero _ := levelMul_unit_right
  σ_assoc n m p k l h₁ h₂ E a b := by
    rw [levelMul_assoc h₁ h₂ (by omega), levelMul_unitPoint]
    rfl
  σ_equivariant n m k h A B C hC E v := by
    rw [← levelAct_unitPoint B v]
    exact levelMul_equivariant h A B C hC E _
  continuous_μ _ _ _ h := continuous_levelMul h
  μ_base _ _ _ h E F := levelMul_empty h E F
  μ_equivariant _ _ _ h A B C hC := levelMul_equivariant h A B C hC
  μ_assoc n m p k l h₁ h₂ := levelMul_assoc h₁ h₂ (by omega)
  μ_unit _ E := ⟨levelMul_unit_left E, levelMul_unit_right E⟩
  σ_eq_μ n m k h E v := by rw [levelMul_unit_left]
  central n C hC E t := by
    refine levelMul_comm _ _ C (finRotate (n + 1)) hC ?_ ?_ _ _ <;> funext i <;> refine Fin.ext ?_
    · simp only [Function.comp_apply, coe_finRotate, Fock.inlIdx, Fock.inrIdx]
      rw [if_neg fun h => by have := congrArg Fin.val h; simp at this; omega]
      simp
    · simp only [Function.comp_apply, coe_finRotate, Fock.inlIdx, Fock.inrIdx]
      rw [if_pos (Fin.ext (by simp))]
      simp

/-- The multiplication of `ku` is commutative. -/
theorem isUltraCommutative_kuRing : OrthogonalRingSpectrum.IsUltraCommutative kuRing :=
  fun n m k h h' E F => by
    refine levelMul_comm h h' (OrthogonalSpectrum.blockSwap n m k h)
      ((finCongr h).symm.trans (finAddFlip.trans (finCongr h'))) rfl ?_ ?_ E F <;> funext i
    · simp [Fock.inlIdx, Fock.inrIdx, finAddFlip_apply_castAdd]
    · simp [Fock.inlIdx, Fock.inrIdx, finAddFlip_apply_natAdd]

/-- The connective global K-theory spectrum `ku`: its value at `ℝⁿ` is the space
`C(Sym(ℂⁿ), Sⁿ)` of configurations of pairwise orthogonal finite-dimensional subspaces of the
symmetric algebra, labelled by points of `Sⁿ`. An orthogonal matrix acts on the labels and, through
the symmetric algebra, on the subspaces; two configurations multiply by multiplying subspaces in
disjoint variables and concatenating labels; the unit sends `v` to the line of `1` labelled `v`.
It is an object of the category of ultra-commutative ring spectra.

Convention: levels are indexed by `ℝⁿ`, as for all orthogonal spectra of the library, in place of all euclidean spaces; `Sym(ℂⁿ)` is `ℂ[X₁,…,Xₙ]`, monomials orthogonal, `X^α` of squared norm `α!`; `S ⊗ T` is read through the isometry `Sym(ℂⁿ) ⊗ Sym(ℂᵖ) ≅ Sym(ℂⁿ⁺ᵖ)` as the span of the products.

See more: standard textbooks
See more: schwede-global-homotopy-theory p.649 -/
def ku : UltraCommutativeRingSpectrum.{0} :=
  ⟨kuRing, isUltraCommutative_kuRing⟩

end GlobalKTheory
